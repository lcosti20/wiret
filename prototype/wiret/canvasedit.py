"""The edits the graph canvas makes, without the canvas: wiring two pins, dropping a wire on a
node, disconnecting a pin and setting an input's value. The desktop editor (editor.py) and the
web page (webapi.edit) both make their canvas edits through these, so the rules are the same.

Each function changes the graph and returns a short description of the edit (for the status
line and the undo history), returns None when there is nothing to do, or raises Refused with
the reason to show.
"""
from __future__ import annotations

import re
from typing import Callable, Optional

from . import ops
from . import palette as pal
from .checker import GraphInfo
from .explain import type_words
from .model import Attr, Box, Graph, Lit, PinRef, set_note_text
from .parser import ParseError, parse_literal
from .printer import fmt_string
from .registry import (COUNTED_PINS, PRIM_TYPES, can_convert, enum_values, flattenable_pin,
                       indexed_name, is_flat, lit_fits, pin_count, pin_index, removable_pin)

# geom(node id) -> (x, y, width) of a node as drawn, or None; used to place an inserted node
Geom = Callable[[str], Optional[tuple]]


class Refused(Exception):
    """An edit the canvas does not make. The message says why, in plain words."""


def connect(g: Graph, info, idx, a: tuple, b: tuple, geom: Geom) -> Optional[str]:
    """Wire pin `a` to pin `b`, each (node, "in"/"out", pin), in either order. A data wire
    between different types that convert gets a visible Convert node in between."""
    (na, da, pa), (nb, db, pb) = a, b
    if da == db:
        raise Refused("Connect an output pin to an input pin.")
    if da == "in":
        (na, da, pa), (nb, db, pb) = b, a
    if na == nb:
        raise Refused("A node cannot be wired to itself.")
    sig_a, sig_b = info.sigs.get(na), info.sigs.get(nb)
    out = sig_a.output(pa) if sig_a else None
    inp = sig_b.input(pb) if sig_b else None
    if out is None or inp is None:
        return None
    if out.is_exec != inp.is_exec:
        raise Refused("Exec pins connect only to exec pins (E0120).")
    if out.is_exec:
        single = sig_a.exec_outs[0].name if len(sig_a.exec_outs) == 1 else None
        ops.wire_exec(g, na, pa, nb, pb, single)
        return f"Wired {na}.{pa} -> {nb}" + ("" if pb == "in" else f".{pb}")
    target = g.node(nb)
    if out.type == inp.type or (target is not None and target.kind == "Format"
                                and out.type in PRIM_TYPES):
        # a Format input takes the type of what is bound to it (section 3.3)
        ops.bind(g, nb, pb, PinRef(na, pa))
        return f"Bound {nb}.{pb} = {na}.{pa}"
    if can_convert(out.type, inp.type, idx):
        # Insert a visible Convert node rather than changing a type silently (section 7.5)
        ga, gb = geom(na) or (0, 0, 0), geom(nb) or (0, 0, 0)
        conv = ops.create_node(g, "Convert", None, [out.type, inp.type],
                               (ga[0] + ga[2] + gb[0]) / 2 - 60, (ga[1] + gb[1]) / 2 + 40)
        ops.bind(g, conv.id, "value", PinRef(na, pa))
        ops.bind(g, nb, pb, PinRef(conv.id, "result"))
        return f"Inserted {conv.id} = Convert#<{out.type}, {inp.type}>"
    raise Refused(f"Cannot connect {out.type} to {inp.type}: no conversion exists (E0110).")


def connect_to_node(g: Graph, info, idx, a: tuple, nid: str, geom: Geom) -> Optional[str]:
    """A wire from pin `a` dropped on a node: connect it to the first pin there that fits."""
    na, da, pa = a
    sig = info.sigs.get(nid)
    src_sig = info.sigs.get(na)
    if sig is None or src_sig is None:
        return None
    pin = src_sig.output(pa) if da == "out" else src_sig.input(pa)
    if pin is None:
        return None
    if da == "out":
        cands = [p for p in sig.inputs if p.is_exec == pin.is_exec and
                 (pin.is_exec or p.type == pin.type) and
                 (pin.is_exec or g.node(nid).binding(p.name) is None)]
        if cands:
            return connect(g, info, idx, a, (nid, "in", cands[0].name), geom)
    else:
        cands = [p for p in sig.outputs if p.is_exec == pin.is_exec and
                 (pin.is_exec or p.type == pin.type)]
        if cands:
            return connect(g, info, idx, a, (nid, "out", cands[0].name), geom)
    return None


def disconnect(g: Graph, info, nid: str, d: str, pin: str) -> str:
    """Remove the wires at one pin: what feeds an input, or everything an output feeds."""
    sig = info.sigs[nid]
    if d == "in":
        p = sig.input(pin)
        if p is not None and p.is_exec:     # remove every exec wire into this pin
            for m in g.nodes:
                m.execs = [e for e in m.execs
                           if not (e.target == nid and (e.target_pin or "in") == pin)]
        else:
            ops.unbind(g, nid, pin)
    else:
        p = sig.output(pin)
        if p is not None and p.is_exec:
            single = sig.exec_outs[0].name if len(sig.exec_outs) == 1 else None
            ops.unwire_exec(g, nid, pin, single)
        else:
            for m in g.nodes:
                for b in list(m.bindings):
                    if isinstance(b.value, PinRef) and b.value.node == nid and b.value.pin == pin:
                        m.bindings.remove(b)
    return f"Disconnected {nid}.{pin}"


def toggle_bool(g: Graph, nid: str, pin: str) -> str:
    """Flip a bool input's value (true when it has none yet)."""
    b = g.node(nid).binding(pin)
    new = Lit("bool", not (b is not None and isinstance(b.value, Lit) and b.value.value))
    ops.bind(g, nid, pin, new)
    return f"Set {nid}.{pin} = {'true' if new.value else 'false'}"


def literal_prompt(g: Graph, info, idx, nid: str, pin: str) -> Optional[dict]:
    """What to ask when an input's value is edited: {"type", "current", "hint"}, or None when
    the pin takes no typed value (an exec pin)."""
    p = info.sigs[nid].input(pin)
    if p is None or p.is_exec:
        return None
    from .printer import fmt_lit
    b = g.node(nid).binding(pin)
    current = fmt_lit(b.value) if b is not None and isinstance(b.value, Lit) else ""
    hint = ""
    if p.type in idx.enums:
        hint = "One of: " + ", ".join(m for m, _ in enum_values(idx.enums[p.type]))
    return {"type": p.type, "current": current, "hint": hint}


def set_literal(g: Graph, info, idx, nid: str, pin: str, text: str, verbatim: bool = False) -> str:
    """Set an input to the value typed for it. Empty text unbinds it (it takes its default).
    A string needs no quotes, and an enum member no type name. With `verbatim` (a text field
    on the canvas), the text of a string input is the string itself, spaces and quotes kept."""
    p = info.sigs[nid].input(pin)
    if p is None or p.is_exec:
        raise Refused(f"{nid}.{pin} takes no value.")
    if p.type in idx.structs:
        raise Refused(f"A {p.type} has no typed value. Wire a 'Make {p.type}' node into {nid}.{pin}.")
    b = g.node(nid).binding(pin)
    if verbatim and b is not None and not isinstance(b.value, Lit):
        raise Refused(f"{nid}.{pin} is wired. Disconnect it to type a value.")
    if verbatim and p.type == "string" and text:
        ops.bind(g, nid, pin, Lit("string", text))
        return f"Set {nid}.{pin} = {fmt_string(text)}"
    text = text.strip()
    if not text:
        ops.unbind(g, nid, pin)
        return f"Unbound {nid}.{pin}"
    if p.type == "string" and not text.startswith('"'):
        text = '"' + text.replace("\\", "\\\\").replace('"', '\\"') + '"'
    if p.type in idx.enums and "." not in text and "::" not in text:
        text = f"{p.type}::{text}"          # a bare member name is enough
    try:
        lit = parse_literal(text)
    except ParseError as e:
        if p.type not in idx.enums:
            raise Refused(e.msg)
        lit = None
    if p.type in idx.enums and (lit is None or not lit_fits(lit, p.type) or
                                idx.enums[p.type].member(lit.value.split(".")[1]) is None):
        names = ", ".join(m for m, _ in enum_values(idx.enums[p.type]))
        raise Refused(f"{text} is not a member of {p.type}. Choose one of: {names}")
    if not lit_fits(lit, p.type):
        raise Refused(f"{text} is not a valid {p.type}")
    ops.bind(g, nid, pin, lit)
    return f"Set {nid}.{pin} = {text}"


def palette(g: Graph, info, idx, context: Optional[tuple] = None) -> Optional[tuple]:
    """The node palette: (title, items, ranked by palette.rank). With a pin `context`
    (node, "in"/"out", pin), only nodes with a pin that fits are listed. None when the
    context pin does not exist."""
    candidates = pal.items(g, idx)
    title = "Add node — type to search (↑↓, Enter)"
    if context:
        nid, d, pin = context
        sig = info.sigs.get(nid)
        p = (sig.output(pin) if d == "out" else sig.input(pin)) if sig else None
        if p is None:
            return None
        candidates = [it for it in candidates
                      if pal.compatible(it, g, idx, d, p.type) is not None]
        title = f"Add a node for {nid}.{pin} ({type_words(p.type)})"
    return title, candidates


def add_node(g: Graph, idx, item, x: float, y: float, context: Optional[tuple] = None,
             geom: Optional[Geom] = None) -> tuple:
    """Add the palette item at (x, y): (its id, a description of the edit). With a pin
    `context`, the new node is wired to that pin; a producer for an input goes to its left."""
    if context and context[1] == "in":
        x -= 200
    n = ops.create_node(g, item.kind, item.symbol, item.targs, x, y)
    if not context:
        return n.id, f"Added {n.id}"
    info = GraphInfo(g, idx)
    nid, d, pin = context
    sig = info.sigs[nid]
    p = sig.output(pin) if d == "out" else sig.input(pin)
    other = pal.compatible(item, g, idx, d, p.type)
    reason = connect(g, info, idx, context, (n.id, "in" if d == "out" else "out", other),
                     geom or (lambda _nid: None))
    return n.id, reason or f"Added {n.id}"


def place_unplaced(g: Graph, remembered: dict) -> None:
    """Give every node without a `pos` one, where the automatic layout put it: auto-placed
    nodes get a `pos` when first saved (section 2.3)."""
    for n in g.nodes:
        if g.place(n.id) is None:
            x, y = remembered.get((g.name, n.id), (0, 0))
            ops.place(g, n.id, x, y)


# -- the context menu's edits ------------------------------------------------------------
# Each takes what was typed into the menu's prompt. The desktop editor asks with its dialogs,
# the web page with a box over the canvas; both then call these.

def set_enum(g: Graph, nid: str, pin: str, ty: str, member: str) -> str:
    ops.bind(g, nid, pin, Lit("enum", f"{ty}.{member}"))
    return f"Set {nid}.{pin} = {ty}.{member}"


def break_struct(g: Graph, nid: str, pin: str, ty: str, geom: Geom) -> tuple:
    """A BreakStruct to the right of a struct output, wired to it: (its id, description)."""
    gm = geom(nid)
    x, y = (gm[0] + gm[2] + 60, gm[1]) if gm else (0, 0)
    n = ops.create_node(g, "BreakStruct", ty, [], x, y)
    ops.bind(g, n.id, "obj", PinRef(nid, pin))
    return n.id, f"Added {n.id}: {nid}.{pin} split into fields"


def make_for_pin(g: Graph, nid: str, pin: str, ty: str, geom: Geom) -> tuple:
    """A MakeStruct to the left of a struct input, wired into it: (its id, description)."""
    gm = geom(nid)
    x, y = (gm[0] - 220, gm[1]) if gm else (0, 0)
    n = ops.create_node(g, "MakeStruct", ty, [], x, y)
    ops.bind(g, nid, pin, PinRef(n.id, "result"))
    return n.id, f"Added {n.id}: a {ty} for {nid}.{pin}"


def rename_node(g: Graph, nid: str, new: str) -> Optional[str]:
    """Name a node, or rename a named one; every wire follows. A node named for the first
    time is declared with `node new = ...`, after the names already there (section 2.3).
    None when the name is unchanged."""
    from .parser import RESERVED
    if not new or new == nid:
        return None
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", new) or new in RESERVED or new in ("self", "it"):
        raise Refused("Not a valid name.")
    if g.node(new) or g.box(new):
        raise Refused(f"'{new}' is already used in this graph (E0102).")
    ops.rename_node(g, nid, new)
    return f"Renamed {nid} to {new}"


def captured_name(g: Graph, idx, nid: str, pin: str) -> Optional[str]:
    """The name an output pin has in `it`, where a block captures it (section 2.3), or None
    when no block does: only a captured pin can have an alias."""
    from .printer import captured_pins
    return captured_pins(g, idx).get((nid, pin))


def set_alias(g: Graph, idx, nid: str, pin: str, text: str) -> Optional[str]:
    """Give a captured output pin an alias, `.pin as alias`, or take it away (empty text), so
    `it.alias` reads it. A name `it` already holds there is refused."""
    from .parser import RESERVED
    n = g.node(nid)
    old = captured_name(g, idx, nid, pin)
    if n is None or old is None:
        raise Refused(f"'{pin}' is not read through 'it', so it has no alias.")
    new = text.strip()
    if new == old or (not new and old == pin and pin not in n.aliases):
        return None
    if new and (not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", new) or new in RESERVED
                or new in ("self", "it")):
        raise Refused("Not a valid name.")
    before = dict(n.aliases)
    if new and new != pin:
        n.aliases[pin] = new
    else:
        n.aliases.pop(pin, None)
    got = captured_name(g, idx, nid, pin)
    if new and got != new:
        n.aliases = before
        raise Refused(f"'it' already holds a pin named '{new}' there.")
    if not new and got != pin:
        return f"'{pin}' of {nid} is read as it.{got}: 'it' already holds '{pin}' there"
    return f"{nid}.{pin} is read as it.{got}"


def _place_of(g: Graph, nid: str, remembered: dict):
    p = g.place(nid)
    if p is None:
        x, y = remembered.get((g.name, nid), (0, 0))
        ops.place(g, nid, x, y)
        p = g.place(nid)
    return p


def current_prop(g: Graph, nid: str, key: str) -> str:
    """A node's or box's `label` or `color`, as text ("" when it has none)."""
    p = g.place(nid) or g.box(nid)
    v = p.prop(key) if p else None
    return v.value if v is not None else ""


def set_label(g: Graph, nid: str, text: str, remembered: dict) -> str:
    """A node's display label (layout only); empty clears it."""
    _place_of(g, nid, remembered).set_prop("label", Lit("string", text) if text else None)
    return f"Labelled {nid}"


def set_color(g: Graph, nid: str, text: str, remembered: dict) -> str:
    """A node's or box's colour, #RRGGBB; empty clears it."""
    if text and not re.fullmatch(r"#[0-9A-Fa-f]{6}", text):
        raise Refused("Use the form #RRGGBB.")
    p = g.box(nid) or _place_of(g, nid, remembered)
    p.set_prop("color", Lit("string", text.upper()) if text else None)
    return f"Coloured {nid}"


def toggle_attr(g: Graph, nid: str, name: str) -> str:
    n = g.node(nid)
    if n.attr(name):
        n.attrs = [a for a in n.attrs if a.name != name]
    else:
        n.attrs.append(Attr(name))
    return f"Toggled @{name} on {nid}"


def int_attr(g: Graph, nid: str, name: str, default: int = 2) -> int:
    a = g.node(nid).attr(name)
    return a.args[0][1].value if a and a.args else default


def set_int_attr(g: Graph, nid: str, name: str, value) -> str:
    """#name<value> on a node, value a whole number from 1 to 64 (as Sequence's #count)."""
    try:
        v = int(str(value).strip())
    except ValueError:
        raise Refused("Enter a whole number from 1 to 64.")
    if not 1 <= v <= 64:
        raise Refused("Enter a whole number from 1 to 64.")
    n = g.node(nid)
    n.attrs = [x for x in n.attrs if x.name != name] + [Attr(name, [(None, Lit("int", v))])]
    return f"Set #{name}<{v}> on {nid}"


MAX_PINS = 64


def _set_count(n, name: str, v: int):
    n.attrs = [x for x in n.attrs if x.name != name] + [Attr(name, [(None, Lit("int", v))])]


def _next_case(g: Graph, idx, n) -> Optional[Lit]:
    """The value a new Switch case starts with: the first enum member no case has yet, or the
    integer after the largest; None when there is none to suggest (it is then set by hand)."""
    ty = n.targs[0] if n.targs else None
    have = [b.value for b in n.bindings if pin_index(b.pin) and isinstance(b.value, Lit)]
    if ty in idx.enums:
        used = {v.value for v in have if v.kind == "enum"}
        for member, _ in enum_values(idx.enums[ty]):
            if f"{ty}.{member}" not in used:
                return Lit("enum", f"{ty}.{member}")
        return None
    if ty in ("i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"):
        nums = [v.value for v in have if v.kind == "int"]
        return Lit("int", max(nums) + 1 if nums else 0)
    return None


def add_pin(g: Graph, idx, nid: str) -> str:
    """The "Add pin" button: one more indexed pin on a Sequence (`then[2]`), a Switch
    (`case[2]`, given the next value that no case has) or a MakeArray (`item[2]`)."""
    n = g.node(nid)
    count = pin_count(n) if n is not None else None
    if count is None:
        raise Refused("Only a Sequence, a Switch or a MakeArray has pins to add.")
    name, base, side, _, _ = COUNTED_PINS[n.kind]
    what = "inputs" if side == "in" else "outputs"
    if count >= MAX_PINS:
        raise Refused(f"A {n.kind} has at most {MAX_PINS} {what}.")
    _set_count(n, name, count + 1)
    pin = indexed_name(base, count)
    if n.kind == "Switch":
        lit = _next_case(g, idx, n)
        if lit is not None:
            ops.bind(g, nid, pin, lit)
    return f"Added {nid}.{pin}"


def remove_pin(g: Graph, nid: str, pin: str) -> str:
    """Remove one indexed pin of a Sequence, Switch or MakeArray, with its wire and its value.
    The pins after it move down one, `case[2]` becoming `case[1]`, keeping their wires and
    values."""
    n = g.node(nid)
    count = pin_count(n) if n is not None else None
    if count is None:
        raise Refused("Only a Sequence, a Switch or a MakeArray has pins to remove.")
    name, base, side, _, least = COUNTED_PINS[n.kind]
    what = "input" if side == "in" else "output"
    ix = pin_index(pin)
    if ix is None or ix[0] != base or ix[1] >= count:
        raise Refused(f"'{pin}' is not one of the {n.kind}'s indexed {what}s.")
    if count <= least:
        raise Refused(f"A {n.kind} needs at least {least} {what}{'s' if least != 1 else ''}.")
    k = ix[1]

    def shift(p):
        i = pin_index(p)
        if i is None or i[0] != base:
            return p
        return p if i[1] < k else indexed_name(base, i[1] - 1)

    n.execs = [e for e in n.execs if e.pin != pin]
    for e in n.execs:
        e.pin = shift(e.pin)
    n.bindings = [b for b in n.bindings if b.pin != pin]
    for b in n.bindings:
        b.pin = shift(b.pin)
    _set_count(n, name, count - 1)
    return f"Removed {nid}.{pin}"


def toggle_flat(g: Graph, info, nid: str) -> str:
    """The small triangle beside a node's bottom exec output (registry.flattenable_pin):
    flatten it, so `}.else` drops its `-> { }` and the statements it runs continue in the
    node's own block, or unflatten it, so they are gathered back into `.else -> { ... }`."""
    n = g.node(nid)
    sig = info.sigs.get(nid) if n is not None else None
    pin = flattenable_pin(n, sig)
    if pin is None:
        raise Refused("Only the bottom exec output of a node, one that gives no values, "
                      "can be flattened.")
    if is_flat(n, sig):
        n.flat, n.flat_pin = False, None
        return f"Unflattened {nid}.{pin}"
    n.flat, n.flat_pin = True, pin
    return f"Flattened {nid}.{pin}"


def add_note(g: Graph, on: Optional[str], text: str) -> Optional[str]:
    """A note on a node or box, or on the whole graph (`on` None)."""
    if not text:
        return None
    ops.add_note(g, on, text)
    return "Added note"


def edit_note(g: Graph, key: str, text: str) -> Optional[str]:
    _, nt = ops.find_note(g, key)
    if nt is None or not text:
        return None
    set_note_text(nt, text)
    return "Edited note"


def delete_note(g: Graph, key: str) -> str:
    ops.delete_note(g, key)
    return "Deleted note"


def add_text_note(g: Graph, x: float, y: float, text: str) -> Optional[str]:
    """A `pres Note` at (x, y): text on the canvas, attached to nothing (section 2.3)."""
    if not text:
        return None
    bid = f"box.{len(g.boxes)}"
    g.boxes.append(Box(bid, int(x), int(y), [], w=0, h=0, kind="Note", text=text))
    return f"Added note {bid}"


def set_text_note(g: Graph, bid: str, text: str) -> Optional[str]:
    """Change a `pres Note`'s text."""
    b = g.box(bid)
    if b is None or b.kind != "Note" or not text or text == b.text:
        return None
    b.text = text
    return f"Changed the text of {bid}"


def add_box(g: Graph, x: float, y: float, title: str, member: Optional[str] = None) -> Optional[str]:
    """A box at (x, y) titled `title`, drawn around the selected node (`member`) if there is
    one. A box has no member list: the nodes inside it move with it (section 2.3)."""
    if not title:
        return None
    w, h = 360, 220
    p = g.place(member) if member else None
    if p is not None:
        x, y = p.x - 20, p.y - 40
    g.boxes.append(Box(f"box.{len(g.boxes)}", int(x), int(y), [], title=title, w=w, h=h))
    return f"Added box {title!r}"


def resize_box(g: Graph, bid: str, text: str) -> str:
    """A box's size from "width, height" (at least 40 each)."""
    try:
        w, h = (int(v) for v in (text or "").split(","))
    except ValueError:
        raise Refused("Enter the width and height, as in 360, 220.")
    b = g.box(bid)
    b.w, b.h = max(40, w), max(40, h)
    return f"Resized {bid}"


def retitle_box(g: Graph, bid: str, text: str) -> Optional[str]:
    if not text:
        return None
    g.box(bid).title = text
    return f"Retitled {bid}"


def local_prompt(idx, kw: str = "local") -> str:
    own = sorted(idx.structs) + sorted(idx.enums)
    example = f"  or  pos: {own[0]}" if own else ""
    return f"name: type   (e.g.  count: i32  or  scores: array#<i32>{example})"


def add_local(g: Graph, idx, kw: str, text: str) -> Optional[str]:
    """A local (or state) variable from "name: type"."""
    from .model import Local
    from .registry import type_ok
    if not text or ":" not in text:
        return None
    name, ty = (s.strip() for s in text.split(":", 1))
    if not re.fullmatch(r"[A-Za-z_]\w*", name) or not type_ok(ty, idx):
        own = sorted(idx.structs) + sorted(idx.enums)
        extra = f", or one of this module's types: {', '.join(own)}" if own else ""
        raise Refused("Use a valid name and a type such as i32, string "
                      f"or array#<i32>{extra}.")
    (g.locals if kw == "local" else g.states).append(Local(name, ty))
    return f"Added {kw} {name}"
