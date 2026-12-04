// E088 | Frames that name a field | 2-3 min | class, reads, modifies, frame expression, field frame, opaque
// GOAL
//   A Node has a successor next (null for none) and a flag marked. Closed(s) says that every node
//   in the set s whose next is not null has its next in s; MarkAll(s) sets marked on every node
//   in s. Client(s, t) marks s and must still know Closed(t), for ANY set t, sharing nodes with s
//   or not. Everything is frozen except the two frame lines in the gaps between the spec regions,
//   and the stub's frames name whole nodes: narrow each one to the single field it needs. Closed
//   is opaque, so callers never see its body, only its frame (with a visible body, Client would
//   re-evaluate Closed(t) after the call, and `reads s` would pass too).
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The frames below have a SKELETON: the order in which those entries are used.

/* SKELETON · Closed and MarkAll (the two frame lines in the gaps)
  1. After the call MarkAll(s), Client knows Closed(t) only if nothing that Closed(t) reads was
     written. The frame `reads s` names whole nodes, so a write to n.marked, for an n that may be
     in t, makes Client forget Closed(t). In the first gap, name the one field of the nodes in s
     that Closed's body reads.                                                                R1, R2
  2. The frame `modifies s` lets MarkAll write every field of the nodes in s. Client's own frame
     allows one field only, so the call is rejected, and Client also forgets every next field.
     In the second gap, name the one field of the nodes in s that MarkAll's body writes.     R3, R4
  3. Client then gets Closed(t) from the two frames alone: no `s !! t` is needed.                W1
  Checkpoints. The stub: two errors in Client, "call might violate context's modifies clause" at
  MarkAll(s) and "assertion might not hold" at assert Closed(t). Only Closed's frame narrowed:
  the same two errors. Only MarkAll's frame narrowed: the assertion error alone. The first gap
  empty: "insufficient reads clause to read field" in Closed's body. The second gap empty:
  "assignment might update an object field not in the enclosing context's modifies clause" at
  n.marked := true.
*/

// BEGIN SPEC
class Node {
  var next: Node?
  var marked: bool
}

opaque ghost predicate Closed(s: set<Node>)
// END SPEC
  reads s`next
// BEGIN SPEC
{
  forall n :: n in s && n.next != null ==> n.next in s
}

method MarkAll(s: set<Node>)
// END SPEC
  modifies s`marked
// BEGIN SPEC
  ensures forall n :: n in s ==> n.marked
{
  forall n | n in s {
    n.marked := true;
  }
}

method Client(s: set<Node>, t: set<Node>)
  requires Closed(t)
  modifies s`marked
{
  MarkAll(s);
  assert Closed(t);
  assert forall n :: n in s ==> n.marked;
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Client sees only the two contracts, never the bodies. Which field does Closed's body read, and
    which field does MarkAll's body write (R1, R3)?
H2. A frame can name one field of every object in a set: the set, a backtick, the field. Use that
    form in both gaps: in `reads` as R1's Low, in `modifies` as R3_AllOn; W1 uses the two together.
H3. reads s`next   and   modifies s`marked
*/
