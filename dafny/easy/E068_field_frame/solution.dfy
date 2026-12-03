// E068 | Modify one field only | 1-2 min | class, modifies, frame expression, field frame, old
// GOAL
//   A Cell object has two int fields, val and tag. SetVal(c, v) sets c.val to v, and Client calls
//   it and must conclude that c.tag kept its value. Everything is frozen except one line in the
//   gap between the spec regions: SetVal's frame. The stub's `modifies c` lets SetVal change every
//   field of c, so Client cannot conclude anything about c.tag. Narrow the frame.
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · SetVal
  1. After the call SetVal(c, 5), Client knows about c only what SetVal promises: its ensures
     (c.val == 5) and its frame, the objects and fields it may change. The frame `modifies c`
     allows any field of c to change, tag included.                                          R1
  2. In the gap, write a frame that names only the field SetVal's body writes. Then a caller
     knows every other field of c is unchanged.                                              R1
  Checkpoints. The stub (`modifies c`): one error, "a postcondition could not be proved on this
  return path", at Client, on c.tag == old(c.tag). A frame naming the other field instead:
  "assignment might update an object not in the enclosing context's modifies clause" at
  c.val := v, plus the same Client error. No frame line at all: only the assignment error.
*/

// BEGIN SPEC
class Cell {
  var val: int
  var tag: int
}

method SetVal(c: Cell, v: int)
  ensures c.val == v
// END SPEC
  modifies c`val
// BEGIN SPEC
{
  c.val := v;
}

method Client(c: Cell)
  modifies c
  ensures c.val == 5 && c.tag == old(c.tag)
{
  SetVal(c, 5);
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. After the call, Client knows only SetVal's ensures and its frame. Which fields of c does the
    frame `modifies c` allow SetVal to change, and which one does its body really write (R1)?
H2. A frame can name one field of an object instead of the whole object, with a backtick between
    them. A caller then knows every other field kept its value (R1, the probe after R1_SetX).
H3. modifies c`val
*/
