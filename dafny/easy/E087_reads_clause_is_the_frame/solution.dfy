// E087 | The reads clause is the frame | 1-2 min | class, reads, frame, opaque function
// GOAL
//   A Cell object has one int field, val. Total(a, b) is a.val + b.val, declared `opaque`, so
//   outside its body the verifier sees only its signature: its result type and its frame (the
//   `reads` clause, the objects its value may depend on). Client saves t := Total(a, b), writes a
//   third cell c (known to differ from a and b), and asserts Total(a, b) == t. Everything is frozen
//   except one line in the gap between the spec regions: Total's reads clause. The stub's
//   `reads *` (every object) lets Total depend on c too, so Client cannot conclude. Narrow it.
//   `ensures` is banned outside the spec: restating the body there would undo `opaque`.
// BANNED: ensures
//
// GUIDE
//   Entries R1–R3 and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Total
  1. The frame must cover the body: every object whose field the body reads.               R1
  2. Client sees only Total's frame, not its body. A frame of `*` changes with every write
     (R3); a frame that lists exactly the objects the body reads keeps its value across a
     write to c, because Client knows c != a and c != b.                                 R2, R3
  Checkpoints. The stub (`reads *`): one error, "assertion might not hold", at Client's
  assert. A frame listing only one of the two cells: "insufficient reads clause to read
  field" in Total's body, and Client verifies. No reads line at all: two such errors, one
  for each cell.
*/

// BEGIN SPEC
class Cell {
  var val: int
}

opaque function Total(a: Cell, b: Cell): int
// END SPEC
  reads a, b
// BEGIN SPEC
{
  a.val + b.val
}

method Client(a: Cell, b: Cell, c: Cell)
  requires c != a && c != b
  modifies c
{
  var t := Total(a, b);
  c.val := 7;
  assert Total(a, b) == t;
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Client never sees Total's body, only its frame. Which objects does the frame `reads *` say
    Total's value may depend on, and does c count (R3)?
H2. List exactly the objects whose fields the body reads (R1). Then the write to c, which Client
    knows is neither of them, keeps Total(a, b) (R2, W1).
H3. reads a, b
*/
