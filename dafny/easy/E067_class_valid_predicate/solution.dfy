// E067 | Class invariant Valid() | 2-3 min | class, ghost predicate, reads this, class invariant
// GOAL
//   A Range object holds two int fields lo and hi. Valid() is its class invariant: the fact that
//   every method may assume at the start and must give back at the end. Write Valid() (a reads
//   clause and a body) so that Width(), the number hi - lo as a nat (an int >= 0), verifies; then
//   write Widen, which moves lo down and hi up by d.
//
// GUIDE
//   Entries R1 and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

/* SKELETON · Valid
  1. Give Valid() a reads clause, on its own line between END SPEC and the `{`. A function reads
     nothing by default, and Valid's body must read this object's fields.                   R1
  2. The body: the one fact about lo and hi that Width needs for hi - lo to be a nat, and
     that the constructor's a <= b gives.                                                  R1
  Checkpoints. The stub's body `true`: "value does not satisfy the subset constraints of
  'nat'" on Width's hi - lo. The right body without the reads clause: the same error, plus
  "insufficient reads clause to read field" on the body.
*/

// BEGIN SPEC
class Range {
  var lo: int
  var hi: int

  ghost predicate Valid()
// END SPEC
    reads this
  {
    lo <= hi
  }

  /* SKELETON · Widen
    1. Two field assignments: lo goes down by d, hi goes up by d. `modifies this` allows them.
    2. Nothing else: `requires Valid()` puts the invariant in the context at the start, and the
       verifier re-proves `ensures Valid()` from the new field values by itself.             W1
    Checkpoints. Only the lo assignment: "a postcondition could not be proved on this return
    path" on hi == old(hi) + d. An empty body: the same error on lo == old(lo) - d.
  */

// BEGIN SPEC
  constructor (a: int, b: int)
    requires a <= b
    ensures Valid() && lo == a && hi == b
  {
    lo := a;
    hi := b;
  }

  method Widen(d: nat)
    requires Valid()
    modifies this
    ensures Valid() && lo == old(lo) - d && hi == old(hi) + d
// END SPEC
  {
    lo := lo - d;
    hi := hi + d;
  }

// BEGIN SPEC
  function Width(): nat
    requires Valid()
    reads this
  {
    hi - lo
  }
// END SPEC
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Width's body hi - lo must be a nat, and all Width knows is Valid(). So what must Valid() say,
    and what may its body read (R1)?
H2. Valid needs a reads clause naming this object, and a body comparing lo and hi (R1). Widen is
    two assignments; Valid() at the start gives Valid() at the end (W1).
H3. reads this   and the body   lo <= hi      Widen: lo := lo - d; hi := hi + d;
*/
