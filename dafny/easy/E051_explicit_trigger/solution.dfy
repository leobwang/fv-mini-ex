// E051 | Explicit trigger | 1-2 min | trigger, quantifier instantiation, ghost predicate
// GOAL
//   Prove UseIt: from its requires, "Good(i) for every int i", conclude Good(7). Good is a ghost
//   predicate with no body, so that requires is the only fact about it. Idx is the identity
//   function on int. The requires carries the trigger {:trigger Idx(i)}: the verifier uses the
//   forall at a value v only when the term Idx(v) appears in the proof.
//
// GUIDE
//   Entries R1–R1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · UseIt
  1. Make the term Idx(7) appear in the body, for example in an assert about its value. The
     requires then fires at i = 7, and Good(7) joins what the verifier knows.                 R1
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on ensures Good(7). A body that only asserts Good(7): "assertion might not hold" on
  that assert (Good(7) does not match the trigger Idx(i)). A term at the wrong value, such as
  Idx(3): the postcondition error again.
*/

// BEGIN SPEC
function Idx(i: int): int { i }

ghost predicate Good(i: int)

lemma UseIt()
  requires forall i {:trigger Idx(i)} :: Good(i)
  ensures Good(7)
// END SPEC
{
  assert Idx(7) == 7;  // WHY: the term Idx(7) fires the requires at i = 7
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Good(7) is the requires at i = 7. When does the verifier use a forall at a value (R1)?
H2. Only when a term matching the trigger appears: write any statement that mentions Idx(7)
    (R1; W1 does it twice in a row).
H3. assert Idx(7) == …;
*/
