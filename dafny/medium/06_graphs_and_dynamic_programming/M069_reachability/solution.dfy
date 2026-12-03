// M069 | Reachability | 12-18 min | least predicate, least lemma
// GOAL
//   Ev and CanReach are defined inductively (smallest predicates closed under their rules).
//   Prove facts about them by induction on derivations, and build derivations (ReachFar: every
//   distance n >= 8 is reachable with steps of 3 and 5). All four lemmas are {:induction false}:
//   Dafny's automatic induction is off, so each proof makes its own recursive call.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · EvSound
  1. A least lemma: the proof is an induction on the DERIVATION of Ev(n). n is an int with no
     lower bound, so this is the only induction available. {:induction false}: the recursive
     call is yours.                                                                            R2
  2. n == 0: the first rule fired, and n >= 0 && n % 2 == 0 hold. Nothing to write.
  3. n != 0: the second rule fired, so the premise Ev(n - 2) holds. Call the lemma on it: that
     adds the ensures at n - 2, and the ensures at n follows.                                  R2
  Checkpoint. Empty body: two errors "a postcondition could not be proved on this return path",
  one on each conjunct of the ensures (n >= 0 and n % 2 == 0).
*/

// BEGIN SPEC
least predicate Ev(n: int) { n == 0 || Ev(n - 2) }

least predicate CanReach(x: int, y: int) { x == y || CanReach(x + 3, y) || CanReach(x + 5, y) }

least lemma {:induction false} EvSound(n: int)
  requires Ev(n)
  ensures n >= 0 && n % 2 == 0
// END SPEC
{
  if n != 0 { EvSound(n - 2); }
}

/* SKELETON · EvComplete
  1. The other direction: BUILD a derivation of Ev(n), by ordinary induction on the nat n.     R3
  2. n == 0: Ev(0) is the first rule. Nothing to write.
  3. n > 0: n is even, so n >= 2. The call on n - 2 adds Ev(n - 2); one unfolding of Ev (the
     verifier does it) gives Ev(n). Guard the call with `if n > 0`: n - 2 must be a nat.       R3, R1
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" (related
  location: ensures Ev(n)). The call without the guard: "value does not satisfy the subset
  constraints of 'nat'" at n - 2.
*/

// BEGIN SPEC
lemma {:induction false} EvComplete(n: nat)
  requires n % 2 == 0
  ensures Ev(n)
// END SPEC
{
  if n > 0 { EvComplete(n - 2); }
}

/* SKELETON · ReachForward
  1. A least lemma on CanReach (three rules). x == y: the first rule; nothing to write.         R2
  2. x != y: one of the two step rules fired, but the verifier does not know which. Split with
     an `if` on the first step's premise, and in each branch call the lemma on the premise
     that holds there (one step of 3, else one step of 5).                                      R4
  Checkpoints. Empty body, or the else branch left empty: two errors "a postcondition could not
  be proved on this return path" (x <= y and y != x + 1). A single call on the +3 premise with
  no split: "a precondition for this call could not be proved", twice. The split without the
  `x != y` test: the same precondition error on the else call.
*/

// BEGIN SPEC
least lemma {:induction false} ReachForward(x: int, y: int)
  requires CanReach(x, y)
  ensures x <= y && y != x + 1
// END SPEC
{
  if x != y {
    if CanReach(x + 3, y) {
      ReachForward(x + 3, y);
    } else {
      ReachForward(x + 5, y);
    }
  }
}

/* SKELETON · ReachFar
  1. Build derivations (R3) by induction on n; `decreases n` is in the spec because the first
     parameter, x, is not the measure (W1). A step of 3 goes from n - 3 to n, and the call
     needs n - 3 >= 8: so there are three base cases, n = 8, 9, 10.                           R3, W1
  2. Base cases. 8 = 3 + 5 and 10 = 5 + 5 are two-step derivations: the verifier finds them by
     itself. 9 = 3 + 3 + 3 takes three steps: assert one intermediate point first.             R1
  3. n >= 11: the induction hypothesis at n - 3, with the START POINT moved one step of 3
     along; one unfolding of CanReach then gives CanReach(x, x + n).                            W1
  Checkpoints. Without the recursive call, or calling it from x instead of the moved start:
  "a postcondition could not be proved on this return path" on that branch. Without the n == 10
  case: "a precondition for this call could not be proved" (requires n >= 8). The n == 9 case
  with no assert: "a postcondition could not be proved on this return path" there. One assert
  is enough there; 8 and 10 need none.
*/

// BEGIN SPEC
lemma {:induction false} ReachFar(x: int, n: int)
  requires n >= 8
  ensures CanReach(x, x + n)
  decreases n
// END SPEC
{
  if n == 8 {
  } else if n == 9 {
    assert CanReach(x + 3, x + 9);
  } else if n == 10 {
  } else {
    ReachFar(x + 3, n - 3);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. EvSound and ReachForward are least lemmas: call the lemma on the premise of the rule that
    fired (R2, R4). EvComplete and ReachFar build derivations: a call gives the predicate one
    step away, and the verifier unfolds the rest (R3, R1).
H2. EvSound: if n != 0, recurse on n - 2 (R2). EvComplete: the same call under `if n > 0` (R3).
    ReachForward: case on which step rule fired (R4). ReachFar: base cases 8, 9, 10 (9 needs one
    intermediate assert, R1); n >= 11 reduces to n - 3 from the moved start point (W1).
H3. if x != y { if CanReach(x + 3, y) { ReachForward(x + 3, y); } else { ReachForward(x + 5, y); } }
    ReachFar: n == 9: assert CanReach(x + 3, x + 9);   n >= 11: ReachFar(x + 3, n - 3);
*/
