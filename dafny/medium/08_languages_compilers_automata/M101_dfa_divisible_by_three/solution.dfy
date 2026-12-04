// M101 | Design a DFA for multiples of three | 15-20 min | DFA design, state invariant, snoc lemma, seq induction, {:induction false}, mod arithmetic
// GOAL
//   A word w: seq<bool> is a binary number written most significant bit first (true is 1, false
//   is 0). Value(w) is that number: Value([]) = 0, Value([true, true, false]) = 6. Design a DFA
//   (deterministic finite automaton) that accepts exactly the multiples of 3: write the body of
//   Delta(q, b), the state reached from state q by reading the bit b. The frozen ensures
//   Delta(q, b) < 3 gives it three states 0, 1, 2. Run(q, w) is the state reached from q after
//   reading all of w, first bit first, and Accepts(w) says the run from state 0 ends in state 0.
//   Prove Div3: Accepts(w) exactly when Value(w) % 3 == 0 (x % 3 is the remainder, 0, 1 or 2).
//   Div3 carries {:induction false}, which turns off Dafny's automatic induction (a hypothesis
//   exists only where a proof calls the lemma); it could not help anyway, since Div3 is too weak
//   to be its own induction hypothesis. You will write lemmas of your own.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the lemma below have a SKELETON: the order in which those entries are used.

/* SKELETON · Delta
  1. Decide what each state says about the bits read so far. It must fit the empty word in the
     start state 0, and "the run ends in state 0" must mean exactly "a multiple of 3". Only
     three states, so a state cannot remember the whole number: what part of it is enough?
  2. Work out how one more bit b changes the value of the bits read so far (they are read most
     significant first, so the old bits move one place left). Delta(q, b) is what your meaning
     of q becomes after that change. Keeping it below 3 needs no proof step if it ends in % 3. R1
  Checkpoints. The stub's Delta (always 0) accepts every word, so Div3 is false and no proof of
  it can verify. Any Delta that keeps the ensures type-checks; only a right one lets the proof
  below go through.
*/

// BEGIN SPEC
function Run(q: nat, w: seq<bool>): nat
  decreases |w|
{
  if |w| == 0 then q else Run(Delta(q, w[0]), w[1..])
}

predicate Accepts(w: seq<bool>)
{
  Run(0, w) == 0
}

function Value(w: seq<bool>): nat
{
  if |w| == 0 then 0 else 2 * Value(w[..|w| - 1]) + (if w[|w| - 1] then 1 else 0)
}

function Delta(q: nat, b: bool): nat
  ensures Delta(q, b) < 3
// END SPEC
{
  (2 * q + (if b then 1 else 0)) % 3
}

// Reading w + [b] is reading w, then one Delta step on b.
lemma {:induction false} RunSnoc(q: nat, w: seq<bool>, b: bool)
  ensures Run(q, w + [b]) == Delta(Run(q, w), b)
  decreases |w|  // WHY: q is not smaller at the call; the word is
{
  if |w| > 0 {
    assert (w + [b])[1..] == w[1..] + [b];
    RunSnoc(Delta(q, w[0]), w[1..], b);
  }
}

lemma ModStep(v: int, c: int)
  ensures (2 * (v % 3) + c) % 3 == (2 * v + c) % 3
{
}

// The state after w is the remainder of Value(w): Div3 strengthened.
lemma {:induction false} RunValue(w: seq<bool>)
  ensures Run(0, w) == Value(w) % 3
{
  if |w| > 0 {
    var u, b := w[..|w| - 1], w[|w| - 1];
    assert w == u + [b];
    RunValue(u);
    RunSnoc(0, u, b);
    ModStep(Value(u), if b then 1 else 0);  // WHY: without it the verifier runs out of resource
  }
}

/* SKELETON · Div3
  Write three lemmas after Delta's body, before this SKELETON (Dafny ignores declaration order),
  then prove Div3 with one call.
  1. Strengthen. Div3 says only whether the final state is 0. Prove instead what the state after
     w IS, in terms of Value(w): the meaning you gave the states in Delta's step 1. Div3 then
     follows from that lemma by one call.                                                     R5
  2. Snoc lemma. Run reads w[0] first, but Value peels off the LAST bit, so the induction for
     step 1 needs Run on a word with one bit appended: reading w + [b] from q is reading w,
     then one Delta step on b. Prove it by induction on w: when |w| > 0, one extensionality
     assert rewrites (w + [b])[1..] as w[1..] + [b], then call the lemma on w[1..] from the new
     start Delta(q, w[0]). q comes first in the default measure and is not smaller at the     R2, R3
     call, so the lemma needs `decreases |w|`.
  3. Mod step: the arithmetic fact that links Delta's formula to Value's last step (a remainder
     taken early gives the same final remainder), as a lemma of its own. Dafny proves it with an
     empty body.                                                                              R1
  4. The step-1 lemma, by induction on the prefix: when |w| > 0, name u := w[..|w| - 1] and
     b := w[|w| - 1], assert w == u + [b], then call the step-1 lemma on u, the snoc lemma on
     u and b, and the mod step.                                                               R4, W1
  Your own lemmas may omit {:induction false}. Dafny then supplies their hypotheses itself: the
  recursive calls become optional (so, in step 4, does the mod step), while both asserts and the
  snoc call stay needed. Writing the calls out shows what each case uses.
  Checkpoints. An empty Div3 body (with Delta right): one error, "a postcondition could not be
  proved on this return path", at the body's opening brace. Without the step-2 extensionality
  assert, or without its recursive call: the same error in the snoc lemma, at `if |w| > 0 {`.
  Without `decreases |w|`: "cannot prove termination; try supplying a decreases clause", at the
  recursive call. In step 4, without the assert w == u + [b], the call on u, or the snoc call:
  one postcondition error at `if |w| > 0 {`. Without the mod-step call: no postcondition error
  but "Verification out of resource" on the step-1 lemma: the verifier gave up, it did not find
  the claim false.
*/

// BEGIN SPEC
lemma {:induction false} Div3(w: seq<bool>)
  ensures Accepts(w) <==> Value(w) % 3 == 0
// END SPEC
{
  RunValue(w);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A state can remember the remainder mod 3 of the number read so far; one more bit turns a
    value v into 2 * v + b. Div3 is too weak to prove by induction: prove that the state IS
    that remainder (R5), with a snoc lemma for Run (R2, R3) and induction on w[..|w| - 1] (R4, W1).
H2. Lemmas: RunSnoc(q, w, b): Run(q, w + [b]) == Delta(Run(q, w), b), by induction on w from
    the new start Delta(q, w[0]), with decreases |w|. ModStep(v, c):
    (2 * (v % 3) + c) % 3 == (2 * v + c) % 3, empty body (R1). RunValue(w):
    Run(0, w) == Value(w) % 3, by induction on the prefix. Div3: call RunValue(w).
H3. Delta:     (2 * q + (if b then 1 else 0)) % 3
    RunSnoc:   if |w| > 0 { assert (w + [b])[1..] == w[1..] + [b];
                            RunSnoc(Delta(q, w[0]), w[1..], b); }
    RunValue:  if |w| > 0 { var u, b := w[..|w| - 1], w[|w| - 1]; assert w == u + [b];
                            RunValue(u); RunSnoc(0, u, b); ModStep(Value(u), if b then 1 else 0); }
*/
