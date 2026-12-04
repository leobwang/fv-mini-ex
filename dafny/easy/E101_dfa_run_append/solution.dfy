// E101 | Running a DFA on a concatenation | 2-3 min | DFA, generic datatype, seq induction, {:induction false}, extensionality
// GOAL
//   A DFA (deterministic finite automaton) over states S has a total transition function
//   delta (state and character to the next state), a start state and an acceptance test acc.
//   Run(d, q, w) is the state d reaches from state q after reading the word w, first character
//   first. Prove RunAppend: reading u + v from q is reading u, then reading v from wherever u
//   left off. DFA is declared DFA<!S> because S appears left of an arrow in delta's type
//   ((S, char) -> S); Dafny rejects a plain <S> there. RunAppend carries {:induction false},
//   which turns off Dafny's automatic induction: the induction hypothesis exists only where your
//   proof calls the lemma.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · RunAppend
  1. Induction on u, the word Run reads first: split on |u| > 0.                              R1
  2. |u| > 0: Run(d, q, u + v) unfolds by itself to Run from d.delta(q, u[0]) on (u + v)[1..].
     Rewrite that tail as "the rest of u, then v" with one extensionality assert.             R2
  3. Then the induction hypothesis: call RunAppend on u[1..], starting from the state after
     the first character, not from q.                                                         R1
  4. |u| == 0 (the base case): Run(d, q, u) is q, but u + v is not yet the term v. One more
     extensionality assert.                                                                   R3
  Steps 2 and 4 with a plain recursive call are W1; step 3's new start state is R1.
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on the ensures. Without the step 2 assert, the step 3 call, or the step 4 assert: the
  same error, on the branch that lost its step. The step 3 call with q as its start state: the
  same error. The step 3 call outside the if: "index out of range" at u[0].
*/

// BEGIN SPEC
datatype DFA<!S> = DFA(delta: (S, char) -> S, start: S, acc: S -> bool)

function Run<S>(d: DFA<S>, q: S, w: seq<char>): S
  decreases |w|
{
  if |w| == 0 then q else Run(d, d.delta(q, w[0]), w[1..])
}

lemma {:induction false} RunAppend<S>(d: DFA<S>, q: S, u: seq<char>, v: seq<char>)
  ensures Run(d, q, u + v) == Run(d, Run(d, q, u), v)
// END SPEC
{
  if |u| > 0 {
    assert (u + v)[1..] == u[1..] + v;
    RunAppend(d, d.delta(q, u[0]), u[1..], v);
  } else {
    // WHY: the verifier knows u == [] but not that u + v is the same term as v.
    assert u + v == v;
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Run reads the FIRST character of u + v, so induct on u (R1). The hypothesis you need is
    about a different start state: the one after that first character.
H2. W1's shape: if |u| > 0, an extensionality assert about (u + v)[1..] (R2) and the recursive
    call on u[1..], here from d.delta(q, u[0]) (R1); else an extensionality assert that u + v is
    v (R3).
H3. if |u| > 0 { assert (u + v)[1..] == u[1..] + v; then call the lemma on u[1..] with start
    state d.delta(q, u[0]) and the same d and v }  else { assert u + v == v; }
*/
