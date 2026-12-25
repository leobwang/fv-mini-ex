// E063 | A DFA as a record of functions | 2-3 min | datatype with function fields, lambdas, const, variance !S
// GOAL
//   A DFA (deterministic finite automaton) over states of type S is a record of three fields:
//   start (the first state), step(s, c) (the next state after reading the character c in state s)
//   and accept(s) (whether s is accepting). Run(d, s, w) is the state after reading the string w
//   from s, one character at a time; Accepts(d, w) says that reading w from start ends in an
//   accepting state. Define EvenAs, a DFA with bool states that accepts exactly the strings with
//   an even number of 'a's, with lambdas for step and accept. The frozen Test checks it on five
//   strings, and the frozen Toggles on one step from any state: the start state is accepting, and
//   reading c switches between accepting and not accepting exactly when c is 'a'. (DFA's type
//   parameter is written `!S` because S appears left of an arrow.)
//
// GUIDE
//   Entry R1 (the one new construct) and W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The constant below has a SKELETON: the order in which those entries are used.

/* SKELETON · EvenAs
  1. Choose what a bool state means: "the number of 'a's read so far is even". So the start
     state, before any character, is the value for "zero is even".                           R1
  2. step: a lambda with two parameters, (s, c) => …. Reading 'a' flips the state; any other
     character keeps it. Compare c with the character literal 'a', not the string "a".       R1
  3. accept: a lambda with one parameter, s => …, true exactly when the count is even.       R1
  4. Write the value after END SPEC: `:= DFA(start, step, accept)`. Test then needs no proof:
     on literal strings the verifier runs Run by itself, as in W1.                            W1
  Checkpoints. The stub's value, or the right step and accept with the wrong start: two errors
  "a postcondition could not be proved on this return path", on the first ensures of Test,
  pointing at Accepts(EvenAs, ""), and on the first ensures of Toggles. Flipping on 'b' instead
  of 'a': the same error in Test, pointing at Accepts(EvenAs, "aba"), and on the second ensures
  of Toggles. No `:= …` at all: seven such errors, one per string and two in Toggles, because
  EvenAs is then an arbitrary DFA. c == "a": the resolution error "arguments must have comparable
  types (got char and string)". A one-parameter step s => …: "incorrect argument type at index 1 for
  datatype constructor parameter 'step' (expected (bool, char) -> bool, …)".
*/

// BEGIN SPEC
datatype DFA<!S> = DFA(start: S, step: (S, char) -> S, accept: S -> bool)

function Run<S>(d: DFA<S>, s: S, w: string): S
  decreases |w|
{
  if |w| == 0 then s else Run(d, d.step(s, w[0]), w[1..])
}

predicate Accepts<S>(d: DFA<S>, w: string) { d.accept(Run(d, d.start, w)) }

const EvenAs: DFA<bool>
// END SPEC
  := DFA(true, (s, c) => if c == 'a' then !s else s, s => s)

// BEGIN SPEC
lemma Test()
  ensures Accepts(EvenAs, "") && Accepts(EvenAs, "aba") && Accepts(EvenAs, "aab")
  ensures !Accepts(EvenAs, "ab") && !Accepts(EvenAs, "bab")
{
}

lemma Toggles(s: bool, c: char)
  ensures EvenAs.accept(EvenAs.start)
  ensures EvenAs.accept(EvenAs.step(s, c)) == (EvenAs.accept(s) != (c == 'a'))
{
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. EvenAs is a value, not a proof: a constructor call DFA(…, …, …) whose last two arguments are
    lambdas, like Egg in R1.
H2. One bit of memory is enough: the state says whether the count of 'a's so far is even. Start in
    the "even" state; step flips it on 'a' and keeps it otherwise; accept reads it (R1). Test is
    then checked by running Run on the literal strings (W1).
H3. := DFA(true, (s, c) => if c == 'a' then !s else s, …)
*/
