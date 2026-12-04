// H060 | Pumping lemma for DFAs | 60-120 min | DFA, pumping lemma, pigeonhole, seq comprehension, forall statement, :| witnesses, exists over a ghost predicate, {:induction false}
// GOAL
//   A DFA (deterministic finite automaton) over states S has a total transition function delta
//   (state and character to the next state), a start state and an acceptance test acc. Run(d, q, w)
//   is the state d reaches from q after reading the word w, first character first, and d accepts w,
//   Accepts(d, w), when acc holds of Run(d, d.start, w). DFA is declared DFA<!S> because S appears
//   left of an arrow in delta's type ((S, char) -> S); Dafny rejects a plain <S> there. Here the
//   states are numbers, S = nat, and WF(d, n) says the n states 0 .. n - 1 contain the start and
//   delta never leaves them (delta on a state >= n is unconstrained; no run from the start
//   reaches one). Rep(y, k) is the word y written k times (Rep(y, 0) is the empty word). Prove the
//   pumping lemma: if d accepts w and |w| >= n, then w = x + y + z with y nonempty and
//   |x + y| <= n, such that d accepts x + Rep(y, k) + z for EVERY k >= 0 (k = 0 drops y).
//   PumpSplit(d, n, w, x, y, z) is that condition; it is a named ghost predicate because the same
//   exists/forall written inline in the ensures gives a matching-loop warning (Dafny warns that
//   the quantifier's triggers could instantiate each other forever), an error here. Pumping and
//   the four milestones carry {:induction false}, as every automaton lemma of this topic. It turns
//   off Dafny's automatic induction, which would otherwise supply the recursive calls of RunIn and
//   RunRep: each induction hypothesis you need is a call you write.
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used, milestones first.

// BEGIN SPEC
datatype DFA<!S> = DFA(delta: (S, char) -> S, start: S, acc: S -> bool)

function Run<S>(d: DFA<S>, q: S, w: seq<char>): S
  decreases |w|
{
  if |w| == 0 then q else Run(d, d.delta(q, w[0]), w[1..])
}

predicate Accepts<S>(d: DFA<S>, w: seq<char>)
{
  d.acc(Run(d, d.start, w))
}

ghost predicate WF(d: DFA<nat>, n: nat)
{
  d.start < n && forall q: nat, c: char :: q < n ==> d.delta(q, c) < n
}

function Rep(y: seq<char>, k: nat): seq<char>
{
  if k == 0 then [] else y + Rep(y, k - 1)
}

ghost predicate PumpSplit(d: DFA<nat>, n: nat, w: seq<char>, x: seq<char>, y: seq<char>, z: seq<char>)
{
  w == x + y + z && |y| > 0 && |x + y| <= n && forall k: nat :: Accepts(d, x + Rep(y, k) + z)
}
// END SPEC

/* SKELETON · Pumping
  The milestones come first. They sit below Pumping, outside the spec regions, each with an
  empty body. A helper of your own goes there too; Dafny ignores declaration order.
  1. RunAppend: E101's proof. No `decreases`: q has the type parameter S, which the default
     measure skips, so it sees u go down (`decreases |u|` as in WalkAppend does no harm).    E101
  2. RunIn (a run from a state below n stays below n): induction on u, the call from the state
     after u[0], as in RunAppend; WF says that state is below n too. q is a nat that does not
     go down, so add `decreases |u|` between the ensures and the body.                       R2
  3. Pigeon (pigeonhole: more than n numbers, all below n, contain a repeat): induction on n,
     with `decreases n` (the sequence is rebuilt, not cut, so the default measure fails).    R2
     Let m = |s| - 1, the last index. Split on whether s[m] equals an earlier element:       R6
       it does:      nothing to write; Dafny finds the two indices itself.
       it does not:  the earlier elements all avoid the value s[m]. Build t of length m from
                     them (R1), renaming the value n - 1 to s[m]: every value of t is then
                     below n - 1. Call Pigeon on t and n - 1. A repeat in t is a repeat in s,
                     and Dafny maps it back by itself.                                        R1
     n = 0 needs no case of its own: no nat is below 0.
  4. RunRep (a word that leads from q back to q does so however often it is repeated):
     induction on k. Rep puts the new copy FIRST, Rep(y, k) = y + Rep(y, k - 1): split there
     with RunAppend, then the hypothesis for k - 1. W1 is this with the copy last.            R5, W1
  Pumping itself:
  5. s: the n + 1 states reached after the prefixes w[..0], w[..1], …, w[..n] (R1). All of them
     are below n: a forall statement over the indices, with RunIn inside (R3). Then Pigeon(s, n),
     and name the repeat with :|, i < j <= n (R4).                                        R1, R3, R4
  6. Cut w: x before index i, y from i to j, z after j. Prove the cut with one assert (R4).     R4
  7. Two RunAppend calls about w itself: one shows y leads from s[i] to s[j], which is s[i]
     (RunRep's requires); the other shows that w's accepted run ends by reading z from there.
     Step 6's assert is all they need: Dafny gets x + y == w[..j] (s[j]'s prefix) from it by
     itself, so no second extensionality assert.
  8. A forall statement over every k: nat proving Accepts(d, x + Rep(y, k) + z): RunRep at k,
     and RunAppend twice to cut x + Rep(y, k) + z where step 7 cut x + y + z.             R3, W2
  9. The witness: assert PumpSplit(...) for your x, y, z.                                      R7
  Checkpoints. An empty Pumping body, or everything but the step 9 assert: one error, "a
  postcondition could not be proved on this return path", at Pumping's opening brace, related
  location its ensures. Step 5 without the RunIn call: one error, "possible violation of
  postcondition of forall statement", at that forall. Without the whole forall statement, or
  with only n states in s: one error, "a precondition for this call could not be proved", at
  Pigeon(s, n) (related location requires forall … s[i] < n, or requires |s| > n). With a state
  for every prefix of w (|w| + 1 of them) instead of n + 1: one error, "assertion might not
  hold", at the step 9 assert, related location the clause |x + y| <= n of PumpSplit. Without
  the step 6 assert: two errors, the forall error at the step 8 forall (related location
  Accepts's body) and the precondition error at the RunRep call (related location
  requires Run(d, q, y) == q). Without the first step 7 call: that RunRep error alone. Without
  the second step 7 call, or any of the three step 8 calls: the step 8 forall error alone.
  Milestones: Pigeon without `decreases n`, or RunIn without `decreases |u|`: one error,
  "cannot prove termination; try supplying a decreases clause", at the recursive call. Pigeon
  building t without the step 3 split: one error, the precondition error at Pigeon(t, n - 1),
  related location requires forall … s[i] < n. RunRep with W1's split (Rep(y, k - 1), then y):
  one error, "a postcondition could not be proved on this return path", at its if k > 0.
*/

// BEGIN SPEC
lemma {:induction false} Pumping(d: DFA<nat>, n: nat, w: seq<char>)
  requires WF(d, n) && Accepts(d, w) && |w| >= n
  ensures exists x, y, z :: PumpSplit(d, n, w, x, y, z)
// END SPEC
{
  var s := seq(n + 1, i requires 0 <= i <= n => Run(d, d.start, w[..i]));
  forall i | 0 <= i <= n ensures s[i] < n {
    RunIn(d, n, d.start, w[..i]);
  }
  Pigeon(s, n);
  var i, j :| 0 <= i < j <= n && s[i] == s[j];
  var x, y, z := w[..i], w[i..j], w[j..];
  assert w == x + y + z;
  RunAppend(d, d.start, x, y);
  RunAppend(d, d.start, x + y, z);
  forall k: nat ensures Accepts(d, x + Rep(y, k) + z) {
    RunRep(d, s[i], y, k);
    RunAppend(d, d.start, x, Rep(y, k));
    RunAppend(d, d.start, x + Rep(y, k), z);
  }
  // WHY: the goal is an exists over PumpSplit; this names the witness.
  assert PumpSplit(d, n, w, x, y, z);
}

// MILESTONE (optional: change or delete)
lemma {:induction false} RunAppend<S>(d: DFA<S>, q: S, u: seq<char>, v: seq<char>)
  ensures Run(d, q, u + v) == Run(d, Run(d, q, u), v)
{
  if |u| > 0 {
    assert (u + v)[1..] == u[1..] + v;
    RunAppend(d, d.delta(q, u[0]), u[1..], v);
  } else {
    assert u + v == v;
  }
}

// MILESTONE (optional: change or delete)
lemma {:induction false} RunIn(d: DFA<nat>, n: nat, q: nat, u: seq<char>)
  requires WF(d, n) && q < n
  ensures Run(d, q, u) < n
  decreases |u|
{
  if |u| > 0 {
    RunIn(d, n, d.delta(q, u[0]), u[1..]);
  }
}

// MILESTONE (optional: change or delete)
lemma {:induction false} Pigeon(s: seq<nat>, n: nat)
  requires |s| > n
  requires forall i :: 0 <= i < |s| ==> s[i] < n
  ensures exists i, j :: 0 <= i < j < |s| && s[i] == s[j]
  decreases n
{
  var m := |s| - 1;
  if !exists i :: 0 <= i < m && s[i] == s[m] {
    // WHY: s[..m] avoids s[m], so the value n - 1 can be renamed to s[m]: n - 1 values left.
    var t := seq(m, i requires 0 <= i < m => if s[i] == n - 1 then s[m] else s[i]);
    Pigeon(t, n - 1);
  }
}

// MILESTONE (optional: change or delete)
lemma {:induction false} RunRep(d: DFA<nat>, q: nat, y: seq<char>, k: nat)
  requires Run(d, q, y) == q
  ensures Run(d, q, Rep(y, k)) == q
{
  if k > 0 {
    RunAppend(d, q, y, Rep(y, k - 1));
    RunRep(d, q, y, k - 1);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Pigeonhole on states. The n + 1 prefixes w[..0] … w[..n] lead to n + 1 states, all below n
    (RunIn), so two of them are equal (Pigeon). The piece of w between those two prefixes is y:
    it leads from a state back to the same state, so it can be repeated any number of times,
    or dropped (RunRep, W1), and the rest of the run is unchanged.
H2. Milestones first: RunIn as RunAppend plus R2's decreases; RunRep by R5 and W1's shape;
    Pigeon by induction on n with R6's split on "the last element repeats", R1 to rename the
    value n - 1 in the prefix, and R2's decreases n. Pumping: R1 for the state sequence, R3
    with RunIn, Pigeon and R4's :|, R4's cut assert, RunAppend at (x, y) and at (x + y, z), a
    forall k: nat statement as in W2, and R7's assert.
H3. var s := seq(n + 1, i requires 0 <= i <= n => Run(d, d.start, w[..i]));
    after Pigeon(s, n):  var i, j :| 0 <= i < j <= n && s[i] == s[j];
                         var x, y, z := w[..i], w[i..j], w[j..];  assert w == x + y + z;
    inside forall k: nat:  RunRep(d, s[i], y, k); RunAppend(d, d.start, x, Rep(y, k));
                           RunAppend(d, d.start, x + Rep(y, k), z);
    Pigeon:  var m := |s| - 1;  if !exists i :: 0 <= i < m && s[i] == s[m] {
               var t := seq(m, i requires 0 <= i < m => if s[i] == n - 1 then s[m] else s[i]);
               Pigeon(t, n - 1); }
*/
