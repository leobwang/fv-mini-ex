// H047 | Balanced parentheses: counter = grammar | 90-120 min | string, ghost grammar predicate, depth additivity, strong induction, ghost loop, forall statement, frozen code with an invariant slot, lemma hook, milestones
// GOAL
//   Two definitions of "balanced parentheses", proved equal. Dyck(s) is the grammar
//   S -> empty | ( S ) S: s is empty, or s[0] == '(' and some index i (1 <= i < |s|) has
//   s[i] == ')' with the inside s[1..i] and the rest s[i + 1..] both balanced. Depth(s) is the
//   number of '(' in s minus the number of ')' (other characters count 0). Ok(s) is what a
//   counter checks: every character is '(' or ')', no prefix s[..k] has a negative depth, and
//   Depth(s) == 0. Dyck, Depth and Ok are ghost: code cannot call them.
//   (1) Prove CounterIsGrammar: Ok(s) <==> Dyck(s). It carries {:induction false}: Dafny's
//       automatic induction would supply the induction hypothesis on s[1..i] and s[i + 1..] by
//       itself, so here those calls are yours. Review rule (./check cannot enforce it): every
//       lemma you add carries {:induction false} too, and no other {:induction ...} attribute
//       appears. Otherwise a copy of CounterIsGrammar without the attribute verifies with no
//       induction calls, and the hole is skipped.
//   (2) Prove IsDyck: one left-to-right pass over s with an integer depth counter d. Its
//       statements are frozen (spec regions inside its body): a compiled copy of Dyck or of Ok
//       would meet the spec otherwise. You fill the invariant slot (between the for line and
//       its {) and the milestone DepthStep, which the frozen code calls: DepthStep may be
//       restated but not renamed or deleted.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma and the method below each have a SKELETON: the order in which those entries are
//   used. Each MILESTONE has its own short SKELETON.

// BEGIN SPEC
ghost predicate Dyck(s: string)
  decreases |s|
{
  |s| == 0 ||
  (s[0] == '(' && exists i :: 1 <= i < |s| && s[i] == ')' && Dyck(s[1..i]) && Dyck(s[i + 1..]))
}

ghost function Depth(s: string): int
  decreases |s|
{
  if |s| == 0 then 0
  else Depth(s[..|s| - 1]) + (if s[|s| - 1] == '(' then 1 else if s[|s| - 1] == ')' then -1 else 0)
}

ghost predicate Ok(s: string)
{
  (forall k :: 0 <= k < |s| ==> s[k] == '(' || s[k] == ')') &&
  (forall k :: 0 <= k <= |s| ==> Depth(s[..k]) >= 0) &&
  Depth(s) == 0
}
// END SPEC

// MILESTONE (optional: change or delete)
// Depth is additive: the depth of a + b is the depth of a plus the depth of b.
/* SKELETON · DepthApp (milestone)
  1. Induction on b, peeling its LAST character, as Depth does. When b is empty, a + b is a,
     but only after an extensionality assert.                                                  R1
  2. Otherwise tell the verifier what a + b is without its last character (a with b's prefix),
     then call the induction hypothesis at that prefix of b.                                   R1
  Checkpoints. An empty body, or the base case without its assert: "a postcondition could not
  be proved on this return path", related location the ensures. Step 2 without its assert, or
  without its call: the same error, at the else branch.
*/
lemma {:induction false} DepthApp(a: string, b: string)
  ensures Depth(a + b) == Depth(a) + Depth(b)
{
  if |b| == 0 {
    assert a + b == a;
  } else {
    assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];
    DepthApp(a, b[..|b| - 1]);
  }
}

// MILESTONE (optional: change or delete)
// Dyck ==> Ok, one step: "(" + x + ")" + y passes the counter when x and y do. Here s is that
// string, with the inside x = s[1..i] and the rest y = s[i + 1..].
/* SKELETON · JoinOk (milestone)
  1. The depths at the two brackets: cut s[..i] after the '(' into s[..1] and x, and apply
     DepthApp: the depth is 1. Then s[..i + 1] is one more character (M020's unfolding step),
     so its depth is 0.                                                                        R2
  2. Every prefix: a forall statement over 0 <= k <= |s|. For k inside the brackets, cut s[..k]
     after the '(' (a prefix of x follows); for k past the ')', cut it after the ')' (a prefix
     of y follows). k == 0 needs nothing.                                                  R2, R3
  3. The total: cut s itself after the ')'.                                                    R2
  The first conjunct of Ok (only parentheses) needs no step.
  Checkpoints. Without the assert of step 1's cut: two "a postcondition could not be proved on
  this return path" on ensures Ok(s), with related locations in Ok's body at the first
  conjunct and at Depth(s) == 0, plus "possible violation of postcondition of forall
  statement". Without the whole cut (assert and call), without only its DepthApp call, or
  without the unfolding assert: one postcondition error (related location Depth(s) == 0) plus
  the forall error. Without a cut inside the forall: only the forall error. Without one of
  step 3's two lines: the postcondition error, related location Depth(s) == 0. Without both:
  that error and also "assertion might not hold" at the cut of the 1 <= k <= i case. That
  assert is true: with less in the proof the solver takes another path and gives up on it.
*/
lemma {:induction false} JoinOk(s: string, i: nat)
  requires 1 <= i < |s| && s[0] == '(' && s[i] == ')' && Ok(s[1..i]) && Ok(s[i + 1..])
  ensures Ok(s)
{
  var x, y := s[1..i], s[i + 1..];
  assert s[..i] == s[..1] + x;
  DepthApp(s[..1], x);
  assert s[..i + 1][..i] == s[..i];
  forall k | 0 <= k <= |s| ensures Depth(s[..k]) >= 0 {
    if 1 <= k <= i {
      assert s[..k] == s[..1] + x[..k - 1];
      DepthApp(s[..1], x[..k - 1]);
    } else if k > i {
      assert s[..k] == s[..i + 1] + y[..k - i - 1];
      DepthApp(s[..i + 1], y[..k - i - 1]);
    }
  }
  assert s == s[..i + 1] + y;
  DepthApp(s[..i + 1], y);
}

// MILESTONE (optional: change or delete)
// Ok ==> Dyck needs the split point: the FIRST return of the depth to 0 after the opening '('.
/* SKELETON · FirstReturn (milestone)
  1. Before the loop, make the whole string a prefix the verifier can use: Ok's Depth(s) == 0
     is about s, the guard below about s[..i + 1].                                             R4
  2. A ghost while loop: i starts at 1 and moves up while the depth of s[..i + 1] is not 0.    R4
  3. Invariants: a bound on i (the guard reads s[..i + 1]), and "every prefix passed so far,
     from length 1 on, has depth at least 1" (the second ensures, with the loop's i). The body
     is i := i + 1 and needs no step. A decreases clause: i moves toward |s|.                  R4
  Checkpoints. Without step 1: "this invariant could not be proved to be maintained by the
  loop", on the bound invariant. Without the bound invariant: "upper bound below lower bound or
  above length of sequence", on the other invariant. Without the decreases clause: "cannot
  prove termination; try supplying a decreases clause for the loop".
*/
lemma {:induction false} FirstReturn(s: string) returns (i: nat)
  requires Ok(s) && |s| > 0
  ensures 1 <= i < |s| && Depth(s[..i + 1]) == 0
  ensures forall k :: 1 <= k <= i ==> Depth(s[..k]) >= 1
{
  // WHY: the bound invariant needs Depth(s[..|s|]) == 0, and Ok only says Depth(s) == 0.
  assert s[..|s|] == s;
  i := 1;
  while Depth(s[..i + 1]) != 0
    invariant 1 <= i < |s|
    invariant forall k :: 1 <= k <= i ==> Depth(s[..k]) >= 1
    decreases |s| - i
  {
    i := i + 1;
  }
}

// MILESTONE (optional: change or delete)
// Ok ==> Dyck, one step: at the first return i, s is "(" + x + ")" + y with x and y Ok.
/* SKELETON · SplitOk (milestone)
  1. Name the parts x = s[1..i] and y = s[i + 1..]. Unfold Depth(s[..i + 1]) one character
     (M020's step): with the depths at 1, i and i + 1 the two brackets follow.                 R2
  2. Ok(x): its depth by cutting s[..i] after the '(' (as in JoinOk); its prefixes by a forall
     statement over 0 <= k <= |x| that cuts s[..k + 1] after the '('.                      R2, R3
  3. Ok(y): its prefixes by a forall statement that cuts s[..i + 1 + k] after the ')'; its
     depth by cutting s itself after the ')'.                                              R2, R3
  Checkpoints. Dafny splits the ensures at its &&s: each "a postcondition could not be proved
  on this return path" has the failing conjunct as related location. Without the unfolding
  step of step 1: two errors, at s[i] == ')' and at Ok(s[1..i]) (with Depth(s) == 0 in Ok).
  Without the cut of s[..i] (assert and call): two errors, at s[0] == '(' and at Ok(s[1..i]).
  Without a cut inside a forall: "possible violation of postcondition of forall statement".
  Without the final cut of s: one error, at Ok(s[i + 1..]).
*/
lemma {:induction false} SplitOk(s: string, i: nat)
  requires Ok(s) && 1 <= i < |s| && Depth(s[..i + 1]) == 0
  requires forall k :: 1 <= k <= i ==> Depth(s[..k]) >= 1
  ensures s[0] == '(' && s[i] == ')' && Ok(s[1..i]) && Ok(s[i + 1..])
{
  var x, y := s[1..i], s[i + 1..];
  assert s[..i + 1][..i] == s[..i];
  assert s[..i] == s[..1] + x;
  DepthApp(s[..1], x);
  forall k | 0 <= k <= |x| ensures Depth(x[..k]) >= 0 {
    assert s[..k + 1] == s[..1] + x[..k];
    DepthApp(s[..1], x[..k]);
  }
  forall k | 0 <= k <= |y| ensures Depth(y[..k]) >= 0 {
    assert s[..i + 1 + k] == s[..i + 1] + y[..k];
    DepthApp(s[..i + 1], y[..k]);
  }
  assert s == s[..i + 1] + y;
  DepthApp(s[..i + 1], y);
}

/* SKELETON · CounterIsGrammar
  1. A strong induction on s: the induction hypothesis is CounterIsGrammar called on any
     string shorter than s. On the slices s[1..i] and s[i + 1..] Dafny accepts the call with
     no decreases clause.                                                                      R5
  2. The empty string is both Ok and Dyck: nothing to write. For |s| > 0 prove an <==> as two
     ifs: `if Dyck(s) { … }` proves Ok(s), and `if Ok(s) { … }` proves Dyck(s).
  3. Dyck(s): name the split point with a :| statement (Dyck's exists gives one). Then the
     induction hypothesis on the inside and on the rest, then JoinOk.                          R5
  4. Ok(s): FirstReturn names the split point, SplitOk gives the brackets and Ok of the two
     parts, the induction hypothesis turns those into Dyck. Dyck(s)'s exists then holds with
     that split point as witness, with no step.                                                R5
  Milestones: DepthApp, JoinOk, FirstReturn, SplitOk.
  Checkpoints. An empty body: "a postcondition could not be proved on this return path",
  related location the ensures. In step 3, without the call on the inside: "a precondition for
  this call could not be proved" at JoinOk, related locations its requires and the first
  conjunct of Ok. Without the call on
  the rest, or without JoinOk: "Verification out of resource" on the lemma, not an error at a
  line (cheatsheet Traps). In step 4, without any one of its three calls: the postcondition
  error, at the if Ok(s) branch.
*/

// BEGIN SPEC
lemma {:induction false} CounterIsGrammar(s: string)
  ensures Ok(s) <==> Dyck(s)
// END SPEC
{
  if |s| > 0 {
    if Dyck(s) {
      var i :| 1 <= i < |s| && s[i] == ')' && Dyck(s[1..i]) && Dyck(s[i + 1..]);
      CounterIsGrammar(s[1..i]);
      CounterIsGrammar(s[i + 1..]);
      JoinOk(s, i);
    }
    if Ok(s) {
      var i := FirstReturn(s);
      SplitOk(s, i);
      CounterIsGrammar(s[1..i]);
      CounterIsGrammar(s[i + 1..]);
    }
  }
}

// MILESTONE (optional: change or delete; the frozen code calls it, so keep the name and arity)
// One character more: the depth of s[..i + 1] is the depth of s[..i] plus what s[i] adds.
/* SKELETON · DepthStep (milestone)
  1. M020's unfolding step: Depth(s[..i + 1]) peels its last character and leaves
     s[..i + 1][..i], which the verifier has to be told is s[..i].
  Checkpoints. An empty body: "a postcondition could not be proved on this return path",
  related location the ensures. IsDyck still verifies: it uses only the statement.
*/
lemma {:induction false} DepthStep(s: string, i: int)
  requires 0 <= i < |s|
  ensures Depth(s[..i + 1]) ==
          Depth(s[..i]) + (if s[i] == '(' then 1 else if s[i] == ')' then -1 else 0)
{
  assert s[..i + 1][..i] == s[..i];
}

/* SKELETON · IsDyck
  The code is frozen: it calls CounterIsGrammar(s), so each return only has to decide Ok(s).
  Then a loop for i := 0 to |s| calls DepthStep(s, i), adds 1 to d for '(' and -1 for ')',
  returns false at a character that is not a parenthesis or when d drops below 0, and after
  the loop returns d == 0. Your part is the invariant slot (the for loop already knows
  0 <= i <= |s|).
  1. Three invariants, one per conjunct of Ok, about the scanned part s[..i]: d is its depth;
     none of its prefixes has a negative depth; each of its characters is a parenthesis. Each
     return inside the loop is proved from them and the facts of this pass.                  R6
  2. The return after the loop knows the invariants at i == |s|, about s[..|s|], and there is
     no line after the loop to connect that to s. An invariant can carry the fact: it does not
     mention i or d, so it holds on entry and every pass keeps it.                              R6
  Milestone: DepthStep.
  Checkpoints. An empty slot, no step 2, or no prefix or character invariant: "a
  postcondition could not be proved on this return path" at the final return d == 0. Without
  the depth invariant: that error and "this invariant could not be proved to be maintained by
  the loop" on the prefix invariant.
*/

// BEGIN SPEC
method IsDyck(s: string) returns (b: bool)
  ensures b <==> Dyck(s)
{
  CounterIsGrammar(s);
  var d := 0;
  for i := 0 to |s|
  // END SPEC
    invariant s[..|s|] == s
    invariant d == Depth(s[..i])
    invariant forall k :: 0 <= k <= i ==> Depth(s[..k]) >= 0
    invariant forall k :: 0 <= k < i ==> s[k] == '(' || s[k] == ')'
  // BEGIN SPEC
  {
    DepthStep(s, i);
    if s[i] == '(' {
      d := d + 1;
    } else if s[i] == ')' {
      d := d - 1;
      if d < 0 {
        return false;
      }
    } else {
      return false;
    }
  }
  return d == 0;
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove the milestones in order. DepthApp is the one induction on strings (R1). JoinOk and
    SplitOk are depth computations: cut a prefix into two parts and add their depths (R2), for
    every prefix at once with a forall statement (R3). FirstReturn is a ghost loop (R4).
    CounterIsGrammar is then a strong induction that calls them (R5). IsDyck's code is frozen:
    its invariants are its whole proof (R6), and DepthStep is M020's unfolding step.
H2. Every depth fact is one move: `assert s[..k] == s[..j] + t;` then `DepthApp(s[..j], t);`.
    In JoinOk the cuts are after the '(' (s[..1]) and after the ')' (s[..i + 1]). FirstReturn:
    assert s[..|s|] == s first; invariants 1 <= i < |s| and "prefixes of length 1..i have depth
    >= 1"; decreases |s| - i. IsDyck: invariants s[..|s|] == s, d == Depth(s[..i]), every
    prefix of s[..i] has depth >= 0, every s[k] with k < i is a parenthesis. DepthStep: one
    assert.
H3. DepthApp:  if |b| == 0 { assert a + b == a; }
               else { assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1]; DepthApp(a, b[..|b| - 1]); }
    JoinOk:    var x, y := s[1..i], s[i + 1..];
               assert s[..i] == s[..1] + x; DepthApp(s[..1], x); assert s[..i + 1][..i] == s[..i];
               forall k | 0 <= k <= |s| ensures Depth(s[..k]) >= 0 {
                 if 1 <= k <= i { assert s[..k] == s[..1] + x[..k - 1]; DepthApp(s[..1], x[..k - 1]); }
                 else if k > i { assert s[..k] == s[..i + 1] + y[..k - i - 1]; DepthApp(s[..i + 1], y[..k - i - 1]); }
               }
               assert s == s[..i + 1] + y; DepthApp(s[..i + 1], y);
    SplitOk:   the same cuts, with forall k | 0 <= k <= |x| ensures Depth(x[..k]) >= 0 cutting
               s[..k + 1] == s[..1] + x[..k], and likewise for y with s[..i + 1 + k].
    CounterIsGrammar:
      if |s| > 0 {
        if Dyck(s) {
          var i :| 1 <= i < |s| && s[i] == ')' && Dyck(s[1..i]) && Dyck(s[i + 1..]);
          CounterIsGrammar(s[1..i]); CounterIsGrammar(s[i + 1..]); JoinOk(s, i);
        }
        if Ok(s) {
          var i := FirstReturn(s); SplitOk(s, i);
          CounterIsGrammar(s[1..i]); CounterIsGrammar(s[i + 1..]);
        }
      }
    DepthStep: assert s[..i + 1][..i] == s[..i];
    IsDyck:    invariant s[..|s|] == s
               invariant d == Depth(s[..i])
               invariant forall k :: 0 <= k <= i ==> Depth(s[..k]) >= 0
               invariant forall k :: 0 <= k < i ==> s[k] == '(' || s[k] == ')'
*/
