// M010 | Triggers | 10-15 min | trigger, quantifier instantiation
// GOAL
//   Prove the three lemmas. Each needs its quantified hypothesis instantiated at terms the goal
//   does not mention: an instance is added (it "fires") only when terms matching the trigger occur.
//   UseMarked's hypothesis has an explicit {:trigger Marked(i)}: only a term Marked(t) fires it.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Chain
  1. The hypothesis's trigger is the pair {f(x), f(x + 1)}: the instance at x := t needs both   R1
     f(t) and f(t + 1) to occur. The goal mentions only f(0) and f(3), so nothing fires yet.
  2. One chained assert from f(0) up to f(3) through the missing middle terms (as in W1).      R2
     Writing each link mentions its two terms, so each link is one instance of the hypothesis,
     and the chain gives f(0) < f(3).
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return path"
  (related location: ensures f(0) < f(3)). A reflexive mention, assert f(1) == f(1); assert
  f(2) == f(2);: the same error. A chain that stops one link early (at f(2)) still verifies:
  f(3) is already in the goal.
*/

// BEGIN SPEC
ghost function f(x: int): int
ghost predicate Marked(i: int)

lemma Chain()
  requires forall x :: f(x) < f(x + 1)
  ensures f(0) < f(3)
// END SPEC
{
  assert f(0) < f(1) < f(2) < f(3);
}

/* SKELETON · SkipOne
  1. The goal is a forall: a forall statement over x with the same ensures, so that x is a     R3
     name you can write terms with.
  2. Inside it, the Chain move at x: a chain from f(x) to f(x + 2) through the middle term     R1, R2
     (as in W2).
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" (related
  location: the ensures forall). The forall statement with an empty block: "possible violation
  of postcondition of forall statement". assert forall x :: f(x) < f(x + 1) < f(x + 2); in
  place of the forall statement: the warning "Could not find a trigger for this quantifier"
  (an error here) plus the postcondition error.
*/

// BEGIN SPEC
lemma SkipOne()
  requires forall x :: f(x) < f(x + 1)
  ensures forall x :: f(x) < f(x + 2)
// END SPEC
{
  forall x ensures f(x) < f(x + 2) { assert f(x) < f(x + 1) < f(x + 2); }
}

/* SKELETON · UseMarked
  1. The hypothesis's trigger is Marked(i), chosen explicitly, so the goal's s[2] fires nothing:  R4
     the instance at i := 2 needs a term Marked(2). Mention it in a tautology (as in R4); that
     instance gives s[2] > 0, since 0 <= 2 < |s| holds by the second requires.
  Checkpoints. Empty body: "a postcondition could not be proved on this return path" (related
  location: ensures s[2] > 0). Mentioning s[2] instead (var t := s[2];), or a reflexive
  assert Marked(2) == Marked(2);: the same error.
*/

// BEGIN SPEC
lemma UseMarked(s: seq<int>)
  requires forall i {:trigger Marked(i)} :: 0 <= i < |s| ==> s[i] > 0
  requires |s| > 2
  ensures s[2] > 0
// END SPEC
{
  assert Marked(2) || !Marked(2);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Ask, for each hypothesis: which terms must appear for it to be instantiated where you need
    it (R1)? UseMarked's trigger is written out, and it is not s[i] (R4).
H2. Chain: the missing terms are f(1) and f(2); one chained assert mentions them and proves each
    link (R2, W1). SkipOne: a forall statement over x (R3) with the same chain at x inside (W2).
    UseMarked: a Marked(2) term must appear; a tautology that is not a reflexive equation will do.
H3. assert f(0) < f(1) < f(2) < f(3);      forall x ensures f(x) < f(x + 2) { (Chain's move at x) }
    assert Marked(2) || !Marked(2);
*/
