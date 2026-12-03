// M007 | Right-associating sums: a termination measure | 15-20 min | lexicographic decreases, measure functions on a datatype, lemma call in a function body, lemma decreases
// GOAL
//   An Expr is a sum: a literal Lit(n) or Add(l, r). Eval(e) is its value, Size(e) its number of
//   nodes, and IsRA(e) says e is right-associated: every left child on the right spine is a
//   literal, as in 1 + (2 + (3 + 4)). RA(e) right-associates e by rotating Add(Add(a, b), c) into
//   Add(a, Add(b, c)). RA's body is frozen, and the frozen lemma RAEquations restates its three
//   cases, so RA must keep that body. Make Dafny accept that RA terminates, by writing its
//   decreases clause on the editable line, any measure functions you need, and the ensures of the
//   lemma Rot, which RA's body calls before each rotation. Size(e) alone is no measure, since a
//   rotation keeps it. Then prove RAok: RA keeps the value and right-associates. RAok is
//   {:induction false}: Dafny's automatic induction is off (it would make one of your recursive
//   calls unnecessary), so each induction hypothesis is a call you write. `requires` is banned:
//   `requires false` on RA and on RAok would make both vacuous. (RAok's two facts as an ensures
//   of RA also verify and empty RAok's body, but skip the lemma half of the lesson.)
// BANNED: requires
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the lemma below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Expr = Lit(n: int) | Add(l: Expr, r: Expr)

function Eval(e: Expr): int {
  match e
  case Lit(n) => n
  case Add(l, r) => Eval(l) + Eval(r)
}

function Size(e: Expr): nat {
  match e
  case Lit(_) => 1
  case Add(l, r) => 1 + Size(l) + Size(r)
}

predicate IsRA(e: Expr) {
  match e
  case Lit(_) => true
  case Add(l, r) => l.Lit? && IsRA(r)
}
// END SPEC

// Your measure functions go here. Rot is called in RA's body below; its statement is yours.
function LeftSize(e: Expr): nat {
  match e
  case Lit(_) => 0
  case Add(l, _) => Size(l)
}

lemma Rot(a: Expr, b: Expr, c: Expr)
  ensures Size(Add(a, Add(b, c))) == Size(Add(Add(a, b), c))   // WHY: the decreases check unfolds Size only one level
{
}

/* SKELETON · RA
  1. Without a clause Dafny measures RA by e itself (structurally), and the rotated argument
     Add(a, Add(b, c)) is not a part of e. Write a measure: Size(e) drops at the call RA(r), but a
     rotation keeps it.                                                                        R2
  2. Design a second component: a function of e, written above, that a rotation lowers while
     Size stays the same. It may grow at RA(r), so mind the order of the two.              R1, W1
  3. Even the right measure fails at the rotation: the termination check unfolds Size only one
     level, and misses Size at a node the rotation builds. Rot(a, b, c) is called just before
     that call: give Rot an ensures with the missing fact. Its body can stay empty.            R3
  Checkpoints. No clause: "cannot prove termination; try supplying a decreases clause", at the
  rotation call RA(Add(a, Add(b, c))). Size(e) alone, or the right measure with Rot still
  without ensures: "decreases clause might not decrease", at the rotation call. The two
  components swapped (or the second one alone): "decreases clause might not decrease", at RA(r).
*/

// BEGIN SPEC
function RA(e: Expr): Expr
// END SPEC
  decreases Size(e), LeftSize(e)   // WHY: a rotation keeps Size; at RA(r) LeftSize may grow
// BEGIN SPEC
{
  match e
  case Lit(_) => e
  case Add(Lit(n), r) => Add(Lit(n), RA(r))
  case Add(Add(a, b), c) =>
    Rot(a, b, c);
    RA(Add(a, Add(b, c)))
}

lemma RAEquations(n: int, r: Expr, a: Expr, b: Expr, c: Expr)
  ensures RA(Lit(n)) == Lit(n)
  ensures RA(Add(Lit(n), r)) == Add(Lit(n), RA(r))
  ensures RA(Add(Add(a, b), c)) == RA(Add(a, Add(b, c)))
{
}
// END SPEC

/* SKELETON · RAok
  1. Follow RA: a match on e with RA's three cases. The Lit case needs nothing.
  2. RAok's recursion follows RA's calls, and the rotated expression is not a part of e: give
     the lemma RA's decreases clause, on a line between END SPEC and the {.                    R4
  3. Case Add(Lit(n), r): the induction hypothesis at r.                                       R4
  4. Case Add(Add(a, b), c): the induction hypothesis at Add(a, Add(b, c)), with Rot(a, b, c)
     called first, so that the lemma's measure drops there as RA's does.               R3, R4, W2
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", on both
  ensures. Without the decreases line: "cannot prove termination; try supplying a decreases
  clause", at the call at Add(a, Add(b, c)). Without the Rot call, or with it after that call:
  "decreases clause might not decrease", at the same call. Without the call at r: "a
  postcondition could not be proved on this return path", on both ensures.
*/

// BEGIN SPEC
lemma {:induction false} RAok(e: Expr)
  ensures Eval(RA(e)) == Eval(e)
  ensures IsRA(RA(e))
// END SPEC
  decreases Size(e), LeftSize(e)
{
  match e
  case Lit(_) =>
  case Add(Lit(n), r) =>
    RAok(r);
  case Add(Add(a, b), c) =>
    Rot(a, b, c);
    RAok(Add(a, Add(b, c)));
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Which call keeps Size(e) the same, and what gets smaller there? Which call can make that
    quantity bigger? What does the termination check need to know about the expression the
    rotation builds?
H2. RA: a lexicographic measure (R1) of two function calls (R2): Size first, then the size of
    the left child (0 for a literal). Rot's ensures is Size unfolded at Add(b, c), or that the
    rotation keeps Size (R3, as in W1). RAok: the same decreases (R4), the match of RA, one
    recursive call per recursive case, and Rot before the rotated one, as in W2.
H3. function LeftSize(e: Expr): nat { match e case Lit(_) => 0 case Add(l, _) => Size(l) }
    Rot:  ensures Size(Add(a, Add(b, c))) == Size(Add(Add(a, b), c))
    RA and RAok:  decreases Size(e), LeftSize(e)
    RAok's rotation case:  Rot(a, b, c); RAok(Add(a, Add(b, c)));
*/
