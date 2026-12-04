// M089 | Parse what you print | 15-20 min | recursive-descent parser, termination by a function postcondition, structural induction, generalised rest, seq regrouping
// GOAL
//   Expressions are a digit, (l+r) or (l*r), always fully parenthesised. Expr is the syntax tree,
//   WF(e) says every Lit holds one digit 0..9, and Print(e) is the text, e.g. "((1+2)*3)". Parse
//   is a recursive-descent prefix parser with E097's contract: from the front of s it reads one
//   expression and returns Some((e, rest)), with rest the text it did not consume, or None.
//   Option, Expr, WF, Print, Parse's body and the lemma ParseUnfolds are frozen. Two holes:
//   (1) Parse's second recursive call is on t[1..], where t is the rest returned by its first
//       call, so Dafny cannot see that the input got shorter. Write the termination clauses on
//       the open line between Parse's signature and its body. That line takes clauses only.
//       ParseUnfolds, proved as it stands, pins Parse to the frozen body: a different body
//       written on that line makes it fail.
//   (2) Prove Complete: parsing Print(e) followed by any text rest gives back e and exactly rest.
//       Complete carries {:induction false}: with Dafny's automatic induction on, even a correct
//       proof runs out of resources, and with it off the induction hypothesis is a call you
//       write. Review rule (./check cannot enforce it): every lemma you add carries
//       {:induction false} too, and no other {:induction ...} attribute appears.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the lemma below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

datatype Expr = Lit(d: nat) | Add(l: Expr, r: Expr) | Mul(l: Expr, r: Expr)

predicate WF(e: Expr)
{
  match e
  case Lit(d) => d < 10
  case Add(l, r) => WF(l) && WF(r)
  case Mul(l, r) => WF(l) && WF(r)
}

function Print(e: Expr): string
  requires WF(e)
{
  match e
  case Lit(d) => [('0' as int + d) as char]
  case Add(l, r) => "(" + Print(l) + "+" + Print(r) + ")"
  case Mul(l, r) => "(" + Print(l) + "*" + Print(r) + ")"
}
// END SPEC

/* SKELETON · Parse
  1. The hole is the open line between the signature and the frozen body: clauses written there
     belong to Parse's declaration. Two clauses. ParseUnfolds, after the body, is frozen and
     verifies as it stands.
  2. The first recursive call, Parse(s[1..]), passes Dafny's default measure: a slice of s is
     smaller than s. The second, Parse(t[1..]), slices t, the rest the first call returned, and t
     is not a slice of s. Measure the input by its length instead.                             R1
  3. Dafny knows of t only what Parse promises, so make Parse promise it: a postcondition saying
     that a successful parse returns a rest shorter than its input. Dafny proves it from the body,
     using the same promise at the two recursive calls, and the termination check uses it at the
     second call.                                                                              R2
  Checkpoints. Neither clause (the stub): "cannot prove termination; try supplying a decreases
  clause" at Parse(t[1..]). The length measure alone: "decreases clause might not decrease" at the
  same call. The postcondition alone: the first error again. The postcondition without the
  Some? guard: "destructor 'value' can only be applied to datatype values constructed by
  'Some'" on that line, and "a postcondition could not be proved on this return path" at a None.
*/

// BEGIN SPEC
function Parse(s: string): Option<(Expr, string)>
// END SPEC
  ensures Parse(s).Some? ==> |Parse(s).value.1| < |s|
  decreases |s|  // WHY: Parse(t[1..]) slices the rest t, not s, so the default measure (s itself) fails
// BEGIN SPEC
{
  if |s| == 0 then None
  else if '0' <= s[0] <= '9' then Some((Lit(s[0] as int - '0' as int), s[1..]))
  else if s[0] != '(' then None
  else match Parse(s[1..])
    case None => None
    case Some((l, t)) =>
      if |t| == 0 || (t[0] != '+' && t[0] != '*') then None
      else match Parse(t[1..])
        case None => None
        case Some((r, u)) =>
          if |u| == 0 || u[0] != ')' then None
          else Some((if t[0] == '+' then Add(l, r) else Mul(l, r), u[1..]))
}

// Parse is its body above, unfolded once. Frozen and proved as it stands: it pins Parse to that
// body, so the open line above can add clauses and nothing else.
lemma ParseUnfolds(s: string)
  ensures Parse(s) == (
    if |s| == 0 then None
    else if '0' <= s[0] <= '9' then Some((Lit(s[0] as int - '0' as int), s[1..]))
    else if s[0] != '(' then None
    else match Parse(s[1..])
      case None => None
      case Some((l, t)) =>
        if |t| == 0 || (t[0] != '+' && t[0] != '*') then None
        else match Parse(t[1..])
          case None => None
          case Some((r, u)) =>
            if |u| == 0 || u[0] != ')' then None
            else Some((if t[0] == '+' then Add(l, r) else Mul(l, r), u[1..])))
{
}
// END SPEC

/* SKELETON · Complete
  1. Structural induction on e: a match with one case per constructor. A call of Complete on l
     or r is an induction hypothesis.                                                          R3
  2. Lit: Dafny unfolds Print and Parse one level and reads the digit back: nothing to write.
  3. Add (Mul is the same with '*'). Parse drops the '(' and calls itself on the text after it.
     That text is Print(l) followed by everything that comes after Print(l): name that tail, and
     assert the regrouping, so that Parse's argument has the shape of the hypothesis'.         R5, W1
  4. The hypothesis on l with rest := that tail, not the rest of Complete's statement.          R4, W1
  5. Steps 3 and 4 again for r: the tail after the operator character, regrouped as Print(r)
     followed by what comes after it, then the hypothesis on r with that.                       R4, R5
     The closing ')' is then read by Dafny itself.
  Checkpoints. Empty body: "a postcondition could not be proved on this return path", related
  location ensures Parse(Print(e) + rest) == Some((e, rest)). Any one of steps 3–5 missing in a
  case (an assert, a call, or the hypothesis on l called with the original rest): the same error,
  reported at that case line (case Add(l, r) =>); Dafny does not say which step. To find it, add
  this probe after the call on l, written with the slice Parse takes:
    assert Parse((Print(e) + rest)[1..]) == Some((l, tail));
  It fails with "assertion might not hold" while step 3 or 4 is wrong. Written as
  Parse(Print(l) + tail) it passes without step 3, so it cannot find that step.
*/

// BEGIN SPEC
lemma {:induction false} Complete(e: Expr, rest: string)
  requires WF(e)
  ensures Parse(Print(e) + rest) == Some((e, rest))
// END SPEC
{
  match e
  case Lit(d) =>
  case Add(l, r) =>
    var tail := "+" + Print(r) + ")" + rest;
    assert (Print(e) + rest)[1..] == Print(l) + tail;
    Complete(l, tail);  // WHY: the hypothesis at the text after Print(l), not at rest
    assert tail[1..] == Print(r) + (")" + rest);
    Complete(r, ")" + rest);
  case Mul(l, r) =>
    var tail := "*" + Print(r) + ")" + rest;
    assert (Print(e) + rest)[1..] == Print(l) + tail;
    Complete(l, tail);
    assert tail[1..] == Print(r) + (")" + rest);
    Complete(r, ")" + rest);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Parse: the call Parse(t[1..]) is the problem; Dafny needs a measure that sees past slices
    (R1) and a promise about the length of the rest that every caller, Parse included, can use
    (R2). Complete: induction on e (R3) in which the hypothesis for l is used with a different
    rest (R4), as in W1.
H2. Parse: decreases on the length of s, plus an ensures guarded by Parse(s).Some?. Complete, per
    Add/Mul case: the tail after Print(l) is the operator, Print(r), ")" and rest. Regroup the
    text after '(' as Print(l) + tail (R5), call Complete(l, tail); regroup tail[1..] as Print(r)
    + (")" + rest), call Complete(r, ")" + rest).
H3. Parse:     ensures Parse(s).Some? ==> |Parse(s).value.1| < |s|
               decreases |s|
    Complete, case Add(l, r) (Mul: "*" for "+"):
               var tail := "+" + Print(r) + ")" + rest;
               assert (Print(e) + rest)[1..] == Print(l) + tail;
               Complete(l, tail);
               assert tail[1..] == Print(r) + (")" + rest);
               Complete(r, ")" + rest);
*/
