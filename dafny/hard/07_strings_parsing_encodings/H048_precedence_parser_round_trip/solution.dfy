// H048 | Precedence parser and minimal-parenthesis printer | 45-90 min | precedence grammar, recursive-descent parser, left-associative tail functions, minimal parentheses, mutually recursive lemmas, lexicographic decreases with a rank, generalised induction hypothesis, seq regrouping, sequence prefix, milestones
// GOAL
//   Expressions over single digits with + and *, where * binds tighter than + and both group to
//   the left: 1+2*3 means 1+(2*3), and 1+2+3 means (1+2)+3. Expr is the syntax tree (Lit(d),
//   Add(l, r), Mul(l, r)), and WF(e) says every Lit holds one digit 0..9. The grammar has one
//   level per precedence: an E is one or more T's joined by '+', a T is one or more F's joined
//   by '*', and an F is a digit or "(" E ")". PrintE, PrintT and PrintF print e at those levels
//   with the fewest parentheses: only PrintF adds "(" ")", around a sum or a product. So
//   Add(Lit(1), Mul(Lit(2), Lit(3))) prints 1+2*3, while Mul(Add(..), ..) prints (1+2)*3 and
//   Add(Lit(1), Add(..)) prints 1+(2+3). ParseE, ParseT and ParseF are the matching
//   recursive-descent prefix parsers with E097's contract: Some((e, rest)), rest the text not
//   consumed, or None. ETail(acc, s) is ParseE's loop: acc was read already, and while s starts
//   with '+' it reads one more T, t, and continues with Add(acc, t); TTail does the same with
//   '*' and Mul. The tails make the parse group to the left. A printer calls another printer on
//   the same e (PrintE of a product is PrintT of it), so each has the measure e, then a rank:
//   RankE, RankT and RankF give the order of the three levels for each constructor. p <= s
//   says the string p is a prefix of s. Everything above is frozen. Prove RoundTrip: parsing
//   what PrintE prints gives back e with nothing left over. The MILESTONE lemmas carry
//   {:induction false}: with Dafny's automatic induction on, it adds the calls on l by itself,
//   and the lesson is to write them. Review rule (./check cannot enforce it): every lemma you
//   add carries {:induction false} too, and no other {:induction ...} attribute appears.
//
// GUIDE
//   Entries R1–R6, W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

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

function RankE(e: Expr): nat { match e case Lit(_) => 2 case Add(_, _) => 0 case Mul(_, _) => 1 }
function RankT(e: Expr): nat { match e case Lit(_) => 1 case Add(_, _) => 2 case Mul(_, _) => 0 }
function RankF(e: Expr): nat { match e case Lit(_) => 0 case Add(_, _) => 1 case Mul(_, _) => 2 }

function PrintE(e: Expr): string
  requires WF(e)
  decreases e, RankE(e)
{
  match e
  case Add(l, r) => PrintE(l) + "+" + PrintT(r)
  case _ => PrintT(e)
}

function PrintT(e: Expr): string
  requires WF(e)
  decreases e, RankT(e)
{
  match e
  case Mul(l, r) => PrintT(l) + "*" + PrintF(r)
  case _ => PrintF(e)
}

function PrintF(e: Expr): string
  requires WF(e)
  decreases e, RankF(e)
{
  match e
  case Lit(d) => [('0' as int + d) as char]
  case _ => "(" + PrintE(e) + ")"
}

function ParseE(s: string): Option<(Expr, string)>
  ensures ParseE(s).Some? ==> |ParseE(s).value.1| < |s|
  decreases |s|, 2
{
  match ParseT(s)
  case None => None
  case Some((t, r)) => ETail(t, r)
}

function ETail(acc: Expr, s: string): Option<(Expr, string)>
  ensures ETail(acc, s).Some? ==> |ETail(acc, s).value.1| <= |s|
  decreases |s|, 2
{
  if "+" <= s then
    match ParseT(s[1..])
    case None => None
    case Some((t, r)) => ETail(Add(acc, t), r)
  else Some((acc, s))
}

function ParseT(s: string): Option<(Expr, string)>
  ensures ParseT(s).Some? ==> |ParseT(s).value.1| < |s|
  decreases |s|, 1
{
  match ParseF(s)
  case None => None
  case Some((f, r)) => TTail(f, r)
}

function TTail(acc: Expr, s: string): Option<(Expr, string)>
  ensures TTail(acc, s).Some? ==> |TTail(acc, s).value.1| <= |s|
  decreases |s|, 1
{
  if "*" <= s then
    match ParseF(s[1..])
    case None => None
    case Some((f, r)) => TTail(Mul(acc, f), r)
  else Some((acc, s))
}

function ParseF(s: string): Option<(Expr, string)>
  ensures ParseF(s).Some? ==> |ParseF(s).value.1| < |s|
  decreases |s|, 0
{
  if |s| == 0 then None
  else if '0' <= s[0] <= '9' then Some((Lit(s[0] as int - '0' as int), s[1..]))
  else if s[0] != '(' then None
  else match ParseE(s[1..])
    case None => None
    case Some((e, r)) => if ")" <= r then Some((e, r[1..])) else None
}
// END SPEC

/* SKELETON · RoundTrip
  The three milestones below are the path, one per grammar level. Each states what the parser
  of its level does on the printed text followed by ANY rest.
  1. RoundTrip: ParsePrintE at the empty rest. Its statement is about PrintE(e) + "", which
     Dafny does not identify with PrintE(e) until an equation says so.                        R2, W1
  2. The milestones call each other on the same e (ParsePrintE on a product calls ParsePrintT
     on that product, and so on round the levels), as the printers do. Give each milestone the
     decreases clause of the printer it follows.                                                  R3
  3. ParsePrintF. A digit needs nothing. Otherwise the text is "(", PrintE(e), ")" and rest:
     regroup the part after "(" as PrintE(e) followed by ")" + rest, then ParsePrintE with that
     rest. Its requires asks that this rest not start with '*': write down its first character
     before the call. ETail then meets ')' and stops by itself.                           R1, R5, R6
  4. ParsePrintT, two cases: Mul(l, r), and everything else. Mul: the text is PrintT(l)
     followed by a tail ('*', PrintF(r), rest). Name the tail and regroup; call the milestone on
     l with the tail as its rest (its conclusion is TTail at the tail: the generalised
     hypothesis); regroup the part of the tail after '*'; ParsePrintF on r. TTail then takes its
     step to Mul(l, r) by itself. Everything else: ParsePrintF on e.                          R1, R4
  5. ParsePrintE: the same shape with Add, '+', PrintT and ParsePrintT, plus the
     first-character step before the call on l. In both cases ParsePrintT's TTail meets a rest
     that does not start with '*' and stops: that is what the requires is for.        R1, R4, R5, R6
  Checkpoints. Without the step of 1: "a postcondition could not be proved on this return
  path", related location RoundTrip's ensures. Without the three decreases clauses: "cannot
  prove termination; try supplying a decreases clause", twice at each call on the same e (one
  per milestone). Without one of them, ParsePrintF's: that error at its call of ParsePrintE,
  and "decreases clause might not decrease" at ParsePrintT's call of ParsePrintF. Without a
  first-character step: "a precondition for this call could not be proved" at that call
  (twice in ParsePrintF), related location ParsePrintE's requires. Without any one regrouping
  or call in a case: "a postcondition could not be proved on this return path" at that case
  line, related location the milestone's ensures; Dafny does not say which step is missing.
  Stating ParsePrintT as Some((e, rest)) instead: the same error at its everything-else case,
  because it is false when rest starts with '*'.
*/

// BEGIN SPEC
lemma RoundTrip(e: Expr)
  requires WF(e)
  ensures ParseE(PrintE(e)) == Some((e, ""))
// END SPEC
{
  ParsePrintE(e, "");
  assert PrintE(e) + "" == PrintE(e);  // WHY: the milestone speaks of PrintE(e) + ""
}

// MILESTONE (optional: change or delete)
// Level F: ParseF reads exactly PrintF(e), whatever follows it.
lemma {:induction false} ParsePrintF(e: Expr, rest: string)
  requires WF(e)
  ensures ParseF(PrintF(e) + rest) == Some((e, rest))
  decreases e, RankF(e)
{
  match e
  case Lit(d) =>
  case _ =>
    assert (PrintF(e) + rest)[1..] == PrintE(e) + (")" + rest);
    assert (")" + rest)[0] == ')';  // WHY: ParsePrintE requires !("*" <= ")" + rest)
    ParsePrintE(e, ")" + rest);
}

// MILESTONE (optional: change or delete)
// Level T: after PrintT(e), ParseT goes on exactly as TTail would with e already read.
lemma {:induction false} ParsePrintT(e: Expr, rest: string)
  requires WF(e)
  ensures ParseT(PrintT(e) + rest) == TTail(e, rest)
  decreases e, RankT(e)
{
  match e
  case Mul(l, r) =>
    var tail := "*" + PrintF(r) + rest;
    assert PrintT(e) + rest == PrintT(l) + tail;
    ParsePrintT(l, tail);  // WHY: the hypothesis at the tail after PrintT(l), not at rest
    assert tail[1..] == PrintF(r) + rest;
    ParsePrintF(r, rest);
  case _ =>
    ParsePrintF(e, rest);
}

// MILESTONE (optional: change or delete)
// Level E: the same with ETail, for a rest that does not start with '*'.
lemma {:induction false} ParsePrintE(e: Expr, rest: string)
  requires WF(e)
  requires !("*" <= rest)
  ensures ParseE(PrintE(e) + rest) == ETail(e, rest)
  decreases e, RankE(e)
{
  match e
  case Add(l, r) =>
    var tail := "+" + PrintT(r) + rest;
    assert PrintE(e) + rest == PrintE(l) + tail;
    assert tail[0] == '+';
    ParsePrintE(l, tail);
    assert tail[1..] == PrintT(r) + rest;
    ParsePrintT(r, rest);
  case _ =>
    ParsePrintT(e, rest);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. RoundTrip is one milestone call plus an equation (W1). The milestones are three
    mutually recursive lemmas: give them the printers' measures (R3), then, case by case,
    regroup the text (R1), call the milestone on the left part with what follows it as its
    rest (R4), and name first characters for ParsePrintE's requires (R5, R6).
H2. ParsePrintF: decreases e, RankF(e); non-digit case: regroup (PrintF(e) + rest)[1..], one
    first-character assert, ParsePrintE(e, ")" + rest). ParsePrintT: decreases e, RankT(e); case
    Mul(l, r): tail := "*" + PrintF(r) + rest, regroup PrintT(e) + rest, ParsePrintT(l, tail),
    regroup tail[1..], ParsePrintF(r, rest); other cases: ParsePrintF(e, rest). ParsePrintE:
    decreases e, RankE(e); the same with Add, "+", PrintT and ParsePrintT.
H3. RoundTrip:    ParsePrintE(e, "");  assert PrintE(e) + "" == PrintE(e);
    ParsePrintF:  match e
                  case Lit(d) =>
                  case _ =>
                    assert (PrintF(e) + rest)[1..] == PrintE(e) + (")" + rest);
                    assert (")" + rest)[0] == ')';
                    ParsePrintE(e, ")" + rest);
    ParsePrintT, case Mul(l, r):
                  var tail := "*" + PrintF(r) + rest;
                  assert PrintT(e) + rest == PrintT(l) + tail;
                  ParsePrintT(l, tail);
                  assert tail[1..] == PrintF(r) + rest;
                  ParsePrintF(r, rest);
    ParsePrintE, case Add(l, r): the same with "+", PrintE/PrintT, and assert tail[0] == '+';
                  before ParsePrintE(l, tail).
*/
