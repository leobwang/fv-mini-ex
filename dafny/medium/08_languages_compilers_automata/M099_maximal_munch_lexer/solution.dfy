// M099 | Maximal-munch lexer | 15-20 min | maximal munch, longest match, recursive function ensures, lookahead, induction following a function's branches
// GOAL
//   A lexer cuts a string into tokens. Here a Token is Tok(kind, text): a number (KNum, a run of
//   digits 0-9), an identifier (KIdent, a run of letters a-z), a space run (KSpace, a run of ' '),
//   or one of the operators < (KLt), <= (KLe), = (KAssign) and == (KEq). Lexable(c) says c is one
//   of those characters; ValidTok(t) says t's text is a non-empty run of its kind's class, or
//   exactly its operator. Flatten(ts) glues the texts back together. Munch(t1, t2) is the
//   maximal-munch rule for two adjacent tokens: two runs of the same kind are never adjacent (the
//   first run would have taken the second), and after < or = the next token never starts with '='
//   (the longer operator <= or == would have been taken). Write Lex(s) and prove LexCorrect: the
//   tokens glue back to s, each is valid, and each adjacent pair obeys Munch. Together these fix the
//   answer: "<==" must lex as "<=", "=". Values are plain strings and nothing can fail: inputs with
//   other characters are ruled out by Lex's requires instead of being reported as errors.
//   LexCorrect carries {:induction false}: Dafny would otherwise prove it with an empty body by
//   automatic induction, so your proof makes the recursive calls itself. Write no lemma of your
//   own (helper functions are fine): a helper lemma without {:induction false} would get that
//   automatic induction back.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the lemma below have a SKELETON: the order in which those entries are used.

/* SKELETON · Lex
  1. A helper function, outside the spec regions (after Lex's body, before the LexCorrect
     SKELETON; Dafny ignores declaration order): Span(s, k), the length of the longest prefix
     of s whose characters are all InClass(k, ·). Recursive: 1 + Span(s[1..], k) while the
     first character is in the class, else 0.                                                 R1
  2. Give Span three ensures, because Dafny unfolds a recursive function only about two levels:
       a bound:       Span(s, k) <= |s|                     (so s[..n] and s[n..] are legal)
       the run:       every s[i] with i < Span(s, k) is InClass(k, s[i])       (ValidTok)
       maximality:    if Span(s, k) < |s|, then s[Span(s, k)] is NOT in the class  (Munch)  R1
  3. Lex: if s is empty, no tokens. Otherwise look at s[0]:
       '<': take "<=" if the NEXT character is '=' (guard it: |s| > 1 && s[1] == '='),
            else "<"; then Lex the rest after the token.                                     R2
       '=': the same with "==" and "=".                                                      R2
       otherwise s[0] is a digit, a letter or a space: pick its kind k, take n := Span(s, k)
            characters as one token, then Lex(s[n..]). n >= 1 because s[0] is in the class,
            and Dafny sees that by itself, so Lex needs no decreases.                        R1
  Checkpoints (with the SKELETON's LexCorrect). Without the maximality ensures: one error, "a
  postcondition could not be proved on this return path", at LexCorrect's run branch, related
  location the Munch ensures. Without the run ensures: the same at the same branch, related
  location the ValidTok ensures. Without the bound: four errors, the first "upper bound below
  lower bound or above length of sequence" at s[..n] in Lex. Lex with "<" always taken alone
  (no lookahead, and LexCorrect calling itself on s[1..] there): one postcondition error at
  LexCorrect's '<' branch, related location the Munch ensures.
*/

// BEGIN SPEC
datatype Kind = KNum | KIdent | KSpace | KLt | KLe | KAssign | KEq
datatype Token = Tok(kind: Kind, text: string)

predicate IsRun(k: Kind) { k == KNum || k == KIdent || k == KSpace }

predicate InClass(k: Kind, c: char)
{
  match k
  case KNum => '0' <= c <= '9'
  case KIdent => 'a' <= c <= 'z'
  case KSpace => c == ' '
  case KLt | KLe | KAssign | KEq => false
}

predicate Lexable(c: char)
{
  InClass(KNum, c) || InClass(KIdent, c) || InClass(KSpace, c) || c == '<' || c == '='
}

predicate ValidTok(t: Token)
{
  match t.kind
  case KNum | KIdent | KSpace => |t.text| > 0 && forall i :: 0 <= i < |t.text| ==> InClass(t.kind, t.text[i])
  case KLt => t.text == "<"
  case KLe => t.text == "<="
  case KAssign => t.text == "="
  case KEq => t.text == "=="
}

predicate Munch(t1: Token, t2: Token)
{
  (IsRun(t1.kind) ==> t2.kind != t1.kind)
  && ((t1.kind == KLt || t1.kind == KAssign) && |t2.text| > 0 ==> t2.text[0] != '=')
}

function Flatten(ts: seq<Token>): string
{
  if |ts| == 0 then "" else ts[0].text + Flatten(ts[1..])
}

function Lex(s: string): seq<Token>
  requires forall i :: 0 <= i < |s| ==> Lexable(s[i])
// END SPEC
{
  if |s| == 0 then []
  else if s[0] == '<' then
    if |s| > 1 && s[1] == '=' then [Tok(KLe, "<=")] + Lex(s[2..]) else [Tok(KLt, "<")] + Lex(s[1..])
  else if s[0] == '=' then
    if |s| > 1 && s[1] == '=' then [Tok(KEq, "==")] + Lex(s[2..]) else [Tok(KAssign, "=")] + Lex(s[1..])
  else
    var k := if InClass(KNum, s[0]) then KNum else if InClass(KIdent, s[0]) then KIdent else KSpace;
    var n := Span(s, k);
    [Tok(k, s[..n])] + Lex(s[n..])
}

// The length of the longest prefix of s in k's class. WHY: Dafny unfolds a recursive function
// only about two levels, so Lex and LexCorrect learn the three facts below only from the ensures.
function Span(s: string, k: Kind): nat
  ensures Span(s, k) <= |s|
  ensures forall i :: 0 <= i < Span(s, k) ==> InClass(k, s[i])
  ensures Span(s, k) < |s| ==> !InClass(k, s[Span(s, k)])
{
  if |s| > 0 && InClass(k, s[0]) then 1 + Span(s[1..], k) else 0
}

/* SKELETON · LexCorrect
  1. Follow Lex's branches exactly: the same if/else chain on |s|, s[0] and the lookahead.  R3
  2. In each branch that recurses, call LexCorrect on the SAME suffix Lex recursed on
     (s[2..], s[1..] or s[n..]). In the run branch the solution copies Lex's two lets
     (var k := …; var n := Span(s, k);) and calls LexCorrect(s[n..]). That call is the
     induction hypothesis for the rest of the tokens. Nothing else is needed: Lex(s) unfolds one level in the
     branch, Flatten unfolds on [t] + rest, and Lex also unfolds once on the rest, so its
     first token is known to start with the rest's first character (s[n] after a run,
     which is not in the run's class by maximality).                                      R3, W1, W2
  Checkpoints. An empty body: three errors, "a postcondition could not be proved on this
  return path", at the body's opening brace, one per ensures. Without the call in the run
  branch: two errors of that kind at that branch, related locations the Flatten and the
  ValidTok ensures (the Munch ensures is not reported: a failed ensures is assumed afterwards).
  In the '<' branch, calling LexCorrect(s[1..]) for both "<=" and "<": three errors at that
  branch, one per ensures. With var k but without var n in the lemma, calling
  LexCorrect(s[Span(s, k)..]): "Verification out of resource (LexCorrect)" at the lemma's name
  (measured 12.9M resource units against the 10M limit; the solution's spelling takes 2.2M).
  That is solver cost, not a rule: keeping var n and calling s[Span(s, k)..] takes 1.4M, and
  no lets at all, with the kind written inline, takes 2.2M; both verify.
*/

// BEGIN SPEC
lemma {:induction false} LexCorrect(s: string)
  requires forall i :: 0 <= i < |s| ==> Lexable(s[i])
  ensures Flatten(Lex(s)) == s
  ensures forall i :: 0 <= i < |Lex(s)| ==> ValidTok(Lex(s)[i])
  ensures forall i :: 0 <= i < |Lex(s)| - 1 ==> Munch(Lex(s)[i], Lex(s)[i + 1])
// END SPEC
{
  if |s| == 0 {
  } else if s[0] == '<' {
    if |s| > 1 && s[1] == '=' { LexCorrect(s[2..]); } else { LexCorrect(s[1..]); }
  } else if s[0] == '=' {
    if |s| > 1 && s[1] == '=' { LexCorrect(s[2..]); } else { LexCorrect(s[1..]); }
  } else {
    var k := if InClass(KNum, s[0]) then KNum else if InClass(KIdent, s[0]) then KIdent else KSpace;
    var n := Span(s, k);
    LexCorrect(s[n..]);   // WHY: Lex's suffix; with var k alone, s[Span(s, k)..] ran out of resource
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Lex is a chain of cases on the first character. A run token takes the longest run of its
    class, measured by a helper function with ensures (R1, W1). An operator looks one character
    ahead before choosing the short one (R2, W2).
H2. Span(s, k): if |s| > 0 && InClass(k, s[0]) then 1 + Span(s[1..], k) else 0, with three
    ensures: the bound, the run, and maximality. LexCorrect: the same if/else chain as Lex, and
    in each branch one recursive call on the suffix Lex recursed on (R3).
H3. ensures Span(s, k) < |s| ==> !InClass(k, s[Span(s, k)])
    Lex:  else if s[0] == '<' then
            if |s| > 1 && s[1] == '=' then [Tok(KLe, "<=")] + Lex(s[2..]) else [Tok(KLt, "<")] + Lex(s[1..])
          … else var k := …; var n := Span(s, k); [Tok(k, s[..n])] + Lex(s[n..])
    LexCorrect, the same branch:  if |s| > 1 && s[1] == '=' { LexCorrect(s[2..]); } else { LexCorrect(s[1..]); }
*/
