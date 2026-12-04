// M088 | Quoted string literals | 20 min | string, escaping, prefix parser, two-character escape token, completeness and soundness, generalised rest
// GOAL
//   Escape(s) is the string s with a backslash '\\' put in front of every '"' and every '\\'; every
//   other character stays as it is. Quote(s) is '"', then Escape(s), then '"': how a string
//   literal is printed in source code. Write Unquote(t), a prefix parser (E097's contract): it
//   reads one quoted literal at the front of the input t and returns Some((s, rest)), with s the
//   contents (escapes undone) and rest the input after the closing quote, or None. Prove Complete
//   (every printed literal reads back, whatever rest follows it, even one starting with '"') and
//   Sound (whatever Unquote accepts is a printed literal followed by its rest, so an unterminated
//   literal or a backslash before any other character is rejected). Both lemmas carry
//   {:induction false}: Dafny's automatic induction is off, so every induction hypothesis is a
//   call you write. Review rule (./check cannot enforce it): every lemma you add carries
//   {:induction false} too, no other {:induction ...} attribute appears, no function you add
//   has an ensures clause, and nothing in your code re-encodes: neither Unquote nor any function
//   you add calls Escape, Quote or a copy of either under another name, and Unquote never
//   compares its input with a literal it rebuilt (your lemmas may mention Escape and Quote).
//   Otherwise Dafny proves the soundness induction by itself, or Unquote checks its answer at
//   run time instead, and the soundness hole is skipped.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and the two lemmas below each have a SKELETON: the order in which those entries
//   are used.

/* SKELETON · Unquote
  1. Unquote checks the opening '"' and hands everything after it to a recursive helper function
     of your own (outside the spec), here called Body: Body reads the contents up to and
     including the closing '"' and returns (contents, rest), or None.             (no entry)
  2. Body reads one token per call. Three kinds of token: the closing '"' (contents "", the rest
     after it); an escape, a backslash and then a second character, which must exist and must
     be '"' or '\\' (anything else: None); any other character, which stands for itself. An
     input that ends before the closing quote: None.                                          R1
  3. After an escape or a plain character Body calls itself on the input after the token and
     puts the character in front of the contents it gets back (a match on the recursive
     result, as in the guide's ReadTally).                                                    R2
  Checkpoints. The stub None: "a postcondition could not be proved on this return path" in
  Complete, related location its ensures. Without the bound before the second character:
  "index out of range" at t[1] (once your soundness helper exists, also "lower bound out of
  range" at its t[2..]). An escape that accepts any second character: everything here
  verifies, and the error appears in the soundness helper of Sound's SKELETON ("a
  postcondition could not be proved on this return path" at its escape case).
*/

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

function Escape(s: string): string
{
  if |s| == 0 then ""
  else if s[0] == '"' || s[0] == '\\' then ['\\', s[0]] + Escape(s[1..])
  else [s[0]] + Escape(s[1..])
}

function Quote(s: string): string
{
  "\"" + Escape(s) + "\""
}

function Unquote(t: string): Option<(string, string)>
// END SPEC
{
  if |t| > 0 && t[0] == '"' then Body(t[1..]) else None
}

// Body(t): the contents of a literal whose opening quote is already read, up to and including the
// closing quote. Some((contents with escapes undone, the rest after the closing quote)), or None.
function Body(t: string): Option<(string, string)>
{
  if |t| == 0 then None
  else if t[0] == '"' then Some(("", t[1..]))
  else if t[0] == '\\' then
    if |t| < 2 || (t[1] != '"' && t[1] != '\\') then None   // WHY: the escape needs a second character
    else match Body(t[2..])
      case None => None
      case Some((c, r)) => Some(([t[1]] + c, r))
  else match Body(t[1..])
    case None => None
    case Some((c, r)) => Some(([t[0]] + c, r))
}

/* SKELETON · Complete
  1. A helper lemma of your own about Body, with the rest generalised: Body on Escape(s), then
     the closing '"', then any rest, returns Some((s, rest)). Induction on s, one character per
     step, the rest unchanged.                                                                 R4
  2. In the step case (s nonempty), three facts:
       the induction hypothesis on s[1..], with the same rest;                                 R4
       the input regrouped as Escape's first token, then the input of the hypothesis, once
         per case of Escape (the token has two characters or one);                             R3
       the contents rebuilt: s[0] in front of s[1..] is s (Dafny needs it as a fact of its
         own, because here it sits inside Some((…, rest))).                                     R5
  3. Complete: the helper at s and rest, and Quote(s) + rest regrouped as the opening '"', then
     the helper's input.                                                                        W1
  Checkpoints. An empty body: "a postcondition could not be proved on this return path",
  related location ensures Unquote(Quote(s) + rest) == Some((s, rest)); without the step 3
  regroup, the same error. In the helper, without the hypothesis call or without either
  regroup: the same error at the helper's `if`, related location the helper's ensures. Without
  the contents fact: the same error, reported at the plain-character branch.
*/

// BEGIN SPEC
lemma {:induction false} Complete(s: string, rest: string)
  ensures Unquote(Quote(s) + rest) == Some((s, rest))
// END SPEC
{
  BodyComplete(s, rest);
  assert Quote(s) + rest == "\"" + (Escape(s) + "\"" + rest);
}

lemma {:induction false} BodyComplete(s: string, rest: string)
  ensures Body(Escape(s) + "\"" + rest) == Some((s, rest))
{
  if |s| > 0 {
    BodyComplete(s[1..], rest);
    var x := Escape(s[1..]) + "\"" + rest;
    if s[0] == '"' || s[0] == '\\' {
      assert Escape(s) + "\"" + rest == ['\\', s[0]] + x;
    } else {
      assert Escape(s) + "\"" + rest == [s[0]] + x;
    }
    assert [s[0]] + s[1..] == s;   // WHY: inside Some((…, rest)) Dafny does not compare the strings itself
  }
}

/* SKELETON · Sound
  1. A helper lemma of your own: whenever Body(t) is Some, t is Escape of the contents, then
     '"', then the rest. Induction on t that follows Body's own cases: its requires rules out
     the None cases, the closing quote needs nothing, and each case that recursed needs the
     induction hypothesis on the same smaller input that Body used. Nothing else.                R6
  2. Sound: the helper on the input after the opening quote.                                    R6
  Checkpoints. An empty body: "a postcondition could not be proved on this return path",
  related location ensures t == Quote(s) + rest. In the helper, a missing hypothesis call: the
  same error at the `if` of that case, related location the helper's ensures. A helper without
  {:induction false} verifies with an empty body, and so does Sound itself when Unquote accepts
  only if t == Quote(c) + r, or t equals a literal rebuilt with a copy of Escape: that is why
  the review rule exists.
*/

// BEGIN SPEC
lemma {:induction false} Sound(t: string, s: string, rest: string)
  requires Unquote(t) == Some((s, rest))
  ensures t == Quote(s) + rest
// END SPEC
{
  BodySound(t[1..]);
}

lemma {:induction false} BodySound(t: string)
  requires Body(t).Some?
  ensures t == Escape(Body(t).value.0) + "\"" + Body(t).value.1
{
  if t[0] == '\\' {
    BodySound(t[2..]);
  } else if t[0] != '"' {
    BodySound(t[1..]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Unquote is the opening quote plus a recursive helper Body for the rest (R1, R2). Each lemma
    is a wrapper around a helper lemma about Body: Complete's helper is an induction on the
    contents s with the rest generalised (R3, R4, R5, W1); Sound's is an induction on the input
    that follows Body's cases (R6).
H2. Body: if-chain on t[0]; the escape case tests |t| < 2 and t[1] before recursing on t[2..].
    Helpers: BodyComplete(s, rest) ensures Body(Escape(s) + "\"" + rest) == Some((s, rest));
    BodySound(t) requires Body(t).Some? ensures t == Escape(Body(t).value.0) + "\"" + Body(t).value.1.
H3. Body:          if |t| == 0 then None else if t[0] == '"' then Some(("", t[1..]))
                   else if t[0] == '\\' then (if |t| < 2 || (t[1] != '"' && t[1] != '\\') then None
                     else match Body(t[2..]) case None => None case Some((c, r)) => Some(([t[1]] + c, r)))
                   else (the same match on Body(t[1..]) with t[0])
    BodyComplete:  if |s| > 0 { BodyComplete(s[1..], rest); var x := Escape(s[1..]) + "\"" + rest;
                     if s[0] == '"' || s[0] == '\\' { assert Escape(s) + "\"" + rest == ['\\', s[0]] + x; }
                     else { assert Escape(s) + "\"" + rest == [s[0]] + x; }
                     assert [s[0]] + s[1..] == s; }
    Complete:      BodyComplete(s, rest); then the step 3 regroup, written as in W1.
    BodySound:     if t[0] == '\\' { BodySound(t[2..]); } else if t[0] != '"' { BodySound(t[1..]); }
*/
