// H049 | LZ77: decompress inverts compress | 45-90 min | string, LZ77, overlapping copy, Option, tuple let-pattern, induction upward on a position, forall statement, position quantifier, milestones
// GOAL
//   LZ77, reduced to the token format frozen below. A compressed text is a list of tokens:
//   Lit(c) writes the character c; Copy(dist, len) writes len characters one at a time, each a
//   copy of the character dist positions before it (CopyOut). A copy may overlap what it is
//   writing, so len > dist repeats a pattern: Decode([Lit('a'), Lit('b'), Copy(2, 5)], "") is
//   Some("abababa"). Decode(ts, out) runs the tokens ts after the output out written so far,
//   and is None when a Copy has dist == 0 or dist > |out|. The compressor is greedy and frozen:
//   MatchLen(s, j, i) (j < i) is the length of the common run of s[j..] and s[i..];
//   Best(s, i, d) is the (distance, length) of the longest such run over distances 1..d, the
//   smallest distance winning ties, and (0, 0) when no distance gives a nonempty run (so also
//   when d == 0); Compress(s, i) compresses s[i..] searching the Window = 8 positions before i,
//   and emits Copy for a match of at least MinMatch = 3 characters, Lit(s[i]) otherwise.
//   Compress("aaaa", 0) is [Lit('a'), Copy(1, 3)]. Prove Lz77Correct: decoding Compress(s, 0)
//   from "" gives Some(s), and every Copy in it has 1 <= dist <= Window and len >= MinMatch
//   (CopiesOk). No claim about the compression ratio. The milestones carry {:induction false}:
//   Dafny's automatic induction would otherwise prove BestOk with an empty body and give
//   RoundTrip its induction hypothesis with no recursive call. Review rule (./check cannot
//   enforce it, and passes a proof that breaks it): keep {:induction false} on the milestones,
//   put it on every lemma you add, and write no other {:induction ...} attribute.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Lz77Correct
  1. Milestone MatchLenOk: induction on k. MatchLen moves j and i up together, so the
     hypothesis for k - 1 is at j + 1 and i + 1. As j and i go up, the default measure fails:
     a decreases clause names the argument that goes down.                                 R1, R2
  2. Milestone BestOk: induction on d, the count Best recurses on. The ensures names Best's
     pair with a let-pattern; Best(s, i, d) unfolds one level by itself to the pair built
     from Best(s, i, d - 1).                                                                  R1
  3. Milestone CopyOutOk: induction upward on i (i grows, l shrinks), so it needs a decreases
     clause. One step for one copied character: then the output after it is the prefix
     s[..i + 1], and the call at i + 1 applies. The requires, read at p == i, says that the
     character CopyOut copies is s[i].                                                    R2, R3
  4. Milestone RoundTrip: induction upward on i, with a decreases clause. Name the pair
     Best(s, i, Min(i, Window)) as Compress does, and call BestOk on it first: every later
     call needs its facts. Then Compress's two cases:
       Copy: CopyOutOk's requires is a forall over positions. A forall statement proves it,
       one MatchLenOk call per position. Then CopyOutOk, then the hypothesis after the copy.
                                                                                      R1, R4, R2
       Lit: the R3 step for one more character, then the hypothesis at i + 1.              R3
       The end, i == |s|: the output is s[..i] and the goal is about Some(s).             R3
  5. CopiesOk needs an induction of its own: a lemma of yours stating CopiesOk(Compress(s, i))
     for every i <= |s|, with the same pair, BestOk call and case split (no CopyOut, no
     forall). Lz77Correct is then one call of each lemma at i == 0.                       R1, R2
  Checkpoints. In RoundTrip, without the BestOk call: "index out of range" on the forall line,
  "a precondition for this call could not be proved" at the MatchLenOk and CopyOutOk calls,
  and "value does not satisfy the subset constraints of 'nat'" at the MatchLenOk call. With
  a forall statement whose body is empty: "possible violation of postcondition of forall
  statement". Without the CopyOutOk call, or without the hypothesis after the copy: "a
  postcondition could not be proved on this return path", pointing at the Copy case. Without
  either Lit step: the same error, pointing at the Lit case; without the step at the end: at
  the last case. Without the decreases clause: "cannot prove termination; try supplying a
  decreases clause" at the recursive calls (in MatchLenOk and CopyOutOk too). In BestOk,
  without the call: that postcondition error three times, one per conjunct after the ==>;
  each error's related location marks its own conjunct (the first <=, the second <=, the
  ==). In your CopiesOk lemma, without the BestOk call: the postcondition error, plus "this
  proposition could not be proved" inside CopiesOk's body.
*/

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)

datatype Token = Lit(c: char) | Copy(dist: nat, len: nat)

const Window: nat := 8
const MinMatch: nat := 3

function Min(a: nat, b: nat): nat { if a <= b then a else b }

function CopyOut(out: string, dist: nat, len: nat): string
  requires 1 <= dist <= |out|
  decreases len
{
  if len == 0 then out else CopyOut(out + [out[|out| - dist]], dist, len - 1)
}

function Decode(ts: seq<Token>, out: string): Option<string>
{
  if |ts| == 0 then Some(out)
  else match ts[0]
    case Lit(c) => Decode(ts[1..], out + [c])
    case Copy(d, l) => if 1 <= d <= |out| then Decode(ts[1..], CopyOut(out, d, l)) else None
}

function MatchLen(s: string, j: nat, i: nat): nat
  requires j < i <= |s|
  ensures MatchLen(s, j, i) <= |s| - i
  decreases |s| - i
{
  if i < |s| && s[j] == s[i] then 1 + MatchLen(s, j + 1, i + 1) else 0
}

function Best(s: string, i: nat, d: nat): (nat, nat)
  requires d <= i <= |s|
  ensures Best(s, i, d).1 <= |s| - i
{
  if d == 0 then (0, 0)
  else
    var (bd, bl) := Best(s, i, d - 1);
    var l := MatchLen(s, i - d, i);
    if l > bl then (d, l) else (bd, bl)
}

function Compress(s: string, i: nat): seq<Token>
  requires i <= |s|
  decreases |s| - i
{
  if i == |s| then []
  else
    var (bd, bl) := Best(s, i, Min(i, Window));
    if bl >= MinMatch then [Copy(bd, bl)] + Compress(s, i + bl)
    else [Lit(s[i])] + Compress(s, i + 1)
}

ghost predicate CopiesOk(ts: seq<Token>)
{
  forall k :: 0 <= k < |ts| && ts[k].Copy? ==> 1 <= ts[k].dist <= Window && ts[k].len >= MinMatch
}

lemma Lz77Correct(s: string)
  ensures Decode(Compress(s, 0), "") == Some(s)
  ensures CopiesOk(Compress(s, 0))
// END SPEC
{
  RoundTrip(s, 0);
  CopiesFrom(s, 0);
}

// MILESTONE (optional: change or delete)
// The first MatchLen(s, j, i) characters from j and from i agree.
lemma {:induction false} MatchLenOk(s: string, j: nat, i: nat, k: nat)
  requires j < i <= |s| && k < MatchLen(s, j, i)
  ensures s[j + k] == s[i + k]
  decreases k
{
  if k > 0 {
    MatchLenOk(s, j + 1, i + 1, k - 1);
  }
}

// MILESTONE (optional: change or delete)
// A nonempty best match is a real match: its distance is in range and its length is MatchLen's.
lemma {:induction false} BestOk(s: string, i: nat, d: nat)
  requires d <= i <= |s|
  ensures var (bd, bl) := Best(s, i, d); bl > 0 ==> 1 <= bd <= d && bl == MatchLen(s, i - bd, i)
{
  if d > 0 {
    BestOk(s, i, d - 1);
  }
}

// MILESTONE (optional: change or delete)
// Copying l characters from d back, onto the prefix s[..i], gives the longer prefix, when each
// of those characters of s equals the one d positions before it (overlap included).
lemma {:induction false} CopyOutOk(s: string, i: nat, d: nat, l: nat)
  requires 1 <= d <= i && i + l <= |s|
  requires forall p :: i <= p < i + l ==> s[p - d] == s[p]
  ensures CopyOut(s[..i], d, l) == s[..i + l]
  decreases l
{
  if l > 0 {
    assert s[..i] + [s[i - d]] == s[..i + 1];
    CopyOutOk(s, i + 1, d, l - 1);
  }
}

// MILESTONE (optional: change or delete)
// From position i, with the prefix s[..i] already written, the rest of the tokens finish s.
lemma {:induction false} RoundTrip(s: string, i: nat)
  requires i <= |s|
  ensures Decode(Compress(s, i), s[..i]) == Some(s)
  decreases |s| - i
{
  if i < |s| {
    var (bd, bl) := Best(s, i, Min(i, Window));
    BestOk(s, i, Min(i, Window));
    if bl >= MinMatch {
      forall p | i <= p < i + bl ensures s[p - bd] == s[p] {
        MatchLenOk(s, i - bd, i, p - i);
      }
      CopyOutOk(s, i, bd, bl);
      RoundTrip(s, i + bl);
    } else {
      assert s[..i] + [s[i]] == s[..i + 1];
      RoundTrip(s, i + 1);
    }
  } else {
    // WHY: the goal compares Some(s[..i]) with Some(s); inside Some the verifier does not try
    // to compare the two strings element by element.
    assert s[..i] == s;
  }
}

// Every Copy that Compress emits from position i on is in range.
lemma {:induction false} CopiesFrom(s: string, i: nat)
  requires i <= |s|
  ensures CopiesOk(Compress(s, i))
  decreases |s| - i
{
  if i < |s| {
    var (bd, bl) := Best(s, i, Min(i, Window));
    BestOk(s, i, Min(i, Window));
    if bl >= MinMatch {
      CopiesFrom(s, i + bl);
    } else {
      CopiesFrom(s, i + 1);
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Lz77Correct is about position 0 only; the induction needs every position i, with the
    prefix s[..i] already written: that is RoundTrip, an induction upward on i (R2). The four
    milestones go in order; CopiesOk needs a second, smaller induction of the same shape.
H2. MatchLenOk (decreases k) and BestOk: one recursive call each (R1). CopyOutOk: decreases
    l, the R3 step for the copied character s[i - d], then the call at i + 1 and l - 1.
    RoundTrip: decreases |s| - i; name Best's pair and call BestOk; Copy case: a forall
    statement over i <= p < i + bl calling MatchLenOk (R4), then CopyOutOk, then RoundTrip at
    i + bl; Lit case: the R3 step, then RoundTrip at i + 1; end case: R3's second step.
H3. RoundTrip:
      if i < |s| {
        var (bd, bl) := Best(s, i, Min(i, Window));
        BestOk(s, i, Min(i, Window));
        if bl >= MinMatch {
          forall p | i <= p < i + bl ensures s[p - bd] == s[p] { MatchLenOk(s, i - bd, i, p - i); }
          CopyOutOk(s, i, bd, bl);
          RoundTrip(s, i + bl);
        } else { assert s[..i] + [s[i]] == s[..i + 1]; RoundTrip(s, i + 1); }
      } else { assert s[..i] == s; }
    CopyOutOk:  if l > 0 { assert s[..i] + [s[i - d]] == s[..i + 1]; CopyOutOk(s, i + 1, d, l - 1); }
    CopiesFrom, your CopiesOk lemma:
      lemma {:induction false} CopiesFrom(s: string, i: nat)
        requires i <= |s|
        ensures CopiesOk(Compress(s, i))
        decreases |s| - i
      body: RoundTrip's first two lines (the pair, BestOk), then CopiesFrom(s, i + bl) in the
      Copy case and CopiesFrom(s, i + 1) in the Lit case; nothing at the end.
    Lz77Correct:  RoundTrip(s, 0); CopiesFrom(s, 0);
*/
