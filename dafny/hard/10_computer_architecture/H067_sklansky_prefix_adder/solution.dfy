// H067 | Parallel-prefix (Sklansky) adder | 30-60 min | induction from the end, divide-and-conquer induction, sequence extensionality, seq comprehension, {:isolate_assertions}, milestones, computer architecture [R34]
// GOAL
//   A carry-lookahead adder computes every carry at once from (generate, propagate) pairs. Bits
//   are a seq<bool>, least significant first; B(x) is 1 for true and 0 for false, and Val(s) is
//   the number s denotes, B(s[0]) + 2·Val(s[1..]) (ghost, as in M118). A block of bit positions
//   generates (g) when it sends out a carry with carry-in false, and propagates (p) when a
//   carry-in passes through it: GP(g, p). Op(hi, lo) is the pair of block lo with block hi on
//   top. Gp(a, b) lists the one-position pairs: g = a[k] && b[k], p = a[k] xor b[k] (!= on
//   bool). Scan(xs) is the sequential prefix: Scan(xs)[k] is the pair of positions 0..k. It is
//   defined by recursion on the last element (Scan of xs without it, plus one more prefix), so it
//   grows upward from bit 0 one position per step, like a ripple chain. Below(ys, t) puts the
//   pair t under every element of ys. Sk(xs) is the Sklansky prefix network (Sklansky, 1960):
//   split xs into halves, solve both, and put the low half's last prefix under every prefix of
//   the high half.
//   Carry(pre, cin, k) is the carry into bit k: cin for k = 0, else what the prefix pre[k-1]
//   makes of cin. SumLogic(gp, pre, cin) is the sum bits gp[k].p xor Carry(.., k), plus the
//   carry out as one extra top bit. PrefixAdd(a, b, cin) is SumLogic on the Sklansky prefixes.
//   Prove two lemmas. SkIsScan: Sk(xs) == Scan(xs), the network computes the sequential
//   prefixes. PrefixAddCorrect: for |a| == |b|, the output has |a| + 1 bits and denotes
//   Val(a) + Val(b) + B(cin). The lemma OpAssoc (Op is associative, which is why the network may
//   regroup the prefixes) is a frozen check, not an exercise: its empty body verifies.
//   SkIsScan and the milestones carry {:induction false}, which turns off Dafny's automatic
//   induction: every induction hypothesis is a recursive call you write.
//
// GUIDE
//   Entries R1–R7 and W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   SkIsScan and PrefixAddCorrect each have a SKELETON: the order in which those entries and the
//   milestones are used.

// BEGIN SPEC
function B(x: bool): nat { if x then 1 else 0 }

ghost function Val(s: seq<bool>): nat { if |s| == 0 then 0 else B(s[0]) + 2 * Val(s[1..]) }

datatype GP = GP(g: bool, p: bool)

function Op(hi: GP, lo: GP): GP { GP(hi.g || (hi.p && lo.g), hi.p && lo.p) }

// A check, not an exercise: the empty body verifies.
lemma OpAssoc(x: GP, y: GP, z: GP)
  ensures Op(x, Op(y, z)) == Op(Op(x, y), z)
{
}

function Scan(xs: seq<GP>): seq<GP>
  ensures |Scan(xs)| == |xs|
{
  if |xs| <= 1 then xs
  else
    var s := Scan(xs[..|xs| - 1]);
    s + [Op(xs[|xs| - 1], s[|s| - 1])]
}

function Below(ys: seq<GP>, t: GP): seq<GP>
  ensures |Below(ys, t)| == |ys|
{
  seq(|ys|, k requires 0 <= k < |ys| => Op(ys[k], t))
}

function Sk(xs: seq<GP>): seq<GP>
  ensures |Sk(xs)| == |xs|
{
  if |xs| <= 1 then xs
  else
    var m := |xs| / 2;
    var lo := Sk(xs[..m]);
    lo + Below(Sk(xs[m..]), lo[m - 1])
}

function Gp(a: seq<bool>, b: seq<bool>): seq<GP>
  requires |a| == |b|
  ensures |Gp(a, b)| == |a|
{
  seq(|a|, k requires 0 <= k < |a| => GP(a[k] && b[k], a[k] != b[k]))
}

function Carry(pre: seq<GP>, cin: bool, k: nat): bool
  requires k <= |pre|
{
  if k == 0 then cin else pre[k - 1].g || (pre[k - 1].p && cin)
}

function SumLogic(gp: seq<GP>, pre: seq<GP>, cin: bool): seq<bool>
  requires |pre| == |gp|
{
  seq(|gp| + 1, k requires 0 <= k <= |gp| =>
    if k < |gp| then gp[k].p != Carry(pre, cin, k) else Carry(pre, cin, |gp|))
}

function PrefixAdd(a: seq<bool>, b: seq<bool>, cin: bool): seq<bool>
  requires |a| == |b|
{
  SumLogic(Gp(a, b), Sk(Gp(a, b)), cin)
}
// END SPEC

/* SKELETON · SkIsScan
  The network computes the sequential prefixes. The milestone ScanAppend (below the spec) comes
  first; SkIsScan uses it.
  1. ScanAppend: the scan of xs + ys is the scan of xs, followed by the scan of ys with xs's
     last prefix put under every element. Induction on ys from the end, as in W1:
       |ys| == 0: xs + ys is xs, but the verifier needs that said.                            W1
       otherwise, with n := |ys| - 1: the hypothesis on ys[..n], and the step that lets
       Scan(xs + ys) unfold one element.                                                  R1, R2
     The new last element needs Op(y, Op(s, t)) == Op(Op(y, s), t), associativity. The
     verifier decides it by itself, as in the frozen check OpAssoc: no call is needed.        R7
  2. SkIsScan, by halves with m := |xs| / 2 (W2's shape): first the step that writes xs as the
     concatenation of its halves, then one hypothesis per half, and ScanAppend on the two
     halves.                                                                          R4, R5, W2
  Checkpoints, each measured by deleting one step from a copy of the solution (try them with
  `tools/check-file <copy>`). In ScanAppend, without the |ys| == 0 step, without the hypothesis
  or without the unfolding step: "a postcondition could not be proved on this return path", at
  ScanAppend's ensures. In SkIsScan, without any one of its four lines: the same message, at
  its ensures.
*/

// BEGIN SPEC
lemma {:induction false} SkIsScan(xs: seq<GP>)
  ensures Sk(xs) == Scan(xs)
// END SPEC
{
  if |xs| > 1 {
    var m := |xs| / 2;
    assert xs == xs[..m] + xs[m..];
    SkIsScan(xs[..m]);
    SkIsScan(xs[m..]);
    ScanAppend(xs[..m], xs[m..]);
  }
}

/* SKELETON · PrefixAddCorrect
  Sk is only a faster circuit for Scan (SkIsScan), so what is left is that the adder built on
  Scan adds. Prove the milestones ValSnoc and ScanAdderValue in this order; PrefixAddCorrect is
  the last step.
  1. ValSnoc: what a bit appended at the end weighs. M118's helper; its proof works
     unchanged (unfold an append from the front).                                         R1, R3
  2. ScanAdderValue: the adder built on Scan adds. Induction from the end on the width, with
     n := |a| - 1 and a', b' the low n bits of a, b.
       the hypothesis on a', b'                                                               R1
       the low adder's pairs are the first n pairs, as a sequence equation. Then the low
       adder's Scan is the first n prefixes by Scan's own definition: its first n output bits
       are the big adder's, and its top bit (its carry out) is the carry into bit n.          R6
       write the low adder's output as s + [c] and the big adder's as
       s + [sum bit n] + [carry out], with s the first n bits of the big output and c its
       carry into bit n; and write a as a' + [a[n]], b likewise                               R4
       ValSnoc on each of those appends (the top bit's full-adder arithmetic is automatic)
     The milestone carries {:isolate_assertions}: this proof is the most expensive one, and
     the attribute gives each assert its own resource budget (cheatsheet, Traps).
  3. PrefixAddCorrect: SkIsScan on the pairs, then ScanAdderValue.
  Checkpoints, measured in the same way. Without the SkIsScan call in PrefixAddCorrect: "a
  postcondition could not be proved on this return path", at its Val ensures. In
  ScanAdderValue, without the pairs equation: "assertion might not hold" at the low adder's
  append r' == s + [c]; without the hypothesis, one of the four appends or one ValSnoc call: the
  postcondition message at its ensures.
*/

// BEGIN SPEC
lemma PrefixAddCorrect(a: seq<bool>, b: seq<bool>, cin: bool)
  requires |a| == |b|
  ensures |PrefixAdd(a, b, cin)| == |a| + 1
  ensures Val(PrefixAdd(a, b, cin)) == Val(a) + Val(b) + B(cin)
// END SPEC
{
  SkIsScan(Gp(a, b));
  ScanAdderValue(a, b, cin);
}

// Helper for the milestones (change it if you like): Pow2(n) is 2^n.
ghost function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

// MILESTONE (optional: change or delete)
// The scan of a concatenation: the low part's last prefix goes under every prefix of the high part.
lemma {:induction false} ScanAppend(xs: seq<GP>, ys: seq<GP>)
  requires |xs| > 0
  ensures Scan(xs + ys) == Scan(xs) + Below(Scan(ys), Scan(xs)[|xs| - 1])
{
  if |ys| == 0 {
    assert xs + ys == xs;
  } else {
    var n := |ys| - 1;
    ScanAppend(xs, ys[..n]);
    assert (xs + ys)[..|xs + ys| - 1] == xs + ys[..n];
  }
}

// MILESTONE (optional: change or delete)
// M118's helper: a bit appended at the end weighs 2^|u|.
lemma {:induction false} ValSnoc(u: seq<bool>, x: bool)
  ensures Val(u + [x]) == Val(u) + B(x) * Pow2(|u|)
{
  if |u| > 0 {
    assert (u + [x])[1..] == u[1..] + [x];
    ValSnoc(u[1..], x);
  }
}

// MILESTONE (optional: change or delete)
// The adder built on the sequential prefixes adds. {:isolate_assertions} checks every assert
// and ensures with its own resource budget (cheatsheet, Traps).
lemma {:induction false} {:isolate_assertions} ScanAdderValue(a: seq<bool>, b: seq<bool>, cin: bool)
  requires |a| == |b|
  ensures Val(SumLogic(Gp(a, b), Scan(Gp(a, b)), cin)) == Val(a) + Val(b) + B(cin)
{
  if |a| > 0 {
    var n := |a| - 1;
    var a', b' := a[..n], b[..n];
    ScanAdderValue(a', b', cin);
    var gp := Gp(a, b);
    assert Gp(a', b') == gp[..n];
    var r' := SumLogic(Gp(a', b'), Scan(Gp(a', b')), cin);
    var r := SumLogic(gp, Scan(gp), cin);
    var s := r[..n];
    var c := Carry(Scan(gp), cin, n);
    // WHY: the low adder's top bit is its carry OUT, which is the big adder's carry INTO bit n.
    assert r' == s + [c];
    assert r == s + [r[n]] + [r[n + 1]];
    ValSnoc(s, c);
    ValSnoc(s, r[n]);
    ValSnoc(s + [r[n]], r[n + 1]);
    assert a == a' + [a[n]];
    ValSnoc(a', a[n]);
    assert b == b' + [b[n]];
    ValSnoc(b', b[n]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Sk is a faster circuit for Scan: that is SkIsScan, which needs the scan of a concatenation,
    ScanAppend. PrefixAddCorrect then needs that the adder on Scan adds, ScanAdderValue. Each is
    an induction: from the end for ScanAppend and ScanAdderValue (R1), by halves for SkIsScan
    (R5).
H2. ScanAppend: W1's three steps, with ScanAppend for W1_stable. SkIsScan: W2's two
    hypotheses, ScanAppend for the count lemma, and R4's split of xs written out (W2 gets it
    from R4_split). ScanAdderValue: the hypothesis on a[..n], b[..n]; the R6 step
    Gp(a[..n], b[..n]) == Gp(a, b)[..n]; the two outputs and a, b written as appends (R4);
    then ValSnoc five times. PrefixAddCorrect: SkIsScan(Gp(a, b)); ScanAdderValue(a, b, cin);
H3. ScanAppend and SkIsScan need nothing beyond W1 and W2: hypotheses on exactly the slices
    Scan and Sk unfold to, plus R2's or R4's sequence equation. The key facts of
    ScanAdderValue, with n := |a| - 1, a' := a[..n], b' := b[..n], gp := Gp(a, b),
    r' := SumLogic(Gp(a', b'), Scan(Gp(a', b')), cin), r := SumLogic(gp, Scan(gp), cin),
    s := r[..n] and c := Carry(Scan(gp), cin, n):
      assert Gp(a', b') == gp[..n];
      assert r' == s + [c];
    that is, the low adder's pairs are the first n pairs, and its output is the big output's
    first n bits followed by the carry INTO bit n. The rest is R4 appends and ValSnoc.
*/
