// M118 | Ripple-carry adder equals + | 15-20 min | induction on sequences, helper lemma, sequence extensionality, tuple results, computer architecture [R33]
// GOAL
//   Prove that the ripple-carry adder computes +: for bit sequences a, b of width w (least
//   significant bit first) and carry in c, Ripple's w sum bits plus its carry out weighted 2^w
//   equal Val(a) + Val(b) + B(c). B(x) is 1 for true, 0 for false; Val(s) is the number s
//   denotes; Pow2(n) is 2^n; FASum and FACarry are one full adder's sum and carry bits (symbols:
//   cheatsheet.md). {:induction false} turns off automatic induction; helper lemmas are allowed.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
function B(x: bool): nat { if x then 1 else 0 }

ghost function Val(s: seq<bool>): nat { if |s| == 0 then 0 else B(s[0]) + 2 * Val(s[1..]) }

ghost function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }

function FASum(x: bool, y: bool, c: bool): bool { (x != y) != c }

function FACarry(x: bool, y: bool, c: bool): bool { (x && y) || (c && (x != y)) }

function Ripple(a: seq<bool>, b: seq<bool>, c: bool): (seq<bool>, bool)
  requires |a| == |b|
{
  if |a| == 0 then ([], c)
  else
    var (s, k) := Ripple(a[..|a| - 1], b[..|a| - 1], c);
    (s + [FASum(a[|a| - 1], b[|a| - 1], k)], FACarry(a[|a| - 1], b[|a| - 1], k))
}
// END SPEC

/* SKELETON · RippleCorrect
  1. Split on the width. For |a| == 0 the adder is the carry in alone, and the verifier proves
     that case by itself. Otherwise name the top position, n := |a| - 1.                     R1
  2. Name the low block's result: var (s, k) := Ripple(a[..n], b[..n], c); the adder's output
     is then s followed by the top sum bit, and the top carry.                                R5
  3. The induction hypothesis: RippleCorrect on the low bits a[..n], b[..n], same c. It gives
     |s| == n and the low block's equation, with Pow2(n).                                    R2, W3
  4. Val peels bits off the FRONT, but the top stage appends a bit at the END: nothing is known
     about Val(u + [x]). Write a helper lemma for it (what does the new last bit weigh?),
     outside the spec, proved by induction on u[1..] with the R3 step. W1 is the dual: an
     MSB-first value peels the end, so it needs the lemma for a bit put in front.          R1, R3, W1
  5. Call the helper three times: on s with the top sum bit, on a, and on b. But a is not
     written as "u + [x]": first assert that a is a[..n] followed by a[n], and the same for b. R4, W2
  6. The rest is arithmetic the verifier does alone: the top full adder's sum and carry,
     weighted Pow2(n) and Pow2(n + 1), add up to its three input bits weighted Pow2(n)
     (W3's probe shows the same for a half adder).                                            W3
  Checkpoints. The empty body: two errors, "a postcondition could not be proved on this return
  path", at ensures |Ripple(a, b, c).0| == |a| and at the Val ensures. Steps 1-3 only: one
  error, the same message at the Val ensures. Steps 1-5 with the helper's R3 step left out:
  the same message, at the helper's own ensures. The helper with an empty body and no
  {:induction false}: the same, so Dafny's automatic induction does not prove it either.
  Step 5 without the assert for b (or for a, or without one of the three calls): the Val
  ensures again. Try each on a copy with `tools/check-file <copy>`.
*/

// BEGIN SPEC
lemma {:induction false} RippleCorrect(a: seq<bool>, b: seq<bool>, c: bool)
  requires |a| == |b|
  ensures |Ripple(a, b, c).0| == |a|
  ensures Val(Ripple(a, b, c).0) + B(Ripple(a, b, c).1) * Pow2(|a|) == Val(a) + Val(b) + B(c)
// END SPEC
{
  if |a| > 0 {
    var n := |a| - 1;
    var (s, k) := Ripple(a[..n], b[..n], c);
    RippleCorrect(a[..n], b[..n], c);
    ValSnoc(s, FASum(a[n], b[n], k));
    assert a == a[..n] + [a[n]];
    ValSnoc(a[..n], a[n]);
    assert b == b[..n] + [b[n]];
    ValSnoc(b[..n], b[n]);
  }
}

// WHY: Val peels the FIRST bit, so a bit appended at the END is unfolded only by induction.
lemma {:induction false} ValSnoc(u: seq<bool>, x: bool)
  ensures Val(u + [x]) == Val(u) + B(x) * Pow2(|u|)
{
  if |u| > 0 {
    assert (u + [x])[1..] == u[1..] + [x];
    ValSnoc(u[1..], x);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The induction hypothesis (RippleCorrect on a[..n], b[..n]) covers the low block (R2). The
    top stage appends one bit at the END of s, and a and b also end in one more bit; Val is
    defined from the FRONT. So you need a fact about Val(u + [x]) (R3, W1).
H2. A helper lemma about Val(u + [x]), by induction on u: recursive call on u[1..], after the R3
    step for u + [x] (W1 with front and end swapped). In RippleCorrect: the induction
    hypothesis, then the helper on s, on a[..n] and on b[..n], with the R4 step for a and b (W2).
H3. The helper's statement:  ensures Val(u + [x]) == Val(u) + B(x) * Pow2(|u|)
    The induction hypothesis, for n := |a| - 1:  RippleCorrect(a[..n], b[..n], c);
*/
