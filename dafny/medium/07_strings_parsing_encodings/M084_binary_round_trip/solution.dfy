// M084 | Binary round trip | 15-20 min | seq<bool>, div/mod induction, canonical forms
// GOAL
//   Write ToBin (least significant bit first, no trailing false). Prove both round trips.
//   Both lemmas carry {:induction false}: Dafny's automatic induction is off, so each proof calls
//   its own lemma on the smaller argument.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and each lemma below have a SKELETON: the order in which those entries are used.

/* SKELETON · ToBin
  1. Base case: n == 0 gives [], the only canonical encoding of 0.                             R1
  2. Otherwise one bit, n % 2 == 1, consed in front of ToBin(n / 2) (as Halves conses n in
     front of Halves(n / 2)). n / 2 < n, so Dafny accepts the recursion by itself.             R1, R2
  3. Nothing to prove by hand: the frozen ensures Canonical(ToBin(n)) holds for the recursive
     call, so the last bit of the result is that call's last bit, or the new bit when
     n / 2 == 0, which means n == 1 and the bit is true.                                       R1
  Checkpoints. Returning [false] for n == 0: "a postcondition could not be proved on this return
  path", related location the ensures Canonical(ToBin(n)). The bit written as n % 2 == 0: the
  same error (ToBin(1) would end in false). While that error stands, the lemmas below may verify
  for the wrong reason: the broken ensures is still assumed at every use of ToBin. With [false]
  for 0 it is the only error, even with both lemma bodies empty; with n % 2 == 0 the empty
  lemmas fail, but the solution's lemma bodies verify though the round trips are false. Fix
  ToBin first.
*/

// BEGIN SPEC
function FromBin(b: seq<bool>): nat
{
  if |b| == 0 then 0 else (if b[0] then 1 else 0) + 2 * FromBin(b[1..])
}

predicate Canonical(b: seq<bool>) { |b| == 0 || b[|b| - 1] }

function ToBin(n: nat): seq<bool>
  ensures Canonical(ToBin(n))
// END SPEC
{
  if n == 0 then [] else [n % 2 == 1] + ToBin(n / 2)
}

/* SKELETON · FromTo
  1. Induction on n via n / 2: an if on n > 0. For n == 0, ToBin(0) and FromBin([]) unfold by
     themselves.                                                                               R2
  2. n > 0: ToBin(n) unfolds to the bit followed by ToBin(n / 2), and Dafny sees that the tail
     of that cons is ToBin(n / 2) (the solution states it as an assert; it is optional).
  3. The induction hypothesis: call FromTo on n / 2 (as in W1).                                R2
  4. What remains is n % 2 + 2 * (n / 2) == n, which Dafny knows for the literal 2.            R2
  Checkpoints. Without the step 3 call: one error, "a postcondition could not be proved on this
  return path", related location ensures FromBin(ToBin(n)) == n. Without the step 2 assert: it
  still verifies.
*/

// BEGIN SPEC
lemma {:induction false} FromTo(n: nat)
  ensures FromBin(ToBin(n)) == n
// END SPEC
{
  if n > 0 {
    assert ToBin(n)[1..] == ToBin(n / 2);
    FromTo(n / 2);
  }
}

/* SKELETON · ToFrom
  1. Induction on b via b[1..]: an if on |b| > 0. For b == [], both sides unfold to [].       R3
  2. b non-empty: the tail b[1..] is canonical too (the empty sequence counts), so the
     recursive call's requires holds. Call ToFrom on b[1..] (as in W2).                       R3
  3. The rest Dafny finds itself: FromBin(b) > 0 (so ToBin takes its second branch),
     FromBin(b) / 2 == FromBin(b[1..]), (FromBin(b) % 2 == 1) == b[0] (R2's probes), and
     b == [b[0]] + b[1..]. The solution spells these out as asserts and a helper lemma; all of
     them are optional at this Dafny version.
  Checkpoints. Without the step 2 call: one error, "a postcondition could not be proved on this
  return path", related location ensures ToBin(FromBin(b)) == b. Deleting every other line of
  the body (and the helper lemma's recursive call): it still verifies.
*/

// BEGIN SPEC
lemma {:induction false} ToFrom(b: seq<bool>)
  requires Canonical(b)
  ensures ToBin(FromBin(b)) == b
// END SPEC
{
  if |b| > 0 {
    var k := FromBin(b[1..]);
    assert Canonical(b[1..]);
    ToFrom(b[1..]);
    PositiveIfNonEmpty(b);
    assert FromBin(b) / 2 == k;
    assert (FromBin(b) % 2 == 1) == b[0];
    assert b == [b[0]] + b[1..];
  }
}

lemma PositiveIfNonEmpty(b: seq<bool>)
  requires Canonical(b) && |b| > 0
  ensures FromBin(b) > 0
{
  if |b| > 1 { PositiveIfNonEmpty(b[1..]); }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. ToBin(0) is []; otherwise one bit, then the rest, the way Halves conses n in front of
    Halves(n / 2) (R1). Both lemmas are inductions: FromTo on n via n / 2 (R2), ToFrom on b via
    b[1..] (R3).
H2. Each lemma: an if on the base case, and in the other branch one call of the lemma itself on
    the smaller argument (W1, W2). Dafny then unfolds FromBin and ToBin one level and does the
    % 2 and / 2 arithmetic (R2's probes). In ToFrom the tail of a canonical b is canonical, so
    the call's requires holds (R3).
H3. ToBin:   if n == 0 then [] else [n % 2 == 1] + ToBin(n / 2)
    FromTo:  if n > 0 { FromTo(n / 2); }
    ToFrom:  if |b| > 0 { ToFrom(b[1..]); }
    If Dafny stalls, the facts ToFrom uses: FromBin(b) > 0 for canonical non-empty b (its own
    induction lemma), FromBin(b) / 2 == FromBin(b[1..]), and b == [b[0]] + b[1..].
*/
