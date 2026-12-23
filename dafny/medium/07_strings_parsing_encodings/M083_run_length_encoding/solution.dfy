// M083 | Run-length encoding | 15-20 min | tuples, decode spec, helper lemma [R23]
// GOAL
//   Encode s as maximal runs (value, count) so that decoding gives s back.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Encode
  0. First write a helper lemma, outside the spec region: Decode of runs with one more run r at
     the BACK is Decode(runs) followed by r's copies. Decode recurses from the front, so prove
     it by induction on runs. In the case |runs| > 0, the R3 step for runs + [r] lets Decode
     unfold; the statement for runs[1..] comes from Dafny's automatic induction or from an
     explicit recursive call.                                                              R3, R4
  1. runs := []. If s is empty, return. Otherwise open the first run: cur := s[0], cnt := 1.    R1
  2. One loop: for i := 1 to |s|.
  3. Invariants:
       closed runs + open run = scanned part:  Decode(runs), then cnt copies of cur, is s[..i]   W1
       every closed count is positive:         the second postcondition, for the runs so far
       adjacent closed runs differ:            the third postcondition, for the runs so far
       boundary: the last closed run's value differs from cur                                 W2
  4. In the body: if s[i] == cur, extend the open run (cnt + 1): its copies grow by one, as in
     R2. Otherwise close it: call the helper at the OLD runs and (cur, cnt), THEN append the pair
     (cur, cnt) to runs and open a new run at s[i]. W3 is such a call, W1 the same in a loop.
                                                                                  R1, R2, W1, W3
  5. After the loop: close the open run once more (helper call, then append).                 W1
  Checkpoints. Without the helper call in the loop: one error, "this invariant could not be
  proved to be maintained by the loop", on the closed + open invariant. Without the helper call
  after the loop (or without the final append): "a postcondition could not be proved on this
  return path", for `ensures Decode(runs) == s`. Without the boundary invariant: that error for
  the third ensures, plus "not maintained" on the adjacent-runs invariant. In the helper, without
  the R3 step: a postcondition error on the helper's ensures; without the recursive call it still
  verifies (automatic induction).
*/

// BEGIN SPEC
function Repeat(x: int, n: nat): seq<int> { seq(n, _ => x) }

function Decode(runs: seq<(int, nat)>): seq<int>
{
  if |runs| == 0 then [] else Repeat(runs[0].0, runs[0].1) + Decode(runs[1..])
}

method Encode(s: seq<int>) returns (runs: seq<(int, nat)>)
  ensures Decode(runs) == s
  ensures forall i :: 0 <= i < |runs| ==> runs[i].1 > 0
  ensures forall i :: 0 <= i < |runs| - 1 ==> runs[i].0 != runs[i + 1].0
// END SPEC
{
  runs := [];
  if |s| == 0 { return; }
  var cur, cnt := s[0], 1;
  for i := 1 to |s|
    invariant cnt > 0
    invariant Decode(runs) + Repeat(cur, cnt) == s[..i]
    invariant forall k :: 0 <= k < |runs| ==> runs[k].1 > 0
    invariant forall k :: 0 <= k < |runs| - 1 ==> runs[k].0 != runs[k + 1].0
    invariant |runs| > 0 ==> runs[|runs| - 1].0 != cur
  {
    assert s[..i + 1] == s[..i] + [s[i]];
    if s[i] == cur {
      assert Repeat(cur, cnt + 1) == Repeat(cur, cnt) + [cur];
      cnt := cnt + 1;
    } else {
      DecodeSnoc(runs, (cur, cnt));
      assert Repeat(s[i], 1) == [s[i]];
      runs, cur, cnt := runs + [(cur, cnt)], s[i], 1;
    }
  }
  DecodeSnoc(runs, (cur, cnt));
  runs := runs + [(cur, cnt)];
  assert s[..|s|] == s;
}

lemma DecodeSnoc(runs: seq<(int, nat)>, r: (int, nat))
  ensures Decode(runs + [r]) == Decode(runs) + Repeat(r.0, r.1)
{
  if |runs| > 0 {
    assert (runs + [r])[1..] == runs[1..] + [r];
    DecodeSnoc(runs[1..], r);
  } else {
    assert runs + [r] == [r];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep the closed runs in runs and the run in progress as the pair (cur, cnt) (R1). Close it
    when the value changes, and once more at the end, as W1 closes its blocks.
H2. Needed lemma (R3 + R4, used as in W3): Decode(runs + [r]) == Decode(runs) + Repeat(r.0, r.1),
    by induction on runs. Call it before appending. Track that the last closed run's value
    differs from cur (W2).
H3. invariant Decode(runs) + Repeat(cur, cnt) == s[..i]
    invariant |runs| > 0 ==> runs[|runs| - 1].0 != cur
    (in the lemma, case |runs| > 0: assert (runs + [r])[1..] == runs[1..] + [r];)
*/
