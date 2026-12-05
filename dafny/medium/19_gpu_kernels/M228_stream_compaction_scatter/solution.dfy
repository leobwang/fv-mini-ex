// M228 | Scan-based stream compaction scatters without races | 12-18 min | lemma, {:induction false}, induction, slices, forall statement, data races, stream compaction
// GOAL
//   The scatter phase of scan-based stream compaction (CUB DeviceSelect::Flagged, GPU Gems 3
//   ch. 39.3.1): keep the elements x[t] whose flag f[t] is true, in their order. Count(f) is the
//   number of true flags, and Pos(f, t) = Count(f[..t]), the number of true flags before t, is
//   the exclusive scan of the flags, written by an earlier kernel. One thread per element:
//   thread t (0 <= t < |f|) with f[t] writes out[Pos(f, t)] := x[t]. Filter(x, f) is the
//   sequential answer, the flagged x[t] in order. An Access is (tid, addr, write): which thread,
//   which out index, a write or a read. Two accesses Conflict when different threads touch the
//   same address and at least one writes; a phase (all accesses between two barriers) is
//   RaceFree when no two of its accesses conflict. Prove, for every length: (1) the scatter's
//   accesses ScatterStep(f) are RaceFree; (2) |Filter(x, f)| == Count(f); (3) every flagged
//   thread t writes inside Filter(x, f), and Filter(x, f)[Pos(f, t)] == x[t]. So the Count(f)
//   flagged threads write Count(f) different slots of out[0 .. Count(f) - 1] and fill them with
//   exactly Filter(x, f). Race freedom is what lets the phase run synchronously: every thread
//   reads memory as it was before the phase, and all writes land together. FilterLength and
//   ScatterCorrect carry {:induction false}: Dafny's automatic induction is off, so an induction
//   hypothesis is known only where your proof calls the lemma on a smaller argument.
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemmas below have SKELETONs: the order in which those entries are used.

// BEGIN SPEC
// The race model (a GPUVerify subset): one Access per shared-memory read or write of a phase.
datatype Access = Access(tid: int, addr: int, write: bool)

predicate Conflict(a: Access, b: Access) {
  a.tid != b.tid && a.addr == b.addr && (a.write || b.write)
}

ghost predicate RaceFree(ph: set<Access>) {
  forall a, b :: a in ph && b in ph ==> !Conflict(a, b)
}

// The flags, counted from the back: Count(f) is the number of true entries of f.
function Count(f: seq<bool>): nat {
  if |f| == 0 then 0 else Count(f[..|f| - 1]) + (if f[|f| - 1] then 1 else 0)
}

// The sequential filter: the x[t] with f[t] true, in order.
function Filter(x: seq<int>, f: seq<bool>): seq<int>
  requires |x| == |f|
{
  if |f| == 0 then []
  else Filter(x[..|x| - 1], f[..|f| - 1]) + (if f[|f| - 1] then [x[|x| - 1]] else [])
}

// Scan-then-scatter stream compaction (GPU Gems 3 ch. 39.3.1; CUB DeviceSelect::Flagged). An
// exclusive scan of the flags has written pos[]; then one thread per element runs:
//   int i = blockIdx.x * blockDim.x + threadIdx.x;   -> thread t
//   if (i < n && flags[i])                           -> 0 <= t < |f| && f[t]
//     out[pos[i]] = in[i];                           -> writes out[Pos(f, t)] := x[t]
// pos[i] = flags[0] + ... + flags[i - 1]             -> Pos(f, t)
function Pos(f: seq<bool>, t: int): nat
  requires 0 <= t <= |f|
{
  Count(f[..t])
}

// The accesses of the scatter phase to out (the model applies to global memory as well; the
// reads of flags, pos and in are in other arrays).
ghost function ScatterStep(f: seq<bool>): set<Access> {
  set t | 0 <= t < |f| && f[t] :: Access(t, Pos(f, t), true)
}
// END SPEC

lemma PosMono(f: seq<bool>, t: int, u: int)
  requires 0 <= t < u <= |f| && f[t]
  ensures Pos(f, t) < Pos(f, u)
  decreases u
{
  // WHY: only t needs its flag. A helper that also required f[u] could not call itself at
  // u - 1, whose flag may be false.
  assert f[..u][..u - 1] == f[..u - 1];
  if u > t + 1 { PosMono(f, t, u - 1); }
}

/* SKELETON · ScatterRaceFree
  Every access is a write to out[Pos(f, t)], so a conflict needs two different flagged threads
  with the same Pos. The verifier splits the pairs of accesses by itself; what it lacks is one
  fact about Pos. Prove it as a helper lemma of your own (outside the spec regions).
  1. Helper: for a flagged thread t and any u with t < u <= |f|, Pos(f, t) < Pos(f, u). Only t
     needs its flag; u is any index, flagged or not. Induct on u (`decreases u`), as W1 does
     for "<=": when u - 1 > t, call the helper at u - 1; at u == t + 1 the flag of t adds 1. R1, W1
     Before that, one slice-of-slice step lets Count(f[..u]) unfold to Count(f[..u - 1]).  R2
  2. In ScatterRaceFree: lift the helper to all pairs (t, u) with t < u by a forall statement,
     as in W2. The pairs with u < t need no step: the verifier swaps the two accesses by
     itself (R4).                                                                        R4, W2
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty body
  (the stub), or step 2 missing: one error, "a postcondition could not be proved on this
  return path" (related location: the forall in RaceFree). Step 1 without the slice step, or
  without the call at u - 1: the same error on your helper's `ensures Pos(f, t) < Pos(f, u)`.
  A helper that also requires f[u]: "a precondition for this call could not be proved" at its
  call at u - 1.
*/

// BEGIN SPEC
lemma ScatterRaceFree(f: seq<bool>)
  ensures RaceFree(ScatterStep(f))
// END SPEC
{
  forall t, u | 0 <= t < u <= |f| && f[t] ensures Pos(f, t) < Pos(f, u) { PosMono(f, t, u); }
}

/* SKELETON · FilterLength
  1. When |f| > 0, call FilterLength on the two sequences without their last element. Count and
     Filter unfold one level at those slices by themselves (R3), so that call is all.  R1, R3
  Checkpoint. The empty body (the stub): "a postcondition could not be proved on this return
  path" on `ensures |Filter(x, f)| == Count(f)`.
*/

// BEGIN SPEC
lemma {:induction false} FilterLength(x: seq<int>, f: seq<bool>)
  requires |x| == |f|
  ensures |Filter(x, f)| == Count(f)
// END SPEC
{
  if |f| > 0 { FilterLength(x[..|x| - 1], f[..|f| - 1]); }
}

/* SKELETON · ScatterCorrect
  Induction on |f| once more. With n = |f|, Filter(x, f) is the Filter of the first n - 1
  elements, plus x[n - 1] when f[n - 1] (R3). Split on where t is:
  1. t < n - 1: call ScatterCorrect on x[..n - 1], f[..n - 1] at the same t. Indexing into
     "shorter Filter + tail" below the shorter length needs no step (R3). What the verifier
     lacks is that Pos(f[..n - 1], t) is Pos(f, t): one slice-of-slice step.               R1, R2
  2. t == n - 1: Filter(x, f) ends with x[t], and Pos(f, t) = Count(f[..n - 1]) is the length
     of the shorter Filter: call FilterLength on the shorter sequences.                        R3
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty body
  (the stub): two errors, "a postcondition could not be proved on this return path", one on
  each half of the ensures. Case 1 without the slice step, or without the recursive call: the
  same two errors, pointing at the `if`. Case 2 without the FilterLength call: the same two
  errors, pointing at the `else`.
*/

// BEGIN SPEC
lemma {:induction false} ScatterCorrect(x: seq<int>, f: seq<bool>, t: int)
  requires |x| == |f| && 0 <= t < |f| && f[t]
  ensures Pos(f, t) < |Filter(x, f)| && Filter(x, f)[Pos(f, t)] == x[t]
// END SPEC
{
  var n := |f|;
  if t < n - 1 {
    assert f[..n - 1][..t] == f[..t];
    ScatterCorrect(x[..n - 1], f[..n - 1], t);
  } else {
    FilterLength(x[..n - 1], f[..n - 1]);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A conflict needs two flagged threads with the same Pos, so one fact settles the race lemma:
    from a flagged thread on, Pos strictly increases (R4, W2). FilterLength and ScatterCorrect
    are inductions on |f| whose hypothesis comes from an explicit recursive call (R1).
H2. Prove the Pos fact as a helper by induction on u (R1, W1), with the slice step of R2 first
    in its body; lift it with a forall statement over t < u (R4, W2). In ScatterCorrect, split
    t < n - 1 (recursive call plus a slice step) from t == n - 1 (call FilterLength).
H3. The helper's statement, and its lift in ScatterRaceFree:
      lemma PosMono(f: seq<bool>, t: int, u: int)
        requires 0 <= t < u <= |f| && f[t]
        ensures Pos(f, t) < Pos(f, u)
        decreases u
      forall t, u | 0 <= t < u <= |f| && f[t] ensures Pos(f, t) < Pos(f, u) { PosMono(f, t, u); }
    The slice steps: assert f[..u][..u - 1] == f[..u - 1]; in PosMono, and, with n = |f|,
    assert f[..n - 1][..t] == f[..t]; in case 1 of ScatterCorrect.
*/
