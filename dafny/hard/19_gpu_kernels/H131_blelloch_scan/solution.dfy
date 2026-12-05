// H131 | Blelloch work-efficient exclusive scan | 45-75 min | lemma, seq comprehension, recursion on tree levels, generalized induction hypothesis, induction, sequence extensionality, forall statement, even/odd case split, milestones, CUDA scan
// GOAL
//   The work-efficient (Blelloch) scan of GPU Gems 3, ch. 39: n = Pow(k) = 2^k ints, scanned
//   by n / 2 threads with O(n) additions. Its result is the EXCLUSIVE scan: element i becomes
//   Sum(a[..i]) = a[0] + ... + a[i - 1], so element 0 becomes 0. The kernel sweeps a binary
//   tree, one barrier phase per tree level. An up-sweep level, Contract(a), adds adjacent
//   pairs: thread t computes a[2t] + a[2t + 1]; UpSweep(a, k, j) is the array after j such
//   levels (Pow(k - j) elements). At the top the root is cleared to 0. A down-sweep level,
//   Expand(a, s), goes back down: thread t gives its left child (position 2t) the parent's
//   value s[t], and its right child (position 2t + 1) s[t] + a[2t], where a is the array that
//   level had on the way up. DownSweep(a, k, j, s) runs the down-sweep from level j, where s
//   is what level j holds, to level 0. Scan(a, k) = DownSweep(a, k, k, [0]) is the kernel's two
//   loops with the cleared root between them. Each level is modeled synchronously (every
//   thread reads the level as it was before the phase, and all writes land together), which is
//   valid because the threads of one level touch disjoint pairs of elements. You prove this
//   level-by-level algorithm; the map from levels to the kernel's one in-place array temp[] is
//   the frozen comment's, not a verified statement. CUDA subset: __syncthreads only. Values are
//   int (no overflow). Prove ScanOK: Scan(a, k) is the exclusive scan of a, for every k.
//
// GUIDE
//   Entries R1–R5, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
function Pow(k: nat): nat { if k == 0 then 1 else 2 * Pow(k - 1) }

// Sum(s) = s[0] + ... + s[|s| - 1]; it peels off the LAST element.
function Sum(s: seq<int>): int { if |s| == 0 then 0 else Sum(s[..|s| - 1]) + s[|s| - 1] }

// GPU Gems 3, ch. 39, Example 39-2 (work-efficient scan), read one tree level at a time. Level
// j lives in temp at stride offset = 2^j: element t of level j is temp[offset * (t + 1) - 1].
// Up-sweep, from level j to level j + 1:
//   for (int d = n>>1; d > 0; d >>= 1) {          -> one Contract per level, d = |a| / 2
//     __syncthreads();                            -> one level per barrier phase
//     if (thid < d) {                             -> t < |a| / 2
//       int ai = offset*(2*thid+1)-1;             -> a[2 * t]
//       int bi = offset*(2*thid+2)-1;             -> a[2 * t + 1], and element t of level j + 1
//       temp[bi] += temp[ai]; }                   -> Contract(a)[t] = a[2 * t] + a[2 * t + 1]
//     offset *= 2; }
function Contract(a: seq<int>): seq<int>
  requires |a| % 2 == 0
{
  seq(|a| / 2, t requires 0 <= t < |a| / 2 => a[2 * t] + a[2 * t + 1])
}

// The up-sweep loop after j iterations: level j.
function UpSweep(a: seq<int>, k: nat, j: nat): seq<int>
  requires |a| == Pow(k) && j <= k
  ensures |UpSweep(a, k, j)| == Pow(k - j)
  decreases j
{
  if j == 0 then a else Contract(UpSweep(a, k, j - 1))
}

// Down-sweep, from level j (s, already swept; s[t] sits in temp[bi]) to level j - 1:
//   for (int d = 1; d < n; d *= 2) {              -> one Expand per level, d = |s|
//     offset >>= 1; __syncthreads();              -> one level per barrier phase
//     if (thid < d) {                             -> t < |s|
//       int ai = ..., bi = ...;                   -> positions 2 * t and 2 * t + 1
//       float t = temp[ai];                       -> a[2 * t], left child's up-sweep value
//       temp[ai] = temp[bi];                      -> Expand(a, s)[2 * t] = s[t]
//       temp[bi] += t; } }                        -> Expand(a, s)[2 * t + 1] = s[t] + a[2 * t]
// (The kernel's `float t` is a value, not the thread; the model's values are int.)
function Expand(a: seq<int>, s: seq<int>): seq<int>
  requires |a| == 2 * |s|
{
  seq(|a|, i requires 0 <= i < |a| => if i % 2 == 0 then s[i / 2] else s[i / 2] + a[i - 1])
}

// The down-sweep loop from level j, where level j holds s, down to level 0. Its a at each
// level is that level's up-sweep value, UpSweep(a, k, j - 1).
function DownSweep(a: seq<int>, k: nat, j: nat, s: seq<int>): seq<int>
  requires |a| == Pow(k) && j <= k && |s| == Pow(k - j)
  ensures |DownSweep(a, k, j, s)| == |a|
  decreases j
{
  if j == 0 then s else DownSweep(a, k, j - 1, Expand(UpSweep(a, k, j - 1), s))
}

// The whole kernel on |a| = Pow(k) elements:
//   up-sweep loop                                 -> UpSweep(a, k, k), the root (one element)
//   if (thid == 0) { temp[n - 1] = 0; }           -> the root becomes [0]
//   down-sweep loop                               -> DownSweep(a, k, k, [0])
function Scan(a: seq<int>, k: nat): seq<int>
  requires |a| == Pow(k)
  ensures |Scan(a, k)| == |a|
{
  DownSweep(a, k, k, [0])
}
// END SPEC

/* SKELETON · ScanOK
  ScanOK is about the START of the down-sweep only: level k, holding [0]. DownSweep changes
  both j and s at its recursive call, so an induction on ScanOK itself has no hypothesis to
  use. Prove a stronger fact that holds at EVERY level, for any s, and use it once. Prove the
  milestones after ScanOK first (each optional: change or delete it); your own helpers go
  outside the spec regions too.
  1. The invariant, as a lemma of your own: if s (of size Pow(k - j)) is the exclusive scan of
     level j, UpSweep(a, k, j), then DownSweep(a, k, j, s) is the exclusive scan of a. Write
     its parameters a, k, j, s in that order: the default measure (the parameters in order)
     then shrinks at j - 1, and no `decreases` is needed.                                  R5
  2. Its proof, for j > 0: the ExpandScans milestone one level down (the level j - 1 array, and
     s), then the lemma itself at j - 1 and the expanded array. That level j is Contract of
     level j - 1, and the whole case j = 0 (DownSweep returns s, level 0 is a), need no step.
                                                                                            R5
  3. In ScanOK: one call of step 1 at j = k, s = [0]. That [0] is the exclusive scan of the
     one-element top level needs no step.                                                  R5
  4. SumSnoc: Sum(a[..j + 1]) unfolds one element after one extensionality step.            R1
  5. ContractSum: by induction on i (R3's shape). Count how much each prefix grows from i - 1
     to i: a's prefix by two elements, Contract(a)'s by one pair sum, and each element gained
     needs one SumSnoc call on its own sequence. The elements of Contract(a) need no step. W1
     makes the same count on a different pairing, where the comprehension is the LONGER
     sequence.                                                                     R2, R3, W1
  6. ExpandScans: a forall statement over the positions i of a. Expand's element at i, and
     the arithmetic of i / 2 and i % 2, need no step. An even i is a left child: its value
     s[i / 2] is a sum over a prefix of Contract(a); turn it into a prefix of a. An odd i is a
     right child: the same, plus the one extra element a[i - 1].                        R2, R4
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). ScanOK's empty
  body (the stub): "a postcondition could not be proved on this return path" (related location:
  ScanOK's ensures). Step 2 without the ExpandScans call: "a precondition for this call could not
  be proved" at the recursive call (related location: step 1's requires about s). Step 2 without
  the recursive call still verifies: Dafny's automatic induction supplies it. Step 1 with s
  before j: "cannot prove termination; try supplying a decreases clause" at the recursive call.
  Step 4 without the extensionality step: the postcondition error on SumSnoc's ensures. Step 5
  without the recursive call, or without any one of its SumSnoc calls: the postcondition error on
  ContractSum's ensures. Step 6 without the ContractSum call, or without the SumSnoc call of the
  odd case: "possible violation of postcondition of forall statement" on the forall's ensures;
  that SumSnoc call made for every i: "a precondition for this call could not be proved"
  (related location: `requires 0 <= j < |a|`).
*/

// BEGIN SPEC
lemma ScanOK(a: seq<int>, k: nat)
  requires |a| == Pow(k)
  ensures forall i :: 0 <= i < |a| ==> Scan(a, k)[i] == Sum(a[..i])
// END SPEC
{
  DownScans(a, k, k, [0]);
}

// The down-sweep invariant: at every level j, s holds the exclusive scan of level j.
// WHY: ScanOK fixes j = k and s = [0], but DownSweep's recursive call changes both, so the
// induction must be over every level and every s that meets the invariant.
lemma DownScans(a: seq<int>, k: nat, j: nat, s: seq<int>)
  requires |a| == Pow(k) && j <= k && |s| == Pow(k - j)
  requires forall t :: 0 <= t < |s| ==> s[t] == Sum(UpSweep(a, k, j)[..t])
  ensures forall i :: 0 <= i < |a| ==> DownSweep(a, k, j, s)[i] == Sum(a[..i])
{
  if j > 0 {
    ExpandScans(UpSweep(a, k, j - 1), s);
    DownScans(a, k, j - 1, Expand(UpSweep(a, k, j - 1), s));
  }
}

// MILESTONE (optional: change or delete)
// Sum of a prefix one element longer.
lemma SumSnoc(a: seq<int>, j: int)
  requires 0 <= j < |a|
  ensures Sum(a[..j + 1]) == Sum(a[..j]) + a[j]
{
  assert a[..j + 1][..j] == a[..j];
}

// MILESTONE (optional: change or delete)
// The first 2i elements of a and the first i pair sums of Contract(a) have the same sum.
lemma ContractSum(a: seq<int>, i: int)
  requires |a| % 2 == 0 && 0 <= i <= |a| / 2
  ensures Sum(a[..2 * i]) == Sum(Contract(a)[..i])
{
  if i > 0 {
    ContractSum(a, i - 1);
    SumSnoc(a, 2 * i - 2);
    SumSnoc(a, 2 * i - 1);
    SumSnoc(Contract(a), i - 1);
  }
}

// MILESTONE (optional: change or delete)
// One down-sweep level: if s is the exclusive scan of Contract(a), Expand(a, s) is the
// exclusive scan of a.
lemma ExpandScans(a: seq<int>, s: seq<int>)
  requires |a| == 2 * |s|
  requires forall j :: 0 <= j < |s| ==> s[j] == Sum(Contract(a)[..j])
  ensures forall i :: 0 <= i < |a| ==> Expand(a, s)[i] == Sum(a[..i])
{
  forall i | 0 <= i < |a| ensures Expand(a, s)[i] == Sum(a[..i]) {
    ContractSum(a, i / 2);
    if i % 2 == 1 { SumSnoc(a, i - 1); }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. ScanOK talks about one starting state of a loop-shaped recursion. What does s hold at
    every level j of the down-sweep, not only at the top? (R5) And what links one level's
    scan to the next? A sum fact: the first 2i elements of a have the same sum as the first i
    pair sums of Contract(a).
H2. The invariant: s is the exclusive scan of UpSweep(a, k, j). Prove it for every j and s by
    induction on j (R5): ExpandScans one level down, then the recursive call; ScanOK calls it
    once. SumSnoc is one extensionality step (R1); ContractSum is R3's induction with three
    SumSnoc calls, counted as in W1; ExpandScans is R4's forall statement with an even/odd
    split that uses ContractSum at i / 2.
H3. The invariant lemma's requires about s, and its step:
      requires forall t :: 0 <= t < |s| ==> s[t] == Sum(UpSweep(a, k, j)[..t])
      if j > 0 { ExpandScans(UpSweep(a, k, j - 1), s);
                 <the lemma>(a, k, j - 1, Expand(UpSweep(a, k, j - 1), s)); }
    In ExpandScans, the odd case's extra element is SumSnoc(a, i - 1).
*/
