// M235 | Warp-shuffle reduction: every lane holds the sum | 15-20 min | lemma, helper lemmas, induction, seq comprehension, opaque/reveal, modular arithmetic, per-lane invariant, warp shuffle, CUDA reduction
// GOAL
//   A warp is WARP = 32 lanes (threads) that run together; v[t] is the int held by lane t
//   (0 <= t < WARP). The CUDA C++ Programming Guide sums a warp with a butterfly: for
//   s = 16, 8, 4, 2, 1 every lane runs `value += __shfl_xor_sync(0xffffffff, value, s);`, which
//   adds the value held by lane t ^ s (t with its bit of value s flipped: t + s if that bit is 0,
//   t - s if it is 1). Partner(t, s) is that lane, XorStep(v, s) is one step, WarpAllReduce(v)
//   runs the five steps, and Sum(a) is the sum of the ints in a. Prove that afterwards EVERY
//   lane holds Sum(v), not only lane 0. Each step is modeled synchronously (every lane reads its
//   partner's value from before the step, and all lanes update together), which is exact here:
//   a shuffle is one warp-wide exchange through registers, with no shared memory and so no
//   race. CUDA subset: __shfl_xor_sync with a full mask (all 32 lanes take part). Values are int
//   (no overflow). Partner is opaque: its body is known only after `reveal Partner();`; its
//   range, in its ensures, is always known.
//
// GUIDE
//   Entries R1–R5, W1–W4: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const WARP: int := 32   // lanes per warp

function Sum(a: seq<int>): int { if |a| == 0 then 0 else Sum(a[..|a| - 1]) + a[|a| - 1] }

// CUDA C++ Programming Guide, warp shuffle functions, "reduction across a warp" (butterfly):
//   for (int i = 16; i >= 1; i /= 2)                         -> WarpAllReduce, s = 16, 8, 4, 2, 1
//     value += __shfl_xor_sync(0xffffffff, value, i, 32);    -> XorStep(v, s)
//       (the shuffle returns value from lane laneId ^ i)     -> Partner(t, s)
//   // "value" now contains the sum across all threads        -> the lemma AllLanesSum below
// For a power of two s, t ^ s flips the bit of value s in t, and that bit is (t / s) % 2.
opaque function Partner(t: int, s: int): int
  requires 0 <= t < WARP && s in {1, 2, 4, 8, 16}
  ensures 0 <= Partner(t, s) < WARP
{
  if (t / s) % 2 == 0 then t + s else t - s
}

function XorStep(v: seq<int>, s: int): seq<int>
  requires |v| == WARP && s in {1, 2, 4, 8, 16}
  ensures |XorStep(v, s)| == WARP
  ensures forall t :: 0 <= t < WARP ==> XorStep(v, s)[t] == v[t] + v[Partner(t, s)]
{
  seq(WARP, t requires 0 <= t < WARP => v[t] + v[Partner(t, s)])
}

function WarpAllReduce(v: seq<int>): seq<int>
  requires |v| == WARP
  ensures |WarpAllReduce(v)| == WARP
{
  XorStep(XorStep(XorStep(XorStep(XorStep(v, 16), 8), 4), 2), 1)
}
// END SPEC

lemma {:induction false} SumAppend(a: seq<int>, b: seq<int>)
  ensures Sum(a + b) == Sum(a) + Sum(b)
  decreases |b|
{
  if |b| == 0 {
    assert a + b == a;
  } else {
    assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];
    SumAppend(a, b[..|b| - 1]);
  }
}

lemma SumPairwise(x: seq<int>, a: seq<int>, b: seq<int>)
  requires |x| == |a| == |b|
  requires forall i :: 0 <= i < |x| ==> x[i] == a[i] + b[i]
  ensures Sum(x) == Sum(a) + Sum(b)
{
}

// The fold: a list of 2 * k values folded in half, value i landing on value i + k.
ghost function Fold(a: seq<int>, k: int): seq<int>
  requires 0 <= k && |a| == 2 * k
{
  seq(k, i requires 0 <= i < k => a[i] + a[i + k])
}

lemma FoldSum(a: seq<int>, k: int)
  requires 0 <= k && |a| == 2 * k
  ensures Sum(Fold(a, k)) == Sum(a)
{
  SumPairwise(Fold(a, k), a[..k], a[k..]);
  assert a == a[..k] + a[k..];
  SumAppend(a[..k], a[k..]);
}

// WHY: no total over the lanes survives a step (each lane adds a partner, so it doubles), and
// lane 0 alone is not an induction. Every lane is tracked: its value depends only on t % (2 * s).
lemma StepLanes(v: seq<int>, f: seq<int>, s: int)
  requires |v| == WARP && s in {1, 2, 4, 8, 16} && |f| == 2 * s
  requires forall t :: 0 <= t < WARP ==> v[t] == f[t % (2 * s)]
  ensures forall t :: 0 <= t < WARP ==> XorStep(v, s)[t] == Fold(f, s)[t % s]
{
  reveal Partner();
}

/* SKELETON · AllLanesSum
  A step does NOT keep the total over the 32 lanes: every lane adds a partner's value, so that
  total doubles. What a step keeps is a per-lane fact. Before the step at s, lane t's value
  depends only on t % (2 * s): it is f[t % (2 * s)] for a list f of 2 * s values. After the
  step it depends only on t % s, through the list of s values that folds f in half. Prove that,
  and that folding keeps the total, as helper lemmas of your own (outside the spec regions).
  1. Helper: Sum(a + b) == Sum(a) + Sum(b), with {:induction false} and induction on |b|. Each
     case needs one extensionality step: a + b is a when b is empty, and otherwise (a + b)
     without its last element is a + (b without its last element).                    R1, R2, W1
  2. Helper: if x[i] == a[i] + b[i] at every index (x, a, b of one length), then
     Sum(x) == Sum(a) + Sum(b). Leave {:induction false} off: Dafny's automatic induction
     proves it with an empty body (it makes the recursive call on the three prefixes that R2
     writes by hand). Steps 1 and 2 are M226's two Sum helpers, word for word: if you solved
     M226, copy them.                                                                         R2
  3. A ghost function of your own, the fold: from a list a of 2 * k values, the k values
     a[i] + a[i + k], written as one seq comprehension; its length and its elements are known
     by themselves (R4). Helper: the fold keeps the total, Sum(fold of a) == Sum(a). Step 2 on
     the fold against a's two halves, a split step showing a is its two halves appended, then
     step 1.                                                                          R3, R4, W2
  4. Helper (one step, per lane): for s in {1, 2, 4, 8, 16} and a list f of 2 * s values, if
     every lane t holds f[t % (2 * s)], then after XorStep(v, s) every lane t holds the fold of
     f at index t % s. The body is `reveal Partner();` and nothing else: the verifier then
     splits s over the set, and t % (2 * s) into its lower and upper half, by itself.     R5, W3
  5. In AllLanesSum: name the lane lists after each step and the five folds (v folded at 16,
     that folded at 8, ..., at 1), then call step 4 at each stride and step 3 on each fold. At
     s = 16 the list f is v itself, since t % 32 is t. That the last fold has one element,
     which is its Sum, and that t % 1 is 0, come by themselves.                               W4
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty body
  (the stub): "a postcondition could not be proved on this return path" (related location: the
  forall in AllLanesSum's ensures). Step 5 without the step-4 call at s = 16: "a precondition
  for this call could not be proved" on the call at s = 8 (related location: your helper's
  per-lane requires). Step 5 without any other call: "Verification out of resource" on
  AllLanesSum. Step 4 without the reveal: the postcondition error on your helper's ensures.
  Step 1 without either extensionality step, or without the recursive call: the postcondition
  error on that path, related location the helper's ensures. Step 2 with {:induction false}
  and still an empty body: the same error on its ensures. Step 3 without the split step, or
  without either call: the same error on the fold helper's ensures.
*/

// BEGIN SPEC
lemma AllLanesSum(v: seq<int>)
  requires |v| == WARP
  ensures forall t :: 0 <= t < WARP ==> WarpAllReduce(v)[t] == Sum(v)
// END SPEC
{
  var v16 := XorStep(v, 16);
  var v8 := XorStep(v16, 8);
  var v4 := XorStep(v8, 4);
  var v2 := XorStep(v4, 2);
  var f16 := Fold(v, 16);
  var f8 := Fold(f16, 8);
  var f4 := Fold(f8, 4);
  var f2 := Fold(f4, 2);
  var f1 := Fold(f2, 1);
  StepLanes(v, v, 16);
  StepLanes(v16, f16, 8);
  StepLanes(v8, f8, 4);
  StepLanes(v4, f4, 2);
  StepLanes(v2, f2, 1);
  FoldSum(v, 16);
  FoldSum(f16, 8);
  FoldSum(f8, 4);
  FoldSum(f4, 2);
  FoldSum(f2, 1);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A step doubles the lanes' total, so no total over the lanes is preserved. Track each lane
    instead: before the step at s, lane t holds f[t % (2 * s)] for some list f of 2 * s values
    (W3). At s = 16, f is v. After the step at 1, every lane holds the one value of a list
    whose Sum is Sum(v), because folding a list in half keeps its total (W2).
H2. Two Sum helpers first, M226's: over an append (W1) and over a pointwise sum (R2, empty
    body, no attribute). Then the fold as a ghost seq comprehension (R4) with its total (W2:
    pointwise helper, split step R3, append helper), and the per-lane step lemma, whose body is
    `reveal Partner();` (R5, W3). In AllLanesSum, chain five step calls and five fold-total
    calls on named lists (W4).
H3. The fold and the per-lane step lemma:
      ghost function Fold(a: seq<int>, k: int): seq<int>
        requires 0 <= k && |a| == 2 * k
      { seq(k, i requires 0 <= i < k => a[i] + a[i + k]) }

      lemma StepLanes(v: seq<int>, f: seq<int>, s: int)
        requires |v| == WARP && s in {1, 2, 4, 8, 16} && |f| == 2 * s
        requires forall t :: 0 <= t < WARP ==> v[t] == f[t % (2 * s)]
        ensures forall t :: 0 <= t < WARP ==> XorStep(v, s)[t] == Fold(f, s)[t % s]
    AllLanesSum starts with StepLanes(v, v, 16); then StepLanes(XorStep(v, 16), Fold(v, 16), 8).
*/
