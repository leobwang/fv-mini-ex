// M203 | Group-wise absmax int8 quantization | 20 min | recursive max spec over a group, induction lemma for an upper bound, ceiling by a literal divisor, nested loops with index 32 * g + j, inner loop restating the outer body's facts
// GOAL
//   Group-wise int8 quantization (llama.cpp's Q8_0 format; the 4-bit weight quantizers GPTQ and
//   AWQ also use per-group scales, with larger groups) cuts a tensor x into groups of 32 values
//   and gives each group its own scale, so one large value coarsens only its own group. Group g
//   is x[32 * g], ..., x[32 * g + 31]. absmax(x, 32 * g, 32) is the largest |x[i]| in group g (0
//   for an all-zero group), and the group's scale is scale(m) = ⌈m / 127⌉, written
//   (m + 126) / 127, or 1 when m == 0: the smallest integer step >= 1 whose 127 multiples reach m,
//   so no value of the group is clipped. Each x[i] is stored as an int8 q[i] that satisfies
//   quantizes(x[i], sg, q[i]) for its group's scale sg = s[i / 32]: -127 <= q[i] <= 127 and
//   -sg <= 2 * (x[i] - q[i] * sg) <= sg (round to nearest; a tie may go either way). It is read
//   back as q[i] * sg. x, s and q are integers (fixed point); Q8_0 itself stores the scale m / 127
//   as a 16-bit float.
//   Given (frozen, body included and proved; read them, you do not change them):
//     quantize_in_range(x, s): M197's rounding for one value inside -127 * s <= x <= 127 * s, with
//       M197's scale bound raised from 2^15 to 0x4_0000 = 2^18 (the largest scale here is
//       ⌈2^24 / 127⌉ = 132105).
//     group_absmax(x, g): returns absmax(x, 32 * g, 32), which is at most 2^24 (a running-max
//       loop, R1).
//   1. lemma_absmax_bound(x, lo, n, i): every value of a stretch is at most its absmax,
//      abs(x[i]) <= absmax(x, lo, n) for lo <= i < lo + n.
//   2. quantize_groups(x, ng), for x.len() == 32 * ng, returns (q, s): s[g] is group g's scale
//      for every g < ng, q has one entry per x entry, and every q[i] quantizes x[i] with s[i / 32].
//   Model: one weight tensor of ng groups, one thread. Every |x[i]| <= 2^24, so every exec value
//   fits in i32.
//
// GUIDE
//   Entries R1–R4 and worked combinations W1, W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two items below with a hole each have a SKELETON: the order in which those entries are
//   used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

// BEGIN SPEC
spec fn abs(v: int) -> int {
    if v < 0 { -v } else { v }
}

spec fn absmax(x: Seq<i32>, lo: int, n: nat) -> int
    decreases n,
{
    if n == 0 {
        0
    } else {
        let m = absmax(x, lo, (n - 1) as nat);
        let a = abs(x[lo + n - 1] as int);
        if a > m { a } else { m }
    }
}

spec fn scale(m: int) -> int {
    if m == 0 { 1 } else { (m + 126) / 127 }
}

spec fn quantizes(x: int, s: int, q: int) -> bool {
    &&& -127 <= q && q <= 127
    &&& -s <= 2 * (x - q * s) && 2 * (x - q * s) <= s
}
// END SPEC

// Given: round x / s to the nearest integer, for x inside the range the scale covers. Its proof
// is M197's (R1, R3, R4 and R6 there); quantize_groups calls it once per value.
// BEGIN SPEC
fn quantize_in_range(x: i32, s: i32) -> (q: i8)
    requires
        1 <= s,
        s <= 0x4_0000,
        -127 * s <= x,
        x <= 127 * s,
    ensures
        quantizes(x as int, s as int, q as int),
{
    let a: i32 = if x < 0 { -x } else { x };
    let m: i32 = (a + s / 2) / s;
    proof {
        lemma_fundamental_div_mod((a + s / 2) as int, s as int);
    }
    assert(m <= 127) by (nonlinear_arith)
        requires s * m <= a + s / 2, s >= 1, s / 2 < s, a <= 127 * s;
    if x < 0 {
        assert((-m) * s == -(m * s)) by (nonlinear_arith);
        (-m) as i8
    } else {
        m as i8
    }
}
// END SPEC

// Given: the largest |x[i]| of group g, by a running-max loop (R1). Its loop restates the two
// `requires` (loop isolation); quantize_groups calls it once per group.
// BEGIN SPEC
fn group_absmax(x: &Vec<i32>, g: usize) -> (m: i32)
    requires
        32 * g + 32 <= x.len(),
        forall|i: int| 0 <= i < x.len() ==> -0x100_0000 <= x[i] && x[i] <= 0x100_0000,
    ensures
        m <= 0x100_0000,
        m == absmax(x@, 32 * g, 32),
{
    let mut m: i32 = 0;
    for j in 0..32
        invariant
            32 * g + 32 <= x.len(),
            forall|i: int| 0 <= i < x.len() ==> -0x100_0000 <= x[i] && x[i] <= 0x100_0000,
            m <= 0x100_0000,
            m == absmax(x@, 32 * g, j as nat),
    {
        let v = x[32 * g + j];
        let a = if v < 0 { -v } else { v };
        if a > m {
            m = a;
        }
    }
    m
}
// END SPEC

/* SKELETON · lemma_absmax_bound
  1. Between `// END SPEC` and the body, write the termination measure `decreases n`: the
     recursive call in step 2 needs it.                                                       R2
  2. Body: absmax(x, lo, n) unfolds one level by itself. If i is the last index of the stretch,
     that unfolding is the postcondition. Otherwise the recursive call on n - 1 gives it for the
     shorter stretch: call it only when i < lo + n - 1, the case where its `requires` holds.   R2
  Checkpoints. Without the recursive call: "postcondition not satisfied" on the ensures. With
  the call but without the `if` guard: "precondition not satisfied" on the call, tree
  ✘ tmp%% < tmp%% (the range test lo <= i < lo + (n - 1)). Without `decreases n`: "recursive
  function must have a decreases clause" on the lemma's name.
*/
// BEGIN SPEC
proof fn lemma_absmax_bound(x: Seq<i32>, lo: int, n: nat, i: int)
    requires
        lo <= i < lo + n,
    ensures
        abs(x[i] as int) <= absmax(x, lo, n),
// END SPEC
    decreases n,
{
    // WHY: absmax is recursive, so "every value is at most the max" needs induction on n; for
    // the last value the one-level unfolding already says it, and the call's requires is false.
    if i < lo + n - 1 {
        lemma_absmax_bound(x, lo, (n - 1) as nat, i);
    }
}

/* SKELETON · quantize_groups
  1. q: Vec<i8> and s: Vec<i32> start empty; an outer loop for g in 0..ng; return (q, s).      W2
  2. Outer invariants:                                                                         W2
       x.len() == 32 * ng and the bound on every x entry    restated: group_absmax needs them
       s.len() == g, q.len() == 32 * g                       where the next pushes land
       every scale pushed so far is right                    (the third postcondition, ng → g)
       every value quantized so far is right                 (the fourth, x.len() → 32 * g)
  3. Outer body: m = group_absmax(x, g); sg = the exec form of scale(m) (m <= 2^24 keeps
     m + 126 in i32; with the literal divisor 127, 127 * sg >= m is known by itself); push sg
     onto s BEFORE the inner loop, so that s[i / 32] already exists for the group's values.    R3
  4. Inner loop for j in 0..32. It forgets the outer body's facts about sg (R4); restate:
       x.len() == 32 * ng and g < ng      the read x[32 * g + j] is in range
       bounds on sg                       quantize_in_range's `requires` on s
       that sg covers this group          work out the formula: which fact, together with the
                                          lemma at 32 * g + j, gives -127 * sg <= x[i] <= 127 * sg?
       where sg sits in s                 so that s[i / 32] is sg for the new value
       q.len() == 32 * g + j and every value quantized so far (bound 32 * g + j)
     s.len() needs no restating: the inner loop does not change s, so after it s.len() == g + 1
     is known again.                                                                           R4
  5. Inner body: lemma_absmax_bound at (x@, 32 * g, 32, 32 * g + j), then
     quantize_in_range(x[32 * g + j], sg), pushed onto q. (32 * g + j) / 32 == g is known by
     itself (literal divisor).                                                             W1, R3
  Checkpoints. Without the lemma call: "precondition not satisfied" on the quantize_in_range
  call, tree ✘ (0 - 127) * sg <= tmp% and ✘ tmp% <= 127 * sg. Without the "covers" invariant:
  the same. Without the bounds on sg: the same message, ✘ sg <= 262144. Without "where sg sits in
  s": "invariant not satisfied at end of loop body" on the inner "every value so far". Without
  g < ng: "precondition not satisfied" on the quantize_in_range line (the read x[32 * g + j]).
  With s.push(sg) after the inner loop instead of before it: "invariant not satisfied before
  loop" on "where sg sits in s".
*/
// BEGIN SPEC
fn quantize_groups(x: &Vec<i32>, ng: usize) -> (r: (Vec<i8>, Vec<i32>))
    requires
        x.len() == 32 * ng,
        forall|i: int| 0 <= i < x.len() ==> -0x100_0000 <= x[i] && x[i] <= 0x100_0000,
    ensures
        r.1.len() == ng,
        r.0.len() == x.len(),
        forall|g: int| 0 <= g < ng ==> r.1[g] == scale(absmax(x@, 32 * g, 32)),
        forall|i: int| 0 <= i < x.len() ==> quantizes(x[i] as int, r.1[i / 32] as int, r.0[i] as int),
// END SPEC
{
    let mut q: Vec<i8> = Vec::new();
    let mut s: Vec<i32> = Vec::new();
    for g in 0..ng
        invariant
            x.len() == 32 * ng,
            forall|i: int| 0 <= i < x.len() ==> -0x100_0000 <= x[i] && x[i] <= 0x100_0000,
            s.len() == g,
            q.len() == 32 * g,
            forall|h: int| 0 <= h < g ==> s[h] == scale(absmax(x@, 32 * h, 32)),
            forall|i: int| 0 <= i < 32 * g ==> quantizes(x[i] as int, s[i / 32] as int, q[i] as int),
    {
        let m = group_absmax(x, g);
        let sg: i32 = if m == 0 { 1 } else { (m + 126) / 127 };
        // WHY: push before the inner loop, so s[i / 32] already names this group's scale.
        s.push(sg);
        for j in 0..32
            invariant
                x.len() == 32 * ng,
                g < ng,
                // WHY: the inner loop forgets the outer body's facts about sg; restate them.
                1 <= sg && sg <= 0x4_0000,
                sg == scale(absmax(x@, 32 * g, 32)),
                s[g as int] == sg,
                q.len() == 32 * g + j,
                forall|i: int| 0 <= i < 32 * g + j ==> quantizes(x[i] as int, s[i / 32] as int, q[i] as int),
        {
            proof {
                lemma_absmax_bound(x@, 32 * g as int, 32, 32 * g + j);
            }
            let r = quantize_in_range(x[32 * g + j], sg);
            q.push(r);
        }
    }
    (q, s)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. lemma_absmax_bound is R2 with abs(x[i] as int) in place of the reading. quantize_groups is
    W2: push the group's scale, then an inner loop over the group's 32 values. Before each call
    to quantize_in_range, the lemma at that value puts it below the group's absmax, and 127 * sg
    covers that (R3).
H2. The lemma: `decreases n`, and a body that recurses on n - 1 only when i < lo + n - 1. The
    exec scale is `if m == 0 { 1 } else { (m + 126) / 127 }`. The inner loop restates, about sg:
    its bounds (1 <= sg <= 0x4_0000), that it is this group's scale, and that s[g] holds it (R4).
H3. lemma_absmax_bound: decreases n, then
        if i < lo + n - 1 { lemma_absmax_bound(x, lo, (n - 1) as nat, i); }
    quantize_groups, inner loop:
        invariant x.len() == 32 * ng, g < ng, 1 <= sg && sg <= 0x4_0000,
            sg == scale(absmax(x@, 32 * g, 32)), s[g as int] == sg, q.len() == 32 * g + j,
            forall|i: int| 0 <= i < 32 * g + j ==> quantizes(x[i] as int, s[i / 32] as int, q[i] as int),
        body: proof { lemma_absmax_bound(x@, 32 * g, 32, 32 * g + j); }
            let r = quantize_in_range(x[32 * g + j], sg); q.push(r);
*/
