// H129 | Masked int8 K-loop for a 4x4 output tile | 1-1.5 h | frozen per-tile contract and frozen K-loop with an invariant slot, masked int8 reads (&& mask before a row-major index), by (nonlinear_arith) for asymmetric product bounds and index bounds, induction proof fns on an int counter, three-level loop invariants with an advanced / not-yet split of a 4x4 tile, clamped loop invariant for an overshooting step, milestones
// GOAL
//   Model: the K-loop of Triton's matmul tutorial (03-matrix-multiplication) for one output tile,
//   with int8 inputs and an int32 accumulator (tl.dot(a, b, acc, out_dtype=tl.int32)). Fixed
//   instance: tile BLOCK_M x BLOCK_N = 4 x 4, BLOCK_K = 32, k <= 131071. A is an m x k matrix and
//   B a k x n matrix, both row-major Vec<i8> with the full range [-128, 127]: A's element (r, j)
//   (row r, column j) is a[r * k + j], and B's element (j, c) is b[j * n + c]. Loads are masked
//   with fill 0, as tl.load(..., mask=..., other=0): ma(a, m, k, r, j) is A's element (r, j) when
//   the mask r < m && j < k holds, else 0, and mb(b, k, n, j, c) is B's element (j, c) when
//   j < k && c < n, else 0. (The tutorial wraps rows with % M and masks only K; here rows and
//   columns are masks too, the bounds-checked form.) dotp(a, b, m, n, k, r, c, j) is the dot of
//   row r and column c over the first j K-positions, ma(.., r, 0) * mb(.., 0, c) + ... +
//   ma(.., r, j-1) * mb(.., j-1, c) over int, and 0 for j <= 0. kclamp(x, k) is min(x, k). The
//   tile's top-left corner is output (r0, c0), and tile element (i, jn), 0 <= i, jn < 4, is
//   output (r0 + i, c0 + jn), kept at acc[i * 4 + jn].
//   (1) mac_tile: one trip of the K-loop at K-offset k0 < k: every tile element goes from its dot
//   over the first k0 positions to its dot over the first kclamp(k0 + 32, k). (Positions at or past
//   k are masked to 0, so the last, partial tile stops at k.) Every product and partial sum must
//   fit i32: |a product| <= 16384 = (-128)^2 and 16384 * 131071 <= 2^31 - 1.
//   (2) k_loop: the frozen K-loop (16 zeros, then mac_tile at k0 = 0, 32, 64, ... while k0 < k)
//   ends with every tile element equal to its full dot dotp(.., k); rows past m and columns past
//   n come out 0. Add only the loop invariant, in the gap between the `// END SPEC` line right
//   after `while k0 < k` and the `// BEGIN SPEC` line that follows it.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W4, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below with a hole has a SKELETON: the order in which those entries are used.
//   Three MILESTONEs (optional: change or delete) sit before mac_tile, which uses them.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// MODELS: Triton tutorial 03-matrix-multiplication: a = tl.load(a_ptrs, mask=offs_k[None, :] < K - k * BLOCK_SIZE_K, other=0.0), with the row mask offs_am[:, None] < M added
pub open spec fn ma(a: Seq<i8>, m: int, k: int, r: int, j: int) -> int {
    if r < m && j < k { a[r * k + j] as int } else { 0 }
}

// MODELS: Triton tutorial 03-matrix-multiplication: b = tl.load(b_ptrs, mask=offs_k[:, None] < K - k * BLOCK_SIZE_K, other=0.0), with the column mask offs_bn[None, :] < N added
pub open spec fn mb(b: Seq<i8>, k: int, n: int, j: int, c: int) -> int {
    if j < k && c < n { b[j * n + c] as int } else { 0 }
}

// MODELS: Triton tutorial 03-matrix-multiplication: accumulator = tl.dot(a, b, accumulator), summed over all K positions
pub open spec fn dotp(a: Seq<i8>, b: Seq<i8>, m: int, n: int, k: int, r: int, c: int, j: int) -> int
    decreases j,
{
    if j <= 0 {
        0
    } else {
        dotp(a, b, m, n, k, r, c, j - 1) + ma(a, m, k, r, j - 1) * mb(b, k, n, j - 1, c)
    }
}

// MODELS: Triton tutorial 03-matrix-multiplication: mask=offs_k < K - k * BLOCK_SIZE_K (K positions at or past K add nothing)
pub open spec fn kclamp(x: int, k: int) -> int {
    if x < k { x } else { k }
}
// END SPEC

// MILESTONE (optional: change or delete)
// Every partial dot over the first j <= k positions fits the product bounds times j.
proof fn lemma_dotp_bound(a: Seq<i8>, b: Seq<i8>, m: int, n: int, k: int, r: int, c: int, j: int)
    requires
        0 <= j <= k,
    ensures
        -16256 * j <= dotp(a, b, m, n, k, r, c, j) <= 16384 * j,
    decreases j,
{
    if j > 0 {
        lemma_dotp_bound(a, b, m, n, k, r, c, j - 1);
        let x = ma(a, m, k, r, j - 1);
        let y = mb(b, k, n, j - 1, c);
        assert(-16256 <= x * y <= 16384) by (nonlinear_arith)
            requires
                -128 <= x <= 127,
                -128 <= y <= 127,
        ;
    }
}

// MILESTONE (optional: change or delete)
// Past k every position is masked to 0, so the dot stops growing.
proof fn lemma_dotp_pad(a: Seq<i8>, b: Seq<i8>, m: int, n: int, k: int, r: int, c: int, j: int)
    requires
        0 <= k <= j,
    ensures
        dotp(a, b, m, n, k, r, c, j) == dotp(a, b, m, n, k, r, c, k),
    decreases j,
{
    if j > k {
        lemma_dotp_pad(a, b, m, n, k, r, c, j - 1);
    }
}

// MILESTONE (optional: change or delete)
// One K position for one output element: from the dot over j positions to the dot over j + 1,
// with masked reads, in i32.
fn mac_one(s: i32, a: &Vec<i8>, b: &Vec<i8>, m: usize, n: usize, k: usize, r: usize, c: usize, j: usize) -> (t: i32)
    requires
        a.len() == m * k,
        b.len() == k * n,
        k <= 131071,
        s == dotp(a@, b@, m as int, n as int, k as int, r as int, c as int, j as int),
    ensures
        t == dotp(a@, b@, m as int, n as int, k as int, r as int, c as int, j + 1),
{
    let x: i32 = if r < m && j < k {
        // WHY: r < m alone does not give r * k < m * k: the verifier does not multiply bounds.
        assert(r * k + j < m * k) by (nonlinear_arith) requires r < m, j < k;
        a[r * k + j] as i32
    } else {
        0
    };
    let y: i32 = if j < k && c < n {
        assert(j * n + c < k * n) by (nonlinear_arith) requires j < k, c < n;
        b[j * n + c] as i32
    } else {
        0
    };
    // WHY: the asymmetric range: the largest product is (-128) * (-128), the smallest -128 * 127.
    assert(-16256 <= x * y <= 16384) by (nonlinear_arith) requires -128 <= x <= 127, -128 <= y <= 127;
    let p = x * y;
    proof {
        if j < k {
            lemma_dotp_bound(a@, b@, m as int, n as int, k as int, r as int, c as int, j + 1);
        }
    }
    s + p
}

/* SKELETON · mac_tile
  Why it holds: each of the 16 elements takes 32 K-steps from k0; step j adds the product at
  position k0 + j, which is masked to 0 once k0 + j >= k. So 32 steps reach the dot at k0 + 32,
  and that equals the dot at kclamp(k0 + 32, k).
  1. MILESTONE lemma_dotp_bound: induction on j, the call at j - 1; then bound the j-th product
     with nonlinear_arith, whose `requires` give each factor's i8 range. The product range is
     not symmetric.                                                                   R2 R1 W1
  2. MILESTONE lemma_dotp_pad: induction on j down to k, the call at j - 1.                 R3
  3. MILESTONE mac_one: read the A and B elements as i32 under their masks, tested first; in
     each masked-on branch, bound the row-major index with nonlinear_arith before reading. Then
     bound the product before multiplying, and for the add, the bound lemma at the position the
     sum reaches (only where that position is at most k).                             R4 R1 W2
  4. mac_tile: loops over the tile rows i and the columns jn, and inside, 32 K-steps on a local
     copy s of the element (mac_one each step), stored back with acc.set.                   W3
       rows loop       the `requires` it needs, restated; acc.len() == 16; and the split: rows
                       before i are at the contract's end point, rows from i on still at k0  R5
       columns loop    the same, plus i < 4, with the split at (i, jn) in row-major order   W3
       K-steps loop    the restated `requires`, i < 4, jn < 4, and s is the element's dot
                       at k0 + j. acc is not modified here, so its facts survive the loop.  W3
  5. After the K-steps, s is at k0 + 32. When that is past k, lemma_dotp_pad at the position s
     reached moves it to k, the clamp. Then store s.                                        W4
  Checkpoints.
    In lemma_dotp_bound, without the recursive call or without the product assert:
      "postcondition not satisfied" on its ensures. In lemma_dotp_pad, without the recursive
      call: the same.
    In mac_one, without A's index assert: "possible arithmetic underflow/overflow" on
      `a[r * k + j] as i32`. Without the product assert: the same on `x * y`. Without the bound
      lemma call: the same on `s + p`. With the call made also where j >= k: "precondition not
      satisfied" at the call (its 0 <= j <= k).
    Without the pad call of step 5: "invariant not satisfied at end of loop body" on the
      columns loop's split.
    Without i < 4 in the columns loop: "precondition not satisfied" and "possible arithmetic
      underflow/overflow" on `let mut s = acc[i * 4 + jn];`, plus the note "not all errors may
      have been reported" at the `for jn` header (a note, not an error).
    Without s's invariant in the K-steps loop: "precondition not satisfied" at the mac_one call,
      and "invariant not satisfied at end of loop body" on the columns loop's split.
    The columns loop's split written `ii < i` only (no case for the current row): "invariant
      not satisfied at end of loop body" on the rows loop's split and on the columns loop's.
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
// MODELS: Triton tutorial 03-matrix-multiplication: one trip of the K-loop, the two masked loads, then accumulator = tl.dot(a, b, accumulator)
fn mac_tile(acc: &mut Vec<i32>, a: &Vec<i8>, b: &Vec<i8>, m: usize, n: usize, k: usize, r0: usize, c0: usize, k0: usize)
    requires
        old(acc).len() == 16,
        a.len() == m * k,
        b.len() == k * n,
        k <= 131071,
        k0 < k,
        r0 + 4 <= usize::MAX,
        c0 + 4 <= usize::MAX,
        forall|i: int, jn: int| 0 <= i < 4 && 0 <= jn < 4 ==>
            #[trigger] old(acc)[i * 4 + jn] == dotp(a@, b@, m as int, n as int, k as int, r0 + i, c0 + jn, k0 as int),
    ensures
        final(acc).len() == 16,
        forall|i: int, jn: int| 0 <= i < 4 && 0 <= jn < 4 ==>
            #[trigger] final(acc)[i * 4 + jn] == dotp(a@, b@, m as int, n as int, k as int, r0 + i, c0 + jn, kclamp(k0 + 32, k as int)),
// END SPEC
{
    for i in 0..4usize
        invariant
            a.len() == m * k,
            b.len() == k * n,
            k <= 131071,
            k0 < k,
            r0 + 4 <= usize::MAX,
            c0 + 4 <= usize::MAX,
            acc.len() == 16,
            forall|ii: int, jj: int| 0 <= ii < 4 && 0 <= jj < 4 ==>
                #[trigger] acc[ii * 4 + jj] == dotp(a@, b@, m as int, n as int, k as int, r0 + ii, c0 + jj,
                    if ii < i { kclamp(k0 + 32, k as int) } else { k0 as int }),
    {
        for jn in 0..4usize
            invariant
                a.len() == m * k,
                b.len() == k * n,
                k <= 131071,
                k0 < k,
                r0 + 4 <= usize::MAX,
                c0 + 4 <= usize::MAX,
                i < 4,
                acc.len() == 16,
                forall|ii: int, jj: int| 0 <= ii < 4 && 0 <= jj < 4 ==>
                    #[trigger] acc[ii * 4 + jj] == dotp(a@, b@, m as int, n as int, k as int, r0 + ii, c0 + jj,
                        if ii < i || (ii == i && jj < jn) { kclamp(k0 + 32, k as int) } else { k0 as int }),
        {
            let mut s = acc[i * 4 + jn];
            for j in 0..32usize
                invariant
                    a.len() == m * k,
                    b.len() == k * n,
                    k <= 131071,
                    k0 < k,
                    r0 + 4 <= usize::MAX,
                    c0 + 4 <= usize::MAX,
                    i < 4,
                    jn < 4,
                    s == dotp(a@, b@, m as int, n as int, k as int, r0 + i, c0 + jn, k0 + j),
            {
                s = mac_one(s, a, b, m, n, k, r0 + i, c0 + jn, k0 + j);
            }
            proof {
                if k0 + 32 > k {
                    lemma_dotp_pad(a@, b@, m as int, n as int, k as int, r0 + i, c0 + jn, k0 + 32);
                }
            }
            acc.set(i * 4 + jn, s);
        }
    }
}

/* SKELETON · k_loop
  The body is frozen: write one invariant list, starting with the keyword `invariant`, in the
  gap between the `// END SPEC` line under `while k0 < k` and the next `// BEGIN SPEC` line
  (not on the line right after `while`: that is still inside the spec region, and ./check
  reports "spec region ... was modified"). mac_tile's contract is all the loop knows about acc
  after a trip.
  1. The `requires` mac_tile needs, restated, and acc.len() == 16.
  2. Where the tile has got to, as a forall over (i, jn) like the ensures, with #[trigger] on
     the acc term. On every trip mac_tile needs each element at its dot over the first k0
     positions; the last trip can leave k0 past k, and then the ensures needs the dot at k.
     One position expression covers both, and the spec already has it.                      R6
  Checkpoints. With the plain dot at k0 instead of the clamp: "invariant not satisfied at end of
  loop body" on that line, and "postcondition not satisfied" on the ensures forall. Without
  k <= 131071: "precondition not satisfied" at the mac_tile call and "possible arithmetic
  underflow/overflow" on `k0 = k0 + 32;`. Without acc.len() == 16: "precondition not
  satisfied" at the mac_tile call and "postcondition not satisfied" on out.len() == 16.
  Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies it as it stands.
*/
// BEGIN SPEC
// MODELS: Triton tutorial 03-matrix-multiplication: accumulator = tl.zeros(..., dtype=tl.int32); for k in range(0, tl.cdiv(K, BLOCK_SIZE_K)): ...
fn k_loop(a: &Vec<i8>, b: &Vec<i8>, m: usize, n: usize, k: usize, r0: usize, c0: usize) -> (out: Vec<i32>)
    requires
        a.len() == m * k,
        b.len() == k * n,
        k <= 131071,
        r0 + 4 <= usize::MAX,
        c0 + 4 <= usize::MAX,
    ensures
        out.len() == 16,
        forall|i: int, jn: int| 0 <= i < 4 && 0 <= jn < 4 ==>
            #[trigger] out[i * 4 + jn] == dotp(a@, b@, m as int, n as int, k as int, r0 + i, c0 + jn, k as int),
{
    let mut acc: Vec<i32> = vec![0i32; 16];
    let mut k0: usize = 0;
    while k0 < k
// END SPEC
        invariant
            a.len() == m * k,
            b.len() == k * n,
            k <= 131071,
            r0 + 4 <= usize::MAX,
            c0 + 4 <= usize::MAX,
            acc.len() == 16,
            forall|i: int, jn: int| 0 <= i < 4 && 0 <= jn < 4 ==>
                #[trigger] acc[i * 4 + jn] == dotp(a@, b@, m as int, n as int, k as int, r0 + i, c0 + jn, kclamp(k0 as int, k as int)),
// BEGIN SPEC
        decreases k + 32 - k0,
    {
        mac_tile(&mut acc, a, b, m, n, k, r0, c0, k0);
        k0 = k0 + 32;
    }
    acc
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Build bottom-up: the two lemmas are W1's bound and R3's pad on the exercise's dotp; mac_one
    is W2 with R4's 2D masked reads; mac_tile is W3's tile walk with W4's pad after the inner
    loop; k_loop's invariant is R6's clamp.
H2. Bound: -16256 * j <= dotp(.., j) <= 16384 * j for 0 <= j <= k (16384 = (-128)^2,
    -16256 = -128 * 127). mac_one: x = masked A element, y = masked B element (index bound
    `r * k + j < m * k` under the mask), product bound, then lemma_dotp_bound at j + 1 when
    j < k. mac_tile split: element (ii, jj) is at kclamp(k0 + 32, k) if it comes before the
    current one in row-major order, else at k0; the K-steps loop keeps s at k0 + j. k_loop:
    every element at kclamp(k0, k).
H3. lemma_dotp_bound: if j > 0 { lemma_dotp_bound(.., j - 1); let x = ma(..); let y = mb(..);
        assert(-16256 <= x * y <= 16384) by (nonlinear_arith) requires -128 <= x <= 127, -128 <= y <= 127; }
    lemma_dotp_pad: if j > k { lemma_dotp_pad(.., j - 1); }
    mac_one:
        let x: i32 = if r < m && j < k {
            assert(r * k + j < m * k) by (nonlinear_arith) requires r < m, j < k;
            a[r * k + j] as i32 } else { 0 };
        let y: i32 = if j < k && c < n {
            assert(j * n + c < k * n) by (nonlinear_arith) requires j < k, c < n;
            b[j * n + c] as i32 } else { 0 };
        assert(-16256 <= x * y <= 16384) by (nonlinear_arith) requires -128 <= x <= 127, -128 <= y <= 127;
        let p = x * y;
        proof { if j < k { lemma_dotp_bound(a@, b@, m as int, n as int, k as int, r as int, c as int, j + 1); } }
        s + p
    mac_tile: for i in 0..4usize, for jn in 0..4usize, for j in 0..32usize, each restating
        a.len() == m * k, b.len() == k * n, k <= 131071, k0 < k, r0 + 4 <= usize::MAX,
        c0 + 4 <= usize::MAX (columns: also i < 4; K-steps: also i < 4, jn < 4);
      rows:    acc.len() == 16, forall|ii: int, jj: int| 0 <= ii < 4 && 0 <= jj < 4 ==>
                   #[trigger] acc[ii * 4 + jj] == dotp(a@, b@, m as int, n as int, k as int, r0 + ii, c0 + jj,
                       if ii < i { kclamp(k0 + 32, k as int) } else { k0 as int }),
      columns: the same with `if ii < i || (ii == i && jj < jn)`,
      K-steps: s == dotp(a@, b@, m as int, n as int, k as int, r0 + i, c0 + jn, k0 + j),
      body:    let mut s = acc[i * 4 + jn]; (K-steps: s = mac_one(s, a, b, m, n, k, r0 + i, c0 + jn, k0 + j);)
               proof { if k0 + 32 > k { lemma_dotp_pad(a@, b@, m as int, n as int, k as int, r0 + i, c0 + jn, k0 + 32); } }
               acc.set(i * 4 + jn, s);
    k_loop: invariant a.len() == m * k, b.len() == k * n, k <= 131071, r0 + 4 <= usize::MAX,
        c0 + 4 <= usize::MAX, acc.len() == 16,
        forall|i: int, jn: int| 0 <= i < 4 && 0 <= jn < 4 ==>
            #[trigger] acc[i * 4 + jn] == dotp(a@, b@, m as int, n as int, k as int, r0 + i, c0 + jn, kclamp(k0 as int, k as int)),
*/
