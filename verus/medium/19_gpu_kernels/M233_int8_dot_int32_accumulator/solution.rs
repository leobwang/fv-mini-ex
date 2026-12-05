// M233 | int8 dot product never overflows int32 | 15-20 min | i8 -> i32 casts, by (nonlinear_arith) requires, two-sided accumulator bound, two-sequence drop_last unfolding, induction on a Seq::new row, exists with a Seq witness
// GOAL
//   Model: one output element of an int8 GEMM with an int32 accumulator (PTX
//   mma.sync ... .s32.s8.s8.s32, Triton tl.dot(a, b, out_dtype=tl.int32)): the n products of a
//   row a and a column b, each i8 * i8, summed one at a time in index order into an i32. The
//   operands are symmetric-quantized: sym(s) says every element of s is >= -127, so each value
//   lies in [-127, 127] (i8 alone allows -128). dot(a, b) = a[0] * b[0] + ... + a[n-1] * b[n-1]
//   over int, peeling off the last pair. Fixed instance: i8 operands, i32 accumulator,
//   n = a.len() <= 133144.
//   (1) dot_i8: return dot(a@, b@). Accumulate in an i32, as the hardware does (overflow checks
//   are on). The spec checks only the result, so this part is your discipline, not a check.
//   (2) lemma_bound_is_tight: 133144 is the largest safe n: some sym row of 133145 elements has a
//   dot with itself above i32::MAX = 2^31 - 1.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// MODELS: PTX ISA mma.sync.aligned.m16n8k32.row.col.s32.s8.s8.s32: d[i][j] = sum over k of a[i][k] * b[k][j] (+ c[i][j])
pub open spec fn dot(a: Seq<i8>, b: Seq<i8>) -> int
    decreases a.len(),
{
    if a.len() == 0 || b.len() == 0 {
        0
    } else {
        dot(a.drop_last(), b.drop_last()) + a.last() as int * b.last() as int
    }
}

// MODELS: symmetric int8 quantization: q = clamp(round(x / scale), -127, 127)
pub open spec fn sym(s: Seq<i8>) -> bool {
    forall|k: int| 0 <= k < s.len() ==> s[k] >= -127
}
// END SPEC

/* SKELETON · dot_i8
  M037's running total, over two sequences at once, with a product in every step. Why it fits:
  sym puts each operand in [-127, 127], so one product lies in [-P, P] for P = 127 * 127, and
  i steps keep acc in [-(i * P), i * P]; at the last step (i + 1) * P <= 133144 * P <= i32::MAX.
  1. acc: i32 starting at 0, and one loop: for i in 0..a.len().                             W2
  2. Invariants. Restate the four `requires` (loop isolation, M037). Then:
       acc == dot of the two length-i prefixes                    the running total           W2
       both sides of acc's bound, with P as a literal             acc is signed               R2
  3. In the body, unfold dot one step: one =~= per sequence.                                   R3
  4. Widen a[i] and b[i] to i32. BEFORE the multiply, prove the product bound with
     nonlinear_arith; its `requires` carry the operand bounds, since it sees nothing else (the
     lower bound comes from sym, not from the type).                                     R1 W1
  5. Multiply, add to acc. After the loop, the full-length prefixes are a@ and b@ (=~=).       W2
  Checkpoints. Without step 4: "possible arithmetic underflow/overflow" on the multiply and on
  the add. Without the lower side of the bound, or without the restated `a.len() <= 133144`:
  the same on the add only. Without the restated sym(a@): "requires not satisfied" on step 4's
  `requires`. Without either =~= of step 3: "invariant not satisfied at end of loop body" on
  the running total. Without either =~= of step 5: "postcondition not satisfied" on
  r == dot(a@, b@). Try a checkpoint on a copy of this file: `tools/check-file <copy>` verifies
  it as it stands.
*/
// BEGIN SPEC
// MODELS: Triton tl.dot(a, b, out_dtype=tl.int32): acc += a * b, int8 operands, int32 accumulator
fn dot_i8(a: &Vec<i8>, b: &Vec<i8>) -> (r: i32)
    requires
        a.len() == b.len(),
        a.len() <= 133144,
        sym(a@),
        sym(b@),
    ensures
        r == dot(a@, b@),
// END SPEC
{
    let mut acc: i32 = 0;
    for i in 0..a.len()
        invariant
            a.len() == b.len(),
            a.len() <= 133144,
            sym(a@),
            sym(b@),
            acc == dot(a@.subrange(0, i as int), b@.subrange(0, i as int)),
            -(i * 16129) <= acc <= i * 16129,
    {
        assert(a@.subrange(0, i + 1).drop_last() =~= a@.subrange(0, i as int));
        assert(b@.subrange(0, i + 1).drop_last() =~= b@.subrange(0, i as int));
        let x = a[i] as i32;
        let y = b[i] as i32;
        // WHY: the bound must be known before `x * y`, or its overflow goal fails; the
        // lower bound -127 comes from sym, which nonlinear_arith sees only through its requires.
        assert(-16129 <= x * y <= 16129) by (nonlinear_arith)
            requires
                -127 <= x <= 127,
                -127 <= y <= 127,
        ;
        let p = x * y;
        acc = acc + p;
    }
    assert(a@.subrange(0, a.len() as int) =~= a@);
    assert(b@.subrange(0, b.len() as int) =~= b@);
    acc
}

// The witness row: n copies of 127.
spec fn row127(n: nat) -> Seq<i8> {
    Seq::new(n, |k: int| 127i8)
}

proof fn lemma_dot_row127(n: nat)
    ensures
        dot(row127(n), row127(n)) == n * 16129,
    decreases n,
{
    if n > 0 {
        lemma_dot_row127((n - 1) as nat);
        assert(row127(n).drop_last() =~= row127((n - 1) as nat));
    }
}

/* SKELETON · lemma_bound_is_tight
  The witness is a row of 133145 copies of 127: sym holds, and its dot with itself is
  133145 * P > i32::MAX. dot unfolds one level at a time, so that value needs an induction.
  1. A spec fn of your own: the constant row of length n (Seq::new).                          R4
  2. A proof fn of your own, by induction on n: dot of that row with itself is n * P.
     The step needs two lines.                                                                R4
  3. Call it at the witness length. Its `ensures` mentions dot at the witness, which is the
     trigger term, so the exists is proved with no further line.                               R5
  Checkpoints. Without step 3: "postcondition not satisfied" on the exists. In step 2, without
  the recursive call or without the =~=: "postcondition not satisfied" on its own `ensures`.
*/
// BEGIN SPEC
proof fn lemma_bound_is_tight()
    ensures
        exists|a: Seq<i8>| a.len() == 133145 && sym(a) && #[trigger] dot(a, a) > i32::MAX,
// END SPEC
{
    // WHY: the call's ensures mentions dot(row127(133145), row127(133145)), the trigger term at
    // the witness, so no separate witness assert is needed.
    lemma_dot_row127(133145);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. dot_i8 is W1 (a product bounded before the multiply) merged with W2 (two rows, a signed
    total): one loop, both rows unfolded each step. The lemma is R4's induction on a constant
    row, then R5's call at the witness.
H2. P = 127 * 127 = 16129. Invariant: the four `requires`, acc == dot(a@.subrange(0, i as int),
    b@.subrange(0, i as int)), and -(i * 16129) <= acc <= i * 16129 (R2). Body: two =~= (R3),
    then `assert(-16129 <= x * y <= 16129) by (nonlinear_arith) requires …;` (R1) before
    `let p = x * y;`. Lemma: row(n) = Seq::new(n, |k: int| 127i8) and
    dot(row(n), row(n)) == n * 16129 by induction (R4); 133145 * 16129 > 2^31 - 1.
H3. let mut acc: i32 = 0;
    for i in 0..a.len()
        invariant a.len() == b.len(), a.len() <= 133144, sym(a@), sym(b@),
            acc == dot(a@.subrange(0, i as int), b@.subrange(0, i as int)),
            -(i * 16129) <= acc <= i * 16129,
    {
        assert(a@.subrange(0, i + 1).drop_last() =~= a@.subrange(0, i as int));
        assert(b@.subrange(0, i + 1).drop_last() =~= b@.subrange(0, i as int));
        let x = a[i] as i32;
        let y = b[i] as i32;
        assert(-16129 <= x * y <= 16129) by (nonlinear_arith)
            requires -127 <= x <= 127, -127 <= y <= 127;
        let p = x * y;
        acc = acc + p;
    }
    assert(a@.subrange(0, a.len() as int) =~= a@);
    assert(b@.subrange(0, b.len() as int) =~= b@);
    acc

    spec fn row127(n: nat) -> Seq<i8> { Seq::new(n, |k: int| 127i8) }
    proof fn lemma_dot_row127(n: nat) ensures dot(row127(n), row127(n)) == n * 16129 decreases n
    { if n > 0 { lemma_dot_row127((n - 1) as nat);
                 assert(row127(n).drop_last() =~= row127((n - 1) as nat)); } }
    lemma_bound_is_tight body: lemma_dot_row127(133145);
*/
