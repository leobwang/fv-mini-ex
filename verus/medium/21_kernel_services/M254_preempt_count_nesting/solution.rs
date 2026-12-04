// M254 | preempt_count across nested interrupts | 15-20 min | u32 bit fields, by (bit_vector) with requires, a field bound rules out carry and overflow, mask test with <==>, recursive spec over Seq<bool>, #[trigger] term at i + 1, invariant carrying fields across calls
// GOAL
//   Linux counts how deeply a CPU is nested in non-preemptible contexts in one word,
//   preempt_count. Model (single CPU; Linux's layout as a named subset): p is a u32 with the
//   frozen fields preempt(p) = bits 0-7, softirq(p) = bits 8-15, hardirq(p) = bits 16-19 and
//   nmi(p) = bits 20-23, and upper(p) = bits 24-31 (x86 keeps PREEMPT_NEED_RESCHED in bit 31).
//   same_except_hardirq(a, b) says a and b agree on preempt, softirq, nmi and upper.
//   HARDIRQ_OFFSET = 1 << 16 is one hardirq level. irq_enter(p) (the count update of Linux's
//   __irq_enter, preempt_count_add(HARDIRQ_OFFSET)) requires hardirq(p) < 15 and returns p one
//   level deeper with the rest unchanged; irq_exit(p) requires hardirq(p) >= 1 and undoes it.
//   in_interrupt(p) returns Linux's test (p & IRQ_MASK) != 0, where IRQ_MASK = SOFTIRQ_MASK |
//   HARDIRQ_MASK | NMI_MASK = 0x00ff_ff00 (bits 8-23), and proves that it is true iff softirq,
//   hardirq or nmi is nonzero. run(p, ops) applies a sequence of nested interrupts, ops[k]
//   true = enter and false = exit; balance(s) is the number of trues minus the number of
//   falses in s. run requires the depth hardirq(p) + balance to stay in [0, 15]
//   after every prefix of ops, and returns hardirq(p) + balance(ops) in the HARDIRQ field with
//   the rest of p unchanged. Only the count is modeled (no accounting, no softirq run on exit).
//   Linux relies on hardirqs nesting at most 15 deep (HARDIRQ_BITS = 4); a 16th level would
//   carry into the NMI field, and here the requires rule that out. Exec arithmetic must not
//   overflow u32.
//
// GUIDE
//   Entries R1–R5 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · irq_enter
  1. Show that p + HARDIRQ_OFFSET fits in u32 before computing it: one bit-vector assert of a
     bound on p, with the depth bound hardirq(p) < 15 as its `requires`.                        R1
  2. let r = p + HARDIRQ_OFFSET;
  3. One bit-vector assert whose fact is both postconditions. Its `requires` says what r is and
     restates the depth bound: at hardirq(p) == 15 the add would carry into the NMI field.      R2
  4. Return r.
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`). Without step 1: "possible
  arithmetic underflow/overflow" on `p + HARDIRQ_OFFSET`. With step 1 but no `requires`:
  "bitvector assertion not satisfied". Without step 3: "postcondition not satisfied" on both
  clauses. With step 3 but without the depth bound in its `requires`: "bitvector assertion not
  satisfied". With `p | HARDIRQ_OFFSET` for the add: "requires not satisfied" on step 3's
  `r == p + HARDIRQ_OFFSET`; with that `requires` also changed to `r == p | HARDIRQ_OFFSET`:
  "bitvector assertion not satisfied".
*/
// BEGIN SPEC
pub const HARDIRQ_OFFSET: u32 = 0x1_0000;  // 1 << 16: one hardirq nesting level

pub open spec fn preempt(p: u32) -> u32 {
    p & 0xff
}

pub open spec fn softirq(p: u32) -> u32 {
    (p >> 8) & 0xff
}

pub open spec fn hardirq(p: u32) -> u32 {
    (p >> 16) & 0xf
}

pub open spec fn nmi(p: u32) -> u32 {
    (p >> 20) & 0xf
}

pub open spec fn upper(p: u32) -> u32 {
    p >> 24
}

pub open spec fn same_except_hardirq(a: u32, b: u32) -> bool {
    preempt(a) == preempt(b) && softirq(a) == softirq(b) && nmi(a) == nmi(b) && upper(a) == upper(b)
}

fn irq_enter(p: u32) -> (r: u32)
    requires
        hardirq(p) < 15,
    ensures
        hardirq(r) == hardirq(p) + 1,
        same_except_hardirq(r, p),
// END SPEC
{
    // WHY: the ordinary solver cannot get p + 2^16 < 2^32 from hardirq(p) < 15 (it does not know >>
    // or &); the bit-vector solver can, but sees only its own `requires`.
    assert(p < 0xffff_0000) by (bit_vector) requires hardirq(p) < 15;
    let r = p + HARDIRQ_OFFSET;
    // WHY: the depth bound is what stops a carry out of HARDIRQ into NMI.
    assert(hardirq(r) == hardirq(p) + 1 && same_except_hardirq(r, p)) by (bit_vector)
        requires r == p + HARDIRQ_OFFSET, hardirq(p) < 15;
    r
}

/* SKELETON · irq_exit
  1. Show that p - HARDIRQ_OFFSET does not go below 0: one bit-vector assert of a bound on p,
     with hardirq(p) >= 1 as its `requires`.                                                    R1
  2. let r = p - HARDIRQ_OFFSET;
  3. One bit-vector assert whose fact is both postconditions, as in irq_enter. The `requires`
     must say hardirq(p) >= 1: knowing only p >= HARDIRQ_OFFSET is not enough, because with
     hardirq(p) == 0 and a higher bit set the subtraction borrows from the NMI field.           R2
  4. Return r.
  Checkpoints. Without step 1: "possible arithmetic underflow/overflow" on `p - HARDIRQ_OFFSET`.
  Without step 3: "postcondition not satisfied" on both clauses. With step 3 but `p >=
  HARDIRQ_OFFSET` instead of hardirq(p) >= 1 in its `requires`: "bitvector assertion not
  satisfied".
*/
// BEGIN SPEC
fn irq_exit(p: u32) -> (r: u32)
    requires
        hardirq(p) >= 1,
    ensures
        hardirq(r) == hardirq(p) - 1,
        same_except_hardirq(r, p),
// END SPEC
{
    assert(p >= 0x1_0000) by (bit_vector) requires hardirq(p) >= 1;
    let r = p - HARDIRQ_OFFSET;
    // WHY: hardirq(p) >= 1, not p >= HARDIRQ_OFFSET: with an empty HARDIRQ field the subtraction
    // would borrow from NMI.
    assert(hardirq(r) == hardirq(p) - 1 && same_except_hardirq(r, p)) by (bit_vector)
        requires r == p - HARDIRQ_OFFSET, hardirq(p) >= 1;
    r
}

/* SKELETON · in_interrupt
  1. let m = p & IRQ_MASK; (the first ensures pins r to Linux's mask test).                    R3
  2. One bit-vector assert: m != 0 exactly when one of the three fields is nonzero. Its
     `requires` says what m is.                                                                 R3
  3. Return m != 0.
  Checkpoints. Without step 2: "postcondition not satisfied" on the <==>. Without the
  `requires`: "bitvector assertion not satisfied". With a claim that leaves out a field:
  "bitvector assertion not satisfied" and "postcondition not satisfied" on the <==>. With the
  field spec fns copied into exec code instead of the mask test: "postcondition not satisfied"
  on `r == ((p & IRQ_MASK) != 0)`.
*/
// BEGIN SPEC
pub const IRQ_MASK: u32 = 0x00ff_ff00;  // SOFTIRQ_MASK | HARDIRQ_MASK | NMI_MASK: bits 8-23

fn in_interrupt(p: u32) -> (r: bool)
    ensures
        r == ((p & IRQ_MASK) != 0),
        r <==> softirq(p) != 0 || hardirq(p) != 0 || nmi(p) != 0,
// END SPEC
{
    let m = p & IRQ_MASK;
    // WHY: the ordinary solver cannot relate p & IRQ_MASK to the three field terms; the
    // bit-vector solver can, given what m is.
    assert(m != 0 <==> softirq(p) != 0 || hardirq(p) != 0 || nmi(p) != 0) by (bit_vector)
        requires m == p & IRQ_MASK;
    m != 0
}

/* SKELETON · run
  1. let mut cur = p; then one loop: for i in 0..ops.len().
  2. Invariants. Inside the loop the `requires` is not known, so restate it:
       the depth bound of `requires`, copied verbatim (with its #[trigger])                   W1
       the HARDIRQ depth of cur is p's plus the balance of the ops run so far                 W1
       same_except_hardirq(cur, p)       the other fields have not moved
  3. In the body, before the call: unfold balance by one op (R4), then mention balance of the
     prefix of length i + 1 in an assert, so the restated bound fires at i + 1 (R5). Together
     they give irq_enter's or irq_exit's `requires` for cur.                                R4 R5 W1
  4. if ops[i] { cur = irq_enter(cur); } else { cur = irq_exit(cur); }
  5. After the loop: assert(ops@.subrange(0, ops.len() as int) =~= ops@); then return cur.     W1
  Checkpoints. Without the R4 step, or without the R5 step: "precondition not satisfied" on
  both calls. Without the restated bound: "assertion failed" on the R5 assert. Without the
  same_except_hardirq invariant: "postcondition not satisfied" on `same_except_hardirq(r, p)`.
  Without step 5: "postcondition not satisfied" on the hardirq clause.
*/
// BEGIN SPEC
pub open spec fn balance(s: Seq<bool>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { balance(s.drop_last()) + if s.last() { 1int } else { -1int } }
}

fn run(p: u32, ops: &Vec<bool>) -> (r: u32)
    requires
        forall|j: int| 0 <= j <= ops.len() ==> 0 <= hardirq(p) + #[trigger] balance(ops@.subrange(0, j)) <= 15,
    ensures
        hardirq(r) == hardirq(p) + balance(ops@),
        same_except_hardirq(r, p),
// END SPEC
{
    let mut cur = p;
    for i in 0..ops.len()
        invariant
            forall|j: int| 0 <= j <= ops.len() ==> 0 <= hardirq(p) + #[trigger] balance(ops@.subrange(0, j)) <= 15,
            hardirq(cur) == hardirq(p) + balance(ops@.subrange(0, i as int)),
            same_except_hardirq(cur, p),
    {
        assert(ops@.subrange(0, i + 1).drop_last() =~= ops@.subrange(0, i as int));
        // WHY: the restated bound fires only where balance(ops@.subrange(0, j)) appears; this
        // assert puts the term for j = i + 1 in play, which gives the callee's `requires`.
        assert(0 <= hardirq(p) + balance(ops@.subrange(0, i + 1)) <= 15);
        if ops[i] {
            cur = irq_enter(cur);
        } else {
            cur = irq_exit(cur);
        }
    }
    assert(ops@.subrange(0, ops.len() as int) =~= ops@);
    cur
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The ordinary solver treats >>, & and | as unknown functions: it matches two bit expressions
    only when they are the same expression. A fact that relates different ones (a bound on p,
    the fields of p + HARDIRQ_OFFSET, p & IRQ_MASK against the fields) comes from a
    `by (bit_vector)` assert whose `requires` restates what it needs (R1, R2, R3). run is W1's
    replay loop with irq_enter/irq_exit calls in place of c + 1 and c - 1.
H2. irq_enter: assert p < 0xffff_0000 from the depth bound (R1), add HARDIRQ_OFFSET, then one
    assert of both postconditions with requires r == p + HARDIRQ_OFFSET, hardirq(p) < 15 (R2).
    irq_exit mirrors it: assert p >= HARDIRQ_OFFSET from hardirq(p) >= 1 (R1); the field assert
    still requires r == p - HARDIRQ_OFFSET, hardirq(p) >= 1, not p >= HARDIRQ_OFFSET (R2).
    in_interrupt: assert the <==> with requires m == p & IRQ_MASK (R3).
    run: restate the `requires`, keep the HARDIRQ depth and same_except_hardirq(cur, p) in the
    invariant, and in the body unfold balance (R4) and mention it at i + 1 (R5).
H3. invariant
        forall|j: int| 0 <= j <= ops.len() ==> 0 <= hardirq(p) + #[trigger] balance(ops@.subrange(0, j)) <= 15,
        hardirq(cur) == hardirq(p) + balance(ops@.subrange(0, i as int)),
        same_except_hardirq(cur, p),
    body: assert(ops@.subrange(0, i + 1).drop_last() =~= ops@.subrange(0, i as int));
          assert(0 <= hardirq(p) + balance(ops@.subrange(0, i + 1)) <= 15);
*/
