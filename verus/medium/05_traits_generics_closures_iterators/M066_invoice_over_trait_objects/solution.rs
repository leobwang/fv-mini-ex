// M066 | Invoice total over trait objects | 15-20 min | Box<dyn Trait>, dynamic dispatch, nonlinear_arith overflow bound, checked_add, prefix lemma by induction, for-iterator loop
// GOAL
//   An invoice is a Vec of line items of different kinds, held as trait objects Box<dyn LineItem>:
//   a call b.cents_exec() runs the method of b's own type (dynamic dispatch). A LineItem has a
//   price cents() (a nat, in integer cents) and an exec reader cents_exec() returning it as a u64.
//   Write cents_exec for Flat (a fixed fee: cents() == cents) and for PerUnit (qty units at
//   unit_cents each: cents() == qty * unit_cents). Then write invoice_total(items): Some(t) with
//   t == total(items@) when the sum fits in a u64, and None when total(items@) > u64::MAX
//   (= 2^64 - 1). total(s) is the sum of cents() over the sequence s (frozen, recursive on
//   drop_last). Add in a u64 with checked_add and return None at the first overflow; that exit
//   needs a lemma you write: the total of a prefix is at most the total of the whole. The spec does
//   not force the early exit or the lemma: a loop that keeps scanning after the overflow, with a
//   bool flag recording it, also verifies with no lemma, since its invariant carries the same
//   fact one item at a time. Either way is a full solution; the SKELETON follows the early exit.
//   An index loop also verifies. The frozen client at the end prices a two-line invoice through
//   trait objects.
//
// GUIDE
//   Entries R1–R6 and W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two impls and the function below each have a SKELETON: the order in which those entries
//   are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
trait LineItem {
    spec fn cents(&self) -> nat;

    fn cents_exec(&self) -> (r: u64)
        ensures
            r == self.cents(),
    ;
}

struct Flat {
    cents: u32,
}

struct PerUnit {
    qty: u32,
    unit_cents: u32,
}
// END SPEC

/* SKELETON · Flat's cents_exec
  1. The impl fn proves LineItem's ensures with Flat's cents() == cents as nat (the spec fn body
     just above is known inside the impl). Return the field, widened to u64.                   R1
  Checkpoints. With the stub left in: "postcondition not satisfied", pointing at
  `r == self.cents()` in the trait.
*/
impl LineItem for Flat {
    // BEGIN SPEC
    spec fn cents(&self) -> nat {
        self.cents as nat
    }
    // END SPEC

    fn cents_exec(&self) -> (r: u64) {
        self.cents as u64
    }
}

/* SKELETON · PerUnit's cents_exec
  1. Widen both fields to u64 and multiply them.
  2. The product of two u32 values is below 2^64, but the verifier does no nonlinear arithmetic
     by itself, so the product's overflow goal fails. One assert by (nonlinear_arith) in front
     of it, bounding the product of the two fields, settles it. The ensures then follows by
     itself.                                                                                   R1
  Checkpoints. Without the assert: "possible arithmetic underflow/overflow" on the product, with
  ✘ `clip(u64, self.qty) * clip(u64, self.unit_cents) < 18446744073709551616` in the tree.
*/
impl LineItem for PerUnit {
    // BEGIN SPEC
    spec fn cents(&self) -> nat {
        self.qty as nat * self.unit_cents as nat
    }
    // END SPEC

    fn cents_exec(&self) -> (r: u64) {
        // WHY: u32 * u32 < 2^64, but the solver proves no product bound by itself
        assert(self.qty * self.unit_cents <= u64::MAX) by (nonlinear_arith);
        self.qty as u64 * self.unit_cents as u64
    }
}

// BEGIN SPEC
spec fn total(s: Seq<Box<dyn LineItem>>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last().cents() }
}
// END SPEC

// The total of a prefix is at most the total of the whole: induction from k up to s.len().
proof fn lemma_prefix_le(s: Seq<Box<dyn LineItem>>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        total(s.subrange(0, k)) <= total(s),
    decreases s.len() - k,
{
    if k < s.len() {
        assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));
        lemma_prefix_le(s, k + 1);
    } else {
        assert(s.subrange(0, k) =~= s);
    }
}

/* SKELETON · invoice_total
  0. First a helper lemma of yours, anywhere outside the spec regions:
       proof fn lemma_prefix_le(s: Seq<Box<dyn LineItem>>, k: int)
           requires 0 <= k <= s.len(), ensures total(s.subrange(0, k)) <= total(s),
     Prove it by induction, a proof fn that calls itself with a decreases (R5), unfolding total
     one element per call (R4). Work out which way it recurses, its decreases, and what its base
     case needs.                                                                          R4, R5
  1. A running total acc: u64 from 0, and one loop: for b in it: items.iter(). In the body b is a
     &Box<dyn LineItem>, and *b == items@[it.index@] is known by itself. b.cents_exec() runs
     Flat's or PerUnit's body; the caller sees only the trait's ensures.                       R2
  2. Invariant: acc is the total of the items scanned so far,
     acc == total(items@.subrange(0, it.index@)). No bound: checked_add tests for overflow.     W1
  3. Body: unfold total one element at it.index@ (R4), then match acc.checked_add(b.cents_exec()).
     Some(s): acc = s. None: the total up to and including b is above u64::MAX; call your
     lemma in a proof block to lift that to total(items@), and return None.                R3, R6
  4. After the loop the scanned prefix is all of items: one =~= step, then Some(acc).             W1
  Checkpoints. Without the R4 step in the body: "invariant not satisfied at end of loop body" on
  the acc invariant, and "postcondition not satisfied" on `r is None ==> total(items@) > u64::MAX`.
  Without the lemma call: the same postcondition alone. Without the step after the loop:
  "postcondition not satisfied" on `r matches Some(t) ==> t == total(items@)`.
*/
// BEGIN SPEC
fn invoice_total(items: &Vec<Box<dyn LineItem>>) -> (r: Option<u64>)
    ensures
        r matches Some(t) ==> t == total(items@),
        r is None ==> total(items@) > u64::MAX,
// END SPEC
{
    let mut acc: u64 = 0;
    for b in it: items.iter()
        invariant
            acc == total(items@.subrange(0, it.index@)),
    {
        // WHY: total peels the last element; without this it does not unfold on the longer prefix
        assert(items@.subrange(0, it.index@ + 1).drop_last() =~= items@.subrange(0, it.index@));
        match acc.checked_add(b.cents_exec()) {
            Some(s) => acc = s,
            None => {
                // WHY: the prefix up to b is already over u64::MAX; the lemma lifts it to items@
                proof { lemma_prefix_le(items@, it.index@ + 1); }
                return None;
            },
        }
    }
    assert(items@.subrange(0, items.len() as int) =~= items@);
    Some(acc)
}

// The frozen client. Its boxes come from fns that return Box<dyn LineItem>: coercing a box to
// Box<dyn LineItem> inside a fn body and pushing it loses the later facts about the Vec.
// BEGIN SPEC
fn flat(c: u32) -> (b: Box<dyn LineItem>)
    ensures
        b.cents() == c,
{
    Box::new(Flat { cents: c })
}

fn per_unit(q: u32, u: u32) -> (b: Box<dyn LineItem>)
    ensures
        b.cents() == q * u,
{
    Box::new(PerUnit { qty: q, unit_cents: u })
}

fn client() {
    let mut v: Vec<Box<dyn LineItem>> = Vec::new();
    v.push(flat(250));
    v.push(per_unit(3, 199));
    let r = invoice_total(&v);
    reveal_with_fuel(total, 3);
    assert(r == Some(847u64));
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Flat is a one-liner; PerUnit needs one assert by (nonlinear_arith) before the product (R1).
    invoice_total scans items with for b in it: items.iter() (R2), adds b.cents_exec() with
    checked_add (R3), and returns None at the first overflow after calling a prefix lemma (R6).
    W1 is the same for-iterator loop with a capped addition in place of checked_add.
H2. Invariant: acc is the total of the scanned prefix; unfold total one element in the body (R4).
    In the None arm the unfolding gives total(items@.subrange(0, it.index@ + 1)) > u64::MAX; the
    lemma lifts it to total(items@). Prove the lemma like W2 (R4 + R5). One way recurses upward,
    from k toward s.len() (decreases s.len() - k), and at k == s.len() the prefix =~= s; recursing
    on s.drop_last() as R5 does also works. After the loop, as in W1,
    items@.subrange(0, items.len() as int) =~= items@.
H3. PerUnit:  assert(self.qty * self.unit_cents <= u64::MAX) by (nonlinear_arith);
    lemma:    proof fn lemma_prefix_le(s: Seq<Box<dyn LineItem>>, k: int)
                  requires 0 <= k <= s.len(), ensures total(s.subrange(0, k)) <= total(s),
                  decreases s.len() - k,
              for k < s.len(): the R4 assert at k, then lemma_prefix_le(s, k + 1).
    loop:     invariant acc == total(items@.subrange(0, it.index@)),
              None arm: proof { lemma_prefix_le(items@, it.index@ + 1); } return None;
*/
