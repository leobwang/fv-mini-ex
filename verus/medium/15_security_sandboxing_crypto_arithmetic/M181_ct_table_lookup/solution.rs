// M181 | Oblivious table lookup | 10-15 min | secret index behind mod privacy, eq mask, mask-and-OR scan, loop invariant split on a secret, by (bit_vector)
// GOAL
//   table is a public Vec<u64>; idx is a secret position, a ct::SecretU64 whose u64 sits in a
//   field private to mod ct. idx@ (its closed view, that u64) exists only in specs and proofs:
//   outside mod ct no exec code can read idx (rustc E0616) or use idx@ (spec mode). Return a
//   secret r with r@ == table[idx@]. A plain table[idx] would load an address that depends on
//   the secret, which leaks idx through the cache (the cache-timing attack on table lookups;
//   dalek's LookupTable::select defends against it). Here it cannot even be written: the only
//   way is to read EVERY entry, in an order that does not depend on idx (any fixed order, e.g.
//   ascending), and keep the right one with masks. eq_mask(i, s) is all ones
//   (0xFFFF_FFFF_FFFF_FFFF) when i == s@ and 0 otherwise; and_pub(m, x) is m@ & x; or(x, y) is
//   x@ | y@. The ct fns are the trusted constant-time instructions (branch-free bodies, each
//   specified by its ensures on x@), so any body that verifies touches the same addresses for
//   every idx. zero() is a secret 0; wrapping_sub, and and xor are the topic's shared ct ops,
//   not needed here.
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
mod ct {
    use vstd::prelude::*;

    pub struct SecretU64 {
        v: u64,
    }

    impl View for SecretU64 {
        type V = u64;

        closed spec fn view(&self) -> u64 {
            self.v
        }
    }

    pub fn zero() -> (r: SecretU64)
        ensures
            r@ == 0,
    {
        SecretU64 { v: 0 }
    }

    pub fn wrapping_sub(x: &SecretU64, y: &SecretU64) -> (r: SecretU64)
        ensures
            r@ == x@.wrapping_sub(y@),
    {
        SecretU64 { v: x.v.wrapping_sub(y.v) }
    }

    pub fn and(x: &SecretU64, y: &SecretU64) -> (r: SecretU64)
        ensures
            r@ == x@ & y@,
    {
        SecretU64 { v: x.v & y.v }
    }

    pub fn xor(x: &SecretU64, y: &SecretU64) -> (r: SecretU64)
        ensures
            r@ == x@ ^ y@,
    {
        SecretU64 { v: x.v ^ y.v }
    }

    pub fn or(x: &SecretU64, y: &SecretU64) -> (r: SecretU64)
        ensures
            r@ == x@ | y@,
    {
        SecretU64 { v: x.v | y.v }
    }

    pub fn and_pub(x: &SecretU64, y: u64) -> (r: SecretU64)
        ensures
            r@ == x@ & y,
    {
        SecretU64 { v: x.v & y }
    }

    // Branch-free: d == 0 exactly when i == s; d | (0 - d) has its top bit set exactly when
    // d != 0; so (top bit) - 1 is all ones for i == s and 0 otherwise.
    pub fn eq_mask(i: u64, s: &SecretU64) -> (r: SecretU64)
        ensures
            r@ == if i == s@ { 0xFFFF_FFFF_FFFF_FFFFu64 } else { 0u64 },
    {
        let sv = s.v;
        let d = i ^ sv;
        let nd = 0u64.wrapping_sub(d);
        let top = (d | nd) >> 63u64;
        proof {
            assert(d == i ^ sv ==> (d == 0 <==> i == sv)) by (bit_vector);
            assert((d >= 0x8000_0000_0000_0000u64 || nd >= 0x8000_0000_0000_0000u64)
                ==> (d | nd) >> 63u64 == 1u64) by (bit_vector);
            assert((d == 0 && nd == 0) ==> (d | nd) >> 63u64 == 0u64) by (bit_vector);
        }
        SecretU64 { v: top.wrapping_sub(1) }
    }
}
// END SPEC

proof fn select_word(m: u64, a: u64, x: u64)
    ensures
        m == 0xFFFF_FFFF_FFFF_FFFF ==> 0 | (m & x) == x,
        m == 0 ==> a | (m & x) == a,
{
    assert(m == 0xFFFF_FFFF_FFFF_FFFF ==> 0 | (m & x) == x) by (bit_vector);
    assert(m == 0 ==> a | (m & x) == a) by (bit_vector);
}

/* SKELETON · ct_lookup
  1. Above the function, a helper proof fn on plain u64 words: for a mask m, an accumulator a
     and a table word x, what a | (m & x) is in the two cases the loop meets, one ensures per
     mask value, each written as  m == <value> ==> … == … :
       m all ones, at the entry's own turn (a is still 0 then): the result is x;
       m == 0, at every other turn: the result is a.
     Each is proved by an assert … by (bit_vector) of the same implication.                 R1, R2
  2. acc = ct::zero(), then one loop over EVERY index: for i in 0..table.len().                R4
  3. In the body: m = ct::eq_mask(i as u64, idx); call the helper on m@, acc@, table[i as int]
     in a proof block BEFORE acc is reassigned (so it speaks about the old acc); then
     acc = ct::or(&acc, &ct::and_pub(&m, table[i])).                                          R3
  4. Invariant: a case split of the secret idx@ against the public counter i, one implication
     per case:                                                                                R4
       idx@ < i  ==> acc@ == …     the entry was passed: acc already holds it
       i <= idx@ ==> acc@ == …     not reached yet: acc holds what OR-ing the entry into needs
  5. After the loop i == table.len(), and the requires gives idx@ < table.len(): the first
     case is the postcondition. Nothing more to add.
  Checkpoints. Without the helper call: "invariant not satisfied at end of loop body" on both
  invariant clauses (the default solver knows nothing about | and &). Without the second
  clause: "invariant not satisfied at end of loop body" on the idx@ < i clause (OR into an
  unknown acc). Without the first clause: "postcondition not satisfied". With
  acc = ct::and_pub(&m, table[i]) (overwrite instead of OR): "invariant not satisfied at end of
  loop body" on both clauses (the helper speaks about a | (m & x), not m & x). A helper assert
  without its `m == … ==>` case: "bitvector assertion not satisfied"; without by (bit_vector):
  "assertion failed".
*/
// BEGIN SPEC
fn ct_lookup(table: &Vec<u64>, idx: &ct::SecretU64) -> (r: ct::SecretU64)
    requires
        idx@ < table.len(),
    ensures
        r@ == table[idx@ as int],
// END SPEC
{
    let mut acc = ct::zero();
    for i in 0..table.len()
        invariant
            idx@ < i ==> acc@ == table[idx@ as int],
            // WHY: OR-ing x into acc gives x only if acc is still 0 at idx@'s turn.
            i <= idx@ ==> acc@ == 0,
    {
        let m = ct::eq_mask(i as u64, idx);
        proof { select_word(m@, acc@, table[i as int]); }
        acc = ct::or(&acc, &ct::and_pub(&m, table[i]));
    }
    acc
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Nothing can read idx, so scan every entry and keep one with a mask: R4's loop with a case
    split on the secret, and W1's per-step lemma call. Facts about | and & come from a helper
    proof fn on u64 words proved by bit_vector (R1, R2), called on the views before acc is
    overwritten (R3).
H2. Invariant: two implications on idx@ vs i (R4). Once idx@'s turn has passed, acc@ is the
    entry; before it, acc@ is still 0, so OR-ing in m & x at idx@'s turn gives exactly x.
    Helper: proof fn select_word(m: u64, a: u64, x: u64) with one ensures per mask value.
H3. ensures m == 0xFFFF_FFFF_FFFF_FFFF ==> 0 | (m & x) == x,   m == 0 ==> a | (m & x) == a,
    invariant idx@ < i ==> acc@ == table[idx@ as int],   i <= idx@ ==> acc@ == 0,
    body:  let m = ct::eq_mask(i as u64, idx);
           proof { select_word(m@, acc@, table[i as int]); }
           acc = ct::or(&acc, &ct::and_pub(&m, table[i]));
*/
