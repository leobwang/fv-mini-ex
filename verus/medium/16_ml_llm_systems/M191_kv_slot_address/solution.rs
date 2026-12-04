// M191 | Paged KV slot address | 10-15 min | vstd div_mod lemma, nonlinear_arith with requires, no_duplicates, u32/u64 index casts
// GOAL
//   Paged attention (vLLM) keeps a sequence's KV cache (the attention keys and values of its
//   tokens) in physical blocks of bs token slots each: slot s of the cache is offset s % bs of
//   physical block s / bs. A sequence's block table maps its logical block i to the physical block
//   table[i]. Token position p lies in logical block p / bs at offset p % bs, so its slot is
//   slot(table, bs, p) = table[p / bs] * bs + p % bs (vLLM's slot_mapping).
//   1. slot_of computes that slot without overflow, and shows that it lies inside a cache of
//      num_blocks * bs slots when every table entry is a physical block id < num_blocks.
//   2. slots_distinct: when the table has no repeated block, two different positions p1 != p2 of
//      the sequence (both < table.len() * bs) never share a slot.
//   Model: one sequence's block table (one row of vLLM's block_tables), one thread. The block size
//   bs is a runtime value here, unlike the topic's fixed bs = 16: with a literal 16 both parts
//   verify with no proof text, while with a variable bs every `/`, `%` and `*` fact is nonlinear
//   arithmetic, which is the lesson.
//
// GUIDE
//   Entries R1–R4 and worked combinations W1, W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function and the lemma below each have a SKELETON: the order in which those entries are
//   used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::lemma_fundamental_div_mod;

verus! {

/* SKELETON · slot_of
  1. Compute the logical block blk = pos / bs and the offset off = pos % bs in u32. Exec `/` and
     `%` on unsigned integers mean the same as in spec code, and 1 <= bs rules out a division by
     zero, so these are already the terms slot(..) uses.
  2. Before reading table[blk as usize]: prove blk < table.len() from pos < table.len() * bs, with
     one nonlinear assert whose `requires` restate the facts it uses.                         R1
  3. Read the physical block widened to u64: phys = table[blk as usize] as u64. The forall in the
     `requires`, at index blk, gives phys < num_blocks.
  4. Before returning phys * (bs as u64) + (off as u64): one nonlinear assert on the chain
     phys * bs + off < num_blocks * bs <= 0x400_0000. Its first link is the second postcondition;
     the literal (65536 * 1024) bounds the product too, so it cannot overflow.           R2, W1
  Checkpoints. Without the step-2 assert: "precondition not satisfied" on the table read, and
  "requires not satisfied" on the step-4 assert (phys < num_blocks needs the index in range).
  Without the step-4 assert: two "possible arithmetic underflow/overflow" errors, on the product
  and on the sum, with ✘ phys * clip(u64, bs) < 18446744073709551616 under the product.
*/
// BEGIN SPEC
spec fn slot(table: Seq<u32>, bs: int, p: int) -> int {
    table[p / bs] * bs + p % bs
}

fn slot_of(table: &Vec<u32>, bs: u32, num_blocks: u32, pos: u32) -> (r: u64)
    requires
        1 <= bs <= 1024,
        num_blocks <= 65536,
        forall|i: int| 0 <= i < table.len() ==> table[i] < num_blocks,
        pos < table.len() * bs,
    ensures
        r == slot(table@, bs as int, pos as int),
        r < num_blocks * bs,
// END SPEC
{
    let blk = pos / bs;
    let off = pos % bs;
    assert(blk < table.len()) by (nonlinear_arith)
        requires blk == pos / bs, pos < table.len() * bs, bs >= 1;
    let phys = table[blk as usize] as u64;
    // WHY: bound the product by a literal; a bound by num_blocks * bs alone leaves the overflow open.
    assert(phys * bs + off < num_blocks * bs <= 0x400_0000) by (nonlinear_arith)
        requires phys < num_blocks, off < bs, num_blocks <= 65536, bs <= 1024;
    phys * (bs as u64) + (off as u64)
}

/* SKELETON · slots_distinct
  1. Name the two logical blocks: let b1 = p1 / bs; let b2 = p2 / bs;
  2. Both are valid table indices: b1 < table.len() and b2 < table.len(), one nonlinear assert
     each, as in slot_of's step 2.                                                             R1
  3. Split on the blocks: if b1 == b2 { … } else { … }.                                        W2
       same block        the offsets p1 % bs and p2 % bs must differ, or p1 == p2. Link each
                         position to its block and offset with the vstd lemma, once for p1 and
                         once for p2.                                                         R3
       different blocks  no_duplicates gives table[b1] != table[b2] (it needs step 2). Then the
                         two physical blocks' slot ranges [t * bs, t * bs + bs) are disjoint:
                         one nonlinear assert whose `requires` include table[b1] != table[b2],
                         a fact known only in this branch.                                R4, W2
  Checkpoints. Without either lemma call (R3): "postcondition not satisfied" on the ensures.
  Without either step-2 assert: "requires not satisfied" on the different-blocks assert
  (table[b1] != table[b2] is not known for indices not known to be in range). Without the
  different-blocks assert: "postcondition not satisfied".
*/
// BEGIN SPEC
proof fn slots_distinct(table: Seq<u32>, bs: int, p1: int, p2: int)
    requires
        bs >= 1,
        table.no_duplicates(),
        0 <= p1 < table.len() * bs,
        0 <= p2 < table.len() * bs,
        p1 != p2,
    ensures
        slot(table, bs, p1) != slot(table, bs, p2),
// END SPEC
{
    let b1 = p1 / bs;
    let b2 = p2 / bs;
    assert(b1 < table.len()) by (nonlinear_arith)
        requires b1 == p1 / bs, 0 <= p1 < table.len() * bs, bs >= 1;
    assert(b2 < table.len()) by (nonlinear_arith)
        requires b2 == p2 / bs, 0 <= p2 < table.len() * bs, bs >= 1;
    if b1 == b2 {
        lemma_fundamental_div_mod(p1, bs);
        lemma_fundamental_div_mod(p2, bs);
    } else {
        // WHY: table[b1] != table[b2] holds only in this branch, so it goes in the requires.
        assert(table[b1] * bs + p1 % bs != table[b2] * bs + p2 % bs) by (nonlinear_arith)
            requires table[b1] != table[b2], 0 <= p1 % bs < bs, 0 <= p2 % bs < bs;
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Every fact you need about `/`, `%` and `*` with the variable bs is nonlinear: the verifier
    proves none of them by itself. slot_of is W1 run backwards (flat index to block and offset);
    slots_distinct is W2 on (block, offset) pairs, plus R3 and R4.
H2. slot_of: one nonlinear assert for the index bound (R1), one for the product bound (R2), each
    with its own `requires`. slots_distinct: index bounds for p1 / bs and p2 / bs (R1), then
    split on p1 / bs == p2 / bs: same block, call lemma_fundamental_div_mod on both positions
    (R3); different blocks, no_duplicates (R4) and a disjointness assert as in W2.
H3. slot_of, with blk = pos / bs, off = pos % bs and phys = table[blk as usize] as u64:
      assert(blk < table.len()) by (nonlinear_arith) requires blk == pos / bs, pos < table.len() * bs, bs >= 1;
      assert(phys * bs + off < num_blocks * bs <= 0x400_0000) by (nonlinear_arith)
          requires phys < num_blocks, off < bs, num_blocks <= 65536, bs <= 1024;
    slots_distinct, different blocks (b1 != b2):
      assert(table[b1] * bs + p1 % bs != table[b2] * bs + p2 % bs) by (nonlinear_arith)
          requires table[b1] != table[b2], 0 <= p1 % bs < bs, 0 <= p2 % bs < bs;
*/
