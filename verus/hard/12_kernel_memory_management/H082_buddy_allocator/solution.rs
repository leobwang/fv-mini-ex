// H082 | Buddy allocator | 1.5-2 h | free list Vec<(u64, u64)> with Vec::remove/push, ghost Map of allocated blocks, % pow2(k) through a given table lemma, 1u64 << k as pow2(k), split loop, coalescing loop with break, choose witnesses re-indexed after remove/push, assert forall over pairs, Map =~=, milestones
// GOAL
//   A buddy allocator (Linux's page allocator on a pool of 16 frames, orders 0..4 inclusive:
//   Linux's MAX_PAGE_ORDER, 10 there, is 4 here) hands out blocks. Block (b, k) is the 2^k
//   frames b, b+1, ..., b + 2^k - 1, where pow2(k) is vstd's 2^k (on nat). block_ok(b, k) says
//   k <= 4, b is aligned (b % 2^k == 0) and the block lies in the pool (b + 2^k <= 16). An
//   aligned order-(k+1) block splits into two order-k halves, and each half is the other's
//   buddy: buddy(b, k) is b + 2^k for the lower half (b aligned at k+1) and b - 2^k for the
//   upper one (Linux writes it b ^ 2^k, ^ being XOR). free is the free list of (start, order)
//   pairs. The ghost map alloc (proof-only state) maps the start of each allocated block to its
//   order. wf() is pool_ok(free, alloc): every block, free or allocated, is block_ok; any two
//   are apart (share no frame, so free holds no duplicate); every frame f < 16 is within some
//   block (covered: no frame leaks); and no two free blocks of the same order are buddies (the
//   pool is coalesced). alloc(k), k <= 4, returns Some(b) with b aligned at k, b not allocated
//   before and alloc grown by exactly (b, k), or None only when every free block has order < k,
//   changing nothing. free(b, k) takes back the allocated block (b, k) and leaves alloc shrunk
//   by exactly b. Both keep wf(). The GIVEN block (already verified) holds the buddy arithmetic,
//   the two list searches and lemma_take; three milestones split the rest of the proof, one
//   pool_ok lemma per loop step.
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W2, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two methods below have a SKELETON: the order in which those entries are used, milestones
//   included. Checkpoint experiments edit this file in place (save, then undo), or a copy checked
//   with ./check --scratch.

use vstd::prelude::*;
use vstd::arithmetic::power2::{pow2, lemma2_to64, lemma_pow2_pos};
use vstd::bits::lemma_u64_shl_is_mul;

verus! {

// BEGIN SPEC
spec fn aligned(b: nat, k: nat) -> bool {
    b % pow2(k) == 0
}

spec fn block_ok(b: nat, k: nat) -> bool {
    k <= 4 && aligned(b, k) && b + pow2(k) <= 16
}

spec fn within(f: nat, b: nat, k: nat) -> bool {
    b <= f < b + pow2(k)
}

spec fn apart(b: nat, k: nat, c: nat, j: nat) -> bool {
    b + pow2(k) <= c || c + pow2(j) <= b
}

spec fn buddy(b: nat, k: nat) -> int {
    if aligned(b, k + 1) { b + pow2(k) as int } else { b - pow2(k) as int }
}

spec fn covered(fr: Seq<(u64, u64)>, al: Map<nat, nat>, f: nat) -> bool {
    ||| exists|i: int| #![trigger fr[i]]
            0 <= i < fr.len() && within(f, fr[i].0 as nat, fr[i].1 as nat)
    ||| exists|b: nat| #![trigger al.contains_key(b)] al.contains_key(b) && within(f, b, al[b])
}

spec fn pool_ok(fr: Seq<(u64, u64)>, al: Map<nat, nat>) -> bool {
    &&& forall|i: int| #![trigger fr[i]]
            0 <= i < fr.len() ==> block_ok(fr[i].0 as nat, fr[i].1 as nat)
    &&& forall|b: nat| #![trigger al.contains_key(b)] al.contains_key(b) ==> block_ok(b, al[b])
    &&& forall|i: int, j: int| 0 <= i < fr.len() && 0 <= j < fr.len() && i != j
            ==> apart(fr[i].0 as nat, fr[i].1 as nat, fr[j].0 as nat, fr[j].1 as nat)
    &&& forall|i: int, b: nat| 0 <= i < fr.len() && al.contains_key(b)
            ==> apart(fr[i].0 as nat, fr[i].1 as nat, b, al[b])
    &&& forall|b: nat, c: nat| al.contains_key(b) && al.contains_key(c) && b != c
            ==> apart(b, al[b], c, al[c])
    &&& forall|f: nat| f < 16 ==> #[trigger] covered(fr, al, f)
    &&& forall|i: int, j: int| #![trigger fr[i], fr[j]]
            0 <= i < fr.len() && 0 <= j < fr.len() && fr[i].1 == fr[j].1
            ==> fr[j].0 != buddy(fr[i].0 as nat, fr[i].1 as nat)
}

struct Buddy {
    free: Vec<(u64, u64)>,
    alloc: Ghost<Map<nat, nat>>,
}

impl Buddy {
    spec fn wf(&self) -> bool {
        pool_ok(self.free@, self.alloc@)
    }
}
// END SPEC

// ---- GIVEN: already verified. Use it as it is; its ensures are all the rest of the file needs. --
// The buddy arithmetic (lemma_mod_table, lemma_lit0 .. lemma_lit3, lemma_halves, lemma_upper,
// lemma_buddy), the two list searches (find_smallest, find_block) and lemma_take, the first
// pool_ok step of alloc. lemma_take is also the worked example of the three patterns the
// milestones use: the instance that rules out a key, a pair assert forall (R5), and the covered
// witnesses re-indexed after a remove (R4).

// pow2 at the five orders, and % pow2(k) as % by a literal.
// WHY: % by pow2(k) with a variable k is opaque to the solver; by a literal it is linear.
proof fn lemma_mod_table(x: nat, k: nat)
    requires
        k <= 4,
    ensures
        k == 0 ==> pow2(k) == 1 && x % pow2(k) == x % 1,
        k == 1 ==> pow2(k) == 2 && x % pow2(k) == x % 2,
        k == 2 ==> pow2(k) == 4 && x % pow2(k) == x % 4,
        k == 3 ==> pow2(k) == 8 && x % pow2(k) == x % 8,
        k == 4 ==> pow2(k) == 16 && x % pow2(k) == x % 16,
{
    lemma2_to64();
}

// Alignment at orders k and k + 1 for one literal k: linear arithmetic, which the solver does
// by itself. lemma_halves and lemma_upper pick the one for their k.
proof fn lemma_lit0(x: nat)
    ensures
        x % 2 == 0 ==> x % 1 == 0 && (x + 1) % 1 == 0 && (x + 1) % 2 != 0,
        x % 1 == 0 && x % 2 != 0 ==> x >= 1 && (x - 1) % 2 == 0,
{
}

proof fn lemma_lit1(x: nat)
    ensures
        x % 4 == 0 ==> x % 2 == 0 && (x + 2) % 2 == 0 && (x + 2) % 4 != 0,
        x % 2 == 0 && x % 4 != 0 ==> x >= 2 && (x - 2) % 4 == 0,
{
}

proof fn lemma_lit2(x: nat)
    ensures
        x % 8 == 0 ==> x % 4 == 0 && (x + 4) % 4 == 0 && (x + 4) % 8 != 0,
        x % 4 == 0 && x % 8 != 0 ==> x >= 4 && (x - 4) % 8 == 0,
{
}

proof fn lemma_lit3(x: nat)
    ensures
        x % 16 == 0 ==> x % 8 == 0 && (x + 8) % 8 == 0 && (x + 8) % 16 != 0,
        x % 8 == 0 && x % 16 != 0 ==> x >= 8 && (x - 8) % 16 == 0,
{
}

// The two halves of an aligned order-(k+1) block.
proof fn lemma_halves(p: nat, k: nat)
    requires
        k < 4,
        aligned(p, k + 1),
    ensures
        pow2(k + 1) == 2 * pow2(k),
        aligned(p, k),
        aligned(p + pow2(k), k),
        !aligned(p + pow2(k), k + 1),
{
    lemma2_to64();
    // WHY: one branch per order, so that every % has a literal divisor.
    if k == 0 { lemma_lit0(p); } else if k == 1 { lemma_lit1(p); } else if k == 2 { lemma_lit2(p); } else { lemma_lit3(p); }
}

// An order-k block that is not (k+1)-aligned is the upper half of an aligned order-(k+1) block.
proof fn lemma_upper(b: nat, k: nat)
    requires
        k < 4,
        aligned(b, k),
        !aligned(b, k + 1),
    ensures
        b >= pow2(k),
        aligned((b - pow2(k)) as nat, k + 1),
{
    lemma2_to64();
    if k == 0 { lemma_lit0(b); } else if k == 1 { lemma_lit1(b); } else if k == 2 { lemma_lit2(b); } else { lemma_lit3(b); }
}

// The buddy of an aligned order-k block (k < 4) is an aligned order-k block, the buddy of the
// buddy is the block itself, and the lower of the two is aligned at k + 1.
proof fn lemma_buddy(b: nat, k: nat)
    requires
        k < 4,
        aligned(b, k),
    ensures
        pow2(k + 1) == 2 * pow2(k),
        buddy(b, k) >= 0,
        aligned(buddy(b, k) as nat, k),
        buddy(buddy(b, k) as nat, k) == b,
        aligned(b, k + 1) ==> buddy(b, k) == b + pow2(k),
        !aligned(b, k + 1) ==> buddy(b, k) == b - pow2(k) && aligned(buddy(b, k) as nat, k + 1),
{
    if aligned(b, k + 1) {
        lemma_halves(b, k);
    } else {
        lemma_upper(b, k);
        lemma_halves((b - pow2(k)) as nat, k);
    }
}

// The index of a free block of the smallest order >= k (Linux's __rmqueue_smallest scans the
// orders upward), or fr.len() when every free block has order < k.
fn find_smallest(fr: &Vec<(u64, u64)>, k: u64) -> (i: usize)
    ensures
        i <= fr.len(),
        i == fr.len() ==> forall|t: int| 0 <= t < fr.len() ==> #[trigger] fr@[t].1 < k,
        i < fr.len() ==> fr@[i as int].1 >= k,
        i < fr.len() ==> forall|t: int| 0 <= t < fr.len() && #[trigger] fr@[t].1 >= k
            ==> fr@[t].1 >= fr@[i as int].1,
{
    let mut best: usize = fr.len();
    for t in 0..fr.len()
        invariant
            best <= fr.len(),
            best == fr.len() ==> forall|u: int| 0 <= u < t ==> #[trigger] fr@[u].1 < k,
            best < fr.len() ==> best < t && fr@[best as int].1 >= k,
            best < fr.len() ==> forall|u: int| 0 <= u < t && #[trigger] fr@[u].1 >= k
                ==> fr@[u].1 >= fr@[best as int].1,
    {
        if fr[t].1 >= k && (best == fr.len() || fr[t].1 < fr[best].1) {
            best = t;
        }
    }
    best
}

// The index of the free block (b, k), or fr.len() when it is not in the list.
fn find_block(fr: &Vec<(u64, u64)>, b: u64, k: u64) -> (i: usize)
    ensures
        i <= fr.len(),
        i < fr.len() ==> fr@[i as int] == (b, k),
        i == fr.len() ==> forall|t: int|
            0 <= t < fr.len() ==> !(#[trigger] fr@[t].0 == b && fr@[t].1 == k),
{
    for i in 0..fr.len()
        invariant
            forall|t: int| 0 <= t < i ==> !(#[trigger] fr@[t].0 == b && fr@[t].1 == k),
    {
        if fr[i].0 == b && fr[i].1 == k {
            return i;
        }
    }
    fr.len()
}

// Taking free block i out of the list and recording it as allocated keeps pool_ok.
proof fn lemma_take(fr: Seq<(u64, u64)>, al: Map<nat, nat>, i: int)
    requires
        pool_ok(fr, al),
        0 <= i < fr.len(),
    ensures
        !al.contains_key(fr[i].0 as nat),
        pool_ok(fr.remove(i), al.insert(fr[i].0 as nat, fr[i].1 as nat)),
{
    broadcast use lemma_pow2_pos;
    let b = fr[i].0 as nat;
    let k = fr[i].1 as nat;
    let fr2 = fr.remove(i);
    let al2 = al.insert(b, k);
    if al.contains_key(b) {
        assert(apart(b, k, b, al[b]));
    }
    assert forall|x: nat, y: nat| al2.contains_key(x) && al2.contains_key(y) && x != y
        implies apart(x, al2[x], y, al2[y]) by {
        if y == b {
            assert(apart(b, k, x, al[x]));
        }
    }
    assert forall|f: nat| f < 16 implies covered(fr2, al2, f) by {
        assert(covered(fr, al, f));
        if exists|t: int| #![trigger fr[t]] 0 <= t < fr.len() && within(f, fr[t].0 as nat, fr[t].1 as nat) {
            let t = choose|t: int| #![trigger fr[t]] 0 <= t < fr.len() && within(f, fr[t].0 as nat, fr[t].1 as nat);
            if t == i {
                assert(al2.contains_key(b) && within(f, b, al2[b]));
            } else if t < i {
                assert(fr2[t] == fr[t]);
            } else {
                assert(fr2[t - 1] == fr[t]);
            }
        } else {
            let c = choose|c: nat| #![trigger al.contains_key(c)] al.contains_key(c) && within(f, c, al[c]);
            assert(al2.contains_key(c) && al2[c] == al[c]);
        }
    }
}

impl Buddy {
    /* SKELETON · alloc
      Given (frozen, nothing to write): the model above, Buddy and wf(). Given (verified, use as
      they are): the GIVEN block above, lemma_mod_table, lemma_halves, lemma_upper, lemma_buddy,
      find_smallest, find_block and lemma_take. Work bottom-up: the three milestones below the
      impl first, alloc and free last. One design choice keeps every loop invariant short: the
      block being split (here) or merged (in free), the carried block, is kept in self.alloc@ as
      if it were allocated, at its current order. Then each loop keeps plain pool_ok, and each
      step of a loop is one pool_ok-to-pool_ok lemma: lemma_take before the split loop, the
      milestone lemma_split in it. Read lemma_take first: the milestones repeat its patterns.
      1. lemma_split (milestone). Call lemma_halves(b, j - 1): the halves b and b + 2^(j-1) of
         (b, j) are aligned at j - 1, the upper one not at j. The pairs of the new free half
         (b + 2^(j-1), j - 1) with every free entry and every key, and of the shrunk
         (b, j - 1) with the other keys, come from the old (b, j) being apart from everything
         (R5). covered: R4, with the new half at index fr.len() (W1). coalesced: a free y of
         order j - 1 is not (b, j - 1), which would overlap (b, j), and by lemma_buddy at y,
         y's buddy is not the new half either.                                             R4 R5
      2. alloc. i = find_smallest(&self.free, k), a free block of the smallest order >= k
         (Linux's __rmqueue_smallest). i == self.free.len(): return None, nothing changed.
         Else snapshot self.free@, remove the entry (R3), call lemma_take on the snapshot, then
         record (b, big) in self.alloc@. m = 1u64 << big is tied to pow2(big) by
         lemma_u64_shl_is_mul (R2): its requires 1 * pow2(big) <= u64::MAX holds because
         b + pow2(big) <= 16, with no assert (the remove's result is the snapshot's entry i,
         which fires pool_ok's block_ok clause).                                            R2 R3
      3. The split loop, `while j > k`. Invariants: pool_ok of the current state; self.alloc@
         == old(self).alloc@.insert(b, j), the carried block; b is not a key of old(self)'s
         alloc; k <= j <= 4; m == pow2(j). Body: lemma_split on the current state, before the
         push; then j - 1, m / 2, push (b + m, j), and the ghost insert of (b, j) followed by
         a =~= with old(self).alloc@.insert(b, j) (R6). After the loop, assert that self.alloc@
         has the key b with order k (R8), and return Some(b).                               R6 R8
      Checkpoints (measured on the solution). Without the lemma_take call: "invariant not
      satisfied before loop" on `pool_ok(self.free@, self.alloc@),` and on
      `!old(self).alloc@.contains_key(b as nat),`. Without the shift lemma: "invariant not
      satisfied before loop" on `m == pow2(j as nat),`. Without the lemma_split call:
      "invariant not satisfied at end of loop body" on `pool_ok(self.free@, self.alloc@),` and
      "possible arithmetic underflow/overflow" on `self.free.push((b + m, j));`. Without the
      =~=: "invariant not satisfied at end of loop body" on
      `self.alloc@ == old(self).alloc@.insert(b as nat, j as nat),`. Without the final assert:
      "postcondition not satisfied" on the `match r` clause, ✘ aligned(b, old(k)). In
      lemma_split, without the lemma_halves call: "assertion failed" on the two pair assert
      foralls. Without lemma_buddy at y: "assertion failed" on the coalesced assert forall,
      ✘ !(clip(nat, b + h) == buddy(…)). Without the covered witness for the new half:
      "assertion failed" on the covered assert forall.
    */
// BEGIN SPEC
    fn alloc(&mut self, k: u64) -> (r: Option<u64>)
        requires
            old(self).wf(),
            k <= 4,
        ensures
            final(self).wf(),
            match r {
                Some(b) => {
                    &&& aligned(b as nat, k as nat)
                    &&& !old(self).alloc@.contains_key(b as nat)
                    &&& final(self).alloc@ == old(self).alloc@.insert(b as nat, k as nat)
                },
                None => {
                    &&& forall|i: int| #![trigger old(self).free@[i]]
                        0 <= i < old(self).free.len() ==> old(self).free@[i].1 < k
                    &&& *final(self) == *old(self)
                },
            },
// END SPEC
    {
        let i = find_smallest(&self.free, k);
        if i == self.free.len() {
            return None;
        }
        let ghost fr0 = self.free@;
        let (b, big) = self.free.remove(i);
        proof {
            lemma_take(fr0, self.alloc@, i as int);
            self.alloc@ = self.alloc@.insert(b as nat, big as nat);
            lemma_u64_shl_is_mul(1u64, big);
        }
        let mut j: u64 = big;
        let mut m: u64 = 1u64 << big;
        // WHY: the block being split is kept in self.alloc@ as if allocated, at its current
        // order j, so the loop invariant is plain pool_ok: no "wf except the carried block".
        while j > k
            invariant
                pool_ok(self.free@, self.alloc@),
                self.alloc@ == old(self).alloc@.insert(b as nat, j as nat),
                !old(self).alloc@.contains_key(b as nat),
                k <= j <= 4,
                m == pow2(j as nat),
            decreases j,
        {
            proof {
                lemma_split(self.free@, self.alloc@, b as nat, j as nat);
            }
            j = j - 1;
            m = m / 2;
            self.free.push((b + m, j));
            proof {
                self.alloc@ = self.alloc@.insert(b as nat, j as nat);
                assert(self.alloc@ =~= old(self).alloc@.insert(b as nat, j as nat));
            }
        }
        proof {
            assert(self.alloc@.contains_key(b as nat) && self.alloc@[b as nat] == k);
        }
        Some(b)
    }

    /* SKELETON · free
      1. lemma_merge (milestone). bb = fr[i].0 is buddy(c, j) and p is the lower of c and bb.
         lemma_buddy(c, j) makes p aligned at j + 1 and puts the two halves side by side, so a
         block apart from both halves is apart from their union (linear arithmetic, no help).
         What needs you: bb is not a key of al (the instance trick of lemma_take); the pairs
         of the new (p, j + 1) with every free entry and every other key, naming both halves'
         apart facts (R5); covered, where the frames of either half are now within p's block
         (R4).                                                                              R4 R5
      2. lemma_release (milestone). The pairs with the pushed (c, j) (R5). coalesced, both
         ways: no free y of order j is c's buddy (the requires), and c is not y's buddy:
         lemma_buddy at y when j < 4 (buddy is its own inverse). At j == 4 the one call
         lemma_mod_table(y, j) (R1) is all the case needs: with pow2(4) == 16 every order-4
         block starts at 0, and buddy(0, 4) is 16, not 0. (Another route: name the free-alloc
         instance apart(fr[y], c, j); with pow2(4) == 16 it is false, so no free y of order 4
         exists.) The pushed entry paired with itself needs nothing: buddy(c, j) is c + 2^j
         or c - 2^j. covered (R4, W1).                                                   R1 R4 R5
      3. free. c = b, j = k, m = 1u64 << k with R2's lemma. Assert
         old(self).alloc@.remove(b).insert(b, k) =~= old(self).alloc@, so that the loop
         invariant holds on entry (R6).                                                      R2 R6
      4. The coalescing loop: `loop` with `invariant` and `ensures`, left by break (R7).
         Invariant: pool_ok; self.alloc@ == old(self).alloc@.remove(b).insert(c, j); c is not a
         key of old(self).alloc@.remove(b); j <= 4; m == pow2(j). Ensures: the same, and, when
         j < 4, no free entry is (buddy(c, j), j), which is what lemma_release requires.      R7
         Body: at j == 4, break. Else assert self.alloc@.contains_key(c), so that block_ok(c,
         j) is known (R8); lemma_buddy(c, j) and lemma_pow2_pos(j). The buddy is
         bb = c + m when c % (m + m) == 0, else c - m: exactly buddy(c, j). (Linux's c ^ m
         also works, with M154's bit bridge.) i = find_block(&self.free, bb, j); not there
         (i == self.free.len()): break.
         Found at i: snapshot, remove (R3), p = the lower of c and bb, lemma_merge on the
         snapshot, the ghost update remove(c).insert(p, j + 1) and its =~= (R6); then c = p,
         j + 1, m + m.                                                                    R3 R6 R8
      5. After the loop: lemma_release on the current state, push (c, j), the ghost remove of
         c, and a =~= with old(self).alloc@.remove(b) (R6).                                     R6
      Checkpoints (measured on the solution). Without the entry =~=: "invariant not satisfied
      before loop" on
      `self.alloc@ == old(self).alloc@.remove(b as nat).insert(c as nat, j as nat),`.
      Without the R8 assert: "precondition not satisfied" on `lemma_buddy(c as nat, j as nat);`,
      ✘ aligned(c, j), and "possible arithmetic underflow/overflow" on the bb line. Without
      the =~= after the merge's ghost update: "invariant not satisfied at end of loop body" on
      the same clause as the entry =~=. Without
      the lemma_buddy call: "possible arithmetic underflow/overflow" on the bb line, ✘
      0 <= c - m, and "loop invariant not satisfied" on the `j < 4 ==> forall …` ensures at
      the second break. Without lemma_pow2_pos: "possible division by zero" on the bb line.
      Without the lemma_merge call: "invariant not satisfied at end of loop body" on
      `pool_ok(self.free@, self.alloc@),` and on
      `!old(self).alloc@.remove(b as nat).contains_key(c as nat),`. Without the no-buddy
      ensures: "precondition not satisfied" on the lemma_release call. Without the
      lemma_release call: "postcondition not satisfied" on `final(self).wf(),`. Without the
      last =~=: "postcondition not satisfied" on
      `final(self).alloc@ == old(self).alloc@.remove(b as nat),`. In lemma_merge, without
      one half's apart fact: "assertion failed" on that pair assert forall. In lemma_release,
      without lemma_buddy at y: "assertion failed", ✘ !(c == buddy(fr.index(t).0, j)); without
      the table call at j == 4: "assertion failed" on the same assert forall, ✘
      !(fr.index(t).0 == buddy(c, j)) and ✘ !(c == buddy(fr.index(t).0, j)).
    */
// BEGIN SPEC
    fn free(&mut self, b: u64, k: u64)
        requires
            old(self).wf(),
            old(self).alloc@.contains_key(b as nat),
            old(self).alloc@[b as nat] == k,
        ensures
            final(self).wf(),
            final(self).alloc@ == old(self).alloc@.remove(b as nat),
// END SPEC
    {
        let mut c: u64 = b;
        let mut j: u64 = k;
        proof {
            assert(old(self).alloc@.remove(b as nat).insert(b as nat, k as nat)
                =~= old(self).alloc@);
            lemma_u64_shl_is_mul(1u64, k);
        }
        let mut m: u64 = 1u64 << k;
        // WHY: as in alloc, the carried block (c, j) sits in self.alloc@ until it is released.
        loop
            invariant
                pool_ok(self.free@, self.alloc@),
                self.alloc@ == old(self).alloc@.remove(b as nat).insert(c as nat, j as nat),
                !old(self).alloc@.remove(b as nat).contains_key(c as nat),
                j <= 4,
                m == pow2(j as nat),
            ensures
                pool_ok(self.free@, self.alloc@),
                self.alloc@ == old(self).alloc@.remove(b as nat).insert(c as nat, j as nat),
                !old(self).alloc@.remove(b as nat).contains_key(c as nat),
                j < 4 ==> forall|t: int| #![trigger self.free@[t]] 0 <= t < self.free.len()
                    ==> !(self.free@[t].0 == buddy(c as nat, j as nat) && self.free@[t].1 == j),
            decreases 4 - j,
        {
            if j == 4 {
                break;
            }
            proof {
                assert(self.alloc@.contains_key(c as nat));
                lemma_buddy(c as nat, j as nat);
                lemma_pow2_pos(j as nat);
            }
            let bb: u64 = if c % (m + m) == 0 { c + m } else { c - m };
            let i = find_block(&self.free, bb, j);
            if i == self.free.len() {
                break;
            }
            let ghost fr0 = self.free@;
            self.free.remove(i);
            let p: u64 = if c < bb { c } else { bb };
            proof {
                lemma_merge(fr0, self.alloc@, c as nat, j as nat, i as int);
                self.alloc@ = self.alloc@.remove(c as nat).insert(p as nat, (j + 1) as nat);
                assert(self.alloc@
                    =~= old(self).alloc@.remove(b as nat).insert(p as nat, (j + 1) as nat));
            }
            c = p;
            j = j + 1;
            m = m + m;
        }
        proof {
            lemma_release(self.free@, self.alloc@, c as nat, j as nat);
        }
        self.free.push((c, j));
        proof {
            self.alloc@ = self.alloc@.remove(c as nat);
            assert(self.alloc@ =~= old(self).alloc@.remove(b as nat));
        }
    }
}

// MILESTONE (optional: change or delete)
// Splitting the allocated block (b, j): its upper half goes on the free list, and b keeps the
// lower half at order j - 1.
proof fn lemma_split(fr: Seq<(u64, u64)>, al: Map<nat, nat>, b: nat, j: nat)
    requires
        pool_ok(fr, al),
        al.contains_key(b),
        al[b] == j,
        j >= 1,
    ensures
        pow2(j) == 2 * pow2((j - 1) as nat),
        b + pow2(j) <= 16,
        pool_ok(
            fr.push(((b + pow2((j - 1) as nat)) as u64, (j - 1) as u64)),
            al.insert(b, (j - 1) as nat),
        ),
{
    let k = (j - 1) as nat;
    let h = pow2(k);
    let n = fr.len() as int;
    let fr2 = fr.push(((b + h) as u64, k as u64));
    let al2 = al.insert(b, k);
    lemma_halves(b, k);
    assert forall|x: int, y: int| 0 <= x < fr2.len() && 0 <= y < fr2.len() && x != y
        implies apart(fr2[x].0 as nat, fr2[x].1 as nat, fr2[y].0 as nat, fr2[y].1 as nat) by {
        if x == n {
            assert(apart(fr[y].0 as nat, fr[y].1 as nat, b, j));
        } else if y == n {
            assert(apart(fr[x].0 as nat, fr[x].1 as nat, b, j));
        }
    }
    assert forall|x: int, c: nat| 0 <= x < fr2.len() && al2.contains_key(c)
        implies apart(fr2[x].0 as nat, fr2[x].1 as nat, c, al2[c]) by {
        if x == n && c != b {
            assert(apart(b, j, c, al[c]));
        } else if x < n {
            assert(apart(fr[x].0 as nat, fr[x].1 as nat, c, al[c]));
        }
    }
    assert forall|x: nat, y: nat| al2.contains_key(x) && al2.contains_key(y) && x != y
        implies apart(x, al2[x], y, al2[y]) by {
        assert(apart(x, al[x], y, al[y]));
    }
    // WHY: a free block that is the new half's buddy would be (b, j - 1), inside (b, j).
    assert forall|t: int| #![trigger fr[t]] 0 <= t < n && fr[t].1 == k implies
        fr[t].0 != b && b + h != buddy(fr[t].0 as nat, k) by {
        assert(apart(fr[t].0 as nat, fr[t].1 as nat, b, j));
        lemma_buddy(fr[t].0 as nat, k);
    }
    assert forall|f: nat| f < 16 implies covered(fr2, al2, f) by {
        assert(covered(fr, al, f));
        if exists|t: int| #![trigger fr[t]] 0 <= t < fr.len() && within(f, fr[t].0 as nat, fr[t].1 as nat) {
            let t = choose|t: int| #![trigger fr[t]] 0 <= t < fr.len() && within(f, fr[t].0 as nat, fr[t].1 as nat);
            assert(fr2[t] == fr[t]);
        } else {
            let c = choose|c: nat| #![trigger al.contains_key(c)] al.contains_key(c) && within(f, c, al[c]);
            if c == b && f >= b + h {
                assert(within(f, fr2[n].0 as nat, fr2[n].1 as nat));
            } else {
                assert(al2.contains_key(c) && within(f, c, al2[c]));
            }
        }
    }
}

// MILESTONE (optional: change or delete)
// Merging the allocated block (c, j) with its free buddy, free block i: the buddy leaves the
// list, and the lower of the two starts an allocated block of order j + 1.
proof fn lemma_merge(fr: Seq<(u64, u64)>, al: Map<nat, nat>, c: nat, j: nat, i: int)
    requires
        pool_ok(fr, al),
        al.contains_key(c),
        al[c] == j,
        j < 4,
        0 <= i < fr.len(),
        fr[i].0 == buddy(c, j),
        fr[i].1 == j,
    ensures
        !al.contains_key(fr[i].0 as nat),
        pool_ok(
            fr.remove(i),
            al.remove(c).insert(if c < fr[i].0 { c } else { fr[i].0 as nat }, j + 1),
        ),
{
    broadcast use lemma_pow2_pos;
    let bb = fr[i].0 as nat;
    let p = if c < bb { c } else { bb };
    let fr2 = fr.remove(i);
    let al2 = al.remove(c).insert(p, j + 1);
    lemma_buddy(c, j);
    if al.contains_key(bb) {
        assert(apart(bb, j, bb, al[bb]));
    }
    // WHY: a block apart from both halves is apart from their union, the order-(j+1) block.
    assert forall|x: int, d: nat| 0 <= x < fr2.len() && al2.contains_key(d)
        implies apart(fr2[x].0 as nat, fr2[x].1 as nat, d, al2[d]) by {
        let y = if x < i { x } else { x + 1 };
        if d == p {
            assert(apart(fr[y].0 as nat, fr[y].1 as nat, c, j));
            assert(apart(fr[y].0 as nat, fr[y].1 as nat, bb, j));
        }
    }
    assert forall|x: nat, y: nat| al2.contains_key(x) && al2.contains_key(y) && x != y
        implies apart(x, al2[x], y, al2[y]) by {
        if x == p {
            assert(apart(c, j, y, al[y]));
            assert(apart(bb, j, y, al[y]));
        } else if y == p {
            assert(apart(c, j, x, al[x]));
            assert(apart(bb, j, x, al[x]));
        }
    }
    assert forall|f: nat| f < 16 implies covered(fr2, al2, f) by {
        assert(covered(fr, al, f));
        if exists|t: int| #![trigger fr[t]] 0 <= t < fr.len() && within(f, fr[t].0 as nat, fr[t].1 as nat) {
            let t = choose|t: int| #![trigger fr[t]] 0 <= t < fr.len() && within(f, fr[t].0 as nat, fr[t].1 as nat);
            if t == i {
                assert(al2.contains_key(p) && within(f, p, al2[p]));
            } else if t < i {
                assert(fr2[t] == fr[t]);
            } else {
                assert(fr2[t - 1] == fr[t]);
            }
        } else {
            let d = choose|d: nat| #![trigger al.contains_key(d)] al.contains_key(d) && within(f, d, al[d]);
            if d == c {
                assert(al2.contains_key(p) && within(f, p, al2[p]));
            } else {
                assert(al2.contains_key(d) && al2[d] == al[d]);
            }
        }
    }
}

// MILESTONE (optional: change or delete)
// Releasing the allocated block (c, j) onto the free list, when its buddy is not free (or j is
// 4, the whole pool), keeps pool_ok without it in al.
proof fn lemma_release(fr: Seq<(u64, u64)>, al: Map<nat, nat>, c: nat, j: nat)
    requires
        pool_ok(fr, al),
        al.contains_key(c),
        al[c] == j,
        j < 4 ==> forall|t: int| #![trigger fr[t]]
            0 <= t < fr.len() ==> !(fr[t].0 == buddy(c, j) && fr[t].1 == j),
    ensures
        pool_ok(fr.push((c as u64, j as u64)), al.remove(c)),
{
    broadcast use lemma_pow2_pos;
    let fr2 = fr.push((c as u64, j as u64));
    let al2 = al.remove(c);
    let n = fr.len() as int;
    assert forall|x: int, y: int| 0 <= x < fr2.len() && 0 <= y < fr2.len() && x != y
        implies apart(fr2[x].0 as nat, fr2[x].1 as nat, fr2[y].0 as nat, fr2[y].1 as nat) by {
        if x == n {
            assert(apart(fr[y].0 as nat, fr[y].1 as nat, c, j));
        }
    }
    // WHY: buddy is its own inverse, so "c is not y's buddy" follows from "y is not c's".
    assert forall|t: int| #![trigger fr[t]] 0 <= t < n && fr[t].1 == j implies
        fr[t].0 != buddy(c, j) && c != buddy(fr[t].0 as nat, j) by {
        if j < 4 {
            lemma_buddy(fr[t].0 as nat, j);
        } else {
            lemma_mod_table(fr[t].0 as nat, j);
        }
    }
    assert forall|f: nat| f < 16 implies covered(fr2, al2, f) by {
        assert(covered(fr, al, f));
        if exists|t: int| #![trigger fr[t]] 0 <= t < fr.len() && within(f, fr[t].0 as nat, fr[t].1 as nat) {
            let t = choose|t: int| #![trigger fr[t]] 0 <= t < fr.len() && within(f, fr[t].0 as nat, fr[t].1 as nat);
            assert(fr2[t] == fr[t]);
        } else {
            let d = choose|d: nat| #![trigger al.contains_key(d)] al.contains_key(d) && within(f, d, al[d]);
            if d == c {
                assert(within(f, fr2[n].0 as nat, fr2[n].1 as nat));
            } else {
                assert(al2.contains_key(d) && al2[d] == al[d]);
            }
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Keep the carried block in self.alloc@, as if allocated, at its current order. Then both
    loops keep plain pool_ok, and each step is one lemma: the given lemma_take, then
    lemma_split per pass (alloc); lemma_merge per pass, then lemma_release (free). Inside the
    milestones the work is witnesses (R4, W1) and pair instances (R5), as in lemma_take.
H2. Split loop invariant: pool_ok(self.free@, self.alloc@), self.alloc@ ==
    old(self).alloc@.insert(b, j), b not a key of old(self).alloc@, k <= j <= 4, m == pow2(j).
    Coalescing loop: pool_ok, self.alloc@ == old(self).alloc@.remove(b).insert(c, j), c not a
    key of old(self).alloc@.remove(b), j <= 4, m == pow2(j); its ensures adds "no free
    (buddy(c, j), j)" when j < 4. The pair instance each lemma names is the old block's apart
    fact with the other block: apart(fr[y], b, j) in lemma_split, apart(fr[y], c, j) and
    apart(fr[y], bb, j) in lemma_merge.
H3. lemma_split's coalesced clause, with k = j - 1, h = pow2(k), n = fr.len():
      assert forall|t: int| #![trigger fr[t]] 0 <= t < n && fr[t].1 == k implies
          fr[t].0 != b && b + h != buddy(fr[t].0 as nat, k) by {
          assert(apart(fr[t].0 as nat, fr[t].1 as nat, b, j));
          lemma_buddy(fr[t].0 as nat, k);
      }
    In lemma_merge's covered block, a frame whose old witness is the key c (or the free buddy
    at index i) is now within the parent: assert(al2.contains_key(p) && within(f, p, al2[p]));
    free's buddy: let bb: u64 = if c % (m + m) == 0 { c + m } else { c - m };
*/
