// M226 | Data before flag on one RC queue pair | 15-20 min | recursive spec fn over a Seq prefix, Map insert and dom, take and drop_last with =~=, proof by induction on a prefix length, strengthening a statement that is not inductive, one forall per fact
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC transport only (verbs RDMA WRITE, RDMA READ, SEND,
//   8-byte atomics); this problem is the "data, then flag" idiom on one RC queue pair (QP). For
//   each message i = 0, 1, ..., data.len() - 1 the requester posts (queues) an RDMA WRITE of
//   data[i] to the message's own slot in the responder's memory, address i, and then an RDMA WRITE
//   of i + 1 to the flag address flag() = -1 (negative, so it never collides with a slot).
//   prog(data) is that sequence of 2 * data.len() writes, each a Write { addr, val }. The
//   responder's memory is a Map<int, int> from address to value; init() holds only flag() => 0.
//   apply(m, ops) applies the writes ops to m in order, one m.insert(addr, val) each. The model's
//   ordering rule (frozen; it models common hardware and is stronger than what IBA promises): the
//   writes of one RC QP are placed in post order, the order the requester queued them, so at any
//   moment the memory is placed(data, k), the first k writes of prog(data) applied to init(), for
//   some 0 <= k <= prog(data).len(). Prove lemma_flag_covers_data: a poller that reads the flag
//   value j + 1 finds every slot i with 0 <= i <= j written (in the map's domain) and holding
//   data[i].
//
// GUIDE
//   Entries R1–R4 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct Write {
    addr: int,
    val: int,
}
// END SPEC

/* SKELETON · lemma_flag_covers_data
  1. Induction on k does not work on this statement as it is. Its hypothesis at k - 1 is about
     whatever value the flag had then, and nothing says what that value was (R4). Write a helper
     proof fn of your own, say lemma_prefix(data: Seq<int>, k: int) with
     requires 0 <= k <= prog(data).len(), whose ensures says what placed(data, k) holds, each
     part a formula in k:                                                                     R4
       the flag's value               how many flag writes are among the first k writes
       which slots are written        a bound on i in terms of k (slot i is written by write
                                      number 2 * i, counting from 0)
       what a written slot holds      data[i]
     Write the last two as two separate foralls, not one forall over a conjunction (Traps).
  2. Prove the helper by induction on k (decreases k): when k > 0, call it at k - 1.        R3 W1
  3. In the same branch, unfold apply one step: say that the first k writes without the last one
     are the first k - 1 writes (=~= on take and drop_last). Nothing else: the solver works out
     that write k - 1 is a data write when k - 1 is even and a flag write when it is odd, and
     that the insert leaves every other address alone (slots are >= 0, the flag is -1).  R2 R1
  4. The lemma itself: call the helper at k. The flag reads j + 1, so the flag formula at k is
     j + 1, and every i <= j then lies in the written range.
  Checkpoints. Without step 3's =~= assert, or without step 2's call: "postcondition not
  satisfied" on the helper's flag clause and on its dom().contains(i) forall. Without the flag
  clause in the helper: "postcondition not satisfied" on its dom().contains(i) forall and on the
  ensures of lemma_flag_covers_data. One forall over a conjunction (dom().contains(i) && … ==
  data[i]) in the helper: "postcondition not satisfied" on that forall. The notes "not all
  errors may have been reported" and "recommendation not met" next to these errors are harmless.
*/
// BEGIN SPEC
spec fn flag() -> int {
    -1
}

spec fn init() -> Map<int, int> {
    map![flag() => 0]
}

spec fn prog(data: Seq<int>) -> Seq<Write> {
    Seq::new(
        2 * data.len(),
        |p: int|
            if p % 2 == 0 {
                Write { addr: p / 2, val: data[p / 2] }
            } else {
                Write { addr: flag(), val: p / 2 + 1 }
            },
    )
}

spec fn apply(m: Map<int, int>, ops: Seq<Write>) -> Map<int, int>
    decreases ops.len(),
{
    if ops.len() == 0 {
        m
    } else {
        apply(m, ops.drop_last()).insert(ops.last().addr, ops.last().val)
    }
}

spec fn placed(data: Seq<int>, k: int) -> Map<int, int> {
    apply(init(), prog(data).take(k))
}

proof fn lemma_flag_covers_data(data: Seq<int>, k: int, j: int)
    requires
        0 <= k <= prog(data).len(),
        placed(data, k)[flag()] == j + 1,
    ensures
        forall|i: int| 0 <= i <= j ==> placed(data, k).dom().contains(i) && placed(data, k)[i] == data[i],
// END SPEC
{
    lemma_prefix(data, k);
}

// The statement strengthened: what the first k writes leave, each part a formula in k.
proof fn lemma_prefix(data: Seq<int>, k: int)
    requires
        0 <= k <= prog(data).len(),
    ensures
        placed(data, k)[flag()] == k / 2,
        // WHY: two foralls. In one forall over `dom().contains(i) && … == data[i]` the trigger is
        // data[i] alone, so the hypothesis from the call at k - 1 never fires for the dom part.
        forall|i: int| 0 <= i && 2 * i < k ==> placed(data, k).dom().contains(i),
        forall|i: int| 0 <= i && 2 * i < k ==> placed(data, k)[i] == data[i],
    decreases k,
{
    if k > 0 {
        lemma_prefix(data, k - 1);
        // WHY: apply peels off the last write; this lets it unfold onto placed(data, k - 1).
        assert(prog(data).take(k).drop_last() =~= prog(data).take(k - 1));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The statement is not inductive (R4). Prove a stronger helper about placed(data, k) by
    induction on k, as in W1 (R3), then call it once.
H2. After k writes the flag holds the number of flag writes so far, k / 2; slot i is written as
    soon as write 2 * i is placed, so for 2 * i < k. Two foralls: one for dom().contains(i), one
    for the value. Induction step: the call at k - 1 and R2's =~= on take(k).drop_last().
H3. proof fn lemma_prefix(data: Seq<int>, k: int)
        requires 0 <= k <= prog(data).len(),
        ensures placed(data, k)[flag()] == k / 2,
            forall|i: int| 0 <= i && 2 * i < k ==> placed(data, k).dom().contains(i),
            forall|i: int| 0 <= i && 2 * i < k ==> placed(data, k)[i] == data[i],
        decreases k,
    and in lemma_flag_covers_data the one line lemma_prefix(data, k);
*/
