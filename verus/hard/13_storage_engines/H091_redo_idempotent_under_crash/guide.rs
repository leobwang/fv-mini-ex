/* Guide for H091 (Redo is idempotent under a crash during recovery).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/13_storage_engines/H091_redo_idempotent_under_crash/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H091` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a ledger, not pages and a log).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, u32/u64, Vec and v@,
spec fn, proof fn), and M037's drop_last unfolding.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A ledger: bal holds account balances, and a transaction (acct, amt) adds amt to account acct
// when acct is an account (acct < bal.len()); otherwise it is ignored. post(bal, txs) posts the
// transactions in order. Like M037's sum it peels off the LAST transaction.
spec fn post(bal: Seq<int>, txs: Seq<(nat, int)>) -> Seq<int>
    decreases txs.len(),
{
    if txs.len() == 0 {
        bal
    } else {
        let b = post(bal, txs.drop_last());
        let (acct, amt) = txs.last();
        if acct < b.len() {
            b.update(acct as int, b[acct as int] + amt)
        } else {
            b
        }
    }
}

// best(s): the largest entry of s, or 0 when no entry is larger (so best of the empty sequence
// is 0). It also peels off the last entry.
spec fn best(s: Seq<int>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else if s.last() > best(s.drop_last()) {
        s.last()
    } else {
        best(s.drop_last())
    }
}

// zero_at: transactions that all move 0 leave every account as it was. (Proved like W1; R5 uses it.)
proof fn zero_at(bal: Seq<int>, txs: Seq<(nat, int)>, k: int)
    requires
        0 <= k < bal.len(),
        forall|j: int| 0 <= j < txs.len() ==> (#[trigger] txs[j]).1 == 0,
    ensures
        post(bal, txs)[k] == bal[k],
    decreases txs.len(),
{
    if txs.len() > 0 {
        zero_at(bal, txs.drop_last(), k);
        r1_len(bal, txs.drop_last());
    }
}

// ==== Part R ==================================================================================

// R1 · a recursive call inside a `proof fn` changes the CONTEXT: it is induction. To prove P(txs)
// about a recursive spec fn for every txs, call the lemma on txs.drop_last(): its ensures
// P(txs.drop_last()) becomes known, and the one-level unfolding of post(bal, txs) finishes P(txs).
// `decreases txs.len()` makes the call legal. Here P is "posting keeps the number of accounts".
proof fn r1_len(bal: Seq<int>, txs: Seq<(nat, int)>)
    ensures
        post(bal, txs).len() == bal.len(),
    decreases txs.len(),
{
    if txs.len() > 0 {
        // ? assert(post(bal, txs.drop_last()).len() == bal.len());
        r1_len(bal, txs.drop_last());  // ◀ R1
    }
}

// R2 · calling a lemma changes the CONTEXT with its ensures AT THE ARGUMENTS YOU PASS. Unfolding
// post(bal, txs) one level shows the test `acct < b.len()` on the intermediate b =
// post(bal, txs.drop_last()). Nothing is known about b's length until r1_len is called on exactly
// those arguments.
proof fn r2_last(bal: Seq<int>, txs: Seq<(nat, int)>, k: int)
    requires
        0 <= k < bal.len(),
        txs.len() > 0,
        txs.last().0 == k,
    ensures
        post(bal, txs)[k] == post(bal, txs.drop_last())[k] + txs.last().1,
{
    // ? assert(post(bal, txs.drop_last()).len() > k);
    r1_len(bal, txs.drop_last());  // ◀ R2
    // ? assert(post(bal, txs.skip(1)).len() == bal.len());
}

// R3 · `assert((a + b).drop_last() =~= a + b.drop_last());` changes the CONTEXT. To unfold a
// spec fn on a + b one level, the verifier needs "a + b without its last entry is a followed by
// b without its last entry". It does not see that by itself; `=~=` compares the two element by
// element. (a + b).last() == b.last() it knows already.
proof fn r3_append(a: Seq<int>, b: Seq<int>)
    ensures
        best(a + b) >= best(a),
    decreases b.len(),
{
    if b.len() > 0 {
        r3_append(a, b.drop_last());
        // ? assert((a + b).last() == b.last());
        assert((a + b).drop_last() =~= a + b.drop_last());  // ◀ R3
    }
}

// R4 · `assert forall|j: int| 0 <= j < s.len() - 1 implies #[trigger] s[j] == s.drop_last()[j] by {}`
// changes the CONTEXT: it bridges two quantifiers. The recursive call's forall fires only on
// terms s.drop_last()[j]; the goal's forall is about s[j]. The bridge mentions both, so for every
// j the call's fact about s.drop_last()[j] becomes a fact about s[j].
proof fn r4_each(s: Seq<int>)
    ensures
        forall|j: int| 0 <= j < s.len() ==> #[trigger] s[j] <= best(s),
    decreases s.len(),
{
    if s.len() > 0 {
        r4_each(s.drop_last());
        // ? assert(forall|j: int| 0 <= j < s.len() - 1 ==> s[j] <= best(s.drop_last()));
        assert forall|j: int| 0 <= j < s.len() - 1 implies #[trigger] s[j] == s.drop_last()[j] by {}  // ◀ R4
    }
}

// R5 · `assert forall|k: int| R(k) implies Q(k) by { lemma(…, k); }` changes the CONTEXT: it
// proves Q(k) for an arbitrary k, calling a per-index lemma for that k inside the block, and then
// ∀ k. R(k) ⟹ Q(k) is known. Here it gives the pointwise fact, and the ensures, an `==` between
// sequences written directly, is then proved element by element (with the lengths from R1).
proof fn r5_unchanged(bal: Seq<int>, txs: Seq<(nat, int)>)
    requires
        forall|j: int| 0 <= j < txs.len() ==> (#[trigger] txs[j]).1 == 0,
    ensures
        post(bal, txs) == bal,
{
    r1_len(bal, txs);
    assert forall|k: int| 0 <= k < bal.len() implies #[trigger] post(bal, txs)[k] == bal[k] by { zero_at(bal, txs, k); }  // ◀ R5
}

// R6 · `assert(b1 =~= b2);` changes the CONTEXT: from equal lengths and a pointwise forall it
// makes b1 == b2 known. Only an `==` lets the verifier replace b1 by b2 inside another term such
// as post(b1, txs); a forall over indices does not.
proof fn r6_rewrite(b1: Seq<int>, b2: Seq<int>, txs: Seq<(nat, int)>)
    requires
        b1.len() == b2.len(),
        forall|k: int| 0 <= k < b1.len() ==> b1[k] == b2[k],
    ensures
        post(b1, txs) == post(b2, txs),
{
    // ? assert(b1 == b2);
    assert(b1 =~= b2);  // ◀ R6
}

// R7 · `assert(s =~= s.take(i) + s.skip(i));` changes the CONTEXT: s.take(i) is the first i
// entries and s.skip(i) the rest. The verifier knows each one's entries, but not that the two
// glued together are s; after the step a lemma about a + b applies to s.
proof fn r7_prefix(s: Seq<int>, i: int)
    requires
        0 <= i <= s.len(),
    ensures
        best(s) >= best(s.take(i)),
{
    assert(s =~= s.take(i) + s.skip(i));  // ◀ R7
    r3_append(s.take(i), s.skip(i));
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 with two starting points: two ledgers that agree on account k still agree on k
// after posting the same transactions. Stating the lemma for any two starts b1, b2 is what lets
// the recursive call apply: the intermediate ledgers post(b1, txs.drop_last()) and
// post(b2, txs.drop_last()) are again two starts that agree on k. The test `acct < b.len()` is
// read on both, so both lengths are needed (R2).
proof fn w1_same(b1: Seq<int>, b2: Seq<int>, txs: Seq<(nat, int)>, k: int)
    requires
        b1.len() == b2.len(),
        0 <= k < b1.len(),
        b1[k] == b2[k],
    ensures
        post(b1, txs)[k] == post(b2, txs)[k],
    decreases txs.len(),
{
    if txs.len() > 0 {
        w1_same(b1, b2, txs.drop_last(), k);  // ◀ W1
        r1_len(b1, txs.drop_last());  // ◀ W1
        r1_len(b2, txs.drop_last());  // ◀ W1
    }
}

} // verus!
