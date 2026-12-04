/* Guide for H026 (Sparse set (Briggs-Torczon)).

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
  - From a terminal: `tools/check-file verus/hard/04_structs_view_type_invariants/H026_sparse_set_briggs_torczon/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H026` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs with "not a problem file"): to try a SKELETON checkpoint in
    problem.rs, edit problem.rs in place, save, and undo afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sparse or dense arrays, no
members, no universe).
Assumed: Verus basics (fn, requires/ensures, structs, Vec and v@, Seq and Set, spec fn, proof fn,
proof { } blocks, assert forall, &mut self with old/final), Rust modules (`mod m { pub ... }`,
private fields), impl View (E088), use_type_invariant (E089), writing inv (E090) and taking a
Vec out of a type-invariant struct with std::mem::swap (M052).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// R1–R3 and W1 work on plain Seqs and Sets: ticket numbers in a queue, the taken seats of a bus,
// prefixes of a Seq. R4, R5, R7 and W2 work on a library lending desk, the struct Desk below:
// slots 0..n of `book` hold the ids of the books on loan, and due[b] is book b's due day. Its
// type invariant asks that every book on loan has an id below due.len() and a due day > 0.
// Nothing is asked of book[i] for i >= n, or of due[b] for a book b that is not on loan: those
// cells are leftovers that nobody reads.
mod library {
    use vstd::prelude::*;
    use vstd::set_lib::lemma_len_subset;

    // ==== Part R ==================================================================================

    // R1 · `t.unique_seq_to_set();` (requires t.no_duplicates()) changes the CONTEXT: afterwards
    // t.to_set().len() == t.len(). Set sizes are never compared with Seq lengths by themselves.
    // Here no_duplicates is known without help (the probe): from t[i] == t[j] the verifier gets
    // i == t[i] / 10 == t[j] / 10 == j, because the requires gives a left inverse of t. The
    // guide's object: a queue of ticket numbers, where the ticket at position i lies in
    // [10i, 10i + 9].
    proof fn r1_ticket_count(t: Seq<u32>)
        requires
            forall|i: int| 0 <= i < t.len() ==> #[trigger] t[i] / 10 == i,
        ensures
            t.to_set().len() == t.len(),
    {
        // ? assert(t.no_duplicates());
        t.unique_seq_to_set();  // ◀ R1
    }

    // R2 · pigeonhole: `lemma_len_subset(a, b);` (requires a.subset_of(b)) changes the CONTEXT:
    // afterwards a.len() <= b.len(). `Set::<usize>::range(lo, hi)` is the set of usize values in
    // [lo, hi); its membership and its size hi - lo are known by default. Both bounds have the
    // element type (`Set::<A>::range(lo: A, hi: A)`): here usize, so a nat bound needs `as usize`. The subset fact is
    // proved automatically from the requires here. The guide's object: the taken seats of a bus
    // with seats 0..29; a free seat x below 30 means that fewer than 30 are taken.
    proof fn r2_free_seat(taken: Set<usize>, x: usize)
        requires
            forall|y: usize| taken.contains(y) ==> y < 30,
            x < 30,
            !taken.contains(x),
        ensures
            taken.len() < 30,
    {
        // ? assert(Set::<usize>::range(0, 30).len() == 30);
        // ? assert(taken.insert(x).len() == taken.len() + 1);
        lemma_len_subset(taken.insert(x), Set::<usize>::range(0, 30));  // ◀ R2
    }

    // R3 · `s.to_set().contains(y)` is `s.contains(y)`, an `exists`: some k with s[k] == y. To PROVE
    // it about a subrange, write the witness as an entry of that very subrange,
    // `assert(t.subrange(0, m)[k] == y);`: that term triggers the to_set facts. To USE a known
    // contains, `let k = choose|k: int| … && #[trigger] t.subrange(0, m)[k] == y;` names a witness
    // k, and an assert at the matching entry of the other subrange proves the goal. Both change
    // the CONTEXT.
    proof fn r3_witness(t: Seq<u32>, m: int, k: int)
        requires
            0 <= k < m <= t.len(),
        ensures
            t.subrange(0, m).to_set().contains(t[k]),
    {
        assert(t.subrange(0, m)[k] == t[k]);  // ◀ R3
    }

    proof fn r3_choose(t: Seq<u32>, m: int, y: u32)
        requires
            0 <= m < t.len(),
            t.subrange(0, m).to_set().contains(y),
        ensures
            t.subrange(1, m + 1).to_set().contains(y) || t[0] == y,
    {
        let k = choose|k: int| 0 <= k < m && #[trigger] t.subrange(0, m)[k] == y;
        if k > 0 {
            assert(t.subrange(1, m + 1)[k - 1] == y);  // ◀ R3
        }
    }

    pub struct Desk {
        book: Vec<usize>,
        due: Vec<u32>,
        n: usize,
    }

    impl Desk {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            &&& self.n <= self.book.len()
            &&& forall|i: int| 0 <= i < self.n ==> #[trigger] self.book[i] < self.due.len() && self.due[self.book[i] as int] > 0
        }

        // R4 · an IndexMut write `self.v[i] = e;` on a Vec field of a type-invariant struct adds a
        // GOAL that is checked at the end of the call to vec_index_mut, BEFORE e is stored: inv of
        // the struct with cell i holding ANY value. So the write verifies exactly when inv does
        // not constrain cell i at that moment. book[n], the first slot past the books on loan, is
        // free. A live slot is constrained even when the new value is good (the probe: b has a
        // due day, and the write is still refused). So lower the count first: slot n - 1 is then
        // not live and the write passes. The step restores the count, and that assignment
        // re-checks inv once, with b in the slot (E089). Commenting out `self.n = n - 1;` gives
        // the probe's error on the write. The guide's object: reshelve, i.e. replace the last
        // book on loan with b.
        fn r4_reshelve(&mut self, b: usize)
            requires
                0 < old(self).n,
                b < old(self).due.len(),
                old(self).due[b as int] > 0,
            ensures
                final(self).n == old(self).n,
                final(self).book[old(self).n - 1] == b,
        {
            proof { use_type_invariant(&*self); }
            let n = self.n;
            // ? self.book[n - 1] = b;
            self.n = n - 1;
            self.book[n - 1] = b;
            self.n = n;  // ◀ R4
        }

        // R5 · to write a cell that inv constrains only through the live slots (due[b] is
        // constrained when some book[i] == b with i < n), first show that no live slot holds b:
        // `assert forall|i: int| 0 <= i < n implies self.book[i] != b by { … }`. It changes the
        // CONTEXT, and the IndexMut goal of R4 then holds. The requires speaks of the subrange's
        // to_set, so inside the block name the subrange entry at i: that is the term the to_set
        // facts are about (R3).
        fn r5_stamp(&mut self, b: usize, d: u32)
            requires
                b < old(self).due.len(),
                !old(self).book@.subrange(0, old(self).n as int).to_set().contains(b),
            ensures
                final(self).due@ == old(self).due@.update(b as int, d),
        {
            proof { use_type_invariant(&*self); }
            // ? self.due[b] = d;
            assert forall|i: int| 0 <= i < self.n implies self.book[i] != b by {
                assert(self.book@.subrange(0, self.n as int)[i] == self.book[i]);  // ◀ R5
            }
            self.due[b] = d;
        }
    }

    // R6 · `s.lemma_push_to_set_commute(y);` changes the CONTEXT: afterwards
    // s.push(y).to_set() == s.to_set().insert(y). For a longer prefix, first say that it IS the
    // shorter one pushed with the next entry, with `=~=`.
    proof fn r6_one_more(t: Seq<u32>, m: int)
        requires
            0 <= m < t.len(),
        ensures
            t.subrange(0, m + 1).to_set() == t.subrange(0, m).to_set().insert(t[m]),
    {
        assert(t.subrange(0, m + 1) =~= t.subrange(0, m).push(t[m]));  // ◀ R6
        t.subrange(0, m).lemma_push_to_set_commute(t[m]);  // ◀ R6
    }

    impl Desk {
        // R7 · when inv ties two fields together (here n and book.len()), taking one field out
        // with `std::mem::swap(&mut self.book, &mut v);` is refused: inv is checked at the end of
        // the call to core::mem::swap, and an empty book breaks n <= book.len(). Swap the WHOLE
        // struct with a valid placeholder instead, destructure, change the locals, and rebuild
        // with one literal, which adds the GOAL inv of its fields, checked once. Without the
        // rebuild, self keeps the placeholder. Even writing a live slot's own book back into it,
        // in place, is refused (the second probe): the cell is constrained (R4). R4's in-place
        // route (lower n below both slots, write, restore n) would also work here; R7 is the
        // route that needs no count to lower, and checks inv once at the literal.
        fn r7_swap_slots(&mut self, i: usize, j: usize)
            requires
                i < old(self).n,
                j < old(self).n,
            ensures
                final(self).n == old(self).n,
                final(self).book@ == old(self).book@.update(i as int, old(self).book[j as int]).update(j as int, old(self).book[i as int]),
        {
            proof { use_type_invariant(&*self); }
            // ? let mut v: Vec<usize> = Vec::new(); std::mem::swap(&mut self.book, &mut v);
            // ? let t = self.book[i]; self.book[i] = t;
            let mut tmp = Desk { book: Vec::new(), due: Vec::new(), n: 0 };
            std::mem::swap(self, &mut tmp);
            let Desk { mut book, due, n } = tmp;
            let bi = book[i];
            let bj = book[j];
            book.set(i, bj);
            book.set(j, bi);
            *self = Desk { book, due, n };  // ◀ R7
        }
    }

    // ==== Part W ==================================================================================

    // W1 · R3 twice, inside `assert forall|z| A(z) <==> B(z) by { … }`: a set equality between two
    // to_sets, one direction per `if`, each choosing a witness on one side and asserting it on the
    // other. Replacing entry j of a Seq of distinct numbers by a new number y removes t[j] from
    // the set and adds y. (The direction from the updated Seq is proved without help here.)
    proof fn w1_replace(t: Seq<u32>, j: int, y: u32)
        requires
            t.no_duplicates(),
            0 <= j < t.len(),
        ensures
            t.update(j, y).to_set() == t.to_set().remove(t[j]).insert(y),
    {
        assert forall|z: u32| t.update(j, y).contains(z) <==> t.to_set().remove(t[j]).insert(y).contains(z) by {
            if t.to_set().remove(t[j]).insert(y).contains(z) && z != y {
                let k = choose|k: int| 0 <= k < t.len() && #[trigger] t[k] == z;
                assert(t.update(j, y)[k] == z);  // ◀ W1
            }
            if z == y {
                assert(t.update(j, y)[j] == y);  // ◀ W1
            }
        }
    }

    // W2 · R4 + R5: lend book b with due day d, all in place. No live slot holds b (R5), so the
    // IndexMut write to due[b] passes; slot n is past the books on loan, so the write to book[n]
    // passes (R4). Then `self.n = n + 1;` re-checks inv with slot n live: book[n] == b, and
    // due[b] == d > 0. Counting first is refused (the first probe): slot n would be live while it
    // still holds a leftover, and the write to due[b] after it is refused too. The second probe
    // overwrites due[b] with 0 (still legal, b is not on loan yet), and then the count is refused.
    impl Desk {
        fn w2_lend(&mut self, b: usize, d: u32)
            requires
                old(self).n < old(self).book.len(),
                b < old(self).due.len(),
                d > 0,
                !old(self).book@.subrange(0, old(self).n as int).to_set().contains(b),
            ensures
                final(self).n == old(self).n + 1,
                final(self).book[old(self).n as int] == b,
        {
            proof { use_type_invariant(&*self); }
            let n = self.n;
            assert forall|i: int| 0 <= i < n implies self.book[i] != b by {
                assert(self.book@.subrange(0, n as int)[i] == self.book[i]);  // ◀ W2
            }
            // ? self.n = n + 1;
            self.due[b] = d;
            // ? self.due[b] = 0;
            self.book[n] = b;
            self.n = n + 1;
        }
    }
}

} // verus!
