/* Guide for H110 (Continuous batching with preemption).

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
  - From a terminal: `tools/check-file verus/hard/16_ml_llm_systems/H110_batch_scheduler_preemption/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H110` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit problem.rs in place and restore it. (A copy saved outside
    the problem folders also works: `./check --scratch <file>` verifies it with the learner's
    settings and no spec check, and tools/check-file does that for any other .rs file.)
  - `./check -v verus H110` checks problem.rs and prints its whole output. Plain `./check` keeps
    only the last lines, and hides the trigger notes that Verus prints for the foralls.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a library: books move between
a returns cart and a shelf with a fixed amount of room, standing in for the two queues and the
free KV blocks; a book's isbn stands in for a request's id, its pages for the blocks it holds).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, u32,
Vec and v@, spec fn, proof fn, structs with &mut self methods and old/final), unfolding a
drop_last spec fn with =~= (M037), FCFS admission with two budgets (M195), a struct invariant
kept by &mut self methods (M192).
*/
use vstd::prelude::*;
use vstd::seq_lib::lemma_seq_union_to_multiset_commutative;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A book has an isbn and a page count. pages(s) is the total page count of the books in s; like
// most recursive spec fns on sequences it peels off the LAST book. isbns(s) lists the isbns.
struct Book {
    isbn: u32,
    pages: u32,
}

spec fn pages(s: Seq<Book>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { pages(s.drop_last()) + s.last().pages }
}

spec fn isbns(s: Seq<Book>) -> Seq<u32> {
    s.map_values(|b: Book| b.isbn)
}

// A library: books come back on the returns cart and go onto one shelf that holds 1000 pages.
// room is what is left. ok(): the shelf's pages and room add up to 1000, and no isbn appears
// twice among the cart and the shelf.
struct Library {
    cart: Vec<Book>,
    shelf: Vec<Book>,
    room: u32,
}

impl Library {
    spec fn ok(&self) -> bool {
        &&& self.room + pages(self.shelf@) == 1000
        &&& isbns(self.cart@ + self.shelf@).no_duplicates()
    }
}

// ==== Part R ==================================================================================

// R1 · a proof fn that calls itself on s.drop_last() changes the CONTEXT by induction: the
// recursive call's ensures is the fact for the shorter sequence. To use it for s.update(i, b),
// say what dropping the last element of the updated sequence is: when i is the last index the
// update disappears; otherwise it is the update of the shorter sequence. Each case is one =~=.
proof fn r1_update(s: Seq<Book>, i: int, b: Book)
    requires
        0 <= i < s.len(),
    ensures
        pages(s.update(i, b)) == pages(s) - s[i].pages + b.pages,
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.update(i, b).drop_last() =~= s.drop_last());  // ◀ R1
    } else {
        assert(s.update(i, b).drop_last() =~= s.drop_last().update(i, b));  // ◀ R1
        r1_update(s.drop_last(), i, b);  // ◀ R1
    }
}

// R2 · a sum of u32 values is >= 0, but the verifier does not know that for a recursive spec fn:
// it needs an induction (R1's shape, with no case split). The fact changes the GOAL of an exec
// `+` on a u32 field: once pages(rest) >= 0 is known, room + p <= 1000 and cannot overflow.
proof fn r2_nonneg(s: Seq<Book>)
    ensures
        pages(s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        r2_nonneg(s.drop_last());  // ◀ R2
    }
}

fn r2_take_back(lib: &mut Library)
    requires
        old(lib).ok(),
        old(lib).shelf.len() > 0,
    ensures
        final(lib).room == old(lib).room + old(lib).shelf@.last().pages,
{
    let b = lib.shelf.pop().unwrap();
    // ? assert(pages(lib.shelf@) >= 0);
    proof { r2_nonneg(lib.shelf@); }  // ◀ R2
    lib.room = lib.room + b.pages;
}

// R3 · isbns(cart@ + shelf@) is a map over a concatenation. After a Vec change (set, pop,
// insert, remove, push) the verifier knows the new Vec's view, but it does not rewrite the map
// by itself. `assert(isbns(new) =~= …)` changes the CONTEXT: it compares the two sequences entry
// by entry, and afterwards they are equal, so a fact about one (no_duplicates) holds for the
// other. Here a book is re-bound in place: same isbn, more pages.
fn r3_rebind(lib: &mut Library, i: usize)
    requires
        isbns(old(lib).cart@ + old(lib).shelf@).no_duplicates(),
        i < old(lib).shelf.len(),
        old(lib).shelf[i as int].pages < 1000,
    ensures
        isbns(final(lib).cart@ + final(lib).shelf@).no_duplicates(),
{
    let ghost before = lib.shelf@;
    let b = Book { isbn: lib.shelf[i].isbn, pages: lib.shelf[i].pages + 1 };
    lib.shelf.set(i, b);
    assert(isbns(lib.cart@ + lib.shelf@) =~= isbns(lib.cart@ + before));  // ◀ R3
}

// R4 · no_duplicates and multisets. `s.lemma_multiset_has_no_duplicates()` (requires
// s.no_duplicates()) changes the CONTEXT: every value in s.to_multiset() has count 1.
// `t.lemma_multiset_has_no_duplicates_conv()` goes back: from "every count is 1" to
// t.no_duplicates() (its requires is that fact, for t). So equal multisets carry no_duplicates
// from s to t.
proof fn r4_transfer(s: Seq<u32>, t: Seq<u32>)
    requires
        s.no_duplicates(),
        s.to_multiset() == t.to_multiset(),
    ensures
        t.no_duplicates(),
{
    s.lemma_multiset_has_no_duplicates();  // ◀ R4
    t.lemma_multiset_has_no_duplicates_conv();  // ◀ R4
}

// R5 · `lemma_seq_union_to_multiset_commutative(a, b)` (use vstd::seq_lib::…) changes the
// CONTEXT: (a + b).to_multiset() == (b + a).to_multiset(). Nothing about to_multiset of a
// concatenation is known without it.
proof fn r5_swap(a: Seq<u32>, x: u32)
    ensures
        (seq![x] + a).to_multiset() == (a + seq![x]).to_multiset(),
{
    // ? assert((seq![x] + a).to_multiset() =~= (a + seq![x]).to_multiset());
    lemma_seq_union_to_multiset_commutative(seq![x], a);  // ◀ R5
}

// R6 · a call to a &mut self method changes the CONTEXT to exactly its ensures, read with
// old(self) as the object before the call and final(self) as the object after it. Nothing else
// about the object is known after the call: not even a field the method does not touch, unless
// an ensures says so. A `let ghost` copy taken before the call names the old value.
impl Library {
    fn take_last(&mut self) -> (b: Book)
        requires
            old(self).shelf.len() > 0,
        ensures
            final(self).shelf@ == old(self).shelf@.drop_last(),
            final(self).cart@ == old(self).cart@,  // ◀ R6
            b == old(self).shelf@.last(),
    {
        self.shelf.pop().unwrap()
    }
}

fn r6_call(lib: &mut Library)
    requires
        old(lib).shelf.len() > 0,
    ensures
        final(lib).cart@ == old(lib).cart@,
        final(lib).shelf.len() == old(lib).shelf.len() - 1,
{
    let ghost before = lib.shelf@;
    let b = lib.take_last();
    // ? assert(b == before.last());
    // ? assert(lib.room == old(lib).room);
}

// R7 · `loop { … }` with `invariant` and `ensures`, and a ghost counter. A loop that stops for
// more than one reason is a `loop` with a `break` per reason. Its `ensures` must hold at every
// break and is all the code after the loop knows (with the invariant). A ghost counter
// `let ghost mut k: int` counts what the loop did, for the invariant to talk about; it changes
// only in a `proof { … }` block.
fn r7_count_short(v: &Vec<u32>, limit: u32) -> (c: usize)
    ensures
        c <= v.len(),
        forall|j: int| 0 <= j < c ==> v[j] <= limit,
        c == v.len() || v[c as int] > limit,
{
    let mut c: usize = 0;
    let ghost mut k: int = 0;
    loop
        invariant
            c <= v.len(),
            k == c,
            forall|j: int| 0 <= j < c ==> v[j] <= limit,
        ensures
            c <= v.len(),
            forall|j: int| 0 <= j < c ==> v[j] <= limit,
            c == v.len() || v[c as int] > limit,  // ◀ R7
        decreases v.len() - c,
    {
        if c == v.len() || v[c] > limit {
            break;
        }
        c = c + 1;
        proof { k = k + 1; }  // ◀ R7
    }
    c
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4 + R5: shelve the book at the front of the cart (cart.remove(0), then
// shelf.push), and keep ok(). The room: subtract the book's pages (checked to fit), then unfold
// pages(shelf) one book (M037's =~=). The isbns: cart ++ shelf was [x] + rest and is now
// rest + [x]; name both with =~= (R3), then swap them through multisets (R5, R4).
fn w1_shelve_front(lib: &mut Library) -> (moved: bool)
    requires
        old(lib).ok(),
    ensures
        final(lib).ok(),
{
    if lib.cart.len() == 0 || lib.cart[0].pages > lib.room {
        return false;
    }
    let ghost c0 = lib.cart@;
    let ghost s0 = lib.shelf@;
    let b = lib.cart.remove(0);
    lib.room = lib.room - b.pages;
    lib.shelf.push(b);
    assert(lib.shelf@.drop_last() =~= s0);  // ◀ W1
    assert(isbns(c0 + s0) =~= seq![b.isbn] + isbns(lib.cart@ + s0));  // ◀ W1
    assert(isbns(lib.cart@ + lib.shelf@) =~= isbns(lib.cart@ + s0) + seq![b.isbn]);  // ◀ W1
    proof {
        let rest = isbns(lib.cart@ + s0);
        lemma_seq_union_to_multiset_commutative(seq![b.isbn], rest);  // ◀ W1
        (seq![b.isbn] + rest).lemma_multiset_has_no_duplicates();  // ◀ W1
        (rest + seq![b.isbn]).lemma_multiset_has_no_duplicates_conv();  // ◀ W1
    }
    true
}

// W2 · R1 + R3 + a loop over a Vec rewritten in place with set: every shelf book gets a 2-page
// cover, paid from room. Invariants: ok() (the sum equation and the isbns), the prefix already
// covered, the rest untouched (each against the ghost copy s0). In the body: R1's lemma on the
// list before the set, then R3's =~= after it.
fn w2_cover_all(lib: &mut Library)
    requires
        old(lib).ok(),
        old(lib).room >= 2 * old(lib).shelf.len(),
        forall|j: int| 0 <= j < old(lib).shelf.len() ==> old(lib).shelf[j].pages < 1000,
    ensures
        final(lib).ok(),
        final(lib).shelf.len() == old(lib).shelf.len(),
{
    let ghost s0 = lib.shelf@;
    let n = lib.shelf.len();
    let mut i: usize = 0;
    while i < n
        invariant
            lib.ok(),
            n == lib.shelf.len(),
            n == s0.len(),
            i <= n,
            lib.room >= 2 * (n - i),  // ◀ W2
            forall|j: int| 0 <= j < i ==> lib.shelf[j].pages == s0[j].pages + 2,
            forall|j: int| i <= j < n ==> lib.shelf[j] == s0[j],  // ◀ W2
            forall|j: int| i <= j < n ==> lib.shelf[j].pages < 1000,  // ◀ W2
        decreases n - i,
    {
        let ghost before = lib.shelf@;
        let b = Book { isbn: lib.shelf[i].isbn, pages: lib.shelf[i].pages + 2 };
        proof { r1_update(before, i as int, b); }  // ◀ W2
        lib.shelf.set(i, b);
        lib.room = lib.room - 2;
        assert(isbns(lib.cart@ + lib.shelf@) =~= isbns(lib.cart@ + before));  // ◀ W2
        i = i + 1;
    }
}

} // verus!
