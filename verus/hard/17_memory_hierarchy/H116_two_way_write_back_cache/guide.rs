/* Guide for H116 (Two-way write-back cache with flush).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet).
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part
    the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/17_memory_hierarchy/H116_two_way_write_back_cache/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H116` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (a reading room:
a book of pages, trays and boards that copy pages out of it, a row of lamps). No cache, no sets,
no ways, no LRU.
Assumed: Verus basics (structs, &mut self with old/final, Vec and v@, spec fn, proof fn,
for loops with invariants), M207 (a view spec fn over a struct, a well_formed that the
operations keep, calling a &mut self fn and knowing only its ensures).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A book of 32 pages (page numbers p < 32), each page a u64. Desks, trays and boards hold
// copies of pages; what a reader sees is the copy where there is one, else the book.

// ==== Part R ==================================================================================

// R1 · the conjuncts of an invariant you write change the CONTEXT of every fn that requires it:
// they are all it knows about the struct. A length conjunct makes reads at an index in range;
// a range conjunct on the VALUES stored in one Vec makes them usable as an index into another.
pub struct Desk {
    pub page: Vec<u64>,
    pub book: Vec<u64>,
}

impl Desk {
    pub open spec fn r1_ok(&self) -> bool {
        &&& self.page.len() == 4  // ◀ R1
        &&& self.book.len() == 32
        &&& forall|k: int| 0 <= k < 4 ==> #[trigger] self.page[k] < 32  // ◀ R1
    }

    fn r1_peek(&self, k: usize) -> (r: u64)
        requires
            self.r1_ok(),
            k < 4,
        ensures
            r == self.book[self.page[k as int] as int],
    {
        self.book[self.page[k] as usize]
    }
}

// R2 · a clause "every entry that is not excused equals its backing copy" changes the CONTEXT
// of an operation that DROPS an entry: the reader's view does not change, because what was
// shown equals what will be shown. The excuse (here `edited`: changed since it was copied)
// marks the entries the clause says nothing about; those may not simply be dropped.
pub struct Tray {
    pub used: bool,
    pub edited: bool,
    pub page: u64,
    pub text: u64,
    pub book: Vec<u64>,
}

impl Tray {
    pub open spec fn r2_seen(&self) -> Seq<u64> {
        Seq::new(32, |p: int| if self.used && self.page == p { self.text } else { self.book[p] })
    }

    pub open spec fn r2_ok(&self) -> bool {
        &&& self.book.len() == 32
        &&& self.page < 32
        &&& self.used && !self.edited ==> self.text == self.book[self.page as int]  // ◀ R2
    }

    fn r2_put_away(&mut self)
        requires
            old(self).r2_ok(),
            !old(self).edited,
        ensures
            final(self).r2_ok(),
            final(self).r2_seen() == old(self).r2_seen(),
    {
        self.used = false;
    }
}

// R3 · `assert(v[lane(r, 0)] != v[lane(r, 1)]);` changes the CONTEXT: it instantiates a
// quantified clause at one value r. A forall is used only where a term matching its trigger
// appears. Here the trigger is v[lane(r, 0)], and the facts mention v[i] and v[j]: equal
// values, but not that shape, so the clause stays unused until a line mentions it. The
// assert asks for the clause at r = i % 8, and afterwards the contradiction is known.
// lane(r, k) = r + 8 * k: entry r of lane k (k < 2) in a 16-entry Seq.
pub open spec fn lane(r: int, k: int) -> int {
    r + 8 * k
}

// apart(v): the two lanes of a row never hold the same value.
pub open spec fn apart(v: Seq<u64>) -> bool {
    forall|r: int| 0 <= r < 8 ==> #[trigger] v[lane(r, 0)] != v[lane(r, 1)]
}

proof fn r3_same_row(v: Seq<u64>, i: int, j: int)
    requires
        v.len() == 16,
        apart(v),
        0 <= i < 16,
        0 <= j < 16,
        i % 8 == j % 8,
        v[i] == v[j],
    ensures
        i == j,
{
    if i != j {
        // ? assert(false);
        assert(v[lane(i % 8, 0)] != v[lane(i % 8, 1)]);  // ◀ R3
    }
}

// R4 · `assert forall|j| R(j) implies Q(j) by { … }` changes the CONTEXT: after a `set` that
// moved a backing word, it re-proves a forall clause for every j at once. Inside the block j
// is arbitrary and R(j) is known; split on whether j's backing word is the one that moved,
// and in that case call the lemma that rules it out (only entry i backs onto that word).
// `old(self)` passes the state before the set, where the invariant still held.
pub struct Board {
    pub key: Vec<u64>,
    pub val: Vec<u64>,
    pub store: Vec<u64>,
}

impl Board {
    pub open spec fn r4_ok(&self) -> bool {
        &&& self.key.len() == 16
        &&& self.val.len() == 16
        &&& self.store.len() == 64
        &&& forall|i: int| 0 <= i < 16 ==> #[trigger] self.key[i] < 64 && self.key[i] % 8 == i % 8
        &&& apart(self.key@)
        &&& forall|i: int| 0 <= i < 16 ==> #[trigger] self.val[i] == self.store[self.key[i] as int]
    }

    fn r4_put(&mut self, i: usize, x: u64)
        requires
            old(self).r4_ok(),
            i < 16,
        ensures
            final(self).r4_ok(),
    {
        let k = self.key[i] as usize;
        self.store.set(k, x);
        self.val.set(i, x);
        proof {
            assert forall|j: int| 0 <= j < 16 implies #[trigger] self.val[j] == self.store[self.key[j] as int] by {
                if self.key[j] == k {
                    r3_same_row(old(self).key@, i as int, j);  // ◀ R4
                }
            }
        }
    }
}

// R5 · `assert(x =~= y.update(j, x[j]));` changes the CONTEXT. A Seq `==` written directly in
// an ensures or assert is proved element by element. The same `==` inside the body of a spec
// fn (only_at below) is not: there it is plain equality, which the solver cannot prove for
// two Seqs built in different ways. The =~= assert compares them element by element first.
// only_at(x, y, j): x is y with at most entry j changed.
pub open spec fn only_at(x: Seq<u64>, y: Seq<u64>, j: int) -> bool {
    x == y.update(j, x[j])
}

fn r5_mark(v: &mut Vec<u64>, j: usize)
    requires
        j < old(v).len(),
    ensures
        final(v)@ == old(v)@.update(j as int, 1),
{
    v.set(j, 1);
}

fn r5_bump(v: &mut Vec<u64>, j: usize)
    requires
        j < old(v).len(),
    ensures
        only_at(final(v)@, old(v)@, j as int),
{
    r5_mark(v, j);
    v.set(j, 2);
    // ? assert(v@ == old(v)@.update(j as int, v@[j as int]));
    assert(v@ =~= old(v)@.update(j as int, v@[j as int]));  // ◀ R5
}

// R6 · a loop whose body calls a &mut self fn changes the GOAL LIST: after each call only the
// callee's ensures are known, so the invariant carries what the loop has achieved so far
// ("entries below i are done", which the callee's ensures extend by one) and every field the
// postcondition says is unchanged (a frame invariant: field == old(self).field).
pub struct Lamps {
    pub lit: Vec<bool>,
    pub color: Vec<u64>,
}

impl Lamps {
    fn r6_off(&mut self, i: usize)
        requires
            i < old(self).lit.len(),
        ensures
            final(self).lit@ == old(self).lit@.update(i as int, false),
            final(self).color == old(self).color,
    {
        self.lit.set(i, false);
    }

    fn r6_all_off(&mut self)
        requires
            old(self).lit.len() == 8,
        ensures
            forall|j: int| 0 <= j < 8 ==> !#[trigger] final(self).lit[j],
            final(self).color == old(self).color,
    {
        for i in 0..8
            invariant
                self.lit.len() == 8,
                self.color == old(self).color,  // ◀ R6
                forall|j: int| 0 <= j < i ==> !#[trigger] self.lit[j],  // ◀ R6
        {
            self.r6_off(i);
            // ? assert(!self.lit[i as int]);
        }
    }
}

} // verus!
