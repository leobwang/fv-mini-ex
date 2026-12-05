/* Guide for M206 (LRU recency list in a Vec).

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
  - From a terminal: `tools/check-file verus/medium/17_memory_hierarchy/M206_lru_recency_list/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M206` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a scheduler's run queue, where a
task that used up its time slice goes to the BACK; no cache, no keys, no front).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, u32/usize, Vec and
v@, Option, match, structs, &mut parameters with old/final).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A run queue holds task ids (u32), the next task to run at index 0. limit is the most tasks it may
// hold. ok(): no task id appears twice, and there are at most limit of them.
pub struct RunQueue {
    pub tasks: Vec<u32>,
    pub limit: usize,
}

impl RunQueue {
    pub open spec fn ok(&self) -> bool {
        &&& self.tasks@.no_duplicates()
        &&& self.tasks.len() <= self.limit
    }
}

// ==== Part R ==================================================================================

// R1 · a search loop changes the GOAL LIST through its invariant "not found so far",
// forall|j: int| 0 <= j < i ==> t[j] != x. A `return Some(i)` inside the loop proves only the
// Some arm of a `match r { … }` ensures, from the test just made. After the loop, i >= t.len(), and
// the invariant then covers every index: that is !t@.contains(x), since contains means "some index
// holds x".
fn r1_free_slot(t: &Vec<u32>) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < t.len() && t[i as int] == 0,
            None => !t@.contains(0u32),
        },
{
    let mut i: usize = 0;
    while i < t.len()
        invariant
            forall|j: int| 0 <= j < i ==> t[j] != 0,  // ◀ R1
        decreases t.len() - i,
    {
        if t[i] == 0 {
            // ? return Some(i + 1);
            return Some(i);
        }
        i = i + 1;
    }
    // ? assert(!t@.contains(0u32));
    None
}

// R2 · `v.set(i, x)` inside a loop changes the CONTEXT: v is modified by the loop, so inside and
// after it only the invariant describes v, even its length. Restate `v.len() == old(v).len()`.
fn r2_clear_prefix(v: &mut Vec<u32>, n: usize)
    requires
        n <= old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        forall|t: int| 0 <= t < n ==> final(v)[t] == 0,
{
    for i in 0..n
        invariant
            n <= old(v).len(),
            v.len() == old(v).len(),  // ◀ R2
            forall|t: int| 0 <= t < i ==> v[t] == 0,
    {
        v.set(i, 0);
    }
}

// R3 · `old(v)` in a loop invariant is v at the start of the FUNCTION. The part of v the loop has
// not written yet (or never writes) is carried with forall|t: int| range ==> v[t] == old(v)[t]:
// without it the verifier forgets those entries too.
fn r3_clear_keep(v: &mut Vec<u32>, n: usize)
    requires
        n <= old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        forall|t: int| n <= t < old(v).len() ==> final(v)[t] == old(v)[t],
{
    for i in 0..n
        invariant
            n <= old(v).len(),
            v.len() == old(v).len(),
            forall|t: int| i <= t < v.len() ==> v[t] == old(v)[t],  // ◀ R3
    {
        v.set(i, 0);
    }
}

// R4 · a shift loop keeps a MIXED invariant: the part already moved holds old(v)'s entry one place
// away (v[t] == old(v)[t + 1] for a shift down), the rest is untouched (R3). The untouched part is
// what makes the next read v[i + 1] the OLD value. An == between two Seqs in an assert or ensures
// is then checked entry by entry: no extra step.
fn r4_shift_down(v: &mut Vec<u32>)
    requires
        old(v).len() >= 1,
    ensures
        final(v).len() == old(v).len(),
        forall|t: int| 0 <= t < old(v).len() - 1 ==> final(v)[t] == old(v)[t + 1],
{
    let mut i: usize = 0;
    while i + 1 < v.len()
        invariant
            v.len() == old(v).len(),
            i < v.len(),
            forall|t: int| 0 <= t < i ==> v[t] == old(v)[t + 1],  // ◀ R4
            forall|t: int| i <= t < v.len() ==> v[t] == old(v)[t],  // ◀ R4
        decreases v.len() - i,
    {
        let x = v[i + 1];
        v.set(i, x);
        i = i + 1;
    }
    // ? assert(v@ == old(v)@.drop_first().push(old(v)@.last()));
}

// R5 · a loop that counts DOWN, `while j > 0 … decreases j`, reads at j - 1: the guard j > 0 makes
// j - 1 safe, and an invariant j <= t.len() keeps j - 1 inside the Vec. Here: search from the end.
fn r5_last_free(t: &Vec<u32>) -> (r: Option<usize>)
    ensures
        match r {
            Some(i) => i < t.len() && t[i as int] == 0,
            None => !t@.contains(0u32),
        },
{
    let mut j: usize = t.len();
    while j > 0
        invariant
            j <= t.len(),  // ◀ R5
            forall|q: int| j <= q < t.len() ==> t[q] != 0,
        decreases j,
    {
        // ? let y = t[j];
        if t[j - 1] == 0 {
            return Some(j - 1);
        }
        j = j - 1;
    }
    None
}

// R6 · a call `f(&mut self.tasks, …)` from a `&mut self` method changes the CONTEXT: afterwards the
// caller knows about self.tasks only what f's ensures say about final(v), and the other fields
// (self.limit) are unchanged. A value read before the call stays what it was; a read after the call
// sees the new contents.
fn r6_put(v: &mut Vec<u32>, i: usize, x: u32)
    requires
        i < old(v).len(),
    ensures
        final(v).len() == old(v).len(),
        final(v)@ == old(v)@.update(i as int, x),  // ◀ R6
{
    v.set(i, x);
}

impl RunQueue {
    fn r6_replace(&mut self, i: usize, x: u32) -> (was: u32)
        requires
            i < old(self).tasks.len(),
        ensures
            was == old(self).tasks[i as int],
            final(self).tasks@ == old(self).tasks@.update(i as int, x),
            final(self).limit == old(self).limit,
    {
        let was = self.tasks[i];
        r6_put(&mut self.tasks, i, x);
        // ? assert(self.limit == old(self).limit);
        // ? return self.tasks[i];
        was
    }
}

// R7 · `s.no_duplicates()` changes the GOAL: the verifier proves it for a sequence built from a
// distinct one (push, remove, + with a literal) by itself, entry by entry, as long as it knows the
// new element is not already there. That fact, !s.contains(x), comes from a search (R1).
proof fn r7_fresh(s: Seq<u32>, x: u32)
    requires
        s.no_duplicates(),
        !s.contains(x),  // ◀ R7
    ensures
        s.push(x).no_duplicates(),
{
}

// ==== Part W ==================================================================================

// W1 · R2 + R3 + R4: move the task at index p to the BACK of the queue, writing x there. The
// entries after p move down one place (overwriting v[p]), from the bottom up, so each one is read
// before it is overwritten; then x goes into the last slot. Invariant, at loop index i:
// [0, p) untouched, [p, i) moved down (old(v)[t + 1]), [i, len) untouched.
fn w1_move_to_back(v: &mut Vec<u32>, p: usize, x: u32)
    requires
        p < old(v).len(),
    ensures
        final(v)@ == old(v)@.remove(p as int).push(x),
{
    let mut i = p;
    while i + 1 < v.len()
        invariant
            p <= i < v.len(),
            v.len() == old(v).len(),  // ◀ W1
            forall|t: int| 0 <= t < p ==> v[t] == old(v)[t],  // ◀ W1
            forall|t: int| p <= t < i ==> v[t] == old(v)[t + 1],  // ◀ W1
            forall|t: int| i <= t < v.len() ==> v[t] == old(v)[t],  // ◀ W1
        decreases v.len() - i,
    {
        let y = v[i + 1];
        v.set(i, y);
        i = i + 1;
    }
    let last = v.len() - 1;
    v.set(last, x);
}

impl RunQueue {
    // W2 · R6 + R7 + W1: the task at index p used up its time slice and goes to the back. One call
    // that lends self.tasks. ok() afterwards needs ok() before: the moved task was already in the
    // queue, and the verifier then gets no_duplicates of the new queue by itself.
    fn w2_yield(&mut self, p: usize)
        requires
            old(self).ok(),  // ◀ W2
            p < old(self).tasks.len(),
        ensures
            final(self).ok(),
            final(self).limit == old(self).limit,
            final(self).tasks@ == old(self).tasks@.remove(p as int).push(old(self).tasks[p as int]),
    {
        let x = self.tasks[p];
        w1_move_to_back(&mut self.tasks, p, x);
        // ? assert(self.tasks@.no_duplicates());
    }
}

} // verus!
