/* Guide for M073 (Drive a std iterator by hand).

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
  - From a terminal: `tools/check-file verus/medium/05_traits_generics_closures_iterators/M073_scan_a_std_iterator_by_hand/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M073` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no threshold, no stopper).
Assumed: Verus basics (fn, requires/ensures, loops with invariants, Vec and v@, &mut parameters
with old/final, loop isolation), E093 (for x in it: v.iter() and *x for an item).
*/
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Every entry takes src: &mut I, a std iterator over &u32 items (I: Iterator<Item = &'a u32>),
// or a &Vec<u32>. The prophetic view src.remaining() is the Seq<&u32> of items src will still
// return; src.obeys_prophetic_iter_laws() and src.decrease() are vstd's (see the cheatsheet).
// w1_max, in Part W, returns the largest item of src; R4 uses it through its contract only.

// ==== Part R ==================================================================================

// R1 · `src.next()` changes the CONTEXT, but only when src obeys the laws: if remaining() was not
// empty, it returned Some(remaining()[0]) and remaining() is now the old one without its first
// item (drop_first); if it was empty, it returned None and remaining() is unchanged. Without the
// laws, next() says nothing about either.
fn r1_next<'a, I: Iterator<Item = &'a u32>>(src: &mut I) -> (r: u32)
    requires
        old(src).obeys_prophetic_iter_laws(),  // ◀ R1
        old(src).remaining().len() >= 1,
    ensures
        r == *old(src).remaining()[0],
        (*final(src)).remaining() == old(src).remaining().drop_first(),
{
    match src.next() {
        Some(x) => {
            // ? assert(src.remaining() == old(src).remaining().subrange(1, old(src).remaining().len() as int));
            *x
        },
        None => {
            // ? assert(false);
            0
        },
    }
}

// R2 · a `loop` that calls src.next() changes the GOAL LIST: it needs a `decreases`, and the
// measure is `src.decrease()->Some_0`, the payload of src.decrease() (not remaining(), which is
// prophetic and rejected there). next() makes the measure smaller only when the laws hold and the
// measure is Some, and the loop forgets both unless the invariant keeps them.
fn r2_drain<'a, I: Iterator<Item = &'a u32>>(src: &mut I)
    requires
        old(src).obeys_prophetic_iter_laws(),
        old(src).decrease() is Some,
    ensures
        (*final(src)).remaining().len() == 0,
{
    loop
        invariant
            src.obeys_prophetic_iter_laws(),  // ◀ R2
            src.decrease() is Some,  // ◀ R2
        decreases
            src.decrease()->Some_0,
            // ? src.remaining().len(),
    {
        match src.next() {
            Some(_) => {},
            None => {
                return;
            },
        }
    }
}

// R3 · the invariant "what is left" changes the GOAL LIST: after c items, src.remaining() is
// old(src).remaining() without its first c items, a subrange from c to the old length. With it
// the verifier links each item next() returns to old(src).remaining()[c], and keeps it from one
// pass to the next with no assert (a drop_first of a subrange is the next subrange).
fn r3_count<'a, I: Iterator<Item = &'a u32>>(src: &mut I) -> (c: usize)
    requires
        old(src).obeys_prophetic_iter_laws(),
        old(src).decrease() is Some,
        old(src).remaining().len() <= usize::MAX,
    ensures
        c == old(src).remaining().len(),
{
    let mut c: usize = 0;
    loop
        invariant
            src.obeys_prophetic_iter_laws(),
            src.decrease() is Some,
            old(src).remaining().len() <= usize::MAX,
            c <= old(src).remaining().len(),
            src.remaining() == old(src).remaining().subrange(c as int, old(src).remaining().len() as int),  // ◀ R3
        decreases src.decrease()->Some_0,
    {
        // ? assert(src.remaining().len() == old(src).remaining().len() - c);
        match src.next() {
            Some(_) => {
                c = c + 1;
            },
            None => {
                return c;
            },
        }
    }
}

// R4 · `assert(forall|j: int| 0 <= j < v.len() ==> v[j] == *src.remaining()[j]);` on a fresh
// v.iter() changes the CONTEXT. v.iter() says remaining() is v's items as references, so each
// single item is known. But a callee's forall about old(src).remaining()[j] fires only on a term
// remaining()[j], and an ensures about v[j] has none: the assert supplies the link for every j.
fn r4_bound(v: &Vec<u32>) -> (m: u32)
    ensures
        forall|j: int| 0 <= j < v.len() ==> v[j] <= m,
{
    let mut src = v.iter();
    // ? assert(src.remaining().len() == v.len());
    // ? assert(v.len() > 0 ==> *src.remaining()[0] == v[0]);
    assert(forall|j: int| 0 <= j < v.len() ==> v[j] == *src.remaining()[j]);  // ◀ R4
    w1_max(&mut src)
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3: the largest item of src (0 when there is none), as a running maximum m. The
// loop keeps the laws and the measure (R2), what is left as a subrange at the counter c (R3), and
// "every item taken so far is <= m". It stops at the None from next() (R1).
fn w1_max<'a, I: Iterator<Item = &'a u32>>(src: &mut I) -> (m: u32)
    requires
        old(src).obeys_prophetic_iter_laws(),
        old(src).decrease() is Some,
        old(src).remaining().len() <= usize::MAX,
    ensures
        forall|j: int| 0 <= j < old(src).remaining().len() ==> *old(src).remaining()[j] <= m,
        old(src).remaining().len() == 0 ==> m == 0,
{
    let mut m: u32 = 0;
    let mut c: usize = 0;
    loop
        invariant
            src.obeys_prophetic_iter_laws(),  // ◀ W1
            src.decrease() is Some,
            old(src).remaining().len() <= usize::MAX,
            c <= old(src).remaining().len(),
            src.remaining() == old(src).remaining().subrange(c as int, old(src).remaining().len() as int),  // ◀ W1
            forall|j: int| 0 <= j < c ==> *old(src).remaining()[j] <= m,  // ◀ W1
            c == 0 ==> m == 0,  // ◀ W1
        decreases src.decrease()->Some_0,
    {
        match src.next() {
            Some(x) => {
                if *x > m {
                    m = *x;
                }
                c = c + 1;
            },
            None => {
                return m;
            },
        }
    }
}

} // verus!
