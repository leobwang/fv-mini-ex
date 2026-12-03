/* Guide for H035 (Linked stack).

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
  - From a terminal: `tools/check-file verus/hard/06_heap_data_structures/H035_linked_stack/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H035` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no stack, no push/pop, no
reversal).
Assumed: Verus basics (fn, requires/ensures, while loops with invariants, Vec and v@, spec fn,
recursive spec fns with decreases, Seq and seq![..], `&mut` parameters with old/final).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A chain of u32 keys: each Link owns the rest of the chain through an Option<Box<Link>>
// (None ends the chain). keys(c) is the Seq of keys from the first link on.
struct Link {
    key: u32,
    tail: Option<Box<Link>>,
}

spec fn keys(c: Option<Box<Link>>) -> Seq<u32>
    decreases c,
{
    match c {
        None => Seq::empty(),
        Some(b) => seq![b.key] + keys(b.tail),
    }
}

// A Chain caches its number of links in `size`; ok() says the cache is right.
struct Chain {
    first: Option<Box<Link>>,
    size: usize,
}

impl Chain {
    spec fn ok(&self) -> bool {
        keys(self.first).len() == self.size
    }
}

// ==== Part R ==================================================================================

// R1 · a cached field and its predicate (`size` and ok()): ok() in `requires` puts
// "size == number of keys" in the CONTEXT; ok() in `ensures` adds it to the GOAL LIST, so every
// change to the chain needs the matching change to size. Here: move the whole chain out into a
// new Chain (with take(), R2) and leave c empty.
fn r1_steal(c: &mut Chain) -> (d: Chain)
    requires
        old(c).ok(),  // ◀ R1
    ensures
        d.ok(),
        final(c).ok(),
        keys(d.first) == keys(old(c).first),
{
    let f = c.first.take();
    let d = Chain { first: f, size: c.size };
    c.size = 0;  // ◀ R1
    d
}

// R2 · `o.take()` on an Option place (a field, or `*c` for c: &mut Option<..>) changes the
// CONTEXT: it returns the old value and leaves None behind. It is how you move a chain out of a
// `&mut` place (a plain `let t = *c;` is a Rust move error). Whatever you take, you must put a
// value back yourself. Here: swap two chains.
fn r2_swap(c: &mut Option<Box<Link>>, d: &mut Option<Box<Link>>)
    ensures
        keys(*final(c)) == keys(*old(d)),
        keys(*final(d)) == keys(*old(c)),
{
    let t = c.take();
    // ? assert(*c is None);
    // ? assert(t == *old(c));
    *c = d.take();  // ◀ R2
    *d = t;
}

// R3 · a recursive spec fn is unfolded ONE level by itself, at each call that appears in a goal
// or a fact: keys(Some(..)) becomes seq![key] + keys(tail), and that inner keys(tail) stays
// folded. To unfold it too, make it appear on its own: an assert about keys(tail) changes the
// CONTEXT so the next level is unfolded. Here even a one-link chain needs it, because
// keys(None) sits one level down.
fn r3_single(a: u32) -> (r: Option<Box<Link>>)
    ensures
        keys(r) == seq![a],
{
    let e: Option<Box<Link>> = None;
    // ? assert(keys(Some(Box::new(Link { key: a, tail: e }))) == seq![a] + keys(e));
    assert(keys(e).len() == 0);  // ◀ R3
    Some(Box::new(Link { key: a, tail: e }))
}

// R4 · exec arithmetic on the cached field adds an OVERFLOW goal. ok() turns a bound on the
// keys (spec, no overflow) into a bound on `size` (usize): both are needed.
fn r4_room(c: &Chain) -> (n: usize)
    requires
        c.ok(),  // ◀ R4
        keys(c.first).len() + 2 <= usize::MAX,  // ◀ R4
    ensures
        n == keys(c.first).len() + 2,
{
    c.size + 2
}

// R5 · `o.unwrap()` adds a GOAL: its precondition `o is Some`. `let l = *b;` then moves the Link
// out of its Box b, so its fields l.key and l.tail can be used (and moved) separately.
fn r5_head(c: Option<Box<Link>>) -> (k: u32)
    requires
        c is Some,  // ◀ R5
    ensures
        k == keys(c)[0],
{
    let b = c.unwrap();
    let l = *b;
    // ? assert(keys(c) == seq![l.key] + keys(l.tail));
    // ? let b2 = l.tail.unwrap();
    l.key
}

// R6 · a recursive exec fn adds a TERMINATION goal: it needs `decreases e`, and every recursive
// call must make e smaller. Walking a chain by shared reference (`match c { None => …,
// Some(b) => … &b.tail … }`, with b: &Box<Link>), the number of keys left decreases: keys(b.tail)
// is one shorter than keys(*c) (one-level unfolding, R3). Here: copy a chain.
fn r6_copy(c: &Option<Box<Link>>) -> (r: Option<Box<Link>>)
    ensures
        keys(r) == keys(*c),
    decreases keys(*c).len(),  // ◀ R6
{
    match c {
        None => None,
        Some(b) => Some(Box::new(Link { key: b.key, tail: r6_copy(&b.tail) })),
    }
}

// R7 · `while cur.is_some()` over an owned chain: in the body `cur is Some` is known (so
// cur.unwrap() is allowed, R5), and the loop needs `decreases keys(cur).len()` (a TERMINATION goal on
// every pass). Each pass moves cur to its tail. Here: walk to the end, dropping every link.
fn r7_drop_all(c: Option<Box<Link>>) {
    let mut cur = c;
    while cur.is_some()
        decreases keys(cur).len(),  // ◀ R7
    {
        // ? assert(cur is Some);
        let b = cur.unwrap();
        let l = *b;
        cur = l.tail;
    }
}

// R8 · a loop that consumes a chain keeps "what is done + what is left == the whole" in its
// invariant (GOAL LIST): `whole == done + keys(cur)`. When the loop ends, keys(cur) is empty and
// the done part is the whole. `old(c)` in an invariant is c at the start of the function, even
// after c.take(). Here: drain a chain into a Vec.
fn r8_drain(c: &mut Option<Box<Link>>) -> (w: Vec<u32>)
    ensures
        w@ == keys(*old(c)),
        *final(c) is None,
{
    let mut w: Vec<u32> = Vec::new();
    let mut cur = c.take();
    while cur.is_some()
        invariant
            keys(*old(c)) == w@ + keys(cur),  // ◀ R8
        decreases keys(cur).len(),
    {
        let b = cur.unwrap();
        let l = *b;
        w.push(l.key);
        cur = l.tail;
    }
    // ? assert(keys(cur) == Seq::<u32>::empty());
    w
}

// ==== Part W ==================================================================================

// W1 · R2 + R5 + R3 + R1 + R4: remove the SECOND link of a Chain with at least two links.
//   take the chain (R2), unwrap and unbox the first link (R5); keys(l.tail) is one level down, so
//   assert something about it before unwrapping it (R3); relink the first link to the third and
//   lower size (R1); `size - 1` cannot underflow because ok() ties size to the keys (R4).
fn w1_drop_second(c: &mut Chain)
    requires
        old(c).ok(),  // ◀ W1
        keys(old(c).first).len() >= 2,
    ensures
        final(c).ok(),
        keys(final(c).first) == keys(old(c).first).remove(1),
{
    let b = c.first.take().unwrap();
    let l = *b;
    assert(keys(l.tail).len() > 0);  // ◀ W1
    let b2 = l.tail.unwrap();
    let l2 = *b2;
    c.first = Some(Box::new(Link { key: l.key, tail: l2.tail }));  // ◀ W1
    c.size = c.size - 1;  // ◀ W1
}

// W2 · R5 + R7 + R8 + R3: the last key of a non-empty chain, by walking a Box to the last link.
//   invariant: the chain from b on has the same last key as the whole (R8's shape: what is left
//   still determines the answer); the loop stops when b.tail is None, and then keys(b.tail) is
//   one level down, so assert it is empty (R3).
fn w2_last(c: Option<Box<Link>>) -> (k: u32)
    requires
        c is Some,
    ensures
        k == keys(c).last(),
{
    let mut b = c.unwrap();
    while b.tail.is_some()
        invariant
            keys(Some(b)).last() == keys(c).last(),  // ◀ W2
        decreases keys(b.tail).len(),
    {
        let l = *b;
        b = l.tail.unwrap();
    }
    assert(keys(b.tail).len() == 0);  // ◀ W2
    b.key
}

} // verus!
