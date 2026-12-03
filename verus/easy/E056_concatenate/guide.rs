/* Guide for E056 (Concatenate).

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
  - From a terminal: `tools/check-file verus/easy/E056_concatenate/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus E056` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: R1 combined with three more bulk operations (split_off, append, truncate), on objects
that are not the exercise's.
Assumed: Verus basics (fn, requires/ensures, Vec and v@, slices &[T] and s@, Seq + and subrange).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Byte buffers: a Vec<u8> v and slices s, t of u8. No spec fns are needed: the library's specs
// talk about the views v@, s@, t@ directly.

// ==== Part R ==================================================================================

// R1 · `v.clone()` and `w.extend_from_slice(s)` change the CONTEXT. vstd gives both a spec in
// terms of the view, so no loop and no invariant is needed. After `let mut w = v.clone();`,
// w@ == v@: a new Vec with the same elements, and v itself is unchanged. After
// `w.extend_from_slice(s);`, w@ is the old w@ followed by s@ (old w@ + s@).
fn r1_bulk(v: &Vec<u8>, s: &[u8], t: &[u8]) -> (w: Vec<u8>)
    ensures
        w@ == v@ + s@ + t@,
{
    let mut w: Vec<u8> = v.clone();
    // ? assert(w@ == v@);
    // ? assert(w@ == v@ + s@);
    w.extend_from_slice(s);  // ◀ R1
    // ? assert(w.len() == v.len() + s.len());
    w.extend_from_slice(t);  // ◀ R1
    w
}

// ==== Part W ==================================================================================

// W1 · R1 + `split_off` + `append`: rotate v left by k. `x.split_off(k)` cuts x at index k: x
// keeps x@.subrange(0, k) and the call returns the rest (it requires k <= x.len()).
// `w.append(&mut x)` moves all of x onto the end of w: w@ becomes old w@ + old x@ and x ends empty.
fn w1_rotate(v: &Vec<u8>, k: usize) -> (w: Vec<u8>)
    requires
        k <= v.len(),
    ensures
        w@ == v@.subrange(k as int, v.len() as int) + v@.subrange(0, k as int),
{
    let mut front: Vec<u8> = v.clone();
    let mut w: Vec<u8> = front.split_off(k);
    // ? assert(front@ == v@.subrange(0, k as int));
    w.append(&mut front);  // ◀ W1
    // ? assert(front.len() == 0);
    w
}

// W2 · R1 + `truncate`: keep the first n entries of v, then add s. `w.truncate(n)` drops every
// entry from index n on: w@ becomes old w@.subrange(0, n) (no change when n >= w.len()).
fn w2_keep_then_add(v: &Vec<u8>, n: usize, s: &[u8]) -> (w: Vec<u8>)
    requires
        n <= v.len(),
    ensures
        w@ == v@.subrange(0, n as int) + s@,
{
    let mut w: Vec<u8> = v.clone();
    w.truncate(n);  // ◀ W2
    w.extend_from_slice(s);
    w
}

} // verus!
