/* Guide for M156 (Frame reference counts).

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
  - From a terminal: `tools/check-file verus/medium/12_kernel_memory_management/M156_frame_refcounts/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M156` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a stock of weighed items, no
frames, no counts).
Assumed: Verus basics (fn, requires/ensures, u32/u64, Vec and v@, spec fn, proof fn, recursive
proof fns with decreases), and the allocator pattern of E115 (a &mut self method, a Ghost field
updated in proof { }, a wf()-style predicate, a match on the result in ensures).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// weight(s) = the sum of the entries of s. Like count in the exercise it peels off the LAST entry:
// weight(s) is defined from weight(s.drop_last()).
pub open spec fn weight(s: Seq<nat>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { weight(s.drop_last()) + s.last() }
}

// A Stock holds weighed items. items is the ghost list of the weights of the items in stock, and
// left is their total; ok() ties the two together.
struct Stock {
    left: u32,
    items: Ghost<Seq<nat>>,
}

impl Stock {
    spec fn ok(&self) -> bool {
        self.left == weight(self.items@)
    }
}

// ==== Part R ==================================================================================

// R1 · an early `return Err(())` when c == u32::MAX changes the CONTEXT of the code after it: there
// c != u32::MAX is known, so c + 1 fits in u32 and the overflow goal of `+ 1` is proved. The test
// is also the whole proof of the Err arm.
fn r1_bump(c: u32) -> (r: Result<u32, ()>)
    ensures
        match r {
            Ok(d) => d == c + 1,
            Err(_) => c == u32::MAX,
        },
{
    if c == u32::MAX { return Err(()); }  // ◀ R1
    Ok(c + 1)
}

// R2 · `assert(s.push(x).drop_last() =~= s);` changes the CONTEXT. The verifier unfolds
// weight(s.push(x)) one level by itself, to weight(s.push(x).drop_last()) + x, but it does not see
// that s.push(x).drop_last() is s. `=~=` compares the two element by element, and then the
// unfolded term is weight(s).
proof fn r2_push(s: Seq<nat>, x: nat)
    ensures
        weight(s.push(x)) == weight(s) + x,
{
    // ? assert(weight(s.push(x)) == weight(s.push(x).drop_last()) + x);
    assert(s.push(x).drop_last() =~= s);  // ◀ R2
}

// R3 · a recursive proof fn is an induction, and it changes the CONTEXT: the recursive call at
// s.drop_last() is the induction hypothesis. For an operation in the middle of s (here
// s.update(i, x), which replaces entry i by x) the hypothesis is about s.drop_last().update(i, x),
// while the unfolded weight(s.update(i, x)) talks about s.update(i, x).drop_last(): one =~= assert
// says the two are the same sequence. When i is the last index there is no hypothesis to use,
// and a second =~= assert says what is left once entry i is dropped.
proof fn r3_weight_update(s: Seq<nat>, i: int, x: nat)
    requires
        0 <= i < s.len(),
    ensures
        weight(s.update(i, x)) + s[i] == weight(s) + x,
    decreases s.len(),
{
    if i < s.len() - 1 {
        r3_weight_update(s.drop_last(), i, x);  // ◀ R3
        assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));  // ◀ R3
    } else {
        assert(s.update(i, x).drop_last() =~= s.drop_last());  // ◀ R3
    }
}

// R4 · `s.contains(x)` means "there is an index k with s[k] == x": an exists. A known exists is
// used with `let k = choose|k: int| ...;`, which names such an index. A goal t.contains(x) is
// proved only when a term t[j] with t[j] == x is in the context, so assert one: it changes the
// CONTEXT by supplying the witness j.
proof fn r4_tail_has(s: Seq<nat>, x: nat)
    requires
        s.contains(x),
        s[0] != x,
    ensures
        s.subrange(1, s.len() as int).contains(x),
{
    // ? assert(s.subrange(1, s.len() as int).contains(x));
    let k = choose|k: int| 0 <= k < s.len() && s[k] == x;
    assert(s.subrange(1, s.len() as int)[k - 1] == x);  // ◀ R4
}

// R5 · `assert forall|x: nat| P(x) by { lemma(.., x); }` changes the CONTEXT: it proves P for an
// arbitrary x with the lemma's call inside the block, and afterwards forall x. P(x) is known. Its
// #[trigger] term says where it will be used: at every weight(s.update(i, e)) that appears later.
proof fn r5_every_value(s: Seq<nat>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        forall|x: nat| #[trigger] weight(s.update(i, x)) + s[i] == weight(s) + x,
{
    assert forall|x: nat| #[trigger] weight(s.update(i, x)) + s[i] == weight(s) + x by {
        r3_weight_update(s, i, x);  // ◀ R5
    }
}

// ==== Part W ==================================================================================

impl Stock {
    // W1 · R1-style test + R2 + E115's ghost update: add an item of weight x. Fail when the total
    // would pass u32::MAX, changing nothing. Otherwise add x to left, append x to the ghost list
    // in a proof block, and identify the list without its new last entry with the old list (R2),
    // so that ok() unfolds to the old total plus x.
    fn w1_add(&mut self, x: u32) -> (r: Result<(), ()>)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            match r {
                Ok(_) => final(self).items@ == old(self).items@.push(x as nat),
                Err(_) => old(self).left + x > u32::MAX && *final(self) == *old(self),
            },
    {
        if x > u32::MAX - self.left { return Err(()); }  // ◀ W1
        self.left = self.left + x;
        proof {
            let t = self.items@;
            self.items@ = t.push(x as nat);
            assert(self.items@.drop_last() =~= t);  // ◀ W1
        }
        Ok(())
    }
}

} // verus!
