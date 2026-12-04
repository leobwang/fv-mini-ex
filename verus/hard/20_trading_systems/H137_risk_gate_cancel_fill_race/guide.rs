/* Guide for H137 (Risk gate under cancel/fill races).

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
  - From a terminal: `tools/check-file verus/hard/20_trading_systems/H137_risk_gate_cancel_fill_race/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H137` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no slots, no sides, no limits).
Assumed: Verus basics (fn with requires/ensures, if/else and match, u64/i64 and their overflow
checks, structs, Vec and v@, spec fn, proof fn, proof { } blocks), M037 (a recursive sum peeled
with drop_last, `=~=` on sequences), E142 (&mut parameters with old/final; an unassigned field
keeps its old value) and M245 (the exact i128 limit test and the worst-case model of a risk gate).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// total(s) = s[0] + ... + s[len - 1]. As in M037 it peels off the LAST element.
pub open spec fn total(s: Seq<u32>) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { total(s.drop_last()) + s.last() as nat }
}

// A job in a batch scheduler: Idle, or Running with mem MiB of memory reserved.
#[derive(Clone, Copy)]
pub enum Job {
    Idle,
    Running { mem: u32 },
}

pub open spec fn mem_of(j: Job) -> nat {
    match j {
        Job::Running { mem } => mem as nat,
        Job::Idle => 0,
    }
}

// ==== Part R ==================================================================================

// R1 · a hand-written `spec fn wf(&self)` that a method requires is the only thing the method
// knows about self: it changes the CONTEXT of every method that requires it. So wf must carry
// every fact the bodies need: here the length that puts self.items[i] in bounds.
struct Shelf {
    items: Vec<u32>,
    limit: u32,
}

impl Shelf {
    spec fn wf(&self) -> bool {
        &&& self.items.len() == 4  // ◀ R1
        &&& self.limit <= 1000
    }

    fn r1_over(&self, i: usize) -> (b: bool)
        requires
            self.wf(),
            i < 4,
        ensures
            b == (self.items[i as int] > self.limit),
    {
        self.items[i] > self.limit
    }
}

// R2 · `reveal_with_fuel(f, k);` changes the CONTEXT: from this line on, the recursive spec fn f
// unfolds up to k levels instead of 1. total over 4 entries is 4 levels deep, plus one for
// total(empty) == 0: fuel 5. It works on any sequence of known length: vec![x; n], seq![a, b].
fn r2_fuel() -> (v: Vec<u32>)
    ensures
        total(v@) == 0,
{
    let v: Vec<u32> = vec![0u32; 4];
    // ? assert(total(v@) == 0);
    proof { reveal_with_fuel(total, 5); }  // ◀ R2
    v
}

// R3 · an update lemma for a recursive sum is a `proof fn` that calls itself on s.drop_last()
// (with `decreases s.len()`). That recursive call is the induction hypothesis: it adds the
// lemma's ensures for the shorter sequence to the CONTEXT. Two `=~=` asserts tell the verifier
// what the updated sequence minus its last element is: when i is the last index, the old
// s.drop_last(); otherwise s.drop_last() updated at i.
proof fn r3_total_update(s: Seq<u32>, i: int, x: u32)
    requires
        0 <= i < s.len(),
    ensures
        total(s.update(i, x)) == total(s) - s[i] + x,
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.update(i, x).drop_last() =~= s.drop_last());  // ◀ R3
    } else {
        r3_total_update(s.drop_last(), i, x);  // ◀ R3
        assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));  // ◀ R3
    }
}

// R4 · `proof { lemma(v@, …); }` in an exec fn changes the CONTEXT: the lemma's ensures, about
// the value v@ has at that line, are known for the rest of the function. Call an update lemma
// BEFORE the write, while v@ is still the old sequence. Since total is a nat, its ensures also
// bound the old entry by the old total, which is what makes `t - x` safe.
fn r4_clear(v: &mut Vec<u32>, i: usize, t: u64) -> (t2: u64)
    requires
        i < old(v).len(),
        t == total(old(v)@),
    ensures
        final(v)@ == old(v)@.update(i as int, 0),
        t2 == total(final(v)@),
{
    proof { r3_total_update(v@, i as int, 0); }  // ◀ R4
    let x = v[i];
    // ? assert(x <= t);
    v.set(i, 0);
    t - x as u64
}

// R5 · `if let Job::Running { mem } = j { … }` (or a match arm with that pattern) changes the
// CONTEXT: inside, j is Running and mem is its field, j->Running_mem. After it, j is not
// Running only because the body returns: with a body that falls through, the code after the
// `if let` knows nothing about j's variant. In spec code `j is Running` tests the variant and
// `j->Running_mem` reads the field.
fn r5_mem(j: Job) -> (m: u32)
    ensures
        m == mem_of(j),
{
    // ? assert(j is Running ==> mem_of(j) == j->Running_mem);
    if let Job::Running { mem } = j { return mem; }  // ◀ R5
    // ? assert(j is Idle);
    0
}

// ==== Part W ==================================================================================

// W1 · R1 + R3 + R4: a meter of 4 readings with a cached sum. wf ties the cache to the spec sum
// (R1), and clear(i) calls the update lemma (R3) on the readings as they are, before the write
// (R4), so the cache is updated in O(1) and wf holds again.
struct Meter {
    vals: Vec<u32>,
    sum: u64,
}

impl Meter {
    spec fn wf(&self) -> bool {
        &&& self.vals.len() == 4
        &&& self.sum == total(self.vals@)  // ◀ W1
    }

    fn w1_clear(&mut self, i: usize)
        requires
            old(self).wf(),
            i < 4,
        ensures
            final(self).wf(),
            final(self).vals@ == old(self).vals@.update(i as int, 0),
    {
        proof { r3_total_update(self.vals@, i as int, 0); }  // ◀ W1
        let x = self.vals[i];
        self.vals.set(i, 0);
        self.sum = self.sum - x as u64;
    }
}

} // verus!
