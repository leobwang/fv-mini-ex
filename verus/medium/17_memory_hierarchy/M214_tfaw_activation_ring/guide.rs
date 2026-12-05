/* Guide for M214 (tRRD and tFAW with a ring of four).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition fails, the ✔/✘ tree under the error (--expand-errors) shows which part
    the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/medium/17_memory_hierarchy/M214_tfaw_activation_ring/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus M214` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no DRAM, no ACT times, no
ring of four).
Assumed: Verus basics (fn, requires/ensures, structs and impl, &mut self with old/final, Vec and
v@, Vec::set, spec fn, forall, assert forall, Ghost<T> and x@).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Delay is the 3-tap delay line of an audio filter: taps holds the last three samples of the
// ghost history heard (newest last). The oldest of the three sits in slot pos, the next one in
// slot (pos + 1) % 3, the newest in slot (pos + 2) % 3.
pub struct Delay {
    pub taps: Vec<u32>,
    pub pos: usize,
    pub heard: Ghost<Seq<u32>>,
}

impl Delay {
    pub open spec fn ok(&self) -> bool {
        &&& self.taps.len() == 3
        &&& self.pos < 3
        &&& self.heard@.len() >= 3
        &&& forall|k: int| 0 <= k < 3 ==>
                #[trigger] self.taps[(self.pos + k) % 3] == self.heard@[self.heard@.len() - 3 + k]
    }
}

// quiet(s): no sample is more than 100 above the one before it. The forall is over a pair of
// indices (i, j) whose trigger is both entries, s[i] and s[j].
pub open spec fn quiet(s: Seq<u32>) -> bool {
    forall|i: int, j: int| 0 <= i && j == i + 1 && j < s.len() ==> #[trigger] s[j] <= #[trigger] s[i] + 100
}

// ==== Part R ==================================================================================

// R1 · `assert(v[(h + (n - 1)) % 5] == w[n - 1]);` changes the CONTEXT: it names one instance of
// a forall whose trigger is `v[(h + k) % 5]`. The verifier uses the forall only at terms of that
// exact shape, `h` plus something, then `% 5`. `v[(h + n - 1) % 5]` is `(h + n) - 1`, and
// `v[h % 5]` has no `+` at all, so neither fires it. Write the index in the trigger's shape
// (`h + (n - 1)`, `h + 0`) and the instance is known.
proof fn r1_instance(v: Seq<u32>, w: Seq<u32>, h: int, n: int)
    requires
        0 <= h,
        0 < n <= 5,
        forall|k: int| 0 <= k < n ==> #[trigger] v[(h + k) % 5] == w[k],
    ensures
        v[(h + n - 1) % 5] == w[n - 1],
        v[h % 5] == w[0],
{
    // ? assert(v[(h + n - 1) % 5] == w[n - 1]);
    // ? assert(v[h % 5] == w[0]);
    assert(v[(h + (n - 1)) % 5] == w[n - 1]);  // ◀ R1
    assert(v[(h + 0) % 5] == w[0]);  // ◀ R1
}

// R2 · `%` by a literal changes nothing: the verifier does arithmetic modulo a constant by
// itself. A wrapped index stays below the modulus, adding the modulus changes nothing, and a
// head moved by one, (h + 1) % 5, plus k lands where h plus k + 1 does. No lemma is needed.
proof fn r2_mod(h: int, k: int)
    requires
        0 <= h < 5,
        0 <= k,
{
    // ? assert((h + k) % 5 < 5);
    // ? assert((h + 5) % 5 == h);
    // ? assert(((h + 1) % 5 + k) % 5 == (h + (k + 1)) % 5);
}

// R3 · returning false for `ensures b == quiet(s.push(x))` changes the GOAL: the verifier must
// show that quiet fails for the longer sequence, that is, find an instance of its forall that is
// false. It does not search for one, and it builds an instance only when both trigger entries
// are mentioned. The broken pair is (s.len() - 1, s.len()): assert the broken instance itself,
// with both entries written on s.push(x). Mentioning only the new entry s.push(x)[s.len()] is
// not enough.
fn r3_admit(s: Ghost<Seq<u32>>, last: u32, x: u32) -> (b: bool)
    requires
        quiet(s@),
        s@.len() > 0,
        s@.last() == last,
    ensures
        b == quiet(s@.push(x)),
{
    if x > last && x - last > 100 {
        // ? assert(!quiet(s@.push(x)));
        assert(s@.push(x)[s@.len() as int] > s@.push(x)[s@.len() - 1] + 100);  // ◀ R3
        return false;
    }
    // ? assert(quiet(s@.push(x)));
    true
}

impl Delay {
    // R4 · `self.heard = Ghost(e);` inside `proof { }` changes the CONTEXT: the Ghost field gets
    // the spec value e, and afterwards self.heard@ == e. Nothing else changes, and nothing is
    // compiled. Appending to a ghost history is `Ghost(self.heard@.push(x))`.
    fn r4_note(&mut self, x: u32)
        ensures
            final(self).heard@ == old(self).heard@.push(x),
            final(self).taps@ == old(self).taps@,
    {
        proof {
            self.heard = Ghost(self.heard@.push(x));  // ◀ R4
        }
    }
}

// R5 · an index shift inside `assert forall|k| … implies … by { }` changes the CONTEXT. After a
// rotation the new entry k is the old entry k + 1, so the old forall is needed at k + 1, a term
// that no line mentions. One assert of the old trigger term at k + 1 inside the block supplies
// it. The last entry, the value just written, needs nothing.
proof fn r5_rotate(r: Seq<u32>, w: Seq<u32>, h: int, x: u32)
    requires
        r.len() == 3,
        w.len() == 3,
        0 <= h < 3,
        forall|k: int| 0 <= k < 3 ==> #[trigger] r[(h + k) % 3] == w[k],
    ensures
        forall|k: int| 0 <= k < 3 ==> #[trigger] r.update(h, x)[((h + 1) % 3 + k) % 3] == w.drop_first().push(x)[k],
{
    assert forall|k: int| 0 <= k < 3 implies #[trigger] r.update(h, x)[((h + 1) % 3 + k) % 3] == w.drop_first().push(x)[k] by {
        if k < 2 {
            // ? assert(r.update(h, x)[((h + 1) % 3 + k) % 3] == r[(h + (k + 1)) % 3]);
            assert(r[(h + (k + 1)) % 3] == w[k + 1]);  // ◀ R5
        }
    }
}

// ==== Part W ==================================================================================

impl Delay {
    // W1 · R2 + R4 + R5: hear a new sample. It overwrites the oldest tap (slot pos), pos moves on
    // by one, and the ghost history grows by x. Then ok() again: an assert forall over the three
    // taps, with the shifted old instance for the first two.
    fn w1_hear(&mut self, x: u32)
        requires
            old(self).ok(),
        ensures
            final(self).ok(),
            final(self).heard@ == old(self).heard@.push(x),
    {
        let ghost r = self.taps@;
        let ghost s = self.heard@;
        let ghost p = self.pos as int;
        let i = self.pos;
        self.taps.set(i, x);
        self.pos = (self.pos + 1) % 3;
        proof {
            self.heard = Ghost(s.push(x));  // ◀ W1
        }
        assert forall|k: int| 0 <= k < 3 implies
            #[trigger] self.taps[(self.pos + k) % 3] == self.heard@[self.heard@.len() - 3 + k] by {
            if k < 2 {
                assert(r[(p + (k + 1)) % 3] == s[s.len() - 3 + (k + 1)]);  // ◀ W1
            }
        }
    }

    // W2 · R1 + R3: may sample x come next? Read the newest tap: its index (pos + 2) % 3 already
    // has the trigger's shape (k = 2), so it needs no assert. A refusal needs the broken
    // instance of quiet, both entries named.
    fn w2_admit(&self, x: u32) -> (b: bool)
        requires
            self.ok(),
            quiet(self.heard@),
        ensures
            b == quiet(self.heard@.push(x)),
    {
        let last = self.taps[(self.pos + 2) % 3];
        // ? assert(last == self.heard@.last());
        if x > last && x - last > 100 {
            let ghost h = self.heard@;
            assert(h.push(x)[h.len() as int] > h.push(x)[h.len() - 1] + 100);  // ◀ W2
            return false;
        }
        true
    }
}

} // verus!
