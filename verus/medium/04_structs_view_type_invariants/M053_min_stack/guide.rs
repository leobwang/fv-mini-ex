/* Guide for M053 (Min-stack with a prefix-min column).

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
  - From a terminal: `tools/check-file verus/medium/04_structs_view_type_invariants/M053_min_stack/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M053` runs every experiment and
    prints what it says. check-file takes only problem.rs, solution.rs or guide.rs (it refuses a
    renamed copy such as x1.rs): to try a SKELETON checkpoint in problem.rs, edit problem.rs in
    place, save, and undo afterwards.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no stack, no minimum).
Assumed: Verus basics (fn, requires/ensures, structs, Vec and v@, spec fn, proof fn, proof { }
blocks, &mut self with old/final), `exists` and `s.contains(x)` in specs, Rust modules, and
impl View (E088, M049).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// heard(s, n, v): v is one of the first n entries of s, s[0], ..., s[n - 1].
spec fn heard(s: Seq<u32>, n: int, v: u32) -> bool {
    exists|k: int| 0 <= k < n && s[k] == v
}

// A Playlist holds the songs played so far (each a track number) and a column `picks` with one
// entry per song: picks[i] is one of the songs played up to and including song i.
struct Playlist {
    songs: Vec<u32>,
    picks: Vec<u32>,
}

// A Pantry holds jars and their lids, one lid per jar.
struct Pantry {
    jars: Vec<u32>,
    lids: Vec<u32>,
}

// ==== Part R ==================================================================================

impl Playlist {
    // R1 · the body of `spec fn well_formed(&self) -> bool` is yours to choose, one `&&&` line per
    // fact. Style W: it is an ordinary spec fn, so it holds only where a `requires` says so, and
    // must be proved wherever an `ensures` asks for it. Too weak: a method that reads the fields
    // fails. Too strong (false): the constructor fails, and every `requires` gives anything.
    spec fn well_formed(&self) -> bool {
        &&& self.picks.len() == self.songs.len()  // ◀ R1
        &&& forall|i: int| 0 <= i < self.songs.len() ==> heard(self.songs@, i + 1, self.picks[i])  // ◀ R1
        // ? &&& false
    }

    fn new() -> (p: Playlist)
        ensures
            p.well_formed(),
    {
        Playlist { songs: Vec::new(), picks: Vec::new() }
    }

    // A reader that relies on well_formed: the last pick is one of the songs.
    fn r1_last_pick(&self) -> (r: u32)
        requires
            self.well_formed(),
            self.songs.len() > 0,
        ensures
            self.songs@.contains(r),
    {
        self.picks[self.songs.len() - 1]
    }
}

// R2 · an `exists` under a `forall` needs a NAME (a spec fn such as heard) when it is a GOAL. To
// prove `forall i. … ==> exists k. …`, the verifier picks an arbitrary i and must use the facts
// about that i, which fire on a term such as p[i]. Spelled out, p[i] appears only inside the
// exists, where it does not count; inside heard(s, i + 1, p[i]) it does. Even a fact that is
// already known cannot be restated spelled out (the `#[trigger]` mark only lets Verus accept the
// line: without a mark it finds no trigger for the forall).
proof fn r2_name(s: Seq<u32>, p: Seq<u32>)
    requires
        forall|i: int| 0 <= i < p.len() ==> heard(s, i + 1, p[i]),
{
    // ? assert(forall|i: int| 0 <= i < p.len() ==> exists|k: int| 0 <= k < i + 1 && s[k] == #[trigger] p[i]);
    // ? assert(forall|i: int| 0 <= i < p.len() ==> heard(s, i + 1, p[i]));
}

impl Pantry {
    spec fn well_formed(&self) -> bool {
        self.lids.len() == self.jars.len()
    }

    // R3 · in a `&mut self` method, `requires old(self).well_formed()` puts the invariant of the
    // value at the start into the CONTEXT, and `ensures final(self).well_formed()` puts it for the
    // value at the return into the GOAL LIST. It is checked only there, so a field may be changed
    // with any `&mut` call (`self.jars.push(x)`), and the state in between may break it. In the
    // body, old(self) is the value at the start.
    fn r3_add(&mut self, x: u32)
        requires
            old(self).well_formed(),  // ◀ R3
        ensures
            final(self).well_formed(),
            final(self).jars@ == old(self).jars@.push(x),
    {
        self.jars.push(x);
        // ? assert(self.well_formed());
        // ? assert(self.jars@ == old(self).jars@.push(x));
        self.lids.push(x);  // ◀ R3
    }
}

// R4 · a GOAL `exists|k| P(k)` (here inside heard) is proved only when a term at the witness is in
// the context: `assert(t[w] == v);` names entry w, and then P(w) is found. The verifier does not
// search for k.
proof fn r4_witness(s: Seq<u32>, x: u32)
    ensures
        heard(s.push(x), s.len() as int + 1, x),
{
    // ? assert(heard(s.push(x), s.len() as int + 1, x));
    assert(s.push(x)[s.len() as int] == x);  // ◀ R4
}

// R5 · after a Vec changes (push, pop), the old facts `heard(s, i + 1, p[i])` have witnesses in
// the OLD sequence. `assert(forall|k| 0 <= k < n ==> t[k] == s[k]);` changes the CONTEXT: every
// old witness s[k] with k < n is then also t[k], so each heard fact carries over to the new
// sequence t. The witnesses must lie below n: here p.len() == s.len() and k <= i < p.len().
proof fn r5_carry(s: Seq<u32>, p: Seq<u32>, x: u32)
    requires
        p.len() == s.len(),
        forall|i: int| 0 <= i < p.len() ==> heard(s, i + 1, p[i]),
    ensures
        forall|i: int| 0 <= i < p.len() ==> heard(s.push(x), i + 1, p[i]),
{
    assert(forall|k: int| 0 <= k < s.len() ==> s.push(x)[k] == s[k]);  // ◀ R5
}

// ==== Part W ==================================================================================

impl Playlist {
    // W1 · R1 + R3 + R4 + R5: play song x. Its pick is x itself, or (keep, on a non-empty
    // playlist) the previous pick again. Push onto both Vecs (R3), carry the old witnesses over
    // (R5, with old(self) for the start value), and name the new last song (R4).
    fn w1_play(&mut self, x: u32, keep: bool)
        requires
            old(self).well_formed(),
        ensures
            final(self).well_formed(),
            final(self).songs@ == old(self).songs@.push(x),
    {
        let n = self.picks.len();
        let p = if keep && n > 0 { self.picks[n - 1] } else { x };
        self.songs.push(x);
        self.picks.push(p);
        assert(forall|k: int| 0 <= k < n ==> self.songs[k] == old(self).songs[k]);  // ◀ W1
        assert(self.songs[n as int] == x);  // ◀ W1
    }
}

} // verus!
