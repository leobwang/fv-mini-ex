/* Guide for M209 (MSHR file merges misses).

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
  - From a terminal: `tools/check-file verus/medium/17_memory_hierarchy/M209_mshr_merge/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus M209` runs every experiment and
    prints what it says. To try a step of the exercise, copy problem.rs, edit the copy and run
    `tools/check-file <copy>.rs`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on a vote tally (candidate numbers u32 mapped to vote counts u16), and
only at the front of a sequence (index 0) or with one Vec: the exercise adds at the END of two
Vecs and removes at any position p.
Assumed: Verus basics (fn, requires/ensures, while loops with invariants and decreases, Vec and
v@, spec fn, proof fn, &mut parameters with old/final), and M055's Map view: Map::new over
s.to_set(), choose.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A vote tally. cands lists the candidates that have votes, and votes[j] is how many votes
// cands[j] has. spot(s, c) is an index where c sits in s, picked with choose. tally(cs, vs) maps
// each candidate with votes to its vote count.
pub open spec fn spot(s: Seq<u32>, c: u32) -> int {
    choose|j: int| 0 <= j < s.len() && s[j] == c
}

pub open spec fn tally(cs: Seq<u32>, vs: Seq<u16>) -> Map<u32, nat> {
    Map::new(cs.to_set(), |c: u32| vs[spot(cs, c)] as nat)
}

// ==== Part R ==================================================================================

// R1 · a scan with an early `return`. On the path that returns inside the loop the ensures are
// proved from the invariant and the test that fired; after the loop, from the invariant and the
// negated loop condition. Two invariants carry what the scan learned: i <= v.len() (so the exit
// gives i == v.len()) and "no entry before i is x".
fn r1_scan(v: &Vec<u32>, x: u32) -> (p: usize)
    ensures
        p <= v.len(),
        p < v.len() ==> v[p as int] == x,
        p == v.len() ==> forall|j: int| 0 <= j < v.len() ==> v[j] != x,
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v.len(),  // ◀ R1
            forall|j: int| 0 <= j < i ==> v[j] != x,  // ◀ R1
        decreases v.len() - i,
    {
        if v[i] == x {
            return i;
        }
        i = i + 1;
    }
    // ? assert(!v@.to_set().contains(x));
    i
}

// R2 · `s.no_duplicates()` pins choose. spot(s, c) is SOME index holding c, nothing more; when
// no value repeats, s[a] == s[b] forces a == b, so the spot of s[p] is p. That is why a map view
// over parallel sequences needs distinctness: then tally(cs, vs)[cs[p]] is vs[p], and a write
// vs.update(p, n) changes exactly the value of cs[p].
proof fn r2_pinned(cs: Seq<u32>, vs: Seq<u16>, p: int)
    requires
        cs.len() == vs.len(),
        cs.no_duplicates(),  // ◀ R2
        0 <= p < cs.len(),
    ensures
        tally(cs, vs)[cs[p]] == vs[p],
{
    // ? assert(cs[spot(cs, cs[p])] == cs[p]);
    // ? assert(tally(cs, vs.update(p, 7)) == tally(cs, vs).insert(cs[p], 7));
}

// R3 · a witness assert. `t.to_set().contains(y)` is an "exists an index of t holding y" GOAL,
// and the verifier does not search for the index: it finds it only if a term t[k] equal to y is
// already around. After a push the new entry sits at index s.len(), a term nobody wrote:
// `assert(s.push(x)[s.len() as int] == x);` writes it. Absence is the easy direction: when no
// index holds x, the verifier knows by itself that x is not in s.to_set().
proof fn r3_witness(s: Seq<u32>, x: u32)
    requires
        forall|j: int| 0 <= j < s.len() ==> s[j] != x,
    ensures
        s.push(x).to_set().contains(x),
{
    // ? assert(s.push(x).to_set().contains(x));
    // ? assert(!s.to_set().contains(x));
    assert(s.push(x)[s.len() as int] == x);  // ◀ R3
}

// R4 · `assert forall|j: int| A(j) implies B(j) by { … }` changes the CONTEXT: inside the block j
// is arbitrary and A(j) is known, and you prove B(j) there (with a witness, R3). Afterwards
// forall j, A(j) ==> B(j) is known. Quantify over the INDEX j and mark s[j] as the trigger.
// Here every old entry survives a prepend, t = s.insert(0, x), one index higher.
proof fn r4_all_kept(s: Seq<u32>, x: u32)
    ensures
        forall|j: int| 0 <= j < s.len() ==> s.insert(0, x).to_set().contains(s[j]),
{
    let t = s.insert(0, x);
    // ? assert forall|j: int| 0 <= j < s.len() implies t.to_set().contains(#[trigger] s[j]) by { }
    assert forall|j: int| 0 <= j < s.len() implies t.to_set().contains(#[trigger] s[j]) by {
        assert(t[j + 1] == s[j]);  // ◀ R4
    }
}

// R5 · `s.remove(p)` (the view of Vec::remove: v@ becomes old v@.remove(p)) moves every entry
// after p down by one; entries before p keep their index. Indexing into it is known by itself,
// but the index of s[j] in it, j - 1 for j > p, is again a term nobody wrote: the witness
// writes it.
proof fn r5_after_remove(s: Seq<u32>, p: int, j: int)
    requires
        0 <= p < j < s.len(),
    ensures
        s.remove(p).to_set().contains(s[j]),
{
    // ? assert(s.remove(p).len() == s.len() - 1);
    assert(s.remove(p)[j - 1] == s[j]);  // ◀ R5
}

// ==== Part W ==================================================================================

// W1 · R3 + R4 + R2: a new candidate c put at the FRONT of the tally. The key set gains c (a
// witness at index 0) and keeps every old candidate (an assert forall, one index higher). The
// values need nothing: the new cands still have no duplicates, so each spot is pinned (R2).
proof fn w1_add_front(cs: Seq<u32>, vs: Seq<u16>, c: u32, n: u16)
    requires
        cs.len() == vs.len(),
        cs.no_duplicates(),
        forall|j: int| 0 <= j < cs.len() ==> cs[j] != c,
    ensures
        tally(cs.insert(0, c), vs.insert(0, n)) == tally(cs, vs).insert(c, n as nat),
{
    let t = cs.insert(0, c);
    assert(t[0] == c);  // ◀ W1
    assert forall|j: int| 0 <= j < cs.len() implies t.to_set().contains(#[trigger] cs[j]) by {
        assert(t[j + 1] == cs[j]);  // ◀ W1
    }
}

// W2 · R5 + R4 in exec code: Vec::remove(0) returns the entry it takes out, and every later
// entry moves down by one. `let ghost s = v@;` names v before the change, so the assert forall
// after it can talk about the old entries.
fn w2_take_front(v: &mut Vec<u32>) -> (x: u32)
    requires
        old(v).len() > 0,
    ensures
        x == old(v)[0],
        forall|j: int| 1 <= j < old(v).len() ==> final(v)@.to_set().contains(old(v)[j]),
{
    let ghost s = v@;
    let x = v.remove(0);
    // ? assert(v@ == s.remove(0));
    assert forall|j: int| 1 <= j < s.len() implies v@.to_set().contains(#[trigger] s[j]) by {
        assert(v[j - 1] == s[j]);  // ◀ W2
    }
    x
}

} // verus!
