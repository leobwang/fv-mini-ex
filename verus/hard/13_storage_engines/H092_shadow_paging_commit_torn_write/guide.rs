/* Guide for H092 (Shadow-paging commit survives torn writes).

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
  - From a terminal: `tools/check-file verus/hard/13_storage_engines/H092_shadow_paging_commit_torn_write/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H092` runs every experiment and prints what it says.
  - To try a SKELETON checkpoint, edit a copy of problem.rs or solution.rs and run
    `tools/check-file <copy>` on it (the learner's settings, without the frozen-spec check).
  - `./check verus H092` prints the last 25 lines of Verus's output, which can cut off the top
    of a long ✔/✘ tree, and only the message and location of each earlier error.
    `./check -v verus H092` prints all of it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a document editor whose
reviewer locks one page while edits to the other pages wait in a queue).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, if/else, match, Seq, Map, Option,
structs and enums), and H078's state machine with an invariant you write, induction over a run
and `assert forall … implies … by { … }`.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A document of 4 pages, pages[i] the text of page i (an int here). queue holds edits not yet
// saved: page number -> its new text. locked is the page a reviewer is reading, if any, and
// approved (ghost) is the text the reviewer approved when locking it.
pub struct Doc {
    pub pages: Seq<int>,
    pub queue: Map<nat, int>,
    pub locked: Option<nat>,
    pub approved: int,
}

// save: every queued edit lands, and the queue empties
pub open spec fn saved(s: Seq<int>, q: Map<nat, int>) -> Seq<int> {
    Seq::new(s.len(), |k: int| if q.contains_key(k as nat) { q[k as nat] } else { s[k] })
}

pub open spec fn save(d: Doc) -> Doc {
    Doc { pages: saved(d.pages, d.queue), queue: Map::empty(), ..d }
}

// the property we care about: a locked page still shows the approved text
pub open spec fn ok(d: Doc) -> bool {
    d.locked matches Some(i) ==> d.pages[i as int] == d.approved
}

// The editor's steps. Edit(i, v) queues an edit of a page that is not locked; Save lands the
// queue; Lock(i), only with an empty queue, locks page i and records its text as approved;
// Unlock. A run starts with 4 pages, an empty queue and no lock.
pub enum Act {
    Edit(nat, int),
    Save,
    Lock(nat),
    Unlock,
}

pub open spec fn doc_next(d: Doc, d2: Doc, a: Act) -> bool {
    match a {
        Act::Edit(i, v) => i < 4 && d.locked != Some(i) && d2 == Doc { queue: d.queue.insert(i, v), ..d },
        Act::Save => d2 == save(d),
        Act::Lock(i) => {
            &&& d.queue == Map::<nat, int>::empty()
            &&& i < 4
            &&& d2 == Doc { locked: Some(i), approved: d.pages[i as int], ..d }
        },
        Act::Unlock => d2 == Doc { locked: None, ..d },
    }
}

pub open spec fn doc_run(ds: Seq<Doc>, acts: Seq<Act>) -> bool {
    &&& ds.len() == acts.len() + 1
    &&& ds[0].pages.len() == 4
    &&& ds[0].queue == Map::<nat, int>::empty()
    &&& ds[0].locked is None
    &&& forall|k: int| 0 <= k < acts.len() ==> doc_next(ds[k], ds[k + 1], #[trigger] acts[k])
}

// ==== Part R ==================================================================================

// R1 · an INVARIANT conjunct changes the GOAL LIST: ok alone is not kept by save. Take a locked
// page 2 that shows the approved text, and an edit of page 2 in the queue: ok holds, save lands
// the edit, and ok fails. No run reaches that state (an edit of the locked page is never
// queued), but the step lemma does not know it: a counterexample to induction. The conjunct
// that rules it out says what the queue may hold. (The first conjunct is R3's.)
pub open spec fn r1_inv(d: Doc) -> bool {
    &&& d.locked matches Some(i) ==> i < d.pages.len()
    &&& ok(d)
    &&& forall|i: nat| #[trigger] d.queue.contains_key(i) ==> d.locked != Some(i)  // ◀ R1
}

proof fn r1_save_keeps(d: Doc)
    requires
        r1_inv(d),
    ensures
        r1_inv(save(d)),
{
}

// R2 · a forall over the KEYS of a Map, `forall|i: nat| #[trigger] q.contains_key(i) ==> P(i)`, is
// a CONTEXT fact that survives what a step does to the map, with no help: q.insert(j, v) when
// P(j) holds, and Map::empty(). The verifier knows that q.insert(j, v) contains j and the keys
// of q, and nothing else. What it cannot do is invent the fact: it must be in the requires (in
// the exercise: in inv). P(i) may also be about the stored value q[i] (the second step); then
// insert needs it of the new value v.
proof fn r2_keys(q: Map<nat, int>, j: nat, v: int, lock: nat)
    requires
        forall|i: nat| #[trigger] q.contains_key(i) ==> i != lock,  // ◀ R2
        j != lock,
        forall|i: nat| #[trigger] q.contains_key(i) ==> q[i] >= 0,  // ◀ R2
        v >= 0,
    ensures
        forall|i: nat| #[trigger] q.insert(j, v).contains_key(i) ==> i != lock,
        forall|i: nat| #[trigger] Map::<nat, int>::empty().contains_key(i) ==> i != lock,
        forall|i: nat| #[trigger] q.insert(j, v).contains_key(i) ==> q.insert(j, v)[i] >= 0,
{
    // ? assert(q.insert(j, v).contains_key(j) && q.insert(j, v)[j] == v);
}

// R3 · a fact about the payload of an Option goes under `o matches Some(i) ==>` (or, the same,
// `o is Some ==> P(o->0)`): `o->0` of a None is an unknown value, so the bare P(o->0) is not
// known. A struct update `Doc { queue: …, ..d }` copies every other field of d, so such a fact
// about d.locked carries over to the new state by itself.
proof fn r3_payload(d: Doc, d2: Doc, j: nat, v: int)
    requires
        d.locked matches Some(i) ==> i < d.pages.len(),  // ◀ R3
        d2 == (Doc { queue: d.queue.insert(j, v), ..d }),
    ensures
        d2.locked is Some ==> d2.locked->0 < d2.pages.len(),
{
    // ? assert(d2.locked == d.locked && d2.pages == d.pages);
    // ? assert(d.locked->0 < d.pages.len());
}

// R4 · `Seq::new(n, |k: int| if c(k) { new(k) } else { s[k] })` changes the CONTEXT only entry by
// entry: at an index j with 0 <= j < n and !c(j), the entry is s[j]. Both facts are needed.
// Then anything built from untouched entries is unchanged too, with no =~=: the verifier
// replaces equals by equals (a pair of entries, a lookup by a stored number). Whatever the
// changed entries become does not matter.
proof fn r4_frame(s: Seq<int>, q: Map<nat, int>, j: int)
    requires
        0 <= j < s.len(),  // ◀ R4
        !q.contains_key(j as nat),  // ◀ R4
    ensures
        saved(s, q)[j] == s[j],
        seq![saved(s, q)[j], 7] == seq![s[j], 7],
{
    // ? assert(saved(s, q).len() == s.len());
    // ? assert(saved(s, q) =~= s);
}

// R5 · #[verifier::opaque] on an invariant hides its body everywhere, also in this file: r5_inv(d)
// is then only a name, and a known r5_inv(d) proves the goal r5_inv(d) and nothing else.
// `reveal(r5_inv);` changes the CONTEXT: from that line to the end of the block the body is
// known, in the requires and in the ensures (which the tree then splits into conjuncts). So the
// obligations reveal it, and every other proof only calls them.
#[verifier::opaque]
pub open spec fn r5_inv(d: Doc) -> bool {
    d.pages.len() == 4
}

proof fn r5_start(ds: Seq<Doc>, acts: Seq<Act>)
    requires
        doc_run(ds, acts),
    ensures
        r5_inv(ds[0]),
{
    reveal(r5_inv);
}

proof fn r5_keeps(d: Doc, d2: Doc, a: Act)
    requires
        r5_inv(d),
        doc_next(d, d2, a),
    ensures
        r5_inv(d2),
{
    // ? assert(d.pages.len() == 4);
    reveal(r5_inv);  // ◀ R5
}

// R6 · a recursive proof fn with `decreases k` is an INDUCTION on k (as in H078): the call at
// k - 1 is the induction hypothesis, and it changes the CONTEXT: afterwards the invariant at
// ds[k - 1] is known, and the step lemma carries it to ds[k]. The invariant is opaque (R5), so
// k == 0 needs the start lemma too.
proof fn r6_inv_at(ds: Seq<Doc>, acts: Seq<Act>, k: int)
    requires
        doc_run(ds, acts),
        0 <= k < ds.len(),
    ensures
        r5_inv(ds[k]),
    decreases k,
{
    if k == 0 {
        r5_start(ds, acts);  // ◀ R6
    } else {
        r6_inv_at(ds, acts, k - 1);  // ◀ R6
        r5_keeps(ds[k - 1], ds[k], acts[k - 1]);
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 + R3 + R4: one invariant for every step of the editor. With the right conjuncts the step lemma
// needs no proof at all: the verifier unfolds doc_inv, splits doc_next's match, and the Map and
// Seq::new facts need no help. Each marked conjunct is a step: drop one and some step breaks
// ok or another conjunct (a counterexample to induction, R1).
pub open spec fn doc_inv(d: Doc) -> bool {
    &&& d.pages.len() == 4  // ◀ W1
    &&& d.locked matches Some(i) ==> i < 4  // ◀ W1
    &&& ok(d)
    &&& forall|i: nat| #[trigger] d.queue.contains_key(i) ==> d.locked != Some(i)  // ◀ W1
}

proof fn w1_step_keeps(d: Doc, d2: Doc, a: Act)
    requires
        doc_inv(d),
        doc_next(d, d2, a),
    ensures
        doc_inv(d2),
{
}

// W2 · R5 + R6 + H078's assert forall: every state of an editor run is ok. sealed is doc_inv
// made opaque; its three obligations reveal it, the induction only calls them, and the by
// block calls the induction at each k, then w2_ok: sealed is opaque, so ok does not follow
// from it by unfolding (the probe, with only the induction).
#[verifier::opaque]
pub open spec fn sealed(d: Doc) -> bool {
    doc_inv(d)
}

proof fn w2_start(ds: Seq<Doc>, acts: Seq<Act>)
    requires
        doc_run(ds, acts),
    ensures
        sealed(ds[0]),
{
    reveal(sealed);
}

proof fn w2_keeps(d: Doc, d2: Doc, a: Act)
    requires
        sealed(d),
        doc_next(d, d2, a),
    ensures
        sealed(d2),
{
    reveal(sealed);
    w1_step_keeps(d, d2, a);
}

proof fn w2_ok(d: Doc)
    requires
        sealed(d),
    ensures
        ok(d),
{
    reveal(sealed);
}

proof fn w2_at(ds: Seq<Doc>, acts: Seq<Act>, k: int)
    requires
        doc_run(ds, acts),
        0 <= k < ds.len(),
    ensures
        sealed(ds[k]),
    decreases k,
{
    if k == 0 {
        w2_start(ds, acts);
    } else {
        w2_at(ds, acts, k - 1);
        w2_keeps(ds[k - 1], ds[k], acts[k - 1]);
    }
}

proof fn w2_run_ok(ds: Seq<Doc>, acts: Seq<Act>)
    requires
        doc_run(ds, acts),
    ensures
        forall|k: int| 0 <= k < ds.len() ==> #[trigger] ok(ds[k]),
{
    // ? assert forall|k: int| 0 <= k < ds.len() implies #[trigger] ok(ds[k]) by { w2_at(ds, acts, k); }
    assert forall|k: int| 0 <= k < ds.len() implies #[trigger] ok(ds[k]) by { w2_at(ds, acts, k); w2_ok(ds[k]); }  // ◀ W2
}

} // verus!
