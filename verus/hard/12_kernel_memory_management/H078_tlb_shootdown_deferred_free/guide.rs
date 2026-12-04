/* Guide for H078 (TLB shootdown and deferred free).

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
  - From a terminal: `tools/check-file verus/hard/12_kernel_memory_management/H078_tlb_shootdown_deferred_free/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H078` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no TLBs, no frames).
Assumed: Verus basics (spec fn, proof fn, requires/ensures, Seq/Map/Set and their operations,
recursive proof fns with decreases, assert forall).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Three small state machines. Each has a state struct, an enum of step labels, an init
// predicate and a step relation next(s, t, label): t is the state after the step.

// Relay: a baton passed between runners A and B; `flying` means it is in the air.
pub struct Relay {
    pub at_a: bool,
    pub at_b: bool,
    pub flying: bool,
}

pub enum Pass {
    AThrows,
    BCatches,
    BThrows,
    ACatches,
}

pub open spec fn relay_init(s: Relay) -> bool {
    s.at_a && !s.at_b && !s.flying
}

pub open spec fn relay_next(s: Relay, t: Relay, p: Pass) -> bool {
    match p {
        Pass::AThrows => s.at_a && t == Relay { at_a: false, flying: true, ..s },
        Pass::BCatches => s.flying && t == Relay { flying: false, at_b: true, ..s },
        Pass::BThrows => s.at_b && t == Relay { at_b: false, flying: true, ..s },
        Pass::ACatches => s.flying && t == Relay { flying: false, at_a: true, ..s },
    }
}

// The safety property: never two holders.
pub open spec fn one_holder(s: Relay) -> bool {
    !(s.at_a && s.at_b)
}

// A run: states tr[0..], labels ps[0..], tr[0] initial, each step from tr[i] to tr[i + 1].
pub open spec fn relay_run(tr: Seq<Relay>, ps: Seq<Pass>) -> bool {
    &&& tr.len() == ps.len() + 1
    &&& relay_init(tr[0])
    &&& forall|i: int| 0 <= i < ps.len() ==> relay_next(tr[i], tr[i + 1], #[trigger] ps[i])
}

// Store: three shelves c = 0, 1, 2, each a map item -> count; Put never stores more than cap.
pub struct Store {
    pub shelf: Seq<Map<nat, nat>>,
    pub cap: nat,
}

pub enum Op {
    Put { c: int, k: nat, n: nat },
    Take { c: int, k: nat },
}

pub open spec fn store_init(s: Store) -> bool {
    s.shelf == seq![Map::<nat, nat>::empty(), Map::<nat, nat>::empty(), Map::<nat, nat>::empty()]
}

pub open spec fn store_next(s: Store, t: Store, op: Op) -> bool {
    match op {
        Op::Put { c, k, n } => 0 <= c < 3 && n <= s.cap && t == Store { shelf: s.shelf.update(c, s.shelf[c].insert(k, n)), ..s },
        Op::Take { c, k } => 0 <= c < 3 && t == Store { shelf: s.shelf.update(c, s.shelf[c].remove(k)), ..s },
    }
}

// A careless Put that skips the cap check (for the counterexample in W2).
pub open spec fn store_next_sloppy(s: Store, t: Store, op: Op) -> bool {
    match op {
        Op::Put { c, k, n } => 0 <= c < 3 && t == Store { shelf: s.shelf.update(c, s.shelf[c].insert(k, n)), ..s },
        _ => store_next(s, t, op),
    }
}

pub open spec fn under_cap(s: Store) -> bool {
    forall|c: int, k: nat| 0 <= c < 3 && #[trigger] s.shelf[c].contains_key(k) ==> s.shelf[c][k] <= s.cap
}

pub open spec fn over_cap(s: Store) -> bool {
    exists|c: int, k: nat| 0 <= c < 3 && #[trigger] s.shelf[c].contains_key(k) && s.shelf[c][k] > s.cap
}

pub open spec fn store_run(tr: Seq<Store>, ops: Seq<Op>) -> bool {
    &&& tr.len() == ops.len() + 1
    &&& store_init(tr[0])
    &&& forall|i: int| 0 <= i < ops.len() ==> store_next(tr[i], tr[i + 1], #[trigger] ops[i])
}

pub open spec fn store_run_sloppy(tr: Seq<Store>, ops: Seq<Op>) -> bool {
    &&& tr.len() == ops.len() + 1
    &&& store_init(tr[0])
    &&& forall|i: int| 0 <= i < ops.len() ==> store_next_sloppy(tr[i], tr[i + 1], #[trigger] ops[i])
}

// Desk: owner maps a person to the badge they hold; spare holds the badges not handed out.
pub struct Desk {
    pub owner: Map<nat, nat>,
    pub spare: Set<nat>,
}

pub enum Act {
    Issue { who: nat, b: nat },
    Return { who: nat },
}

pub open spec fn desk_next(s: Desk, t: Desk, a: Act) -> bool {
    match a {
        Act::Issue { who, b } => s.spare.contains(b) && !s.owner.contains_key(who)
            && t == Desk { owner: s.owner.insert(who, b), spare: s.spare.remove(b) },
        Act::Return { who } => s.owner.contains_key(who)
            && t == Desk { owner: s.owner.remove(who), spare: s.spare.insert(s.owner[who]) },
    }
}

pub open spec fn no_spare_held(s: Desk) -> bool {
    forall|x: nat| #[trigger] s.owner.contains_key(x) ==> !s.spare.contains(s.owner[x])
}

// ==== Part R ==================================================================================

// R1 · an INDUCTIVE INVARIANT changes the GOAL LIST: the safety property is proved by three
// lemmas, init ==> inv, inv && next ==> inv (the step lemma), inv ==> safe. A safety property
// is often not inductive by itself: one_holder allows the state "A holds it AND it is in the
// air", and B catching then breaks it. No run reaches that state, so you add a conjunct that
// rules it out. That conjunct is the step.
pub open spec fn r1_inv(s: Relay) -> bool {
    &&& one_holder(s)
    &&& !(s.at_a && s.flying)  // ◀ R1
    &&& !(s.at_b && s.flying)  // ◀ R1
}

proof fn r1_step(s: Relay, t: Relay, p: Pass)
    requires
        r1_inv(s),
        relay_next(s, t, p),
    ensures
        r1_inv(t),
{
}

// R2 · `match p { … }` in a proof changes the CONTEXT per arm: in each arm the verifier knows
// which step ran, so it knows t exactly. An assert in one arm asks whether THAT step keeps the
// property. This is how to find the step that breaks a candidate invariant.
proof fn r2_arms(s: Relay, t: Relay, p: Pass)
    requires
        one_holder(s),
        relay_next(s, t, p),
{
    match p {
        Pass::AThrows => {
            // ? assert(one_holder(t) && t.flying);
        },
        Pass::BCatches => {
            // ? assert(t.at_b && !t.flying);
            // ? assert(one_holder(t));
        },
        _ => {},
    }
}

// R3 · a per-index forall over a Seq of Maps, `forall|c: int, k: nat| 0 <= c < 3 &&
// #[trigger] s.shelf[c].contains_key(k) ==> …`, needs a SHAPE conjunct in the invariant,
// `s.shelf.len() == 3`. Seq::update(c, x) says something about index c only when c is below
// the length; without the length, t.shelf[c] after an update is unknown. The step is that
// conjunct (it changes the CONTEXT of every step lemma).
pub open spec fn r3_inv(s: Store) -> bool {
    &&& s.shelf.len() == 3  // ◀ R3
    &&& under_cap(s)
}

proof fn r3_step(s: Store, t: Store, op: Op)
    requires
        r3_inv(s),
        store_next(s, t, op),
    ensures
        r3_inv(t),
{
    // ? assert(t.shelf.len() == 3);
}

// R4 · a TWO-BINDER forall, `forall|x: nat, y: nat| #[trigger] m.contains_key(x) &&
// #[trigger] m.contains_key(y) && m[x] == m[y] ==> x == y` (the map is injective), changes the
// CONTEXT: the two marked terms together are its trigger, so it fires on every pair of keys the
// proof mentions. Return puts owner[who] back in spare; only injectivity says no OTHER person
// still holds that badge.
pub open spec fn r4_inv(s: Desk) -> bool {
    &&& no_spare_held(s)
    &&& forall|x: nat, y: nat| #[trigger] s.owner.contains_key(x) && #[trigger] s.owner.contains_key(y) && s.owner[x] == s.owner[y] ==> x == y  // ◀ R4
}

proof fn r4_step(s: Desk, t: Desk, a: Act)
    requires
        r4_inv(s),
        desk_next(s, t, a),
    ensures
        r4_inv(t),
{
}

// R5 · a recursive proof fn with `decreases k` is INDUCTION over the positions of a run. The
// recursive call gives the invariant at k - 1 (CONTEXT), the step lemma moves it to k. The base
// case k == 0 is the init predicate, which Verus unfolds by itself here.
proof fn r5_prefix(tr: Seq<Relay>, ps: Seq<Pass>, k: int)
    requires
        relay_run(tr, ps),
        0 <= k < tr.len(),
    ensures
        r1_inv(tr[k]),
    decreases k,
{
    if k > 0 {
        r5_prefix(tr, ps, k - 1);  // ◀ R5
        r1_step(tr[k - 1], tr[k], ps[k - 1]);  // ◀ R5
    }
}

// R6 · `assert forall|i: int| R(i) implies Q(i) by { lemma(i); }` changes the CONTEXT: a lemma
// about ONE position becomes a fact about EVERY position. Inside the block i is arbitrary and
// R(i) is known.
proof fn r6_all(tr: Seq<Relay>, ps: Seq<Pass>)
    requires
        relay_run(tr, ps),
    ensures
        forall|i: int| 0 <= i < tr.len() ==> one_holder(#[trigger] tr[i]),
{
    assert forall|i: int| 0 <= i < tr.len() implies one_holder(#[trigger] tr[i]) by {
        r5_prefix(tr, ps, i);  // ◀ R6
    }
}

// R7 · an `exists` GOAL is proved only at a term that matches its trigger. The verifier does
// not search for a witness: an assert that mentions `s.shelf[1].contains_key(5)` names it.
proof fn r7_witness() -> (s: Store)
    ensures
        over_cap(s),
{
    let e = Map::<nat, nat>::empty();
    let s = Store { shelf: seq![e, e.insert(5, 9), e], cap: 4 };
    assert(s.shelf[1].contains_key(5));  // ◀ R7
    s
}

// R8 · a CONCRETE RUN: name each state with `let`, built exactly as the step relation builds it
// (struct update syntax `Relay { field: …, ..prev }` copies the other fields), then return
// seq![…] literals. The verifier reads a seq! literal entry by entry, so the run's forall over
// positions needs no help. A state that is not what its step builds is caught.
proof fn r8_trace() -> (r: (Seq<Relay>, Seq<Pass>))
    ensures
        relay_run(r.0, r.1),
        r.0.last().at_b,
{
    let s0 = Relay { at_a: true, at_b: false, flying: false };
    let s1 = Relay { at_a: false, flying: true, ..s0 };
    let s2 = Relay { flying: false, at_b: true, ..s1 };
    // ? assert(relay_next(s1, s2, Pass::BCatches));
    // ? assert(relay_next(s0, s0, Pass::AThrows));
    (seq![s0, s1, s2], seq![Pass::AThrows, Pass::BCatches])
}

// ==== Part W ==================================================================================

// W1 · R3 + R5 + R6: every state of a Store run is under cap. Induction over the run with the
// shaped invariant r3_inv (R5's shape, R3's step lemma), then one assert forall (R6).
proof fn w1_prefix(tr: Seq<Store>, ops: Seq<Op>, k: int)
    requires
        store_run(tr, ops),
        0 <= k < tr.len(),
    ensures
        r3_inv(tr[k]),
    decreases k,
{
    if k > 0 {
        w1_prefix(tr, ops, k - 1);  // ◀ W1
        r3_step(tr[k - 1], tr[k], ops[k - 1]);  // ◀ W1
    }
}

proof fn w1_all(tr: Seq<Store>, ops: Seq<Op>)
    requires
        store_run(tr, ops),
    ensures
        forall|i: int| 0 <= i < tr.len() ==> under_cap(#[trigger] tr[i]),
{
    assert forall|i: int| 0 <= i < tr.len() implies under_cap(#[trigger] tr[i]) by {
        w1_prefix(tr, ops, i);  // ◀ W1
    }
}

// W2 · R7 + R8: with the sloppy Put, a run ends over cap. Two states (R8), then the witness of
// over_cap at the last one (R7).
proof fn w2_sloppy_run() -> (r: (Seq<Store>, Seq<Op>))
    ensures
        store_run_sloppy(r.0, r.1),
        over_cap(r.0.last()),
{
    let e = Map::<nat, nat>::empty();
    let s0 = Store { shelf: seq![e, e, e], cap: 1 };
    let s1 = Store { shelf: s0.shelf.update(2, s0.shelf[2].insert(4, 6)), ..s0 };
    assert(s1.shelf[2].contains_key(4));  // ◀ W2
    (seq![s0, s1], seq![Op::Put { c: 2, k: 4, n: 6 }])
}

} // verus!
