/* Guide for H136 (Seqlock top of book: no torn quote).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or an assertion fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/20_trading_systems/H136_seqlock_top_of_book/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H136` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no seqlock, no quote words).
Assumed: Verus basics (fn, requires/ensures, spec fn, proof fn, structs and enums, Seq, `match`).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// Tr: a transfer between two accounts in two steps. Debit takes x from a and holds it while
// busy; Credit adds the held amount to b. A run starts with a + b == 100.
pub struct Tr {
    pub a: int,
    pub b: int,
    pub held: int,
    pub busy: bool,
}

pub enum Mv {
    Debit { x: int },
    Credit,
}

pub open spec fn tr_init(s: Tr) -> bool {
    s.a + s.b == 100 && !s.busy
}

pub open spec fn tr_next(s: Tr, t: Tr, m: Mv) -> bool {
    match m {
        Mv::Debit { x } => !s.busy && 0 <= x <= s.a && t == Tr { a: s.a - x, held: x, busy: true, ..s },
        Mv::Credit => s.busy && t == Tr { b: s.b + s.held, busy: false, ..s },
    }
}

// a run: xs[0] is initial and each xs[i + 1] follows xs[i] by the move ms[i]
pub open spec fn tr_run(xs: Seq<Tr>, ms: Seq<Mv>) -> bool {
    &&& xs.len() == ms.len() + 1
    &&& tr_init(xs[0])
    &&& forall|i: int| 0 <= i < ms.len() ==> tr_next(xs[i], xs[i + 1], #[trigger] ms[i])
}

// Cp: a backup job copies the 3 blocks of disk into snap, block i next; saved is the list of
// finished copies.
pub struct Cp {
    pub disk: Seq<int>,
    pub snap: Seq<int>,
    pub i: nat,
    pub saved: Seq<Seq<int>>,
}

pub open spec fn backed_up(s: Cp) -> bool {
    s.saved.last() == s.disk
}

// Sc: a scanner appends src[k] to out, k next; Restart throws out away.
pub struct Sc {
    pub src: Seq<int>,
    pub out: Seq<int>,
    pub k: nat,
}

pub enum ScStep {
    Take,
    Restart,
}

pub open spec fn sc_next(s: Sc, t: Sc, m: ScStep) -> bool {
    match m {
        ScStep::Take => s.k < s.src.len() && t == Sc { out: s.out.push(s.src[s.k as int]), k: s.k + 1, ..s },
        ScStep::Restart => t == Sc { out: Seq::empty(), k: 0, ..s },
    }
}

pub open spec fn sc_inv(s: Sc) -> bool {
    s.k <= s.src.len() && s.out == s.src.subrange(0, s.k as int)
}

pub open spec fn sc_full(s: Sc) -> bool {
    s.out == s.src
}

// ==== Part R ==================================================================================

// R1 · struct update `Tr { b: e, busy: false, ..s }` changes the CONTEXT: a fact
// `t == Tr { b: e, ..s }` says t.b == e for each field written and t.f == s.f for every other
// field f. That is how a step written with `..s` is read: whatever it does not name is unchanged.
// (In a `requires` the literal needs parentheses, `t == (Tr { .. })`; in a spec fn body it does not.)
proof fn r1_update(s: Tr, t: Tr)
    requires
        t == (Tr { b: s.b + s.held, busy: false, ..s }),
{
    // ? assert(t.a == s.a && t.held == s.held);
    // ? assert(!t.busy);
    // ? assert(t.b == s.b);
}

// R2 · strengthening the invariant changes the GOAL LIST of the step lemma: inv(t) is one goal
// per conjunct, proved from inv(s) and the step. The safety a + b <= 100 alone is not kept by
// Credit: from a + b <= 100 nothing bounds a + b + held. The extra conjunct, true in every state
// a run reaches, is what makes the step lemma go through.
pub open spec fn tr_inv(s: Tr) -> bool {
    &&& s.a + s.b <= 100
    &&& s.a + s.b + if s.busy { s.held } else { 0 } == 100  // ◀ R2
}

proof fn r2_step(s: Tr, t: Tr, m: Mv)
    requires
        tr_inv(s),
        tr_next(s, t, m),
    ensures
        tr_inv(t),
{
}

// R3 · a conjunct `forall|k: int| 0 <= k < s.i ==> s.snap[k] == s.disk[k]` (in cp_inv below)
// changes the CONTEXT wherever cp_inv is known: every block before i is already copied. The
// verifier keeps it through `snap.update(i, disk[i])` and `i + 1` by itself: update changes
// entry i only. Without it, nothing at all is known about snap's entries.
pub open spec fn cp_inv(s: Cp) -> bool {
    &&& s.disk.len() == 3
    &&& s.snap.len() == 3
    &&& s.i <= 3
    &&& forall|k: int| 0 <= k < s.i ==> s.snap[k] == s.disk[k]  // ◀ R3
}

proof fn r3_copy(s: Cp, t: Cp)
    requires
        cp_inv(s),
        s.i < 3,
        t == (Cp { snap: s.snap.update(s.i as int, s.disk[s.i as int]), i: s.i + 1, ..s }),
    ensures
        cp_inv(t),
        t.i == 3 ==> t.snap[1] == t.disk[1],
{
    // ? assert(t.snap[s.i as int] == s.disk[s.i as int]);
}

// R4 · `assert(s.snap =~= s.disk);` changes the CONTEXT: it compares the two sequences element
// by element and afterwards s.snap == s.disk is known. A Seq equality inside a spec fn
// (backed_up) or a push is not compared element by element by itself: the finished copy needs
// the step before it can be saved.
proof fn r4_seal(s: Cp, t: Cp)
    requires
        cp_inv(s),
        s.i == 3,
        t == (Cp { saved: s.saved.push(s.snap), ..s }),
    ensures
        backed_up(t),
{
    assert(s.snap =~= s.disk);  // ◀ R4
}

// R5 · `assert(t.out =~= t.src.subrange(0, t.k as int));` changes the CONTEXT: "a prefix with one
// more element pushed is the longer prefix". The same step shows that a prefix of full length
// is the whole sequence (r5_full), and that Seq::empty() is the prefix of length 0 (the Restart
// arm of r6_step below).
proof fn r5_take(s: Sc, t: Sc)
    requires
        sc_inv(s),
        s.k < s.src.len(),
        t == (Sc { out: s.out.push(s.src[s.k as int]), k: s.k + 1, ..s }),
    ensures
        sc_inv(t),
{
    assert(t.out =~= t.src.subrange(0, t.k as int));  // ◀ R5
}

proof fn r5_full(s: Sc)
    requires
        sc_inv(s),
        s.k == s.src.len(),
    ensures
        sc_full(s),
{
    assert(s.src.subrange(0, s.k as int) =~= s.src);  // ◀ R5
}

// R6 · `match m { … }` in a proof fn changes the CONTEXT in each arm: the arm knows its variant,
// so the step's arm of sc_next (its guard and its new state) is known there and nowhere else. A
// line that holds for one step only (here the call r5_take(s, t), whose requires is Take's guard
// and new state) goes in that arm; `_ => {}` covers the steps that need nothing. The match has no
// step to toggle: the probes show what is known before it and inside each arm.
proof fn r6_step(s: Sc, t: Sc, m: ScStep)
    requires
        sc_inv(s),
        sc_next(s, t, m),
    ensures
        sc_inv(t),
{
    // ? assert(t.k == s.k + 1);
    // ? r5_take(s, t);
    match m {
        ScStep::Take => {
            // ? assert(t.k == s.k + 1 && t.src == s.src);
            r5_take(s, t);
        },
        ScStep::Restart => {
            // ? assert(t.k == 0 && t.out.len() == 0);
            assert(t.out =~= t.src.subrange(0, 0));  // ◀ R5
        },
    }
}

// R7 · induction over a run, a recursive proof fn with `decreases k`, changes the CONTEXT: the
// recursive call at k - 1 gives the invariant at the state before, and the step lemma carries it
// to xs[k]. The base case k == 0 is the initial state.
proof fn r7_prefix(xs: Seq<Tr>, ms: Seq<Mv>, k: int)
    requires
        tr_run(xs, ms),
        0 <= k < xs.len(),
    ensures
        tr_inv(xs[k]),
    decreases k,
{
    if k > 0 {
        r7_prefix(xs, ms, k - 1);  // ◀ R7
        r2_step(xs[k - 1], xs[k], ms[k - 1]);  // ◀ R7
    }
}

// R8 · `assert forall|i: int| R(i) implies Q(i) by { … }` changes the CONTEXT: inside the block i
// is an arbitrary index with R(i) known, and once Q(i) is proved there, `forall i. R(i) ==> Q(i)`
// is known. It is how a per-state lemma (R7) becomes a statement about every state of a run.
proof fn r8_all(xs: Seq<Tr>, ms: Seq<Mv>)
    requires
        tr_run(xs, ms),
    ensures
        forall|i: int| 0 <= i < xs.len() ==> #[trigger] xs[i].a + xs[i].b <= 100,
{
    assert forall|i: int| 0 <= i < xs.len() implies #[trigger] xs[i].a + xs[i].b <= 100 by {
        r7_prefix(xs, ms, i);  // ◀ R8
    }
}

// ==== Part W ==================================================================================

// W1 · R1 + R2 on a cache with a version number. Set bumps ver and writes val in one step;
// Load copies val into c and ver into cv. Safety: while cv still equals ver, c is val. The step
// lemma fails on Set until the invariant also says the stamp cv never runs ahead of ver: else a
// state with cv == ver + 1 would make the old copy look current after the bump.
pub struct Ca {
    pub ver: nat,
    pub val: int,
    pub loaded: bool,
    pub cv: nat,
    pub c: int,
}

pub enum CaStep {
    Set { v: int },
    Load,
}

pub open spec fn ca_next(s: Ca, t: Ca, m: CaStep) -> bool {
    match m {
        CaStep::Set { v } => t == Ca { ver: s.ver + 1, val: v, ..s },
        CaStep::Load => t == Ca { loaded: true, cv: s.ver, c: s.val, ..s },
    }
}

pub open spec fn ca_inv(s: Ca) -> bool {
    &&& s.loaded && s.cv == s.ver ==> s.c == s.val
    &&& s.loaded ==> s.cv <= s.ver  // ◀ W1
}

proof fn w1_step(s: Ca, t: Ca, m: CaStep)
    requires
        ca_inv(s),
        ca_next(s, t, m),
    ensures
        ca_inv(t),
{
}

} // verus!
