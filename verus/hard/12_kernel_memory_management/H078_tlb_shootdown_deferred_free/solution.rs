// H078 | TLB shootdown and deferred free | 45-75 min | learner-found inductive invariant, Step enum state machine, struct update syntax, Seq of Maps with per-CPU triggers, map injectivity, generation counters, induction over a run, counterexample trace with an exists witness, milestones [R56]
// GOAL
//   When a kernel unmaps a page, other CPUs may still hold the old translation in their TLB
//   (translation lookaside buffer: a per-CPU cache of page-table entries, filled by the CPU's
//   MMU, the memory-management unit that walks the page table), so the frame cannot be freed at
//   once. This problem is an abstraction of the deferred free in Linux, where the unmap path
//   collects the pages in an mmu_gather batch and frees them only after a TLB shootdown has
//   flushed every CPU. Here each waiting frame is instead tagged with a flush generation and is
//   freed once every CPU has flushed after its unmap. Modeled subset, a frozen spec-level state
//   machine: 3 CPUs, 4 KiB pages, one address space (no ASIDs/PCIDs, the per-address-space tags
//   that let a TLB keep several address spaces), no global pages; a shootdown IPI
//   (inter-processor interrupt telling a CPU to flush) is one atomic full-flush step on its CPU.
//   vpn is a virtual page number, pfn a physical frame number.
//   A state Sys has: pt, the page table (vpn -> pfn); tlb[c], CPU c's TLB (vpn -> pfn) for
//   c = 0, 1, 2; gen, the number of unmaps so far; done[c], the value of gen at CPU c's last
//   flush; pending, the unmapped frames not yet freed (pfn -> the gen of its unmap); free, the
//   frames the allocator may hand out. init: pt, each tlb[c] and pending empty, gen 0, done all 0,
//   free any set. next(s, t, st) is one of six steps: Fill (CPU c caches pt[v]), Invlpg (CPU c
//   drops v), Unmap (pt loses v; its frame becomes pending with tag gen + 1; gen grows; the step
//   names no CPU), Flush (CPU c empties its TLB and sets done[c] = gen), Release (a pending frame
//   whose tag is <= done[c] for every c becomes free), MapPage (a free frame goes to an unmapped
//   vpn).
//   safe(s): no pt or TLB entry maps a free frame, and every TLB entry is current (equal to pt)
//   or stale from an unmap that CPU has not flushed since (pending tag > done[c]).
//   1. all_reachable_safe: every state of a run (init, then next steps) is safe. You write the
//      inductive invariant inv; the MILESTONEs are its three obligations and the induction.
//   2. local_release_breaks: under next_local, whose Release waits only for CPU 0's flush, give
//      a run that ends with a TLB entry mapping a free frame: a use after free. next_local is a
//      kernel that treats CPU 0 as the unmapping CPU, which flushes its own TLB and sends no IPIs.
//
// GUIDE
//   Entries R1–R8 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv and the two theorems below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub struct Sys {
    pub pt: Map<nat, nat>,
    pub tlb: Seq<Map<nat, nat>>,
    pub gen: nat,
    pub done: Seq<nat>,
    pub pending: Map<nat, nat>,
    pub free: Set<nat>,
}

pub enum Step {
    Fill { c: int, v: nat },
    Invlpg { c: int, v: nat },
    Unmap { v: nat },
    Flush { c: int },
    Release { p: nat },
    MapPage { v: nat, p: nat },
}

spec fn init(s: Sys) -> bool {
    &&& s.pt == Map::<nat, nat>::empty()
    &&& s.tlb == seq![Map::<nat, nat>::empty(), Map::<nat, nat>::empty(), Map::<nat, nat>::empty()]
    &&& s.gen == 0
    &&& s.done == seq![0nat, 0nat, 0nat]
    &&& s.pending == Map::<nat, nat>::empty()
}

spec fn next(s: Sys, t: Sys, st: Step) -> bool {
    match st {
        Step::Fill { c, v } => {
            &&& 0 <= c < 3
            &&& s.pt.contains_key(v)
            &&& t == Sys { tlb: s.tlb.update(c, s.tlb[c].insert(v, s.pt[v])), ..s }
        },
        Step::Invlpg { c, v } => {
            &&& 0 <= c < 3
            &&& t == Sys { tlb: s.tlb.update(c, s.tlb[c].remove(v)), ..s }
        },
        Step::Unmap { v } => {
            &&& s.pt.contains_key(v)
            &&& t == Sys {
                pt: s.pt.remove(v),
                pending: s.pending.insert(s.pt[v], s.gen + 1),
                gen: s.gen + 1,
                ..s
            }
        },
        Step::Flush { c } => {
            &&& 0 <= c < 3
            &&& t == Sys { tlb: s.tlb.update(c, Map::empty()), done: s.done.update(c, s.gen), ..s }
        },
        Step::Release { p } => {
            &&& s.pending.contains_key(p)
            &&& forall|c: int| 0 <= c < 3 ==> s.pending[p] <= #[trigger] s.done[c]
            &&& t == Sys { pending: s.pending.remove(p), free: s.free.insert(p), ..s }
        },
        Step::MapPage { v, p } => {
            &&& s.free.contains(p)
            &&& !s.pt.contains_key(v)
            &&& t == Sys { pt: s.pt.insert(v, p), free: s.free.remove(p), ..s }
        },
    }
}

spec fn safe(s: Sys) -> bool {
    &&& forall|v: nat| #[trigger] s.pt.contains_key(v) ==> !s.free.contains(s.pt[v])
    &&& forall|c: int, v: nat| 0 <= c < 3 && #[trigger] s.tlb[c].contains_key(v) ==> {
        &&& !s.free.contains(s.tlb[c][v])
        &&& (s.pt.contains_key(v) && s.pt[v] == s.tlb[c][v])
            || (s.pending.contains_key(s.tlb[c][v]) && s.pending[s.tlb[c][v]] > s.done[c])
    }
}

spec fn run(tr: Seq<Sys>, steps: Seq<Step>) -> bool {
    &&& tr.len() == steps.len() + 1
    &&& init(tr[0])
    &&& forall|i: int| 0 <= i < steps.len() ==> next(tr[i], tr[i + 1], #[trigger] steps[i])
}

// The buggy kernel: Release waits for CPU 0's flush only. Every other step is next's.
spec fn next_local(s: Sys, t: Sys, st: Step) -> bool {
    match st {
        Step::Release { p } => {
            &&& s.pending.contains_key(p)
            &&& s.pending[p] <= s.done[0]
            &&& t == Sys { pending: s.pending.remove(p), free: s.free.insert(p), ..s }
        },
        _ => next(s, t, st),
    }
}

spec fn run_local(tr: Seq<Sys>, steps: Seq<Step>) -> bool {
    &&& tr.len() == steps.len() + 1
    &&& init(tr[0])
    &&& forall|i: int| 0 <= i < steps.len() ==> next_local(tr[i], tr[i + 1], #[trigger] steps[i])
}

spec fn tlb_maps_free(s: Sys) -> bool {
    exists|c: int, v: nat| 0 <= c < 3 && #[trigger] s.tlb[c].contains_key(v) && s.free.contains(s.tlb[c][v])
}
// END SPEC

/* SKELETON · inv
  The inductive invariant: init_inv, step_inv and inv_safe below must all verify. One `&&&`
  conjunct per role; the formulas are yours. Start from safe alone, see which steps break it
  (probe each arm of step_inv as in R2), and add what that step needs:
    shape          tlb and done have one entry per CPU (Seq::update needs it)               R3
    safety         safe(s) itself                                                           R1
    generations    no CPU has flushed past the current generation, so the tag an
                   unmap hands out is newer than every done[c]
    mapped frames  a frame in pt is neither free (part of safe) nor pending
    pending        a pending frame is not free
    one owner      pt never maps two vpns to one frame (which step needs this?)            R4
  Checkpoints (measured on the solution, each conjunct dropped alone). Without the shape
  conjunct for tlb or for done, or without the generations, mapped-frames, pending or
  one-owner conjunct: "postcondition not satisfied" on step_inv's `inv(t)`. Without safe(s):
  the same, and "postcondition not satisfied" on inv_safe's `safe(s)`. The stub's `true` with
  everything else filled in: only inv_safe fails ("postcondition not satisfied" on `safe(s)`):
  `true` is inductive but says nothing.
*/
spec fn inv(s: Sys) -> bool {
    &&& s.tlb.len() == 3
    &&& s.done.len() == 3
    &&& safe(s)
    &&& forall|c: int| 0 <= c < 3 ==> #[trigger] s.done[c] <= s.gen
    &&& forall|v: nat| #[trigger] s.pt.contains_key(v) ==> !s.pending.contains_key(s.pt[v])
    &&& forall|p: nat| #[trigger] s.pending.contains_key(p) ==> !s.free.contains(p)
    // WHY: Unmap makes pt[v]'s frame pending; a second vpn on that frame would stay mapped
    // to a frame that Release can then free.
    &&& forall|v: nat, w: nat|
        #[trigger] s.pt.contains_key(v) && #[trigger] s.pt.contains_key(w) && s.pt[v] == s.pt[w] ==> v == w
}

// MILESTONE (optional: change or delete)
// Obligation 1: every initial state satisfies inv.
proof fn init_inv(s: Sys)
    requires
        init(s),
    ensures
        inv(s),
{
}

// MILESTONE (optional: change or delete)
// Obligation 2: every step keeps inv.
proof fn step_inv(s: Sys, t: Sys, st: Step)
    requires
        inv(s),
        next(s, t, st),
    ensures
        inv(t),
{
    // WHY: empty. Verus unfolds next and splits on st by itself; when inv is too weak, find the
    // failing step with `match st { … }` and an `assert(inv(t));` in one arm (R2).
}

// MILESTONE (optional: change or delete)
// Obligation 3: inv implies safety.
proof fn inv_safe(s: Sys)
    requires
        inv(s),
    ensures
        safe(s),
{
}

// MILESTONE (optional: change or delete)
// The induction: inv holds at every position of a run.
proof fn lemma_inv_prefix(tr: Seq<Sys>, steps: Seq<Step>, k: int)
    requires
        run(tr, steps),
        0 <= k < tr.len(),
    ensures
        inv(tr[k]),
    decreases k,
{
    if k == 0 {
        init_inv(tr[0]);
    } else {
        lemma_inv_prefix(tr, steps, k - 1);
        // WHY: run's forall fires on the term steps[k - 1] that this call mentions.
        step_inv(tr[k - 1], tr[k], steps[k - 1]);
    }
}

/* SKELETON · all_reachable_safe
  1. One `assert forall|i: int| 0 <= i < tr.len() implies safe(tr[i]) by { … }`: inside the
     block i is arbitrary and in range.                                                     R6
  2. In the block: lemma_inv_prefix at i (induction on the position: init_inv at 0, then
     step_inv from position k - 1, R5), then inv_safe at tr[i].                         R5, R6
  The order of the two calls is fixed: inv_safe needs inv(tr[i]) first.
  Checkpoints (measured on the solution). Without the lemma_inv_prefix call: "precondition not
  satisfied" at `inv_safe(tr[i])`. In lemma_inv_prefix, without the recursive call:
  "precondition not satisfied" at the step_inv call; without the step_inv call: "postcondition
  not satisfied" on `inv(tr[k])`. The init_inv and inv_safe calls can go when inv has init's
  consequences and safe(s) among its conjuncts: Verus unfolds inv and init by itself.
*/
// BEGIN SPEC
proof fn all_reachable_safe(tr: Seq<Sys>, steps: Seq<Step>)
    requires
        run(tr, steps),
    ensures
        forall|i: int| 0 <= i < tr.len() ==> safe(#[trigger] tr[i]),
// END SPEC
{
    assert forall|i: int| 0 <= i < tr.len() implies safe(#[trigger] tr[i]) by {
        lemma_inv_prefix(tr, steps, i);
        inv_safe(tr[i]);
    }
}

/* SKELETON · local_release_breaks
  Plan the run on paper first: when the frame is released, which CPU still holds the old
  translation, and how did it get there? (A handful of steps; init's pt is empty.)
  1. Name each state with `let`: s0 satisfies init (pick free yourself), and each later state
     is written exactly as next_local's step builds it, with struct update syntax
     `Sys { field: …, ..prev }`.                                                             R8
  2. tr = seq![s0, s1, …] and steps = seq![Step::…, …]; run_local over the two literals needs
     no help.                                                                                R8
  3. tlb_maps_free is an `exists`: name the witness with an assert that mentions its trigger
     term, `last.tlb[c].contains_key(v)` for your last state and your c and v. Then return
     (tr, steps).                                                                            R7
  Checkpoints (measured on the solution). Without the witness assert: "postcondition not
  satisfied" on `tlb_maps_free(r.0.last())`. A state that differs from what its step builds
  (one CPU number in a label changed, say): "postcondition not satisfied" on
  `run_local(r.0, r.1)`.
*/
// BEGIN SPEC
proof fn local_release_breaks() -> (r: (Seq<Sys>, Seq<Step>))
    ensures
        run_local(r.0, r.1),
        tlb_maps_free(r.0.last()),
// END SPEC
{
    let e = Map::<nat, nat>::empty();
    let s0 = Sys { pt: e, tlb: seq![e, e, e], gen: 0, done: seq![0nat, 0nat, 0nat], pending: e, free: set![7nat] };
    let s1 = Sys { pt: s0.pt.insert(0, 7), free: s0.free.remove(7), ..s0 };
    let s2 = Sys { tlb: s1.tlb.update(1, s1.tlb[1].insert(0, s1.pt[0])), ..s1 };
    let s3 = Sys { pt: s2.pt.remove(0), pending: s2.pending.insert(s2.pt[0], s2.gen + 1), gen: s2.gen + 1, ..s2 };
    let s4 = Sys { tlb: s3.tlb.update(0, Map::empty()), done: s3.done.update(0, s3.gen), ..s3 };
    let s5 = Sys { pending: s4.pending.remove(7), free: s4.free.insert(7), ..s4 };
    let tr = seq![s0, s1, s2, s3, s4, s5];
    let steps = seq![
        Step::MapPage { v: 0, p: 7 },
        Step::Fill { c: 1, v: 0 },
        Step::Unmap { v: 0 },
        Step::Flush { c: 0 },
        Step::Release { p: 7 },
    ];
    // WHY: an exists goal is proved only at a term matching its trigger: CPU 1 still maps vpn 0.
    assert(s5.tlb[1].contains_key(0));
    (tr, steps)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. safe is not inductive: Unmap and Release break it on states that safe allows but no run
    reaches. Write inv = safe, run step_inv, and look at the arms that fail (R2). Each failure
    names a fact about the state that you must add (R1), using R3's per-CPU forall and R4's
    two-binder forall.
H2. Unmap turns current TLB entries into stale ones with tag gen + 1, which must be > done[c]: so
    done[c] <= gen. Release frees p: so no pt entry may map a pending frame, and Unmap keeps that
    only if pt is injective. MapPage takes p from free: so pending frames are not free. Then
    lemma_inv_prefix is R5's induction and all_reachable_safe is R6's assert forall; the
    counterexample is W2's shape: R8's states, R7's witness.
H3. inv(s):  s.tlb.len() == 3, s.done.len() == 3, safe(s),
             forall|c: int| 0 <= c < 3 ==> #[trigger] s.done[c] <= s.gen,
             forall|v: nat| #[trigger] s.pt.contains_key(v) ==> !s.pending.contains_key(s.pt[v]),
             forall|p: nat| #[trigger] s.pending.contains_key(p) ==> !s.free.contains(p),
             forall|v: nat, w: nat| #[trigger] s.pt.contains_key(v) && #[trigger] s.pt.contains_key(w)
                 && s.pt[v] == s.pt[w] ==> v == w
    The run: MapPage { v: 0, p: 7 }, Fill { c: 1, v: 0 }, Unmap { v: 0 }, Flush { c: 0 },
    Release { p: 7 }, starting with free == set![7nat]; witness assert(s5.tlb[1].contains_key(0)).
*/
