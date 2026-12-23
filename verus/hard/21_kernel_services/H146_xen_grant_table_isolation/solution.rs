// H146 | Hypervisor isolation with grant tables | 1-2 h | learner-found inductive invariant, spec-level state machine with a Step enum, Map with tuple keys, struct update syntax, exists in an invariant, choose for a witness, tuple-pattern triggers, two-state safety over a run, induction over a run, milestones
// GOAL
//   Xen's grant tables let one guest domain share a page with another. The hypervisor must keep
//   every guest's writes inside its own memory plus the pages shared with it, whatever the
//   guests request. Modeled subset (grant table v1), a frozen spec-level state machine with two
//   domains, Dom::A and Dom::B, on one CPU. A frame is a machine page number (nat), and
//   mem[frame] is its content (one byte per frame). owner maps each allocated frame to its
//   domain; a frame missing from owner is free (held by the hypervisor). p2m, Xen's
//   physical-to-machine table, maps (d, gfn) to (frame, writable): domain d's guest frame number
//   gfn is that frame, writable or read-only. A grant (d, gref) is entry gref of granter d's
//   grant table, { frame, grantee, readonly, mapped_at }: d lets grantee map frame, read-only
//   when readonly, and mapped_at is Some(gfn) while the grantee has it mapped at gfn (at most
//   one mapping per grant).
//   init: no grants; every p2m entry maps a frame its domain owns; no frame appears twice in p2m.
//   next(s, t, st) is one of seven steps. Their parameters are arbitrary guest requests, and the
//   checks written in next are the only ones made:
//     GrantAccess          d grants a frame it owns to the other domain
//                          (Linux's gnttab_grant_foreign_access)
//     MapGrant             the grantee maps an unmapped grant at a free gfn; the entry is
//                          writable iff the grant is not readonly (GNTTABOP_map_grant_ref)
//     UnmapGrant           the grantee removes that mapping (GNTTABOP_unmap_grant_ref)
//     EndAccess            d deletes a grant that is not mapped; while it is mapped nothing
//                          changes, the model of the "grant still in use" failure
//                          (Linux's gnttab_end_foreign_access)
//     GuestWrite           d writes v to the frame behind one of its writable p2m entries
//     DecreaseReservation  d gives one of its frames back to the hypervisor (balloon out),
//                          refused while d's grant table has a grant on that frame
//     PopulatePhysmap      d receives a free frame at a free gfn (balloon in)
//   Two simplifications. In Xen v1, GrantAccess and EndAccess are not hypercalls: the granter's
//   kernel writes its shared grant table itself, the entry holds the granter's gfn (not a
//   frame), and Xen checks that the granter owns the page only when GNTTABOP_map_grant_ref
//   translates that gfn. The model makes the ownership check at grant time and stores the
//   frame. And the DecreaseReservation check is stricter than Xen, which lets a domain release a
//   granted page and keeps the page alive by reference count until the grantee unmaps it.
//   Not modeled: grant copy and transfer, v2 tables, GNTMAP_device_map, the IOMMU.
//   may_write(s, d, f): frame f has an owner, and the owner is d, or the owner granted f to d
//   writable and d has that grant mapped. Prove guest_writes_isolated: in every run (init, then
//   next steps), every frame whose content a GuestWrite by d changes is one d may write. You
//   write the inductive invariant inv; the MILESTONEs are its three obligations and the
//   induction.
//
// GUIDE
//   Entries R1–R8 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv, step_inv and the theorem below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
pub enum Dom {
    A,
    B,
}

pub struct Grant {
    pub frame: nat,
    pub grantee: Dom,
    pub readonly: bool,
    pub mapped_at: Option<nat>,
}

pub struct St {
    pub owner: Map<nat, Dom>,
    pub grants: Map<(Dom, nat), Grant>,
    pub p2m: Map<(Dom, nat), (nat, bool)>,
    pub mem: Map<nat, u8>,
}

pub enum Step {
    GrantAccess { d: Dom, gref: nat, frame: nat, to: Dom, ro: bool },
    MapGrant { e: Dom, d: Dom, gref: nat, gfn: nat },
    UnmapGrant { e: Dom, d: Dom, gref: nat },
    EndAccess { d: Dom, gref: nat },
    GuestWrite { d: Dom, gfn: nat, v: u8 },
    DecreaseReservation { d: Dom, gfn: nat },
    PopulatePhysmap { d: Dom, gfn: nat, frame: nat },
}

spec fn init(s: St) -> bool {
    &&& s.grants == Map::<(Dom, nat), Grant>::empty()
    &&& forall|k: (Dom, nat)| #[trigger] s.p2m.contains_key(k)
        ==> s.owner.contains_key(s.p2m[k].0) && s.owner[s.p2m[k].0] == k.0
    &&& forall|k: (Dom, nat), j: (Dom, nat)|
        #[trigger] s.p2m.contains_key(k) && #[trigger] s.p2m.contains_key(j) && s.p2m[k].0 == s.p2m[j].0
        ==> k == j
}

spec fn next(s: St, t: St, st: Step) -> bool {
    match st {
        Step::GrantAccess { d, gref, frame, to, ro } => {
            &&& s.owner.contains_key(frame)
            &&& s.owner[frame] == d
            &&& to != d
            &&& !s.grants.contains_key((d, gref))
            &&& t == St {
                grants: s.grants.insert((d, gref), Grant { frame, grantee: to, readonly: ro, mapped_at: None }),
                ..s
            }
        },
        Step::MapGrant { e, d, gref, gfn } => {
            &&& s.grants.contains_key((d, gref))
            &&& s.grants[(d, gref)].grantee == e
            &&& s.grants[(d, gref)].mapped_at is None
            &&& !s.p2m.contains_key((e, gfn))
            &&& t == St {
                grants: s.grants.insert((d, gref), Grant { mapped_at: Some(gfn), ..s.grants[(d, gref)] }),
                p2m: s.p2m.insert((e, gfn), (s.grants[(d, gref)].frame, !s.grants[(d, gref)].readonly)),
                ..s
            }
        },
        Step::UnmapGrant { e, d, gref } => {
            &&& s.grants.contains_key((d, gref))
            &&& s.grants[(d, gref)].grantee == e
            &&& s.grants[(d, gref)].mapped_at is Some
            &&& t == St {
                grants: s.grants.insert((d, gref), Grant { mapped_at: None, ..s.grants[(d, gref)] }),
                p2m: s.p2m.remove((e, s.grants[(d, gref)].mapped_at->0)),
                ..s
            }
        },
        Step::EndAccess { d, gref } => {
            &&& s.grants.contains_key((d, gref))
            &&& if s.grants[(d, gref)].mapped_at is None {
                t == St { grants: s.grants.remove((d, gref)), ..s }
            } else {
                t == s
            }
        },
        Step::GuestWrite { d, gfn, v } => {
            &&& s.p2m.contains_key((d, gfn))
            &&& s.p2m[(d, gfn)].1
            &&& t == St { mem: s.mem.insert(s.p2m[(d, gfn)].0, v), ..s }
        },
        Step::DecreaseReservation { d, gfn } => {
            &&& s.p2m.contains_key((d, gfn))
            &&& s.owner.contains_key(s.p2m[(d, gfn)].0)
            &&& s.owner[s.p2m[(d, gfn)].0] == d
            &&& forall|r: nat| #[trigger] s.grants.contains_key((d, r)) ==> s.grants[(d, r)].frame != s.p2m[(d, gfn)].0
            &&& t == St { owner: s.owner.remove(s.p2m[(d, gfn)].0), p2m: s.p2m.remove((d, gfn)), ..s }
        },
        Step::PopulatePhysmap { d, gfn, frame } => {
            &&& !s.owner.contains_key(frame)
            &&& !s.p2m.contains_key((d, gfn))
            &&& t == St { owner: s.owner.insert(frame, d), p2m: s.p2m.insert((d, gfn), (frame, true)), ..s }
        },
    }
}

// d may write frame f: f has an owner, and it is d, or the owner granted f to d writable and d
// has that grant mapped.
spec fn may_write(s: St, d: Dom, f: nat) -> bool {
    &&& s.owner.contains_key(f)
    &&& (s.owner[f] == d || exists|g: (Dom, nat)| #[trigger] s.grants.contains_key(g) && g.0 == s.owner[f]
        && s.grants[g].frame == f && s.grants[g].grantee == d && !s.grants[g].readonly
        && s.grants[g].mapped_at is Some)
}

// frame f's content differs between m and n (it gained or lost a byte, or holds another one)
spec fn changed(m: Map<nat, u8>, n: Map<nat, u8>, f: nat) -> bool {
    m.contains_key(f) != n.contains_key(f) || (m.contains_key(f) && m[f] != n[f])
}

spec fn write_isolated(s: St, t: St, st: Step) -> bool {
    match st {
        Step::GuestWrite { d, .. } => forall|f: nat| #[trigger] changed(s.mem, t.mem, f) ==> may_write(s, d, f),
        _ => true,
    }
}

spec fn run(tr: Seq<St>, steps: Seq<Step>) -> bool {
    &&& tr.len() == steps.len() + 1
    &&& init(tr[0])
    &&& forall|i: int| 0 <= i < steps.len() ==> next(tr[i], tr[i + 1], #[trigger] steps[i])
}
// END SPEC

// The p2m entry k is explained: its domain owns the frame, or a grant to its domain is mapped
// exactly at k and gives the entry's frame and writability.
spec fn backed(s: St, k: (Dom, nat)) -> bool {
    ||| s.owner.contains_key(s.p2m[k].0) && s.owner[s.p2m[k].0] == k.0
    ||| exists|g: (Dom, nat)| #[trigger] s.grants.contains_key(g) && s.grants[g].grantee == k.0
        && s.grants[g].mapped_at == Some(k.1) && s.grants[g].frame == s.p2m[k].0
        && s.p2m[k].1 == !s.grants[g].readonly
}

/* SKELETON · inv
  The inductive invariant: init_inv, step_inv and inv_safe below must all verify. One `&&&`
  conjunct per role; the formulas are yours. Start from what inv_safe needs, run step_inv with
  its proof, and look at the arms that fail (probe them as in R2): each failure is a state your
  inv allows and no run reaches, so it names a fact to add (R1).
    backing      every p2m entry is explained: its domain owns the frame, or a grant is
                 mapped exactly there. The second case is an `exists` over grant keys     R4
    grants       what GrantAccess checked about a grant stays true while the grant lives
    one mapping  a domain maps a frame it owns at one gfn only (which step needs this?)   R6
  Checkpoints (measured on the solution, each conjunct dropped alone; try them on a copy with
  `tools/check-file <copy>`). Without backing: "postcondition not satisfied" on inv_safe's
  `write_isolated(s, t, st)`, and "assertion failed" on step_inv's backing `assert forall` and
  on its `assert(t.grants.contains_key(g))` (the `choose` has no `exists` to choose from). The
  stub's `true` gives the same three. Without the grants conjunct, or without its ownership part
  alone: "postcondition not satisfied" on step_inv's `inv(t)` and on inv_safe's
  `write_isolated(s, t, st)`, and "assertion failed" on step_inv's DecreaseReservation
  `assert forall`. Without its grantee part alone:
  "postcondition not satisfied" on step_inv's `inv(t)` only, with ✘ on the one-mapping `k == j`
  (MapGrant's new entry). Without one mapping: "assertion failed" on step_inv's backing
  `assert forall`.
*/
spec fn inv(s: St) -> bool {
    &&& forall|k: (Dom, nat)| #[trigger] s.p2m.contains_key(k) ==> backed(s, k)
    // WHY: DecreaseReservation checks only d's own grant table, and MapGrant's new entry is a
    // foreign frame only if the grantee is not the granter.
    &&& forall|g: (Dom, nat)| #[trigger] s.grants.contains_key(g) ==> {
        &&& s.owner.contains_key(s.grants[g].frame)
        &&& s.owner[s.grants[g].frame] == g.0
        &&& s.grants[g].grantee != g.0
    }
    // WHY: DecreaseReservation removes one gfn; a second gfn of d on the same frame would be
    // left mapping a free frame.
    &&& forall|k: (Dom, nat), j: (Dom, nat)|
        #[trigger] s.p2m.contains_key(k) && #[trigger] s.p2m.contains_key(j) && k.0 == j.0
        && s.p2m[k].0 == s.p2m[j].0 && s.owner.contains_key(s.p2m[k].0) && s.owner[s.p2m[k].0] == k.0
        ==> k == j
}

// MILESTONE (optional: change or delete)
// Obligation 1: every initial state satisfies inv.
proof fn init_inv(s: St)
    requires
        init(s),
    ensures
        inv(s),
{
}

/* SKELETON · step_inv
  With the right inv, Verus does most arms by itself. What it cannot do alone:
  1. The backing `exists` at t. One `assert forall|k| t.p2m.contains_key(k) implies … by { … }`
     over t's entries (a helper spec fn for "entry k is backed" keeps it short). Inside:
       an entry that s already backed by a grant: take that grant with `choose` and mention
       it in t, so the `exists` at t finds it                                              R4
       MapGrant's new entry: mention the grant it maps, in t                               R5
  2. DecreaseReservation's check is a forall over keys written `(d, r)`. For a grant key g it
     fires only on a term written as a tuple, `(g.0, g.1)` (or when both g.0 and g.1 already
     appear): restate the grants conjunct for t with an `assert forall` whose block mentions
     that term                                                                             R3
  Checkpoints (measured on the solution; try them on a copy with `tools/check-file <copy>`). Without
  the `choose` witness mentioned in t, or without MapGrant's mention: "assertion failed" on the
  backing `assert forall`. Without the `(g.0, g.1)` mention: "assertion failed" on the
  DecreaseReservation `assert forall`, with ✘ on
  `t.owner.dom().to_iset().contains(t.grants.index(g).frame)`. With an empty body: "postcondition
  not satisfied" on `inv(t)`, with ✘ on the backing and the grants conjuncts.
*/
// MILESTONE (optional: change or delete)
// Obligation 2: every step keeps inv.
proof fn step_inv(s: St, t: St, st: Step)
    requires
        inv(s),
        next(s, t, st),
    ensures
        inv(t),
{
    assert forall|k: (Dom, nat)| #[trigger] t.p2m.contains_key(k) implies backed(t, k) by {
        if s.p2m.contains_key(k) && !(s.owner.contains_key(s.p2m[k].0) && s.owner[s.p2m[k].0] == k.0) {
            let g = choose|g: (Dom, nat)| #[trigger] s.grants.contains_key(g) && s.grants[g].grantee == k.0
                && s.grants[g].mapped_at == Some(k.1) && s.grants[g].frame == s.p2m[k].0
                && s.p2m[k].1 == !s.grants[g].readonly;
            // WHY: the exists at t fires only on a term t.grants.contains_key(_) that names g.
            assert(t.grants.contains_key(g));
        }
        if let Step::MapGrant { e, d, gref, gfn } = st {
            assert(t.grants.contains_key((d, gref)));
        }
    }
    if let Step::DecreaseReservation { d, gfn } = st {
        assert forall|g: (Dom, nat)| #[trigger] t.grants.contains_key(g) implies
            t.owner.contains_key(t.grants[g].frame) && t.owner[t.grants[g].frame] == g.0 by {
            // WHY: the check's trigger is the tuple term (d, r); a bare g matches nothing.
            assert(s.grants.contains_key((g.0, g.1)));
        }
    }
}

// MILESTONE (optional: change or delete)
// Obligation 3: inv implies safety, here a property of one step from s.
proof fn inv_safe(s: St, t: St, st: Step)
    requires
        inv(s),
        next(s, t, st),
    ensures
        write_isolated(s, t, st),
{
}

// MILESTONE (optional: change or delete)
// The induction: inv holds at every position of a run.
proof fn lemma_inv_prefix(tr: Seq<St>, steps: Seq<Step>, k: int)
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

/* SKELETON · guest_writes_isolated
  1. One `assert forall|i: int| 0 <= i < steps.len() implies write_isolated(tr[i], tr[i + 1],
     steps[i]) by { … }`: inside the block i is arbitrary and in range.                    R8
  2. In the block: lemma_inv_prefix at i (induction on the position: init_inv at 0, then
     step_inv from position k - 1, R7), then inv_safe on the step from tr[i].           R7, R8
  Checkpoints (measured on the solution). Without the lemma_inv_prefix call: "precondition not
  satisfied" at the inv_safe call, with ✘ on `inv(tmp%)`. In lemma_inv_prefix, without the
  recursive call: "precondition not satisfied" at the step_inv call; without the step_inv call:
  "postcondition not satisfied" on `inv(tr[k])`. The init_inv and inv_safe calls can go: Verus
  unfolds init, inv and write_isolated by itself here, so they only document the plan.
*/
// BEGIN SPEC
proof fn guest_writes_isolated(tr: Seq<St>, steps: Seq<Step>)
    requires
        run(tr, steps),
    ensures
        forall|i: int| 0 <= i < steps.len() ==> #[trigger] write_isolated(tr[i], tr[i + 1], steps[i]),
// END SPEC
{
    assert forall|i: int| 0 <= i < steps.len() implies #[trigger] write_isolated(tr[i], tr[i + 1], steps[i]) by {
        lemma_inv_prefix(tr, steps, i);
        inv_safe(tr[i], tr[i + 1], steps[i]);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. inv_safe needs every writable p2m entry explained, so start from "every p2m entry is backed"
    (R4's exists). Then run step_inv and find, arm by arm (R2), which reachable facts are
    missing: DecreaseReservation and MapGrant are the arms to look at (R1, R6).
H2. A grant's frame is owned by its granter, and the grantee is the other domain (GrantAccess
    checked both; only DecreaseReservation and PopulatePhysmap change owner). A domain's own
    frame sits at one gfn of that domain (R6's two-binder forall; init gives it). In step_inv:
    carry old grant witnesses with choose (R4), name MapGrant's grant (R5), and fire
    DecreaseReservation's (d, r) check with the tuple term (g.0, g.1) (R3). The theorem is R8's
    assert forall over R7's induction.
H3. backed(s, k): (s.owner.contains_key(s.p2m[k].0) && s.owner[s.p2m[k].0] == k.0)
        || exists|g| #[trigger] s.grants.contains_key(g) && s.grants[g].grantee == k.0
           && s.grants[g].mapped_at == Some(k.1) && s.grants[g].frame == s.p2m[k].0
           && s.p2m[k].1 == !s.grants[g].readonly
    inv(s):  forall|k| #[trigger] s.p2m.contains_key(k) ==> backed(s, k),
             forall|g| #[trigger] s.grants.contains_key(g) ==> s.owner.contains_key(s.grants[g].frame)
                 && s.owner[s.grants[g].frame] == g.0 && s.grants[g].grantee != g.0,
             forall|k, j| #[trigger] s.p2m.contains_key(k) && #[trigger] s.p2m.contains_key(j)
                 && k.0 == j.0 && s.p2m[k].0 == s.p2m[j].0 && s.owner.contains_key(s.p2m[k].0)
                 && s.owner[s.p2m[k].0] == k.0 ==> k == j
    step_inv: in the backing assert forall, `let g = choose|g| <backed's exists body at s>;
    assert(t.grants.contains_key(g));`, and for MapGrant `assert(t.grants.contains_key((d, gref)));`.
*/
