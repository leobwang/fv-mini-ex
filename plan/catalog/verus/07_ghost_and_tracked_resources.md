# Verus 07 · Ghost and tracked resources

Catalog section for `verus/medium|hard/07_ghost_and_tracked_resources/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E097, E098, E099, M087; learner on M087: solved in 8 runs, no hints used)

- **Shape, no channel/crash model.** Every problem is sequential. The "other party" (device, reader, receiver) is just a separate owner of tracked tokens. Leaks are a spec matter, because tracked values are affine and get dropped silently. The spec makes a displaced or moved permission come back: a `-> (tracked evicted: Option<T>)` result with `Some(old(m)[k])` / `is None` clauses (E097), or `wf()` on the receiving struct (M087).
- **Unforgeable tokens** (copy these names). Use `mod <name> { use vstd::prelude::*; pub tracked struct T { ghost f: nat } impl T { pub closed spec fn f(self) -> nat {..} } }`, with no exported constructor. Write `mod`, not `pub mod`, as in M086 and M087 (E097 is the exception). Changes go through `pub proof fn op(tracked &mut self, ..)`, whose ensures are stated on `old(self)`/`final(self)`. A restricted mint takes `tracked cap: &MintCap`, where `pub tracked struct MintCap { ghost sealed: () }` and no problem function is given one. After the module, import it with `use <name>::T;`. If the learner writes code inside the module, add `// BANNED: pub, impl` (M086).
- **Exec and tracked state together.** Write `struct S { bal: u64, coins: Tracked<Coins> }` with `impl S { spec fn wf(&self) -> bool { self.bal == self.coins@.amt() } }`. Put `wf()` in requires and ensures. Never use `type_invariant`.
- **Spec idioms.** Mutable parameters use `old(x)` and `final(x)`. A whole tracked map is compared as `*final(m) == old(m).remove(a).insert(b, v)`. PCell problems use `vstd::cell::pcell`: write `perm.id() == c.id()` and `*perm.value()`. Every fn that takes `Tracked<&mut PointsTo<_>>` must ensure `final(p).id() == c.id()`, or the caller loses the link (E098 R4). Ghost resources use `pt.id() == auth.id()` (a `Loc`).
- **Layout.** The first line is `// ID | Title | time | constructs`, then GOAL, then GUIDE ("Entries R1–Rn: one per construct, each an experiment …"). Outside `verus!`, write `use vstd::prelude::*;` plus named imports only (`use vstd::cell::pcell::{PCell, PointsTo};`, `use vstd::resource::map::{GhostMapAuth, GhostPointsTo};`). Never `vstd::resource::impls::*`, and never a glob import.
- **Folders.** `verus/easy/E0NN_<slug>/` and `verus/medium/07_ghost_and_tracked_resources/M0NN_<slug>/`, with the slug taken from the catalog's backticked name. Cheatsheets link `../../ANNOTATION_EFFECTS.md` from easy folders and `../../../ANNOTATION_EFFECTS.md` from medium ones.
- **SPEC blocks.** The frozen module and structs go in their own `// BEGIN SPEC … // END SPEC` block. Each function then gets `/* SKELETON · fn */`, followed by a BEGIN/END SPEC block holding just the signature and contract.
- **SKELETONs.** Numbered steps, each ending with its right-aligned entry tags (`R2 → R1`). A first paragraph says what is known about closed fns (only the ensures of the ops) and where the tracked state sits (borrowed vs owned). End with `Checkpoints (measured on the solution).`: each one gives the exact error kind and the clause it lands on, and covers the wrong turns a learner will try:
  - `x@.op(..)`
  - `let Tracked(c) = borrowed.field;`, including rustc's `&field` help line
  - a missing `if contains_key`
- **HINTS.** After `} // verus!`, using the `HINTS (spoilers below)` rule line. H1 is the idea, H2 the structure with entry refs, H3 near-code.
- **Guide placeholder objects** (never the problem's). Each problem's guide uses its own versions of the same constructs:
  - E097: `mod desk` with `Pass { ghost door: nat }` in a slot map.
  - E098: `c`/`pc` cells with functions `r1_is_small`/`r2_reset`/`r3_double` (×2 instead of +1).
  - E099: `a`/`p` over `GhostMapAuth<nat, int>` (the problem uses `auth`/`pt` over `<u64, u64>`).
  - M087: `mod water`, with `Water { ghost ml: nat }`, `pour_off`/`pour_in`, and `Jug { ml: u32, water: Tracked<Water> }` with `ok()`.

  Later problems pick a new everyday metaphor of this kind and rename `wf` to something like `ok`. The guide header says what Part W avoids ("no Coins, no Wallet"), and the Assumed line names earlier problems (E071, M086).
- **Measured facts: moving tracked values.**
  - `tracked_insert` overwrites and drops the old value with no error. Only the evicted/receiver clause fails.
  - `tracked_remove` outside `if m.contains_key(k)` gives "precondition not satisfied".
  - Building a token outside its module gives "disallowed: constructor for an opaque datatype".
  - `final(m) == ..` without `*` gives "The result of `final` must be dereferenced".
  - `*m.tracked_borrow(k)` used as a value gives E0507 "cannot move out of a shared reference".
- **Measured facts: modes and borrows.**
  - A proof fn called in a plain exec statement gives "cannot call function … with mode proof". Use `proof { }`, or a bare `let tracked x = …;`, which is legal in an exec body.
  - Changing tracked state in a field behind `&mut` works through `s.f.borrow_mut().op(..)`. Using `s.f@.op(..)` instead gives "cannot take mutable borrow of ghost-mode place", a mode error with no verification-results line.
  - `let Tracked(c) = s.f;` on a borrowed struct gives E0507, and rustc's suggested `&s.f`/`&mut s.f` is E0507 again.
  - On an owned struct, `let S { bal: x, coins: Tracked(mut c) } = s;` works, and `wf()` then carries over to the parts.
  - A u64 passed to a `nat` parameter gives E0308. Write `k as nat`.
  - Without `mut`, a changed `let tracked` in a proof fn gives E0596. Inside an exec `proof { }` block Verus accepts it anyway, so document `mut` as style.
- **Measured facts: PCell and ghost resources.**
  - `p.value()` in exec code gives "cannot call function … with mode spec".
  - `c.borrow(..)` returns `&u64`, while `read` returns `u64`.
  - `*` is optional in spec code. Read before you write, because write forgets the old value.
  - Exec arithmetic on the value read needs a bound on `*old(p).value()` in requires.
  - `pt.agree(auth)` is required: nothing links the two before it. Its only precondition is the id equality.
- **How the ✔/✘ tree prints things.**
  - `mut_ref_current(old(x))` is `old(x)`, and `mut_ref_future(old(x))` is `final(x)`.
  - `m.contains_key(k)` prints as `m.dom().to_iset().contains(k)`.
  - A by-value parameter `k` prints as `old(k)`.
  - A failed map `==` prints as `=~=` with "datatype is opaque here". That note is not a separate error.
- **What the learner flagged.** rustc's E0507 help suggests `let Tracked(c) = &from.coins;`. Every checkpoint or trap row that triggers E0507 must also cover that help line; M087 has since been fixed to do so. When an exercise chains two R entries on different borrowed fields in one `proof { }` block (split on one, join on another), the cheatsheet must say so in its "The exercise is …" line. A guide W entry may show the chain on placeholders, but must not give away the exercise.
- **Running checks.** `tools/check-file` accepts only problem.rs, solution.rs and guide.rs paths. Scratch files are rejected with "not a problem file". Learner docs should send experiments to the guide's `// ?` probes, not to scratch files.

Sources read: the four files each of `/home/leobwang/code/learn/fv-mini-ex/verus/easy/E097_move_tracked_map_entry/`, `/home/leobwang/code/learn/fv-mini-ex/verus/easy/E098_pcell_bump/`, `/home/leobwang/code/learn/fv-mini-ex/verus/easy/E099_ghost_map_points_to_agree/` and `/home/leobwang/code/learn/fv-mini-ex/verus/medium/07_ghost_and_tracked_resources/M087_linear_coins_ledger/`; the top of `/home/leobwang/code/learn/fv-mini-ex/plan/catalog/verus/07_ghost_and_tracked_resources.md`; and `/home/leobwang/code/learn/fv-mini-ex/plan/BUILD_SPEC.md` §8.1 and §13.


**Scope:** Topic 07 teaches proof-mode ownership in single-threaded Verus code: Ghost<T> and Tracked<T> wrappers, linear (tracked) tokens that cannot be duplicated or forged, permission-carrying cells (PCell/PointsTo, maybe-uninit cells, raw byte-range PointsToRaw), tracked collections of permissions, the vstd ghost resources (GhostVar, GhostMap auth/points-to/submap, GhostSet, persistent fragments, FracGhost) and hand-built resource algebras (ResourceAlgebra + PCM + Resource). Boundaries: plain View/type_invariant structs are topic 04; PPtr-linked structures and hash maps are 06; anything with threads, atomics, AtomicInvariant/LocalInvariant or locks is 08. Every problem here is sequential, and the resource reasoning is the point of the problem.

**Libraries and features:** vstd::prelude (Ghost, Tracked, tracked Map/Seq/Option ops: tracked_empty/insert/remove/borrow/push/pop/pop_front/take/unwrap), vstd::modes::tracked_swap (NOT in the prelude; call by full path), vstd::cell::pcell::{PCell, PointsTo}, vstd::cell::pcell_maybe_uninit::{PCell, PointsTo}, vstd::cell::CellId, vstd::raw_ptr::PointsToRaw (split/join/is_range/empty/provenance) + vstd::set_lib::set_int_range, vstd::resource::map::{GhostMapAuth, GhostPointsTo, GhostSubmap, GhostPersistentPointsTo}, vstd::resource::set::{GhostSetAuth, GhostSingleton}, vstd::resource::ghost_var::{GhostVarAuth, GhostVar}, vstd::resource::frac::FracGhost, vstd::resource::pcm::{PCM, Resource} (incl. Resource::extract), vstd::resource::algebra::ResourceAlgebra, vstd::resource::Loc, vstd::arithmetic::div_mod lemmas (bump allocator only). Not usable: verus_state_machines_macros (tokenized_state_machine!/state_machine! are rejected by --no-cheating).

**Modeling rules** (every problem in this topic states these):

- Sequential code only: no threads, atomics, locks or vstd::invariant (those are topic 08). 'Concurrent' actors such as a device, readers or workers are modeled as separate owners of tracked tokens, called in some order by exec code.
- Permissions are tracked (linear) values. They are never duplicated, but Verus lets them be dropped (affine). Whenever 'not leaked' matters, the spec makes the permission come back explicitly (free/reset/release take the Tracked permission as an argument).
- Every token-to-object link is an id equality stated in the spec: PCell uses CellId (`perm.id() == cell.id()`), vstd ghost resources use vstd::resource::Loc (`tok.id() == auth.id()`), Resource<P> uses `.loc()`. Never use int ids for vstd resources.
- User-defined tokens must be unforgeable. Put the tracked struct in a `mod` with private ghost fields and `closed spec fn` accessors, and mint it only through module functions. A tracked struct with pub fields can be built from nothing in proof code. If minting itself must be restricted, mint takes a tracked capability (e.g. `tracked &mut MintAuthority`) that the learner's functions are not given.
- Structs that mix exec fields with tracked fields updated together use a `wf()` spec fn in requires/ensures, not #[verifier::type_invariant]: assigning an exec field under a type invariant that mentions a tracked field fails at the assignment.
- A learner-written wf is safe only if `new` ensures wf and every observable ensures (view, returned values, ids) is frozen; otherwise freeze the wf. Each GOAL says which.
- To change a tracked value stored in a `Tracked<T>` field with a by-value API (Resource::update, PointsToRaw::split), move it out with `Resource::extract()` or `vstd::modes::tracked_swap` against a dummy (`PointsToRaw::empty(p.provenance())`), then put the result back.
- Devices and hardware are spec-level models: a frozen spec fn gives the device's effect (e.g. `dev_result(x)`). Each GOAL names the reduced subset (NVMe bring-up reduced to AQA + CC.EN; one-descriptor DMA; io_uring reduced to one SQ and one CQ of buffer indices). No timing, and no liveness: properties are 'never' properties.
- Fixed small instances first: 4 buffers, 4- or 8-entry tables, 4096-byte pages, capacity-3 semaphores, 64-slot arena capacity. General sizes appear only in hard problems.
- Each GOAL says which cell flavor it uses. pcell is always initialized and its `PointsTo::value()` returns `&V`, so specs dereference it. pcell_maybe_uninit has `is_init()`/`is_uninit()`, and its `value()` returns V.
- Sets: in this vstd every `Set` is finite and `Set::new(pred)` returns `Option<Set<A>>`. Specs describe ghost sets by membership (`forall|x| s.contains(x) <==> ...`) or with set_int_range / set! literals, never `Set::new(..) == ..`.
- Fractions: FracGhost uses spec `real`, which is exact, not float. Specs only use fixed fractions (1/2, 1/4). Where an equality theorem depends on share counts, use an integer-share custom PCM instead.
- Specs that compare a whole tracked `&mut` Map/Seq at exit write `*final(m) == ...`. Without the `*` the types do not match.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E097 | Move a permission between keys | easy | 1-3 min |  |
| E098 | Bump a PCell through its permission | easy | 2-3 min |  |
| E099 | A points-to agrees with its authority | easy | 1-2 min |  |
| M086 | Tracked permission token | medium | 10 min | M22 |
| M087 | Coins that cannot be forged or copied | medium | 10-15 min |  |
| M088 | Lazy initialization with an uninit permission | medium | 10-15 min |  |
| M089 | DMA buffer handoff | medium | 15-20 min |  |
| M090 | Slot arena with per-slot permissions | medium | 15-20 min |  |
| M091 | Carve a raw region into pages | medium | 15-20 min |  |
| M092 | Device bring-up typestate with a ghost variable | medium | 10-15 min |  |
| M093 | Per-key ownership of a table | medium | 15-20 min |  |
| M094 | Name registry with duplicable receipts | medium | 15-20 min |  |
| M095 | Recycled IDs stay unique | medium | 15-20 min |  |
| M096 | Fractional read shares of a config | medium | 10-15 min |  |
| M097 | Semaphore permits as a resource algebra | medium | 15-20 min |  |
| M098 | Design a write-once register algebra | medium | 10-15 min |  |
| H042 | Generational arena with stale-handle safety | hard | 1-2 h |  |
| H043 | Bump allocator over a raw region with marks | hard | 45-90 min |  |
| H044 | Zero-copy buffer handoff through submission and completion queues | hard | 45-90 min |  |
| H045 | RefCell borrow flags with permissions and reader tokens | hard | 1-2 h |  |
| H046 | Sharded table with submap ownership | hard | 45-75 min |  |
| H047 | Monotonic log sequence numbers as a resource algebra | hard | 45-75 min |  |
| H048 | Epoch-based reclamation, sequential model | hard | 1-2 h |  |

#### E097 · Move a permission between keys

`move_tracked_map_entry` · easy · 1-3 min

- **Spec:** Given a module-private tracked token `m::Perm` (private ghost field, no constructor exported), prove `proof fn rekey(tracked m: &mut Map<nat, m::Perm>, from: nat, to: nat)` with `requires old(m).contains_key(from), !old(m).contains_key(to)` and `ensures *final(m) == old(m).remove(from).insert(to, old(m)[from])`.
- **Constructs:** tracked Map: tracked_remove, tracked_insert; tracked &mut parameters; *final(m)
- **Notes:** Perm lives in a mod so the learner cannot build a fresh Perm and must move the existing one. Trap: `final(m) == ..` without `*` is a type error. Two-line solution verified in the draft's probe p20.

#### E098 · Bump a PCell through its permission

`pcell_bump` · easy · 2-3 min

- **Spec:** Implement `fn bump(c: &PCell<u64>, Tracked(p): Tracked<&mut PointsTo<u64>>)` (vstd::cell::pcell) with `requires old(p).id() == c.id(), *old(p).value() < u64::MAX` and `ensures final(p).id() == c.id(), *final(p).value() == *old(p).value() + 1`. The cell is only shared-borrowed. The mutation goes through the permission.
- **Constructs:** vstd::cell::pcell::{PCell, PointsTo}, Tracked(&perm)/Tracked(&mut perm) arguments, cell.read/write, *perm.value()
- **Notes:** Trap: `value()` returns &V, so the spec dereferences it. Empty stub fails. Introduces the 'shared cell, exclusive permission' idea that every PCell problem uses.

#### E099 · A points-to agrees with its authority

`ghost_map_points_to_agree` · easy · 1-2 min

- **Spec:** Prove `proof fn read_through(tracked auth: &GhostMapAuth<u64, u64>, tracked pt: &GhostPointsTo<u64, u64>)` with `requires pt.id() == auth.id()` and `ensures auth@.contains_key(pt.key()), auth@[pt.key()] == pt.value()`.
- **Constructs:** vstd::resource::map::{GhostMapAuth, GhostPointsTo}, calling a resource lemma (agree), Loc ids
- **Notes:** One call: `pt.agree(auth)`. Empty body fails. The card must give the import path `vstd::resource::map::*` (vstd::resource::impls is private).

#### M086 · Tracked permission token

`tracked_permission_token` · medium · 10 min, was M22

- **Spec:** A Vault (exec struct with `id: Ghost<int>` and `balance: u64`) may be modified only by a holder of the matching tracked `Key { ghost id: int }`. Implement `new_vault(id: Ghost<int>) -> (Vault, Tracked<Key>)` (key id = vault id, balance 0), `deposit(v: &mut Vault, amount, Tracked(k): Tracked<&Key>)` (requires k.id == v.id@ and no overflow; balance increases by amount, id unchanged), `deposit_twice` (two deposits through the same borrowed key), and `open_and_fund(a) -> Vault` (balance a, id 42).
- **Constructs:** tracked struct, Tracked<T>, Ghost<T>, let tracked, Tracked(&k) re-borrowing, Tracked(k) patterns
- **Notes:** Absorbed unchanged from verus/medium/M22_tracked_token.rs (solution verus/solutions/medium/M22_tracked_token.rs); it moves into this topic's folder as problem/solution plus guide/cheatsheet. First medium of the topic. Its Key has a pub field, so it is forgeable; linear_coins_ledger fixes that with module privacy. The guide should say so.

#### M087 · Coins that cannot be forged or copied

`linear_coins_ledger` · medium · 10-15 min

- **Spec:** Module `money` (frozen, proved) holds a tracked `Coins` with a private ghost amount, exposed through `closed spec fn amt()`, `proof fn split(tracked &mut self, k: nat) -> tracked Coins` (requires k <= amt) and `proof fn join(tracked &mut self, tracked other: Coins)`. The only way to create coins is `money::mint(tracked cap: &mut MintCap, n) -> tracked Coins`, which needs a tracked mint capability. Exec `Wallet { bal: u64, coins: Tracked<Coins> }` has frozen `wf: bal == coins.amt()`. Implement `pay(from: &mut Wallet, to: &mut Wallet, k: u64)` (no MintCap parameter) with `requires wf both, k <= from.bal, to.bal + k <= u64::MAX` and `ensures wf both, final(from).bal == old(from).bal - k, final(to).bal == old(to).bal + k`.
- **Constructs:** module privacy for unforgeable tracked tokens, closed spec accessors, splitting/joining tracked values inside &mut fields (borrow_mut), exec/ghost consistency invariant
- **Notes:** Reviewer fix: the draft let `money::mint` be called freely, so pay could mint the k coins instead of moving them, and its 'sum conserved' ensures followed from the other two by arithmetic. Now mint needs a MintCap that pay is not given, so the only way to meet wf on `to` is to split coins off `from`. Trap: the coins cannot be moved out of `from.coins` by value; split in place through `from.coins.borrow_mut()`. Domain: ledger/escrow balances as linear resources.

#### M088 · Lazy initialization with an uninit permission

`lazy_init_cell` · medium · 10-15 min

- **Spec:** Using vstd::cell::pcell_maybe_uninit, implement `Lazy { cell: PCell<u64>, perm: Tracked<PointsTo<u64>>, inited: bool }` with a learner-written `wf` and the frozen spec `view() -> Option<u64>` (None iff `perm@.is_uninit()`, else Some(perm@.value())). Implement `new() -> Lazy` (wf, view None); `get_or_init(&mut self, v: u64) -> u64` (requires wf; returns the old value if Some, else v; ensures wf and final view == Some(result)); and `take(&mut self) -> Option<u64>` (requires wf; returns the old view; ensures wf and final view None).
- **Constructs:** pcell_maybe_uninit::{PCell, PointsTo}, is_init/is_uninit, put/take/borrow, exec flag mirrored to permission state
- **Notes:** Trap: `put` requires an uninit permission and `take` an init one, so wf must tie the exec flag to `perm.is_init()` and the permission id to the cell. A vacuous wf is ruled out because new ensures wf and the view is frozen. Domain: lazy statics / once-initialized device config.

#### M089 · DMA buffer handoff

`dma_buffer_handoff` · medium · 15-20 min

- **Spec:** Model a one-descriptor DMA engine (named subset: submit hands the buffer to the device; completion hands it back with contents `dev_result(input)`, where `dev_result(x: u64) -> u64 { x % 251 }` is frozen). Use vstd::cell::pcell. `Dma { held: Tracked<Option<PointsTo<u64>>>, busy: bool, buf: Ghost<CellId>, pending: Ghost<u64> }` with frozen wf: `busy <==> held@ is Some`, and a held permission has id == buf@. Implement `submit(&mut self, Tracked(p): Tracked<PointsTo<u64>>)` (requires wf, !busy, p.id() == buf@; ensures wf, busy, pending == *p.value()) and `complete(&mut self, c: &PCell<u64>) -> Tracked<PointsTo<u64>>` (requires wf, busy, c.id() == buf@; ensures wf, !busy, returned perm id == buf@ and *value == dev_result(old pending)). Also implement the client `round_trip(d: &mut Dma, c: &PCell<u64>, Tracked(p), v: u64) -> (u64, Tracked<PointsTo<u64>>)` that writes v, submits, completes and reads, returning dev_result(v).
- **Constructs:** Tracked<Option<PointsTo>> field, tracked_take / Some(p) moves, ownership transfer to a device model, Ghost bookkeeping field
- **Notes:** Lesson: while the device owns the permission the CPU cannot read the buffer, because it holds no PointsTo; no runtime check is needed. complete must actually write dev_result into the cell (through the held permission) before handing it back. Pattern verified in draft probe p15. Integers only.

#### M090 · Slot arena with per-slot permissions

`slot_arena_permissions` · medium · 15-20 min

- **Spec:** Implement `Arena { cells: Vec<PCell<u64>> (pcell_maybe_uninit), perms: Tracked<Map<nat, PointsTo<u64>>> }` with the frozen `view() -> Map<nat, Option<u64>>` (dom = 0..cells.len(); None = uninit) and a learner-written wf. Implement `new()` (empty view), `alloc(&mut self) -> usize` (requires cells.len() < usize::MAX; returns the old length i; view.insert(i, None)), `put(&mut self, i, v)` (requires view[i] is None; view.insert(i, Some(v))), `get(&self, i) -> u64` (requires view[i] is Some; returns it) and `take(&mut self, i) -> u64` (requires Some; returns it; view.insert(i, None)).
- **Constructs:** Vec<PCell> + tracked Map of permissions, tracked_remove/put/tracked_insert round trip, Map::new(dom, f) view, =~= on views
- **Notes:** Draft probe p08 verified alloc+put. Trap: Map::new takes a Set (use perms@.dom()), not a predicate; writing the view's domain as Set::new(..) fails because Set::new returns Option in this vstd. No slot reuse here (generational_arena adds it).

#### M091 · Carve a raw region into pages

`carve_region_into_pages` · medium · 15-20 min

- **Spec:** Prove `proof fn carve(tracked p: PointsToRaw, base: int, n: nat) -> (tracked pages: Seq<PointsToRaw>)` with `requires p.is_range(base, (n * 4096) as int)` and `ensures pages.len() == n, forall|i| 0 <= i < n ==> pages[i].is_range(base + i * 4096, 4096)`. Also prove the inverse `proof fn reassemble(tracked pages: Seq<PointsToRaw>, base: int, n: nat) -> (tracked p: PointsToRaw)` (requires carve's postcondition; ensures `p.is_range(base, (n * 4096) as int)`).
- **Constructs:** vstd::raw_ptr::PointsToRaw split/join, vstd::set_lib::set_int_range, recursive proof fn returning tracked values, tracked Seq (tracked_empty/tracked_push/tracked_pop), decreases
- **Notes:** carve verified in draft probe p17 (~10 lines; reviewer re-ran it). Trap: split wants a finite Set<int> from set_lib, not iset_lib. reassemble needs tracked_pop from the back (or recursion on a prefix) and an index shift. Page size 4096 is fixed. Domain: carving a physical region into page frames as a pure permission split.

#### M092 · Device bring-up typestate with a ghost variable

`device_typestate_ghost_var` · medium · 10-15 min

- **Spec:** NVMe bring-up reduced to registers AQA (u32) and CC.EN (bool) with frozen states `enum DevState { Reset, Configured, Enabled }`. `Ctrl { aqa: u32, cc_en: bool, cmds: Ghost<Seq<u32>>, auth: Tracked<GhostVarAuth<DevState>> }` has frozen `wf`: the auth value is the state the registers encode (Reset: aqa == 0 && !cc_en; Configured: aqa != 0 && !cc_en; Enabled: aqa != 0 && cc_en). The driver holds a `GhostVar<DevState>` whose id matches. Implement `new() -> (Ctrl, Tracked<GhostVar<DevState>>)` (Reset), `configure(&mut self, Tracked(tok): Tracked<&mut GhostVar>, aqa: u32)` (requires tok@ == Reset, aqa != 0; ends Configured), `enable` (requires Configured; ends Enabled), `reset` (any state -> Reset), and `submit_admin(&mut self, Tracked(tok): Tracked<&GhostVar>, cmd: u32)` (requires wf, id match and tok@ == Enabled only; ensures `old(self).cc_en && old(self).aqa != 0`, registers unchanged and cmds == old.push(cmd)).
- **Constructs:** vstd::resource::ghost_var::{GhostVarAuth, GhostVar}, agree/update through a Tracked field, wf ties exec registers to the auth, typestate
- **Notes:** Lesson: holding the token alone, with no runtime check, proves the device is enabled. submit_admin's precondition says nothing about registers; `agree` brings the facts in. Pattern verified in draft probe p09. Use wf, not type_invariant (assignment trap). The GOAL names the NVMe subset.

#### M093 · Per-key ownership of a table

`per_key_table_ownership` · medium · 15-20 min

- **Spec:** `Table { vals: Vec<u64>, auth: Tracked<GhostMapAuth<nat, u64>> }` with frozen wf: vals.len() == 4 and `auth@ == Map::new(set_int_range-style dom 0..4, |k| vals[k])` (stated by membership: dom is exactly {0,1,2,3} and each value matches). Implement `new() -> (Table, Tracked<GhostSubmap<nat,u64>>)` (all zeros, submap covering all four keys); `get(&self, k: usize, Tracked(pt): Tracked<&GhostPointsTo<nat,u64>>) -> u64` (requires wf, pt.id() == auth id, k == pt.key(); ensures r == pt.value(); no bounds precondition on k); `set(&mut self, k, Tracked(pt): Tracked<&mut GhostPointsTo>, v)` (ensures wf, final pt.value() == v, key/id unchanged); and the client `two_writers(t: &mut Table, Tracked(sub))` that splits points-tos for keys 0 and 1 from sub, sets key 0 to 7, and ensures get(1) still returns the value key 1 had on entry.
- **Constructs:** GhostMapAuth/GhostPointsTo/GhostSubmap::split_points_to, update with auth, key in-bounds via agree, frame reasoning
- **Notes:** Lesson: the points-to gives both 'key is in bounds' and 'my value is current', and frames other clients' keys. Trap: after split_points_to, pt.value() is known only through a snapshot of sub@ taken before the split (draft probe p04). Do not write the wf with Set::new (returns Option).

#### M094 · Name registry with duplicable receipts

`name_registry_receipts` · medium · 15-20 min

- **Spec:** `Registry { names: Vec<u64>, vals: Vec<u64>, auth: Tracked<GhostMapAuth<u64, u64>> }` with learner-written wf and the frozen spec `id()`. Implement `new()`; `register(&mut self, name, val) -> Option<Tracked<GhostPersistentPointsTo<u64,u64>>>`: None iff name was already registered (frozen: iff `old(self).auth@.contains_key(name)`), else a persistent receipt with key name, value val and the registry id; `lookup(&self, name, Tracked(r): Tracked<&GhostPersistentPointsTo<u64,u64>>) -> u64` with `requires wf, r.id() == id(), r.key() == name` and `ensures result == r.value()` (a linear scan with no 'not found' return); and `copy(Tracked(r): Tracked<&..>) -> Tracked<..>` returning a duplicate with the same id/key/value.
- **Constructs:** persistent (duplicable) ghost fragments: persist/duplicate/agree, linear scan with invariant, receipts that prove presence
- **Notes:** Renamed from write_once_name_registry to separate it from the write-once RA problem. Lesson: persistent fragments are freely copyable but freeze the value, so the auth can never update that key, and lookup can drop its 'not found' path. Trap: the scan loop needs the invariant 'name is not in names[0..i]', plus agree and wf, to show the loop exits by finding it. persist/duplicate/agree verified in draft probe p10. Domain: DNS-like bindings / content-addressed blobs.

#### M095 · Recycled IDs stay unique

`recycled_ids_stay_unique` · medium · 15-20 min

- **Spec:** `IdPool { next: u64, free: Vec<u64>, auth: Tracked<GhostSetAuth<u64>> }` with learner-written wf and frozen spec `id()`. Implement `new()`; `acquire(&mut self) -> Option<(u64, Tracked<GhostSingleton<u64>>)>` (reuse a free id if any, else next; None iff free is empty and next == u64::MAX; on Some the singleton has the pool id and value == the returned id); and `release(&mut self, id: u64, Tracked(s): Tracked<GhostSingleton<u64>>)` (requires wf, s.id() == id(), s@ == id; no runtime membership check allowed to fail). Prove the frozen `held_distinct(tracked a: &mut GhostSingleton<u64>, tracked b: &GhostSingleton<u64>)`: same id ==> a@ != b@.
- **Constructs:** vstd::resource::set::{GhostSetAuth, GhostSingleton}, insert/delete_singleton/agree/disjoint, free-list invariant, Option result
- **Notes:** Key insight: release needs no 'already free?' check, because agree puts id in auth, and wf excludes auth members from free. wf must be stated by membership (`forall|x: u64| auth@@.contains(x) <==> x < next && !free@.contains(x)`, free distinct and < next): `Set::new(..)` returns Option in this vstd (reviewer probe q06). delete_singleton now verified (q01). Domain: PID/fd number recycling.

#### M096 · Fractional read shares of a config

`fractional_config_snapshot` · medium · 10-15 min

- **Spec:** With vstd::resource::frac::FracGhost<u64>, implement `Store { val: u64, share: Tracked<FracGhost<u64>> }` with learner-written wf and the frozen `id() -> Loc`. `new(v) -> (Store, Tracked<FracGhost<u64>>, Tracked<FracGhost<u64>>)` returns two reader shares, each with frac 1/4, the store's id and value v. `read(&self, Tracked(r): Tracked<&FracGhost<u64>>) -> u64` (requires wf, r.id() == id(); ensures result == r@). `reconfigure(&mut self, v, Tracked(a), Tracked(b)) -> (Tracked<FracGhost>, Tracked<FracGhost>)` (requires wf, both ids match, a.frac() + b.frac() == 1/2, i.e. all outstanding shares returned; ensures wf, same id, val == v, and two fresh 1/4 reader shares with value v).
- **Constructs:** FracGhost split_to/combine/agree/update inside a Tracked field, spec real fractions, full permission needed for update, exec field mirrored by a fractional ghost
- **Notes:** Reshaped from the draft's three free-standing proof fns, which were a few direct API calls each (reviewer probe q02: share3/reconfigure verified in about 10 lines). Now the exec value must track the ghost share, read cannot return anything but r@, and reconfigure must collect every share because update needs frac == 1. Reshaped version verified (q07_frac_store.rs). Fractions are exact spec reals.

#### M097 · Semaphore permits as a resource algebra

`semaphore_permits_pcm` · medium · 15-20 min

- **Spec:** A frozen counting RA `Tix { n: nat }` (valid iff n <= 3, op adds, unit 0) is given with its ResourceAlgebra + PCM impls. `Pool { avail: u64, permits: Tracked<Resource<Tix>> }` with frozen wf `permits@.value().n == avail` and frozen `loc()`. Implement `new()` (avail 3), `acquire(&mut self) -> Option<Tracked<Resource<Tix>>>` (Some iff old avail > 0; the permit has n == 1 and the pool's loc; avail decreases by 1) and `release(&mut self, Tracked(p))` (requires wf, p.loc() == loc(), p.value().n == 1; ensures wf, avail == old + 1; no runtime bound check, no overflow). Prove the frozen `no_fourth(tracked p1, p2, p3, p4)`: four n == 1 permits at one loc are impossible (ensures false).
- **Constructs:** vstd::resource::pcm::{PCM, Resource}, algebra::ResourceAlgebra, Resource extract/split/join/validate/validate_2, loc ids
- **Notes:** Insight: release proves avail < 3 by joining its permit into the pool's resource and validating. Moving the Resource out of the Tracked field uses `extract()` + `vstd::modes::tracked_swap` (reviewer probe q05). Import trap: glob-importing both pcm::* and algebra::* makes `Resource` ambiguous. The RA laws auto-prove, which is why the RA is given.

#### M098 · Design a write-once register algebra

`write_once_register_ra` · medium · 10-15 min

- **Spec:** The carrier `enum Once { Unit, Pending, Written(u64), Invalid }` is frozen. The learner writes the bodies of `valid`, `op` and `unit` (and the law proofs). Frozen client proofs pin the meaning: `new_register()` allocates Pending; `write(tracked r: Resource<Once>, v)` turns Pending into Written(v) by a frame-preserving update; `dup(r)` splits Written(v) into two Written(v); `agree(&mut a, &b)` shows two Written fragments at one loc hold equal values; `no_double_write(&mut a, &b)` shows Pending and Written cannot coexist at one loc.
- **Constructs:** defining op/valid/unit, ResourceAlgebra/PCM laws, frame-preserving update, idempotent (duplicable) elements, validate_2
- **Notes:** Draft probe p18 (reviewer re-ran: 8 verified): with the natural op table, all laws and the update prove with empty bodies, so the work is the design; medium at the low end. The five client theorems together rule out degenerate designs. Stub holes: bodies that make unit_valid/new_register fail (pilot confirms the stub fails). Domain: OnceCell / write-once configuration.

#### H042 · Generational arena with stale-handle safety

`generational_arena` · hard · 1-2 h

- **Spec:** Frozen fields: `cells: Vec<PCell<u64>>` (pcell_maybe_uninit), `gens: Vec<u32>`, `free: Vec<usize>`, `perms: Tracked<Map<nat, PointsTo<u64>>>`, `issued: Ghost<Set<(nat, nat)>>`, capacity `CAP: usize = 64`. Handles are `(idx: usize, gen: u32)`. Frozen view `Map<(nat,nat), u64>` of live handles; the learner writes wf. `insert(&mut self, v) -> Option<Handle>`: None iff free is empty and cells.len() == CAP; on Some(h): h not in old issued, issued grows by h, view == old view.insert(h, v). `get(&self, h) -> Option<u64>`: Some(x) iff view contains h with x. `remove(&mut self, h) -> Option<u64>`: returns the old view entry and removes h. Every mutator ensures view.dom() ⊆ issued, and the new view's domain ⊆ old view's domain plus the new handle, so a removed or stale handle never resolves again.
- **Constructs:** Vec<PCell> + tracked permission map, free-list invariant (distinct, exactly the reusable uninit slots), u32 generation counters, ghost issued set, Option results, Map views
- **Milestones:**
  1. spec fn wf(&self): cells/gens aligned; perms dom == slot indices with matching ids; perms[i] init <==> some (i, gens[i]) live; free entries distinct, uninit, and gens < u32::MAX; every issued (i, g) has g <= gens[i]
  2. proof fn lemma_free_slot_uninit(&self, k): wf && k < free.len() ==> perms[free[k]].is_uninit() and no live handle has index free[k]
  3. fn insert_new_slot(&mut self, v) (push path) preserving wf and the fresh-handle ensures
  4. fn reuse_free_slot(&mut self, v) (pop path, gens[i] += 1) preserving wf
- **Notes:** Reviewer fix: the draft's 'None only when overflow makes it impossible' was not a frozen condition; now None iff free is empty and len == CAP. Slot i is retired (never pushed back to free) when gens[i] == u32::MAX, so no wrap-around (ABA). Freshness: a reused slot gets gens[i]+1, larger than every issued gen for i. Solution path: extend slot_arena_permissions with a free Vec and gens; arena pieces verified in draft probe p08; the rest is Vec/Set reasoning stated by membership (no Set::new).

#### H043 · Bump allocator over a raw region with marks

`bump_allocator_raw_region` · hard · 45-90 min

- **Spec:** `Bump { base: usize, top: usize, end: usize, rest: Tracked<PointsToRaw> }` with frozen `wf: base <= top <= end && rest.is_range(top, end - top)` and frozen `spec fn align_up(x: int, a: int) -> int { (x + a - 1) / a * a }`. `new(base, len, Tracked(p))` requires p.is_range(base, len) and base + len <= usize::MAX. `alloc(&mut self, size: usize, align: usize) -> Option<(usize, Tracked<PointsToRaw>)>` requires 1 <= align <= 4096 and ensures: None iff align_up(old top, align) + size > end; on Some((a, chunk)): a == align_up(old top, align), a % align == 0, chunk.is_range(old top, a + size - old top) (padding included at the front) and top == a + size. `mark(&self) -> usize` returns top. `release_to(&mut self, m: usize, Tracked(p))` requires wf, base <= m <= top, p.is_range(m, top - m), and restores top == m with wf. Frozen client `scoped(b: &mut Bump)`: mark, two allocations, join their chunks, release_to(mark); ensures top unchanged.
- **Constructs:** PointsToRaw split/join/empty with set_int_range, tracked_swap on a Tracked field, nonlinear align-up with vstd::arithmetic::div_mod lemmas, usize overflow, contiguous-chunk joins
- **Milestones:**
  1. proof fn lemma_align_up(x: int, a: int): requires x >= 0, 1 <= a; ensures align_up(x, a) % a == 0 && x <= align_up(x, a) < x + a (via lemma_fundamental_div_mod)
  2. proof fn split_front(tracked p: PointsToRaw, start: int, k: int, len: int) -> (tracked (PointsToRaw, PointsToRaw)): ranges [start, start+k) and [start+k, start+len)
  3. proof fn join_adjacent(tracked a: PointsToRaw, tracked b: PointsToRaw, s: int, k: int, l: int) -> tracked PointsToRaw: [s, s+k) and [s+k, s+k+l) join into [s, s+k+l) (used by scoped and release_to)
- **Notes:** Retiered work: reviewer probe q08 showed the draft's fixed 8-byte alignment version of alloc verifies in ~15 lines with no arithmetic hints, which is too little for hard. Variable alignment makes align-up nonlinear (division by a variable), and marks/release_to add join reasoning. The 'None iff' is consistent with overflow: if top + align - 1 overflows usize then align_up > end. Solution path: compute top + (align - 1) after an overflow check, divide and multiply, compare with end; swap rest out with PointsToRaw::empty(provenance), split, put the remainder back (q08 pattern). Raw regions come in as tracked parameters: vstd::raw_ptr::allocate's valid_layout did not prove.

#### H044 · Zero-copy buffer handoff through submission and completion queues

`zero_copy_buffer_rings` · hard · 45-90 min

- **Spec:** io_uring reduced to one submission queue and one completion queue of buffer indices. 4 buffers `bufs: Vec<PCell<u64>>` (pcell), `sq: Vec<usize>`, `cq: Vec<usize>`, permissions in `sq_perms: Tracked<Seq<PointsTo<u64>>>`, `dev: Tracked<Map<nat, PointsTo<u64>>>` and `cq_perms: Tracked<Seq<PointsTo<u64>>>`, ghost `submitted: Map<nat, u64>` (each in-flight buffer's input), frozen `dev_result(x) = x % 251`. `submit(&mut self, i, Tracked(p))` (requires p.id() == bufs[i].id(); the app gives up the permission). `device_fetch(&mut self)` (requires sq nonempty) moves the SQ head to the device. `device_complete(&mut self, i)` (requires i held by the device) writes dev_result(input) and pushes i to CQ. `reap(&mut self) -> (usize, Tracked<PointsTo<u64>>)` (requires cq nonempty) returns the CQ head. Frozen ensures: sq@/cq@ change as push / drop_first, the reaped permission's id == bufs[i].id(), and its value == dev_result(submitted[i]).
- **Constructs:** tracked Seq aligned with exec Vec (tracked_push/tracked_pop_front vs push/remove(0)), tracked Map for the device stage, ghost bookkeeping map, frozen device model, multi-stage ownership invariant
- **Milestones:**
  1. spec fn wf(&self): sq@.len() == sq_perms@.len() and sq_perms@[k].id() == bufs[sq[k]].id() (same for cq); dev keys are buffer indices with matching ids; submitted.dom() == the in-flight indices; cq_perms values == dev_result(submitted[..])
  2. proof fn lemma_unique_stage(&self, i): wf ==> buffer i is in at most one of sq, dev, cq (stated in wf and maintained)
  3. fn device_complete preserving wf, with the value fact for the new CQ entry
- **Notes:** Generalizes dma_buffer_handoff (one buffer, no queues). Solution path: each op moves one permission between containers and updates the matching exec Vec and ghost map; the main work is index alignment after remove(0)/tracked_pop_front (drop_first). Vec::remove(0) verified (reviewer q09); tracked Seq ops in exec verified in draft probe p16. Sequential model: device steps are ordinary method calls.

#### H045 · RefCell borrow flags with permissions and reader tokens

`refcell_borrow_flags` · hard · 1-2 h

- **Spec:** Model std::cell::RefCell<u64> with frozen fields `cell: PCell<u64>` (pcell), `perm: Tracked<Option<PointsTo<u64>>>`, `readers: u64`, `writing: bool`, `rauth: Tracked<GhostMapAuth<nat, ()>>`, `next_key: Ghost<nat>`, frozen `rid() == rauth@.id()` and frozen `value() == *perm@->Some_0.value()`; the learner writes wf. ReadTok = GhostPointsTo<nat, ()>. API: `try_borrow(&mut self) -> Option<Tracked<ReadTok>>` (None iff writing || readers == u64::MAX; Some: token id == rid(), readers + 1, value unchanged); `read(&self, Tracked(tok): Tracked<&ReadTok>) -> u64` (requires only wf and tok.id() == rid(); ensures result == value(); no failure path); `release(&mut self, Tracked(tok))` (readers - 1 with no runtime underflow check); `try_borrow_mut(&mut self) -> Option<Tracked<PointsTo<u64>>>` (Some iff readers == 0 && !writing; the permission has the cell's id and value == old value()); `release_mut(&mut self, Tracked(p))` (requires writing, p.id() == cell id; ensures !writing, value() == *p.value()).
- **Constructs:** Tracked<Option<PointsTo>> moved in and out, GhostMapAuth reader tokens with fresh keys (insert/delete_points_to/agree), dom().len() counting, exec flags tied to resource state
- **Milestones:**
  1. spec fn wf(&self): writing <==> perm is None; perm Some ==> id matches cell; rauth@.dom().len() == readers; all token keys < next_key; readers > 0 ==> !writing
  2. proof fn lemma_reader_implies_perm(&self, tok): wf && tok.id() == rid() ==> readers > 0 && !writing && perm is Some (via agree + dom size)
  3. fn release(&mut self, Tracked(tok)) decrementing readers with no underflow check (agree + delete_points_to + dom len)
- **Notes:** Reviewer fixes: the draft's exec `next_tok: u64` could overflow, contradicting 'None iff writing'; keys now come from a ghost nat counter and readers == u64::MAX is an explicit None case. value() is frozen so read's ensures is not vacuous. Lesson: a dynamic borrow check made static by tokens. Solution path: insert a fresh key per borrow, delete on release; dom-len facts after insert/delete_points_to verified (reviewer q01); tracked_take of the Option for borrow_mut (draft p15). One owner, many tokens; not concurrent.

#### H046 · Sharded table with submap ownership

`sharded_table_submaps` · hard · 45-75 min

- **Spec:** `Table { vals: Vec<u64>, auth: Tracked<GhostMapAuth<nat, u64>> }` with frozen wf: vals.len() == 8, auth@ has domain exactly 0..8 and auth@[k] == vals[k]. Workers own `GhostSubmap<nat, u64>` shards. Implement `new() -> (Table, Tracked<GhostSubmap>)` (zeros, full submap); proof `split_shard(tracked sub: &mut GhostSubmap, keys: Set<nat>) -> tracked GhostSubmap` (requires keys ⊆ dom; returned@ == old.restrict(keys), sub@ == old.remove_keys(keys)); `add_range(&mut self, Tracked(shard): Tracked<&mut GhostSubmap>, lo: usize, hi: usize, delta: u64)` (requires wf, id match, every k in lo..hi in shard.dom(), no overflow; ensures wf, shard@[k] == old + delta on lo..hi and unchanged elsewhere, same dom/id); `read(&self, k: usize, Tracked(shard): Tracked<&GhostSubmap>) -> u64` (requires k in shard.dom(); == shard@[k]); proof `migrate(tracked from: &mut GhostSubmap, tracked to: &mut GhostSubmap, keys: Set<nat>)` (from loses keys, to gains them, values preserved). Frozen client: worker A runs add_range on 0..4 while B owns 4..8; afterwards read(5, B) is unchanged.
- **Constructs:** GhostSubmap split/combine/update/agree, loop invariant over exec Vec + auth + submap simultaneously, restrict/remove_keys, frame reasoning
- **Milestones:**
  1. proof fn lemma_shard_agrees(tracked shard: &GhostSubmap, tracked auth: &GhostMapAuth, k): k in shard.dom() ==> auth@[k] == shard@[k] (via agree)
  2. add_range loop invariant: for lo <= k < i the shard and vals hold old + delta, for i <= k < hi they hold old, other keys untouched, auth@ matches vals
  3. proof fn migrate: from@ loses keys, to@ gains them, values preserved (split then combine)
- **Notes:** Generalizes per_key_table_ownership from single points-tos to shards with loops. Solution path: each loop iteration calls `shard.update(auth, shard@.insert(k, new))` (signature verified by reviewer q01: requires m.dom() == sub dom; ensures sub@ == m, auth@ == old.union_prefer_right(m)), then Vec::set. split returns restrict(s) and leaves remove_keys(s) (draft p16). Trap: Map equalities in the invariant need =~=.

#### H047 · Monotonic log sequence numbers as a resource algebra

`monotonic_lsn_witnesses` · hard · 45-75 min

- **Spec:** The carrier `struct Mono { auth: Option<nat>, frag: nat, bad: bool }` is frozen, with frozen helpers A(n) = {Some(n), 0, false} and F(n) = {None, n, false}. The learner defines valid/op/unit (an authoritative current value plus lower-bound fragments combined by max; two auths are invalid) and proves the ResourceAlgebra/PCM laws. Exec `Log { lsn: u64, entries: Ghost<Seq<u64>>, r: Tracked<Resource<Mono>> }` with frozen wf `r@.value() == A(lsn)`. Implement `append(&mut self, x: u64)` (requires lsn < u64::MAX; lsn += 1, entries push x, same loc) and `witness(&mut self) -> Tracked<Resource<Mono>>` (value F(current lsn), same loc, log unchanged). Prove the frozen `observed_le_current(log: &mut Log, tracked w: &Resource<Mono>)`: w.loc() == log loc and w.value() == F(k) ==> k <= log.lsn, so a witness stays valid after any number of appends.
- **Constructs:** designing an authoritative/fragment RA, law proofs, the unit and invalid elements under a frozen carrier, frame-preserving update (advance auth; raise frag before splitting), Resource extract/update/split/validate_2 inside an exec struct
- **Milestones:**
  1. the ResourceAlgebra + PCM impl: op must be literally commutative and op(x, unit) == x for every x, including invalid ones
  2. proof fn advance(tracked r: Resource<Mono>, n: nat) -> tracked Resource<Mono>: A(n) to A(n+1) as a frame-preserving update
  3. proof fn take_witness(tracked r: Resource<Mono>, n: nat) -> tracked (Resource<Mono>, Resource<Mono>): update to {Some(n), n, false}, then split into A(n) and F(n), same loc
- **Notes:** Reviewer probes: natural op -> commutative fails (p21); canonicalizing every invalid result -> op_unit fails (q03); special-casing the unit first, then canonical invalid / merged result -> all laws prove with empty bodies (q04). That two-step design trap is the hard core. Exec part verified (q05): `self.r.borrow_mut().extract()`, `update`, `vstd::modes::tracked_swap` back. Contrast with write_once_register_ra, whose laws auto-prove. Domain: WAL LSNs / watermarks. Possible overlap with a monotonic-counter RA in topic 08 (see open questions).

#### H048 · Epoch-based reclamation, sequential model

`epoch_reclamation_sequential` · hard · 1-2 h

- **Spec:** A sequential model of EBR (crossbeam/RCU subset: pin, unpin, retire, advance, reclaim) over N = 8 nodes created by `new`. Nodes are pcell_maybe_uninit `PCell<u64>` with permissions in `Tracked<Map<nat, PointsTo<u64>>>`; `epoch: u64`. Guards are `GhostPointsTo<nat, nat>` (guard id -> pinned epoch) under `gauth: Tracked<GhostMapAuth<nat, nat>>`, mirrored by an exec `Vec<(u64, u64)>` of (id, epoch). Ghost `retired_at: Map<nat, nat>` and ghost `freed: Set<nat>`. `pin() -> (u64, Tracked<Guard>)` pins at the current epoch; `unpin(id, Tracked(g))`; `advance()` (requires epoch < u64::MAX); `retire(i)` (requires i < 8, not retired; records retired_at[i] = epoch); `reclaim()` frees (removes the permission of) exactly the retired, unfreed nodes r with retired_at[r] < epoch and retired_at[r] < every active guard's epoch. `read(&self, i, Tracked(g): Tracked<&Guard>) -> u64` requires wf, i < 8, g.id() == gauth id and (`!retired_at.contains_key(i)` || g.value() <= retired_at[i]) and must succeed: its permission is present and init.
- **Constructs:** ghost-map guard tokens with epochs, tracked permission map with frees, exec min over a Vec, invariant linking freed nodes to all active guards, delete_points_to on unpin
- **Milestones:**
  1. spec fn wf(&self): perms present and init for every unfreed node; freed ⊆ retired_at.dom(); for every freed f: retired_at[f] < epoch and every active guard's epoch > retired_at[f]; the guards Vec matches gauth@
  2. fn min_active_epoch(&self) -> Option<u64>: None iff no active guard, else a lower bound attained by some guard
  3. proof fn lemma_read_safe(&self, i, g): wf && g agrees with gauth && read precondition ==> i not freed, so perms contains i
- **Notes:** Real trap kept: freeing with only `retired_at < min active` is unsound, because a guard pinned later at the same epoch may still read the node; the frozen reclaim condition also needs `retired_at < epoch`, so later pins get a strictly larger epoch. Solution path: read safety comes from wf's freed-vs-guard clause, maintained by pin (new epoch > any freed retired_at) and reclaim (min check). Fixed N = 8 and the ghost freed set added by the reviewer so read's precondition names a concrete node set. Sequential only; open question whether it moves to 08.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| tracked struct, proof fn with tracked params/returns, let tracked destructuring, tracked &mut with final() | yes | draft p01_tracked_basic.rs: `pub tracked struct Coin { pub ghost val: nat }`, `proof fn split(tracked c: Coin, a: nat) -> (tracked r: (Coin, Coin))`, `proof fn bump(tracked c: &mut Coin) ensures final(c).val == old(c).val + 1` -> 10 verified |
| Tracked<T>/Ghost<T> fields in exec structs; Tracked(..) passing | yes | draft p01: `struct Holder { x: u64, tok: Tracked<Coin>, g: Ghost<int> }` built and destructured in exec fns; verified |
| tracked Map/Seq/Option ops | yes | draft p01/p15/p16: `m.tracked_remove(1)`, `m.tracked_insert(2, c)`, `m.tracked_borrow(2)`, `Map::tracked_empty()`, `s.tracked_pop()`, `o.tracked_unwrap()`, `self.perms.borrow_mut().tracked_push(p)` / `tracked_pop_front()`, `self.held.borrow_mut().tracked_take()` -> verified |
| linearity: tracked value cannot be used twice | yes | draft p12_neg_dup.rs: `consume(k); consume(k);` -> error[E0382]: use of moved value: `k` |
| ghost value cannot flow to exec | yes | draft p13_neg_leak.rs: `fn f(Ghost(g): Ghost<u64>) -> u64 { g }` -> error: cannot access spec-mode place in executable context |
| unforgeable token via module privacy | yes | draft p11_neg.rs: `tok::Key { id: 3 }` outside the mod -> error: disallowed: constructor for an opaque datatype; `pub proof fn mint(id: int) -> (tracked k: Key)` inside the mod verified (p10) |
| vstd::cell::pcell (always-init PCell) | yes | draft p02_pcell.rs: `use vstd::cell::pcell::*;` `PCell::new(5u64)` -> (cell, Tracked(perm)), read/write/replace/borrow/into_inner; `perm.value()` returns &V -> verified |
| vstd::cell::pcell_maybe_uninit | yes | draft p03: `use vstd::cell::pcell_maybe_uninit as mu;` `mu::PCell::<u64>::empty()`, `is_uninit()`, `put`, `is_init() && value() == 3`, `take` -> verified |
| vstd::cell::CellId | yes | draft p15: `use vstd::cell::CellId;` `buf_id: Ghost<CellId>` compared with `p.id()` -> 2 verified |
| Arena: Vec<PCell> + Tracked<Map<nat, PointsTo>> with Map view | yes | draft p08_arena.rs: alloc/put with tracked_insert/tracked_remove; view `Map::new(self.perms@.dom(), \|i\| ..)` -> 3 verified. Reviewer note: the draft's 'pub closed spec + private fields fails' is not general: q07_frac_store.rs (pub struct, private fields, `pub closed spec fn id/wf`, all in one module) verified. The pilot should record the exact failing shape from p08 on the card. |
| vstd::raw_ptr::PointsToRaw split/join (proof) and in-place split inside an exec struct | yes | reviewer re-ran p17_pages.rs -> 2 verified. Reviewer q08_bump.rs: `let tracked mut r = PointsToRaw::empty(self.rest@.provenance()); vstd::modes::tracked_swap(self.rest.borrow_mut(), &mut r); let tracked (c, rest) = r.split(set_int_range(self.top as int, (a + size) as int)); self.rest = Tracked(rest);` with align-8 arithmetic `(self.top + 7) / 8 * 8` -> 1 verified (alloc proves with no arithmetic hints) |
| vstd::raw_ptr::allocate | **no** | draft p14: `allocate(16, 8)` -> precondition not satisfied even after `lemma2_to64()`. Not used: raw regions come in as tracked parameters |
| GhostMapAuth / GhostPointsTo / GhostSubmap basic API | yes | draft p04/p16: `use vstd::resource::map::*;` (vstd::resource::impls is private) new/split_points_to/points_to/agree/update/insert/delete_points_to/disjoint/split/combine -> verified |
| GhostSubmap::update (previously unprobed) | yes | reviewer q01_unprobed.rs: `proof fn sub_upd(tracked auth: &mut GhostMapAuth<nat,u64>, tracked sub: &mut GhostSubmap<nat,u64>, m: Map<nat,u64>) requires old(sub).id() == old(auth).id(), m.dom() == old(sub)@.dom() ensures final(sub)@ == m, final(auth)@ == old(auth)@.union_prefer_right(m), ids unchanged { sub.update(auth, m); }` -> verified |
| GhostMapAuth insert / delete_points_to with dom().len() facts (previously unprobed) | yes | reviewer q01: `auth.insert(k, ())` with `!old(auth)@.contains_key(k)` ensures `final(auth)@.dom().len() == old(auth)@.dom().len() + 1`; `pt.agree(auth); auth.delete_points_to(pt);` ensures len - 1 -> both verified. Set::finite() is deprecated: 'Every Set is always finite' |
| GhostPersistentPointsTo (duplicable) | yes | draft p10: `pt.persist()`, `pp.duplicate()`, `pp2.agree(&auth)` -> verified; vir listing has id/key/value/agree/duplicate |
| GhostSetAuth / GhostSingleton incl. delete_singleton (previously unprobed) | yes | draft p19: new/insert/disjoint verified. Reviewer q01: `proof fn set_del(tracked auth: &mut GhostSetAuth<u64>, tracked s: GhostSingleton<u64>) requires s.id() == old(auth).id() ensures final(auth)@ == old(auth)@.remove(s@), final(auth).id() == old(auth).id() { auth.delete_singleton(s); }` -> verified |
| Set::new in specs | **no** | reviewer q06_idpool.rs: `self.auth@@ == Set::new(\|x: u64\| x < self.next && ...)` -> error[E0308]: expected `Set<u64>`, found `Option<Set<u64>>`. Rewritten as `forall\|x: u64\| #[trigger] self.auth@@.contains(x) <==> (x < self.next && !self.free@.contains(x))`, which typechecks; release with `s.agree(self.auth.borrow())` then `delete_singleton` reaches the Vec-push membership step (the learner's work) |
| GhostVarAuth / GhostVar | yes | draft p05/p09: `use vstd::resource::ghost_var::*;` new/agree/update, also through `self.auth.borrow_mut()` in an exec struct -> verified |
| FracGhost (proof level) | yes | reviewer q02_frac.rs: `a.split_to(1real/3real)` twice gives three 1/3 shares; `a.combine(b); a.combine(c); a.update(v)` under `a.frac()+b.frac()+c.frac() == 1real` -> 3 verified; `readers_agree` with an empty body FAILS (needs `a.agree(b)`) |
| FracGhost inside an exec struct (reshaped fractional problem) | yes | reviewer q07_frac_store.rs: `Store { val: u64, share: Tracked<FracGhost<u64>> }`, `self.share.borrow().agree(r)` in read, `self.share.borrow_mut().combine(a)`, `.update(v)`, `.split_to(1real/4real)` in reconfigure -> 3 verified |
| custom resource algebra (ResourceAlgebra + PCM) and Resource<P> | yes | reviewer re-ran p06_pcm.rs -> 8 verified and p18_once_pcm.rs -> 8 verified (write-once carrier, laws with EMPTY bodies). Imports `use vstd::resource::pcm::{PCM, Resource}; use vstd::resource::algebra::ResourceAlgebra;` (glob-importing both makes `Resource` ambiguous) |
| monotone auth/fragment RA with frozen carrier `Mono { auth: Option<nat>, frag: nat, bad: bool }` | yes | reviewer re-ran p21_mono.rs: natural op -> `commutative` fails (7 verified, 1 error). q03_mono_canon.rs: returning one canonical invalid element -> `op_unit` fails instead. q04_mono_unitcase.rs: op that returns `a` when b is the unit, `b` when a is the unit, else canonical-invalid / merged -> 8 verified, all laws with empty bodies |
| Resource::extract + tracked_swap to update a Resource held in a Tracked field | yes | reviewer q05_mono_exec.rs: `let tracked r = self.r.borrow_mut().extract(); let tracked mut r2 = r.update(A(n+1)); vstd::modes::tracked_swap(self.r.borrow_mut(), &mut r2);` in exec `append`, plus witness via update+split -> 10 verified. Bare `tracked_swap(..)` -> error[E0425] cannot find function (not in prelude) |
| Vec::remove(0) for FIFO queues | yes | reviewer q09_vecremove.rs: `v.remove(0)` ensures `x == old(v)@[0], final(v)@ == old(v)@.drop_first()` -> verified |
| #[verifier::type_invariant] with tracked fields | yes | reviewer re-ran p09_typeinv.rs -> 6 verified. Draft caveat kept: `self.x = n;` under an invariant tying x to a tracked GhostVarAuth -> 'value may fail to meet its declared type invariant after assignment' |
| tokenized_state_machine! / state_machine! | **no** | reviewer re-ran p07c_tsm_nocheat.rs (1-field tokenized_state_machine!) -> error: external_body/assume_specification not allowed with --no-cheating, originating in the macro. Dropped |

**Open questions for the topic pilot:**

- tokenized_state_machine! and state_machine! fail under --no-cheating (the macro emits external_body/assume; the reviewer re-checked this). If the checker could exempt macro-generated code, a VerusSync-style problem (e.g. a refcount state machine) would fit here. As things stand they are dropped. Coordinator decision.
- Freeze fields or only the API in hard problems? This catalog freezes the fields where an exec-level frozen condition is needed (generational_arena's None condition, refcell's value(), bump's wf), and leaves wf to the learner elsewhere, with new ensuring wf so a vacuous wf cannot pass.
- Topic 08's probe directory has a monotonic-counter RA (p20_mono.rs, enum Mono { Ok { auth, lb }, Bad }) and a refcount PCM (p13_rc_pcm.rs). Coordinate with 08 so monotonic_lsn_witnesses (RA design, sequential) and 08's version (atomic_ghost, probably a given RA) teach different things, or drop one.
- Epoch-based reclamation: keep it here as a sequential ownership problem, or move it to 08_concurrency next to RCU/atomics?
- vstd::raw_ptr::allocate needs valid_layout(size, align), which did not prove in the draft probe. Raw problems take the region as a tracked parameter instead. Is that acceptable, or should one problem prove valid_layout?
- In this vstd every Set is finite and Set::new(pred) returns Option<Set<A>> (reviewer probe q06). This affects spec writing in every Verus topic (04, 06 especially); the REFERENCE/cheatsheet should state it once.
- #[verifier::type_invariant] rejects assigning an exec field when the invariant mentions a tracked field updated in the same method. 07 uses wf() instead. Topic 04 should note this trap if it teaches type_invariant with ghost fields.
- The draft's claim that `pub closed spec fn` over private fields triggers 'field expression for an opaque datatype' is not general (q07 verified that shape). The pilot should pin down the exact failing shape from p08 before writing it on a card.

<details><summary>Reviewer's changes to the draft</summary>

- Re-verified feature claims: re-ran p07c (TSM still rejected by --no-cheating), p06, p09, p17, p18 and p21 (results as the draft reported); probed FracGhost (q02), the three previously unprobed signatures GhostSetAuth::delete_singleton, GhostSubmap::update and GhostMapAuth insert/delete_points_to dom-len facts (q01, all verified), Resource::extract + tracked_swap in an exec struct (q05), PointsToRaw::empty + tracked_swap + split in an exec struct (q08) and Vec::remove(0) (q09).
- New finding: Set::new returns Option<Set<A>> and every Set is finite in this vstd (q06). Added a modeling rule; recycled_ids, per_key_table and slot_arena now state sets by membership. Removed the 'signatures not yet probed' open question and added a Set::new one.
- New finding: tracked_swap is not in the prelude (bare call -> E0425); the libraries line and the modeling rule now say to use vstd::modes::tracked_swap. Added the extract/tracked_swap pattern for updating tracked fields as a modeling rule.
- linear_coins_ledger: closed the forgery hole. A pub `money::mint` let pay mint coins instead of moving them, and the conservation ensures was implied by the other two. mint now needs a tracked MintCap that pay does not get; dropped the redundant ensures.
- fractional_read_shares -> fractional_config_snapshot: the draft version was a few direct API calls (q02 verified in about 10 lines). Reshaped into an exec Store whose value is mirrored by a 1/2 share, with 1/4 reader shares; read and reconfigure must use agree/combine/update. Verified (q07).
- bump_allocator_raw_region: the fixed-8-alignment alloc verified in ~15 lines with no hints (q08), too light for hard. Made alignment a parameter 1..4096 (nonlinear align-up, a div_mod lemma milestone), replaced reset with mark/release_to, and added a frozen scoped client. Made the None condition an exact iff that also covers overflow.
- monotonic_lsn_witnesses: corrected the trap description. Canonicalizing invalid results fixes commutativity but breaks op_unit (q03); the working design special-cases the unit first (q04, all laws verified). The exec part was verified with extract/swap (q05). Added frozen A/F helpers and loc ensures.
- generational_arena: replaced the vague 'None only when overflow makes it impossible' with a frozen 'None iff free empty and len == CAP (64)', froze the fields, and stated stale-handle safety as frozen dom-subset/issued ensures.
- refcell_borrow_flags: the exec next_tok could overflow, contradicting 'None iff writing'. Keys now come from a ghost counter, and readers == u64::MAX is an explicit None case. Froze value() and rid() so read's ensures is not vacuous, and added 'requires writing' to release_mut.
- epoch_reclamation_sequential: fixed N = 8 nodes and added a ghost freed set, so read's precondition and the reclaim condition name concrete state. Made reclaim free exactly the eligible nodes.
- write_once_name_registry renamed to name_registry_receipts, to separate it from write_once_register_ra. Froze register's None condition in terms of auth@.
- dma_buffer_handoff: froze dev_result (x % 251), added wf to requires/ensures, and required complete to actually write the result through the held permission. zero_copy_buffer_rings: froze dev_result and the queue ensures as push/drop_first, and noted Vec::remove(0) is verified.
- device_typestate: retimed to 10-15 min (each method is about 3 lines) and added 'registers unchanged' to submit_admin. write_once_register_ra: retimed to 10-15 min (laws auto-prove).
- Reordered in teaching order: easy move_tracked_map_entry first, then mediums by construct family (tokens -> PCell -> raw -> vstd ghost resources -> custom RAs). M22 is kept with existing_id M22 and its current title 'Tracked permission token'. Counts: 3 easy, 13 medium, 7 hard. No duplicates of verus/INDEX.md (E40/M30 use Ghost only; H04 ring buffer has no permissions).

</details>
