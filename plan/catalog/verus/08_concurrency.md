# Verus 08 · Concurrency

Catalog section for `verus/medium|hard/08_concurrency/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E100, E101, E102, E103, M099. The learner solved M099 on the first `./check` run with no hints, in about 10-15 min by its own estimate. It was faster than a real learner, so this says little about difficulty. The checkpoints it tried gave the quoted errors, and all 20 guide experiments matched.)

- **Shape so far:** exec fns on a shared vstd object, safety only. There is no transition system yet, and no channel, crash or leakage model. M105-M108, H049 and H054-H056 set the model shape from the Modeling rules below (`struct State`, `init`, `step`, `inv`, `valid_trace`). Interference is never written as a step relation in exec problems: each acquire or atomic op returns a value about which only the invariant is known.
- **Lock names (M099; repeat them):** stored value `pub struct Accounts { a, b, auth: Tracked<HistoryAuth> }`, predicate `pub struct Bank { id: Loc, total: int }`, `impl RwLockPredicate<Accounts> for Bank { open spec fn inv(self, v) }` as a `&&&` list that includes `total <= u64::MAX`. In E102 `Accounts` is the *predicate*; do not copy that use. Variables: `l` lock, `h` handle, `v` stored value, `view` the caller's half, `auth` the authority.
- **Caller's ghost half:** pass `Tracked(view): Tracked<&mut X>` (or `&X` to read), with `requires old(view).id() == l.pred().id` and `ensures final(view).id() == old(view).id()`. Outcomes are `ok == (…old(view)…)`, `ok ==> …`, `!ok ==> final(view)@ == old(view)@`.
- **"In one step" needs a history.** A before/after spec on a plain `GhostVar` also accepts an operation split over two critical sections. For a linearizability claim, copy M099's frozen `pub mod history` (`HistoryAuth`/`History`, private field `half`, `start`/`agree`/`append`, `now()` = last item) and state `final(view)@ == old(view)@.push(x)`. Say in the GOAL that this is the single-client spec: only the owner of `view` can change the state.
- **Atomics (E101):** `::vstd::prelude::struct_with_invariants!{ … }` by full path in the spec region, `pub` struct, `pub open spec fn wf(&self)` with `predicate { }` first, then `invariant on off with (phase) is (v: u64, g: ()) { }`. Give a frozen, complete constructor (`new_bump`) that shows `AtomicU64::new(Ghost(k), v, Tracked(g))`. Put a ghost field in the result's spec, so that no constant passes.
- **Threads (E100):** the learner fn returns `JoinHandle<T>` with `forall|t: T| #[trigger] h.predicate(t) ==> …`. The frozen client after it (`double_via_thread`) has its whole body in the spec region, returns `Option`, and gives `None` on `Err`.
- **Imports:** explicit names only, outside `verus!`: `vstd::thread::{spawn, JoinHandle}`, `vstd::rwlock::{RwLock, RwLockPredicate}`, `vstd::atomic_ghost::{AtomicU64, atomic_with_ghost}`, `vstd::resource::Loc`, `vstd::resource::ghost_var::{GhostVar, GhostVarAuth}`, `vstd::simple_pptr::{PPtr, PointsTo}`. The only glob is `vstd::prelude::*`. An inner `pub mod` repeats its own `use` lines.
- **Layout:** header `// ID | Title | time | constructs`, GOAL, GUIDE, imports, `verus! { … } // verus!`, then HINTS H1-H3 (H3 nearly the solution). One `/* SKELETON · fn */` sits directly above each fn's spec region. Medium and hard problems go in `verus/<tier>/08_concurrency/`. ANNOTATION_EFFECTS is `../../` from easy folders and `../../../` from medium/hard. The header time must equal the catalog's: E100 and E101 say 2-3 min, the catalog says 1-3.
- **GOAL must state:** the memory model (sequentially consistent), "safety only", what the ghost objects are in plain words (`Loc`, authority, `x@`), and any wrong solution that still verifies.
- **Stubs:** a well-typed wrong value (`(0, 0) // TODO`, `false // TODO`, `(false, p) // TODO`); for a fn that returns a lock or a tracked value, `unreached() // TODO`; for a JoinHandle, a `spawn` whose closure has no `ensures`.
- **SKELETON:** numbered steps in words, each with a right-aligned entry tag (`R2`, `W1`). Then `Checkpoints (try them on a copy with tools/check-file <copy>).` in the form `Without <step>: "<exact message>" on <clause>` or `With <wrong form>: …`. Also list wrong versions that *verify* (a missing release), and say that no checkpoint catches them.
- **Guide objects (never the exercise's):** heap cells of `u32` with a cap at 100 (E100); `Floor`, `Capped`, `Paged` with spec fn `ok` (E101); `Floor`, `Ordered` (E102); bare halves `a`/`f` and a queue length (E103); `AtMost`, module `trail` (`TrailAuth`/`Trail`), `Meter`/`MeterInv` (M099). Use u32 where the exercise uses u64. Later guides can reuse `trail` and `Meter` unless the exercise is itself a counter (M102, H050, H051).
- **Measured, locks:**
  - `acquire_*` gives `l.pred().inv(v)` and nothing else. Two acquisitions are unrelated unless you hold a ghost half and call `agree` in each.
  - `release_write` and `RwLock::new` fail with "precondition not satisfied" pointing into `rwlock.rs`, and the tree does not open `inv`. Put `assert(l.pred().inv(v));` just above to see the failing part.
  - Dropping a handle does not release the lock, and a missing release verifies. After re-acquiring a held lock, `false` may be provable; the learner saw this only with an append while holding, not with two plain acquires.
  - Copy out of `h.borrow()` before `release_read` (else E0505). Using `h` after the release is E0382.
- **Measured, ghost halves:** `append` and `update` also give the old agreement, but only on the path that calls them. A path that changes nothing needs `agree`. In a `Tracked` field use `.borrow()` / `.borrow_mut()`; `@` gives a spec copy ("expression has mode spec, expected mode proof"). Append first with `v.a - amt`, or last with `v.a as int`.
- **Measured, atomics:** the plain method `x.load()` has no `ensures`. `v % 8` closes from `(v - phase) % 8 == 0` and `0 <= phase < 8` with no hint; `v & 7` does not. `ghost as u64` in exec code is E0605. Two loads are not known to be equal.
- **Measured, threads:** a closure cannot take `&mut` of a captured variable, so rebind it (`let tracked mut mine = perm;`). The fn's `requires` are known inside the closure. A missing closure `ensures` is reported on the fn's `forall`; a wrong body is "unable to prove post-condition of closure". Verus does not check *which* thread did the work, so say it in the traps.
- **From the learner:** one mistake can give different errors for different calls. Outside `proof { }`, `agree` gives "cannot call function … with mode proof", but `append(view, (v.a - amt, …))` gives E0308 "expected `int`, found `u64`", which suggests a needless cast. Test the missing-`proof` mistake on every proof fn that takes arithmetic arguments, and give it its own row (M099 now has one).
- **Tooling:** `tools/guide_sync.py` stops at "missing solution.rs" if the learner setup deleted that file. Learner runs should verify `guide.rs` with `tools/check-file`, or put their own solution there first.


**Scope:** Shared-memory concurrency in Verus, safety only. It covers threads (vstd::thread::spawn, JoinHandle::predicate, join; std::sync::Arc) and atomics with invariants (atomic_ghost wrappers, and raw PAtomic + PermissionU64 under AtomicInvariant). It covers the vstd RwLock, first as one big lock and then as fine-grained per-account locks tied together by a global AtomicInvariant. It covers the ghost resources concurrent proofs need: GhostVar contributions and views, GhostSetAuth/GhostSingleton user tokens, custom PCMs for refcounts and monotone counters. It also covers a hand-built lock over PCell and protocol-level transition-system models (Peterson, ticket lock, reader-writer word, barrier, seqlock, SPSC ring, Treiber/ABA, bakery). Boundary: the basics of PCell/PPtr/Ghost/Tracked/permissions belong to 07_ghost_and_tracked_resources and are assumed here. Domain topics build on this one: 12 kernel refcounts, 18 seqlock RDMA read, 20 seqlock top of book. Out of scope: liveness, fairness, deadlock freedom, weak memory.

**Libraries and features:** vstd::thread::{spawn, JoinHandle} (explicit import, never glob); std::sync::Arc; vstd::atomic_ghost::* (struct_with_invariants!, atomic_with_ghost!, AtomicU64/AtomicU32/AtomicBool); vstd::atomic::{PAtomicU64, PermissionU64}; vstd::invariant::{AtomicInvariant, InvariantPredicate, open_atomic_invariant!} (LocalInvariant/open_local_invariant! available in exec code); vstd::rwlock::{RwLock, RwLockPredicate}; vstd::cell::pcell::{PCell, PointsTo}; vstd::simple_pptr::{PPtr, PointsTo}; vstd::modes::tracked_swap; vstd::resource::ghost_var::{GhostVar, GhostVarAuth}; vstd::resource::set::{GhostSetAuth, GhostSingleton}; vstd::resource::pcm::{PCM, Resource} + vstd::resource::algebra::ResourceAlgebra (never both globbed); vstd::resource::Loc; #[verifier::type_invariant]; hand-written spec transition systems (no state-machine macros).

**Modeling rules** (every problem in this topic states these):

- Memory model: every vstd atomic op is sequentially consistent and indivisible, and one atomic op is one step. Non-atomic data (PCell, PPtr) is touched only through its linear PointsTo permission, so a data race shows up as a permission error. No weak-memory reasoning anywhere.
- Safety only. No claim is ever made that another thread makes progress. Every retry or spin loop takes an explicit budget (max_tries: u64) and carries a `decreases`, and running out returns failure. tools/check.py forbids `exec_allows_no_decreases_clause` (regex checked in the verus forbidden list), so hand-built locks are try-locks.
- Forced-success rule for try-operations: 'always fail' satisfies every safety spec, so each problem with a try-operation also has a frozen path on which failure is impossible and the result type is not Option/Result. Either the primitive cannot fail (vstd RwLock acquire_*, fetch_add, atomic load), or the result is forced by receipts (the refcount's Dropped receipts cannot all exist), or there is a 'solo' variant whose precondition hands the caller ghost evidence that nobody else holds the resource (it owns every user's GhostSingleton token, and a lock holder deposits its token in the invariant, so disjoint() rules out a holder). Each problem's notes name the degenerate solution that remains, if any.
- Thread model: `join()` returns Result, and Err (the thread panicked) carries no information and cannot be ruled out (probed: assert(r is Ok) fails). So a learner-written function NEVER returns Option/Result just because of join. Learner thread code returns JoinHandle<T> with `ensures forall|v| #[trigger] h.predicate(v) ==> P(v)`, or Tracked receipts. Option and None appear only in frozen drivers, and a frozen driver's whole body sits inside its spec region, with no editable line inside it. Probed: an editable line inside a frozen body lets the learner inject `{ 0 }); return None; let h = spawn(move || -> (out: u64)` and pass.
- Imports: frozen code names every library item it uses either with an explicit non-glob `use` (e.g. `use vstd::thread::{spawn, JoinHandle};`) in the file header or with a full path. Probed: with `use vstd::thread::*`, a learner-defined `fn spawn` returning a fake handle whose join is always Err shadows the vstd one and the trivial solution verifies. With the explicit import the same code is error E0255. A learner `mod vstd` outside `verus! { }`, a changed import or a redefined name is refused by `./check` (2026-12-21), not by Verus.
- Sharing: shared objects go to threads as `std::sync::Arc<S>` (Arc::new, clone, `&*a`). `S.wf()` is established before sharing.
- Anti-trivialization for shared objects: a result is constrained by ghost data that exec code cannot read (ghost-parameterized invariants such as `v % 8 == phase@`), by a logically atomic spec that takes and updates a GhostVar view, or by receipts (GhostVar contributions, PCM fragments, GhostSingleton tokens) that only the real operation can produce.
- Protocol models (Peterson, ticket, RW word, barrier, seqlock, ABA, SPSC, Treiber, bakery) are hand-written transition systems. Each has a frozen `struct State`, `spec fn init(s)` and `spec fn step(s, t, tid, ..)`. Each step is one atomic action of one thread on one shared variable, and thread program counters are explicit ints. Medium: if Verus proves the three obligations automatically once Inv is given (probed for Peterson: 3 verified with empty bodies), the learner writes `inv` and the frozen theorems init ⇒ inv, inv ∧ step ⇒ inv′ and inv ⇒ safety sit in ONE spec region. Otherwise Inv is frozen as BUILD_SPEC §3.7 says, and the learner proves the obligations plus their lemmas (RW word, barrier; probed: all three obligations fail with empty bodies). Hard: the §3.7 form. Frozen `spec fn valid_trace(t: Seq<State>, who: Seq<int>)` (t[0] is init, each consecutive pair is a step by who[k]) and the frozen theorem `requires valid_trace(t, who) ensures safe(t.last())`. Inv is a learner hole (`true // TODO`), and the milestones are inv_init, inv_step, inv_safe and the trace induction. `state_machine!` and `tokenized_state_machine!` are not used: --no-cheating rejects their generated external_body.
- Sizes fixed small first: 2 threads (tid 0/1), N = 3 for bakery, ring capacity 4, 2 accounts in the fine-grained bank, at most 8 threads in N-thread exec problems. General N appears only in models with N = pc.len() frozen, or in hard problems.
- Data are u8/u32/u64 in exec and nat/int in ghost, never floats. Counters that could overflow carry an explicit bound in the invariant (v <= cap, a@ <= MAXC, total <= u64::MAX). Wrapping ops are used only when the invariant is closed under wrap (residues mod a power of two).
- Each AtomicInvariant is created with a distinct literal namespace constant given in the spec. Ghost resource ids have type `vstd::resource::Loc`, not int.
- Typed hole for an exec fn returning a tracked token: `let tracked none: Option<T> = None; Tracked(none.tracked_unwrap()) // TODO`. It type-checks under --no-verify and fails verification. Typed hole for a fn returning a JoinHandle: `spawn(move || -> (out: u64) { 0 }) // TODO`.

**Corrections from the re-probe of 2026-12-21** (Verus 0.2026.09.27.3cf1832; every feature above works; these override the entries below):

- E100 repeats E074 (same closure contract, plus the join) and E103 repeats E073 (`bump`, same signature). Reshape each so that it teaches something E073–E076 do not, or drop it.
- E101 is close to E076; its `Ghost<int>` phase works. For ghost state that is updated inside atomic_ghost use `Ghost<int>`, not a bare `int`.
- M100: the ghost snapshot and both asserts are not needed (split_off plus two spawns verifies even at --rlimit 1), so as written it is an easy problem. Give the learner a real step, for example a k-way split or the overflow reasoning. The frozen driver's `a + b` also needs a frozen bound lemma, `0 <= sum(s) <= s.len() * u32::MAX`.
- M101: `alloc_id` is E075's proof with 4 in place of 2; the new content is `new` and the two-thread driver.
- M107: `no_early_exit` closes by itself given inv; inv_init and inv_step are the work. inv must also say that the lengths are equal, N >= 1 and pc is 0 or 1.
- M108: the trace has 13 states, not about 8, and init must allow a non-empty list. Build the states with `loc.update(..)`.
- H049: once inv is right, all four theorems close with empty bodies (write the prefix clause with `=~=`). As written it is medium-sized: add the valid_trace theorem the modeling rules ask of hard models, or another real proof step.
- H050: `inc` also needs a lemma that sum_auth <= n, or fetch_add's overflow precondition fails. In the frozen driver call read_total before the final proof block; in the other order a mistake in read_total shows up as an error in the driver.
- H051: types and predicates used in the `struct_with_invariants!` invariant must be `pub`. unlock needs PCell's `PointsTo::is_exclusive`; solo_inc needs a `disjoint()` call after unlock.
- H052: audit and balance_a need `requires bk.wf()`.
- H053: the text below does not verify. Let the live fragments carry the total (`live(k, t)`), or add `total: Ghost<nat>` to RcBox and have drop_ref's Err give `dropped(1, total)`. The receipt bound `receipts <= total - 1` holds with and without the auth.
- H054: init, step and safe close with empty bodies given inv; the work is finding inv and the trace induction. Set the time from the learner run.
- An `exists` in a `struct_with_invariants!` invariant must be the outermost expression, with the other conjuncts inside it, or sit in a named `pub open spec fn`; next to other conjuncts it is not proved.
- Trace inductions need the literal `assert(step(t[k - 1], t[k - 1 + 1], who[k - 1]))`.
- `use vstd::prelude::*;` already provides `struct_with_invariants!`; importing it from vstd::atomic_ghost is E0603. The ghost resources are in vstd::resource::{ghost_var, set, map, frac, frac_opt}.
- The sketches that verified are in /tmp/claude-1000/s/228732539115/scratchpad/probe-verus-08/ (they may be gone after a reboot): use them to check an approach, not as finished text.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E100 | Hand back a thread's promise | easy | 1-3 min |  |
| E101 | Aligned bump offset | easy | 1-3 min |  |
| E102 | Consistent snapshot under an RwLock | easy | 1-3 min |  |
| E103 | Ghost view: agree, then update | easy | 2-3 min |  |
| M099 | Linearizable transfer under one big lock | medium | 10-15 min |  |
| M100 | Fork two half-sums | medium | 8-12 min |  |
| M101 | Striped ID allocator on a raw atomic | medium | 10-15 min |  |
| M102 | Two threads, one counter, ghost contributions | medium | 15-20 min |  |
| M103 | High-water mark with lower-bound tokens | medium | 15-20 min |  |
| M104 | Reference-count ghost algebra | medium | 10-15 min |  |
| M105 | Peterson's algorithm: find the invariant | medium | 10-15 min |  |
| M106 | Reader-writer lock on one atomic word | medium | 15-20 min |  |
| M107 | Sense-reversing barrier: nobody leaves early | medium | 15-20 min |  |
| M108 | ABA: a bad interleaving as a proof | medium | 15-20 min |  |
| H049 | Ticket lock model: exclusion and FIFO entry | hard | 15-20 min |  |
| H050 | N threads, one counter | hard | 1-1.5 h |  |
| H051 | Spinlock over a cell: no lost updates | hard | 1-2 h |  |
| H052 | Fine-grained bank: a concurrent audit sees the total | hard | 1-1.5 h |  |
| H053 | Arc-style refcount: the last dropper reclaims | hard | 1-2 h |  |
| H054 | SPSC ring buffer: no slot race, FIFO | hard | 1-2 h |  |
| H055 | Treiber stack without address reuse | hard | 1-2 h |  |
| H056 | Lamport's bakery for three threads | hard | 45-75 min |  |

#### E100 · Hand back a thread's promise

`spawn_handle_predicate` · easy · 1-3 min

- **Spec:** Implement `fn spawn_double(x: u32) -> (h: JoinHandle<u64>) ensures forall|v: u64| #[trigger] h.predicate(v) ==> v == 2 * x` with one `spawn` of a move closure that carries an `ensures` clause. A frozen client `fn double_in_thread(x: u32) -> (r: Option<u64>) ensures r matches Some(v) ==> v == 2 * x`, whose whole body (join, Ok -> Some, Err -> None) sits in its spec region, shows what the predicate buys. The stub is `spawn(move || -> (out: u64) { 0 }) // TODO`.
- **Constructs:** vstd::thread::spawn, closure ensures, JoinHandle::predicate, join
- **Notes:** Probed (r01): the stub fails, the solution verifies, and `assert(r is Ok)` after join fails, so None stays in the frozen client only. Import `use vstd::thread::{spawn, JoinHandle};` explicitly: with a glob import, a learner-defined `spawn` shadows vstd's (r03). Use x + x, not a multiplication of variables.

#### E101 · Aligned bump offset

`atomic_ghost_aligned_offset` · easy · 1-3 min

- **Spec:** A frozen `struct_with_invariants!` struct `Bump { off: AtomicU64<_, (), _>, phase: Ghost<int> }`. Its wf has `predicate { 0 <= self.phase@ < 8 }` and `invariant on off with (phase) is (v: u64, g: ()) { v as int % 8 == phase@ }`: a bump allocator's offset kept congruent to a ghost phase. Implement `fn current(&self) -> (r: u64) requires self.wf() ensures r as int % 8 == self.phase@` with one atomic_with_ghost! load.
- **Constructs:** vstd::atomic_ghost::AtomicU64, struct_with_invariants!, atomic_with_ghost! (load)
- **Notes:** `phase` is ghost, so exec code cannot make up a value with the right residue, and the load is forced. Do NOT add an `advance` fn without ensures, since its empty stub would pass. The GOAL should list the macro's op names. A ghost field as an invariant dependency follows p11 (Ghost<Loc> deps); the exact Ghost<int> phase shape was not probed, so probe it in the pilot.

#### E102 · Consistent snapshot under an RwLock

`rwlock_consistent_snapshot` · easy · 1-3 min

- **Spec:** A frozen `struct Accounts { pub total: int }` implements `RwLockPredicate<(u64, u64)>` with `inv(self, v) = v.0 + v.1 == self.total`. Implement `fn snapshot(l: &RwLock<(u64, u64), Accounts>) -> (r: (u64, u64)) ensures r.0 + r.1 == l.pred().total` using acquire_read, `*h.borrow()` and release_read.
- **Constructs:** vstd::rwlock::{RwLock, RwLockPredicate}, acquire_read, ReadHandle::borrow, release_read
- **Notes:** `total` lives in the ghost predicate, so the stub `(0, 0)` and any made-up pair fail. Probed (p04).

#### E103 · Ghost view: agree, then update

`ghost_var_agree_update` · easy · 2-3 min

- **Spec:** Prove `proof fn bump(tracked auth: &mut GhostVarAuth<int>, tracked frag: &mut GhostVar<int>) requires old(auth).id() == old(frag).id() ensures final(auth).id() == old(auth).id(), final(frag).id() == old(frag).id(), final(auth)@ == old(frag)@ + 1, final(frag)@ == final(auth)@`. The authority half lives inside a lock or invariant in later problems, and the fragment is a thread's view of it.
- **Constructs:** vstd::resource::ghost_var::{GhostVarAuth, GhostVar}, agree, update
- **Notes:** Probed (r09): `auth.agree(frag); let ghost x = frag@; auth.update(frag, x + 1);` verifies, and the empty body fails 2 postconditions. CONDITIONAL: drop this warm-up if 07_ghost_and_tracked_resources (whose catalog run failed) teaches GhostVar. Five problems here depend on GhostVar.

#### M099 · Linearizable transfer under one big lock

`rwlock_linearizable_transfer` · medium · 10-15 min

- **Spec:** A frozen `struct Bank { pub id: Loc, pub total: int }` implements `RwLockPredicate<(u64, u64, Tracked<GhostVarAuth<(int, int)>>)>`: the auth has id `id` and value `(v.0, v.1)`, `v.0 + v.1 == total`, and `total <= u64::MAX`. Implement `fn transfer(l: &RwLock<..., Bank>, amt: u64, Tracked(view): Tracked<&mut GhostVar<(int, int)>>) -> (ok: bool)`. It has `requires old(view).id() == l.pred().id` and `ensures final(view).id() == old(view).id(), ok == (old(view)@.0 >= amt), ok ==> final(view)@ == (old(view)@.0 - amt, old(view)@.1 + amt), !ok ==> final(view)@ == old(view)@`. The ghost view changes exactly at the write, which pins the behaviour (logically atomic spec).
- **Constructs:** RwLock acquire_write/release_write, tracked value inside the lock, GhostVar agree/update, overflow bound from the lock predicate
- **Notes:** Probed end to end (p16). Trap: without `total <= u64::MAX` in the predicate, `b + amt` overflows. This is BUILD_SPEC's 'first under one big lock'. The fine-grained hard problem fine_grained_bank_audit is the 'then fine-grained' step. A no-op body fails because `ok` is pinned and needs agree. The caller owns the view, so the GOAL should say this is the single-client linearizability spec.

#### M100 · Fork two half-sums

`fork_join_two_halves` · medium · 8-12 min

- **Spec:** Frozen and already proved, inside spec regions: `spec fn sum(s: Seq<u32>) -> int` (recursive on drop_last), `fn seq_sum(v: &Vec<u32>) -> (r: u64) requires v.len() <= 1_000_000 ensures r == sum(v@)`, and `lemma_sum_split(s, m) ensures sum(s) == sum(s.subrange(0, m)) + sum(s.subrange(m, s.len()))`. Implement `fn spawn_halves(v: Vec<u32>) -> (r: (JoinHandle<u64>, JoinHandle<u64>)) requires v.len() <= 1_000_000 ensures forall|s: u64| #[trigger] r.0.predicate(s) ==> s == sum(v@.subrange(0, (v.len() / 2) as int)), forall|s: u64| #[trigger] r.1.predicate(s) ==> s == sum(v@.subrange((v.len() / 2) as int, v.len() as int))`. A frozen driver `par_sum(v) -> (r: Option<u64>) ensures r matches Some(s) ==> s == sum(v@)`, whose whole body sits in its region, joins both handles and adds the results after the split lemma.
- **Constructs:** Vec::split_off spec, ghost snapshot before a move, closure ensures over moved data, JoinHandle::predicate in a fn postcondition
- **Notes:** Reshaped: the sum lemmas and seq_sum are frozen and proved because they duplicate M31/M15/M39. The learner's part is only the fork contract, and no learner hole sits inside the driver. Probed (r09): `let ghost all = left@;` before split_off, the two asserts relating left@/right@ to all.subrange, and the two spawns verify. Trap: subrange bounds need `(x / 2) as int`.

#### M101 · Striped ID allocator on a raw atomic

`atomic_invariant_striped_ids` · medium · 10-15 min

- **Spec:** Frozen pieces: `struct Lane { pub at: PAtomicU64, pub inv: Tracked<AtomicInvariant<(int, PAtomicU64), PermissionU64, LanePred>> }`, with `LanePred::inv(k, p) = p.view().patomic == k.1.id() && p.view().value as int % 4 == k.0` and `spec fn wf(&self) = self.inv@.constant().1 == self.at && 0 <= self.inv@.constant().0 < 4`. Implement `fn new(lane: u64) -> (s: Lane) requires lane < 4 ensures s.wf(), s.inv@.constant().0 == lane as int` (PAtomicU64::new + AtomicInvariant::new with the given literal namespace). Also implement `fn alloc_id(s: &Lane) -> (id: u64) requires s.wf() ensures id as int % 4 == s.inv@.constant().0` (open_atomic_invariant! + fetch_add_wrapping(Tracked(&mut perm), 4), returning the previous value). A frozen driver builds lanes 1 and 2, shares each through Arc, allocates one id per lane in two threads, and `ensures r matches Some((x, y)) ==> x != y` (lanes never collide).
- **Constructs:** vstd::atomic::{PAtomicU64, PermissionU64}, vstd::invariant::{AtomicInvariant, InvariantPredicate}, open_atomic_invariant!, Arc + spawn
- **Notes:** Probed the pattern (p03). Wrapping keeps the residue because 2^64 ≡ 0 mod 4, and Verus proves this automatically. This is the raw layer that atomic_ghost (the easy warm-up) wraps. The `new` stub needs the tracked hole. The driver's body is frozen inside its region.

#### M102 · Two threads, one counter, ghost contributions

`two_thread_counter_contributions` · medium · 15-20 min

- **Spec:** Frozen struct `C { atomic: AtomicU64<_, (GhostVarAuth<int>, GhostVarAuth<int>), _>, ida: Ghost<Loc>, idb: Ghost<Loc> }` with invariant `g.0.id() == ida@ && g.1.id() == idb@ && 0 <= g.0@ <= 1 && 0 <= g.1@ <= 1 && v == g.0@ + g.1@`. Implement `fn inc(c: &C, is_a: bool, Tracked(f): Tracked<GhostVar<int>>) -> (out: Tracked<GhostVar<int>>) requires c.wf(), f.id() == (if is_a { c.ida@ } else { c.idb@ }), f@ == 0 ensures out@.id() == f.id(), out@@ == 1`. Also implement `fn read_total(c: &C, Tracked(fa): Tracked<&GhostVar<int>>, Tracked(fb): Tracked<&GhostVar<int>>) -> (r: u64) requires c.wf(), fa.id() == c.ida@, fb.id() == c.idb@ ensures r == fa@ + fb@`. A frozen driver, whose whole body sits in its region, creates both auths, shares C through Arc, spawns thread B, runs A, joins, and returns Some(read_total(..)) with `ensures r matches Some(v) ==> v == 2`.
- **Constructs:** Owicki-Gries auxiliary (contribution) variables, GhostVar agree/update inside atomic_with_ghost!, fetch_add, Tracked closure results through join
- **Notes:** Probed end to end (p11). This replaces the brief's 'tokenized state_machine counter', which --no-cheating rejects. inc cannot skip the fetch_add: updating the auth without incrementing v breaks `v == a + b`. Destructure join's Ok as `let Tracked(f) = t;`.

#### M103 · High-water mark with lower-bound tokens

`high_water_mark_tokens` · medium · 15-20 min

- **Spec:** Frozen pieces: a monotone PCM `Mono = Ok { auth: Option<nat>, lb: nat } | Bad` (op: at most one auth, lb = max; valid: auth == Some(n) ==> lb <= n), with its laws proved. Also a struct_with_invariants! struct `Hwm { a: AtomicU64<_, Resource<Mono>, _>, loc: Ghost<Loc>, cap: Ghost<nat> }` with invariant `g.loc() == loc@ && g.value() == Mono::Ok { auth: Some(v as nat), lb: 0 } && v <= cap@`. Implement `fn record(&self, x: u64) -> (tok: Tracked<Resource<Mono>>) requires self.wf(), x <= self.cap@ ensures tok@.loc() == self.loc@, tok@.value() == Mono::Ok { auth: None, lb: x as nat }` (fetch_max, then update and split). Also implement `fn read(&self, Tracked(tok): Tracked<&Resource<Mono>>) -> (r: u64) requires self.wf(), tok.loc() == self.loc@, tok.value() matches Mono::Ok { auth: None, .. } ensures tok.value()->lb <= r, r <= self.cap@` (load + validate_2). The token is persistent knowledge that survives other threads' updates (monotonic reads).
- **Constructs:** custom PCM Resource (update, split, validate_2), atomic_with_ghost! fetch_max with update prev -> next, monotone ghost state
- **Notes:** Probed end to end (p20, rlimit 5). `cap` is ghost, so `read` cannot return a constant, and `record` cannot mint lb(x) without raising v to at least x. Resource::weaken returns a reference: update straight to `lb: x`.

#### M104 · Reference-count ghost algebra

`refcount_pcm_ghost_steps` · medium · 10-15 min

- **Spec:** Frozen carrier `RcC = Ok { auth: Option<nat>, frags: nat } | Bad` with frozen `op` (two auths -> Bad, otherwise keep the auth and add frags) and `unit = Ok { auth: None, frags: 0 }`. The learner writes the body of `valid` in the ResourceAlgebra impl (intended: frags <= n under auth Some(n), Bad invalid) and the law proofs. Then the learner proves three frozen ghost steps, all with same-loc requirements. `clone_tok(tracked a, n)`: auth(n) becomes auth(n+1) plus frag(1). `drop_tok(tracked a, tracked f, n)`: auth(n) and frag(1) give auth(n-1), with `ensures n >= 1`. `no_third(tracked a: &mut, tracked f: &)`: `requires auth(1), frag(2)` and `ensures false`.
- **Constructs:** vstd::resource::algebra::ResourceAlgebra + pcm::PCM impl, Resource::update/split/join/validate_2, auth-fragment counting
- **Notes:** Probed carrier and steps (p13): with the reference `valid`, the laws are automatic and each step is 2-3 lines; empty step bodies fail. `valid == true` fails no_third, and `valid == false` fails unit_valid. The region covers op/unit only, since valid's signature comes from the trait. This prepares arc_refcount_last_dropper. Never glob both pcm::* and algebra::*.

#### M105 · Peterson's algorithm: find the invariant

`peterson_mutual_exclusion_model` · medium · 10-15 min

- **Spec:** A frozen two-thread model `struct S { flag: Seq<bool>, turn: int, pc: Seq<int> }` (pc 0 idle, 1 flag set, 2 waiting, 3 critical), with `spec fn init(s)` and `spec fn step(s, t, i)` for i in {0, 1}. Each case is one atomic action: set flag[i]; set turn = 1 - i; enter only if !flag[1-i] || turn == i; leave and clear flag[i]. The learner writes the body of `spec fn inv(s: S) -> bool`. One spec region holds the frozen theorems inv_init (init ⇒ inv), inv_step (inv ∧ step ⇒ inv(t)) and mutex (inv ⇒ !(pc[0] == 3 && pc[1] == 3)).
- **Constructs:** spec transition system, inductive strengthening, Seq update, #[trigger] on s.pc[i]
- **Notes:** Probed (p15, re-run): the 4-clause inv makes all three theorems verify with EMPTY bodies. So Inv must be the hole: the §3.7 frozen-Inv form would make the stub pass (see open questions). The stub `inv = true` fails mutex, and `false` fails inv_init. Keep the three theorems in one region.

#### M106 · Reader-writer lock on one atomic word

`rw_word_lock_model` · medium · 15-20 min

- **Spec:** A frozen N-thread model of a reader-writer lock on one word `w: int` (-1 = held by a writer, k >= 0 = k readers), with pc[i] in {0 idle, 1 reading, 2 writing}. Steps: read_acquire(i) (CAS w -> w+1 when w >= 0), read_release(i) (w -= 1), write_acquire(i) (CAS 0 -> -1), write_release(i) (w = 0). Also frozen: `spec fn count(pc: Seq<int>, x: int) -> nat`, recursive on drop_last, and the inductive invariant (§3.7 medium form): all pc in 0..=2; w >= -1; w == -1 ==> count(pc, 2) == 1 && count(pc, 1) == 0; w >= 0 ==> w == count(pc, 1) && count(pc, 2) == 0. The learner proves the frozen theorems inv_init, inv_step and `exclusion: inv(s) && pc[i] == 2 && j != i ==> pc[j] == 0`, plus the count lemmas these need.
- **Constructs:** counting invariant, recursive count spec, induction lemmas about Seq::update, spec model
- **Notes:** Probed (r10): with a frozen counting inv, all three obligations fail with empty bodies, so the §3.7 frozen-Inv form is honest here. Lemmas needed: count after pc.update(i, y) (by induction), count of Seq::new(n, |i| 0), and count(pc, x) >= 2 when two distinct indices hold x. This teaches counting invariants, unlike Peterson's pointwise ones. The author must double-check the frozen inv: the reviewer's first draft lacked the count(pc, 1) == 0 clause for w == -1.

#### M107 · Sense-reversing barrier: nobody leaves early

`sense_reversing_barrier_model` · medium · 15-20 min

- **Spec:** A frozen N-thread model (N >= 1) of a sense-reversing barrier. Shared state: `count: nat`, `sense: bool`. Locals: `ls: Seq<bool>` and pc in {0 working, 1 waiting}. Ghost: `ep: nat` (completed episodes) and `phase: Seq<nat>` (barrier arrivals per thread). arrive(i) runs when pc[i] == 0: ls[i] = !ls[i], phase[i] += 1, and a fetch_add on count. If the old count was N-1 (the last arriver), the same step resets count = 0, sets sense = ls[i] and ep += 1; otherwise pc[i] = 1. leave(i) moves pc 1 -> 0 only when sense == ls[i]. Frozen inv (§3.7 medium form): count == the number of i with ls[i] != sense; count < N; pc[i] == 0 ==> ls[i] == sense; phase[i] == ep + (if ls[i] != sense {1} else {0}). The learner proves the frozen inv_init and inv_step, and `no_early_exit: inv(s) && pc[i] == 1 && s.sense == s.ls[i] ==> forall j: s.phase[j] >= s.phase[i]` (a thread leaving episode k sees that every thread has arrived at k).
- **Constructs:** episode ghost counter, counting over local senses, Seq::update count lemma, spec model
- **Notes:** Named simplification, stated in the GOAL: the last arriver's reset and sense flip are folded into its fetch_add step (safe because the last arriver is unique). The frozen-Inv form is chosen because the obligations need count lemmas (count after flipping ls[i]; count == N when every ls differs from sense, which gives the flip back to 0). The author should probe that the frozen inv is inductive. The safety statement replaces the draft's phase-difference bound, which followed from the phase clause without proof. This one links to GPU barriers in topic 19.

#### M108 · ABA: a bad interleaving as a proof

`treiber_aba_counterexample` · medium · 15-20 min

- **Spec:** A frozen two-thread Treiber-stack model WITH address reuse. Shared: head (0 = null), mem: Map<nat, (int, nat)>, a free set. Ghost: abs: Seq<int>, plus per-thread local states. The steps are those of treiber_stack_model_no_reuse, except that a popped node is freed and push_alloc may reuse a freed address. The frozen `spec fn list(mem, p, s)` and `spec fn valid_trace(t: Seq<State>, who: Seq<int>)` have the same shape as in the hard problem. Prove `proof fn aba() ensures exists|t: Seq<State>, who: Seq<int>| #[trigger] valid_trace(t, who) && !list(t.last().mem, t.last().head, t.last().abs)` by giving the classic interleaving: T0 reads head A and next B; T1 pops A, pops B, and pushes A again (reused); T0's CAS succeeds and installs the freed B.
- **Constructs:** existential witness for a trace, explicit Map/Seq states, step-by-step assert, counterexample as a theorem
- **Notes:** SMT cannot invent the witness, and with explicit states each step check should be automatic. Expect about 8 states with per-step `assert(step(..))` lines, and =~= on Map updates. NOT probed: probe the witness proof before freezing; if it takes over 20 min, shrink the stack to two nodes or move it to hard. This motivates the hard no-reuse Treiber problem.

#### H049 · Ticket lock model: exclusion and FIFO entry

`ticket_lock_model_fifo` · hard · 15-20 min

- **Spec:** A frozen N-thread model (N = pc.len() >= 1): `struct T { next: nat, serving: nat, pc: Seq<int>, my: Seq<nat>, taken: Seq<int>, entered: Seq<int> }`. Init has next == serving == 0, all pc == 0, and taken == entered == empty. The ghost `taken[k]` is the thread that drew ticket k; the ghost `entered` lists threads in the order they entered. Steps: take(i) (pc 0->1, my[i] = next, next += 1, taken.push(i): one fetch_add); enter(i) (pc 1->2 only if my[i] == serving; entered.push(i)); leave(i) (pc 2->0, serving += 1). The learner writes `inv`. Frozen theorems in one region: init, step, `mutex: inv(s) && pc[i] == 2 && pc[j] == 2 ==> i == j`, and `fifo: inv(s) ==> s.entered == s.taken.subrange(0, s.entered.len() as int)` (threads enter exactly in ticket order).
- **Constructs:** N-thread spec model over Seq, pairwise-distinctness invariant, ghost history sequences, two-index triggers
- **Notes:** Expected invariant: taken.len() == next; serving <= my[i] < next and taken[my[i]] == i for pc[i] >= 1; pc[i] == 2 ==> my[i] == serving; entered.len() == serving + (1 if some pc == 2 else 0), expressed through the holder's ticket; entered is a prefix of taken. The pairwise forall needs explicit triggers (my[i], my[j]). The draft's `last_in` FIFO was nearly definitional and is replaced by entry order == ticket order. Pure spec; whether it verifies with empty bodies once inv is right is unprobed (if it does not, the learner adds small asserts, still medium).

#### H050 · N threads, one counter

`n_thread_counter_contributions` · hard · 1-1.5 h

- **Spec:** Frozen struct `C { atomic: AtomicU64<_, Map<int, GhostVarAuth<int>>, _>, ids: Ghost<Seq<Loc>>, n: Ghost<int> }`. Its invariant says the map domain is 0..n, g[i].id() == ids@[i], 0 <= g[i]@ <= 1, and v == sum_auth(g, n) (a frozen recursive spec fn); sum_frag over a Map<int, GhostVar<int>> is frozen alongside it. The learner implements: `fn new_counter(n: u64) -> (r: (C, Tracked<Map<int, GhostVar<int>>>)) requires 1 <= n <= 8` (auths and fragments allocated in a loop, fragments all 0 with matching ids); `fn inc(c: &C, i: u64, Tracked(f): Tracked<GhostVar<int>>) -> (out: Tracked<GhostVar<int>>)` (f@ == 0 to out@@ == 1, same id); `fn spawn_all(c: &Arc<C>, n: u64, Tracked(fs): Tracked<Map<int, GhostVar<int>>>) -> (hs: Vec<JoinHandle<Tracked<GhostVar<int>>>>) ensures hs.len() == n, forall|j: int, v| 0 <= j < n && #[trigger] hs[j].predicate(v) ==> v@.id() == c.ids@[j] && v@@ == 1`; `fn read_total(c: &C, Tracked(fs): Tracked<&Map<int, GhostVar<int>>>) -> (r: u64) ensures r == sum_frag(fs, n)`; and the frozen lemma `lemma_sum_ones` (all values 1 ⇒ sum_frag == n). A frozen driver `run(n) -> (r: Option<u64>) ensures r matches Some(v) ==> v == n`, with its join loop and invariants inside the region, ties these together.
- **Constructs:** ghost Map of GhostVarAuth in an atomic invariant, sum-over-map lemmas, recursive tracked agree, spawn loop with JoinHandle::predicate, tracked map built in a loop
- **Milestones:**
  1. lemma_sum_update: for 0 <= i < n, setting entry i from x to y changes sum_auth over 0..n by y - x
  2. inc: inside atomic_with_ghost!(fetch_add(1)), tracked_remove auth i, agree, update it to 1, tracked_insert it back, apply lemma_sum_update
  3. agree_all: a recursive proof fn showing auths[i]@ == frags[i]@ for all i < n, called inside read_total's ghost block, so sum_auth == sum_frag
  4. spawn_all loop invariant: hs.len() == i, the remaining fragments cover i..n, and every v with hs[j].predicate(v), j < i, has v@.id() == ids@[j] and v@@ == 1
- **Notes:** Reshaped: the draft put editable loop-invariant lines inside the frozen driver, which allows the `return None` injection (r02). Now the learner's loops live in learner fns with pinned contracts, and only the join loop is frozen. Solution path: generalize the two-thread medium with a Map and one sum lemma, about 60-90 min. Probed: spawn loop with handle predicates (p16), a recursive agree over tracked maps inside an atomic block (p23), two-thread contributions (p11).

#### H051 · Spinlock over a cell: no lost updates

`spinlock_pcell_no_lost_updates` · hard · 1-2 h

- **Spec:** A hand-built try-lock over a non-atomic cell, with user tokens. Frozen pieces: `tracked struct Payload { perm: PointsTo<u64>, a: GhostVarAuth<int>, b: GhostVarAuth<int> }`, and `SpinLock { locked: AtomicBool<_, (Option<Payload>, Option<GhostSingleton<nat>>), _>, cell: PCell<u64>, ida, idb, uid: Ghost<Loc> }`. The invariant is exactly one of two cases. (1) !v, Some(payload), no deposit: perm.id() == cell.id(), auth ids match, 0 <= a@, b@ <= MAXC, perm.value() == a@ + b@. (2) v, None, a deposited user token t with t.id() == uid@ and t@ < 2. Users are the GhostSingletons 0 and 1 of uid. Implement: `new()` (lock plus both user tokens and both contribution fragments at 0); `try_lock(&self, Tracked(me)) -> (r: Result<Tracked<Payload>, Tracked<GhostSingleton<nat>>>)` (one compare_exchange; Ok deposits `me`, Err returns it unchanged); `lock_solo(&self, Tracked(me), Tracked(other): Tracked<&GhostSingleton<nat>>) -> (p: Tracked<Payload>)`, which requires both user tokens (me@ != other@, both < 2), cannot fail, and returns a well-formed payload; `unlock(&self, Tracked(p)) -> (me: Tracked<GhostSingleton<nat>>)` (store(false), payload back, deposited token returned, me@.id() == uid@ && me@@ < 2); `locked_inc(&self, is_a, Tracked(me), Tracked(f), max_tries: u64)`, which returns the token, keeps f's id, and ensures r.0 ==> f'@ == f@ + 1 and !r.0 ==> f' == f (requires f@ < MAXC). Also implement solo_inc and `solo_read(..) -> (r: u64) ensures r == fa@ + fb@`. A frozen driver (body in its region) does one solo_inc for A, spawns B, runs locked_inc K times in each thread, counts successes, joins, and does a solo_read, with `ensures r matches Some((total, sa, sb)) ==> total == 1 + sa + sb`.
- **Constructs:** AtomicBool CAS with `returning`, tracked_swap of a payload, PCell borrow/replace under a permission, GhostVar contributions, GhostSingleton disjointness for a forced solo acquire, bounded retry loop
- **Milestones:**
  1. try_lock: on Ok swap the Payload out and deposit `me`; on Err return `me` untouched
  2. lock_solo: if a token is deposited, disjoint() against the matching owned user token gives false, so the CAS result is Ok
  3. unlock: given a well-formed Payload, store(false), put it back, and swap out the deposited token
  4. critical section: read and replace the cell under the permission, then agree/update your own contribution auth so perm.value() == a@ + b@ still holds
  5. locked_inc: bounded retry loop with decreases max_tries - k; f and the token are unchanged until the first success
- **Notes:** Reshaped with the forced-success rule. The draft's version passed with try_lock always failing. Now lock_solo/solo_read are non-failing, so lock, unlock and the critical section must be real. The remaining degenerate is 'contended attempts always give up', which is legal try-lock behaviour. Probed: the solo argument inside the CAS ghost block (r07), AtomicBool + pcell + CAS + tracked_swap (p09), contributions (p11). The whole design was not probed. MAXC (e.g. 1_000_000) rules out overflow. Solution path: the probed spinlock, then the solo lemma, then contributions, about 90 min.

#### H052 · Fine-grained bank: a concurrent audit sees the total

`fine_grained_bank_audit` · hard · 1-1.5 h

- **Spec:** Two accounts, each behind its own vstd RwLock<(u64, Tracked<GhostVarAuth<int>>), Acct>, where `Acct { id: Loc }` says the auth has that id and its value equals the balance. A frozen global `AtomicInvariant<K, (GhostVar<int>, GhostVar<int>, GhostVarAuth<int>, GhostVarAuth<int>), Ledger>` holds the two balance fragments and the authorities of two transfer budgets. Ledger: ids match K; bal_a == reserve + budget0 + budget1; bal_a + bal_b == total; budgets >= 0; reserve >= 0; total <= u64::MAX (reserve and total are constants in K). Implement: `new(a0, b0, r, bud0, bud1)` (requires a0 == r + bud0 + bud1, a0 + b0 <= u64::MAX; returns the bank and both budget fragments); `fn transfer(bk: &Bank, k: u64, amt: u64, Tracked(budget): Tracked<&mut GhostVar<int>>)` with `requires k < 2, old(budget).id() == bk.budget_id(k), old(budget)@ >= amt` and `ensures final(budget).id() == old(budget).id(), final(budget)@ == old(budget)@ - amt` (lock a, then lock b, then a ghost-only open of the invariant); `fn audit(bk: &Bank) -> (s: u64) ensures s == bk.total()` (both read locks); and `fn balance_a(bk, Tracked(b0), Tracked(b1)) -> (r: u64) ensures r == bk.reserve() + b0@ + b1@`. A frozen driver (body in its region) starts with a0 = 100, b0 = 0, reserve 20 and budgets 30/50. T0 transfers 10 twice, T1 transfers 50, and main audits while they run. The driver `ensures r matches Some((s, a)) ==> s == 100 && a == 30`.
- **Constructs:** per-object RwLocks holding ghost authorities, a global AtomicInvariant opened in a ghost-only block, GhostVar reservations, facts learned inside an invariant block justifying exec arithmetic, ReadHandle borrow
- **Milestones:**
  1. new: allocate the 4 GhostVarAuth/GhostVar pairs, two RwLock::new with Acct predicates, and AtomicInvariant::new with the literal namespace
  2. ghost step: inside the opened invariant, agree both balance auths and the budget fragment, then update bal_a -= amt, bal_b += amt, budget -= amt, keeping Ledger
  3. transfer: acquire_write a, then b; do the ghost step; compute x - amt and y + amt (no underflow or overflow, from facts learned in the block); release both
  4. audit: acquire_read both, borrow in exec, agree in proof, return x + y
- **Notes:** New: this is BUILD_SPEC's 'then fine-grained', and it replaces ticket_lock_exec_tokens (dropped; see changes). Nothing can fail: acquire_* is total and the budget guarantees funds, so there is no Option outside the driver. A no-op transfer fails because the budget must drop by amt, which forces bal_a down by amt (the Ledger equation is exact). Probed core (r08): two RwLocks plus a ghost-only open_atomic_invariant!, the transfer update and audit `s == total` verify. The budget extension was not probed. Lock order a then b only matters for deadlock, which is out of scope. Solution path: r08 plus the budget clause, about 60-90 min.

#### H053 · Arc-style refcount: the last dropper reclaims

`arc_refcount_last_dropper` · hard · 1-2 h

- **Spec:** Frozen PCM RcP tracks live handles n, dropped receipts d and a total N fixed at allocation, with its laws proved: Auth { n, d, total }, fragments Live(k) and Dropped(j, total). Validity: with the auth, live fragments <= n, receipts <= d, and either n + d == total or (n == 0 && d == total - 1); receipts alone are <= total - 1. Frozen struct_with_invariants! struct `RcBox { count: AtomicU64<_, (Resource<RcP>, Option<PointsTo<u64>>), _>, cell: PCell<u64>, loc: Ghost<Loc>, payload: Ghost<u64> }`; its invariant ties the auth to v and has the perm present (with value payload) iff v > 0. Implement `fn new(x: u64, n: u64) -> (RcBox, Tracked<Resource<RcP>>)` (1 <= n <= 8; Live(n) handles; payload == x) and `fn drop_ref(&self, Tracked(h): Tracked<Resource<RcP>>) -> (r: Result<u64, Tracked<Resource<RcP>>>)`. drop_ref has `requires h == Live(1) at loc` and `ensures r matches Ok(v) ==> v == self.payload@, r matches Err(t) ==> t@ is Dropped(1) at loc`. A frozen driver (body in its region) splits 3 handles; two threads each drop one, and main drops the third after joining. The driver returns the payload with `ensures r matches Some(v) ==> v == x`, None only on join Err. If all three drops returned Err, joining the three receipts and calling validate() gives false.
- **Constructs:** custom auth/fragment PCM with receipts, fetch_sub_wrapping with update prev -> next, Resource validate_2/join/update/split inside an atomic ghost block, tracked_swap of the payload perm
- **Milestones:**
  1. no-underflow lemma: validate_2 on auth(n, d) and Live(1) gives n >= 1, so fetch_sub_wrapping does not wrap
  2. non-last branch (prev >= 2): update auth(n, d)·Live(1) to auth(n-1, d+1)·Dropped(1) and split off the receipt
  3. last branch (prev == 1): update to auth(0, d), tracked_swap the PointsTo out of the invariant, read the payload under the permission
  4. new: Resource::alloc of auth(n, 0)·Live(n), PCell::new(x), AtomicU64::new with the invariant
- **Notes:** Receipts force the driver's result (forced-success rule). A non-last dropper cannot return Ok, since reading the cell needs the perm, which the invariant releases only at v == 0. Probed the mechanics (p13, p17). The receipt carrier RcP itself was not probed: the author must prove its laws and should expect case splits. Solution path: the 4 milestones, about 90 min.

#### H054 · SPSC ring buffer: no slot race, FIFO

`spsc_ring_protocol_model` · hard · 1-2 h

- **Spec:** A frozen model of a single-producer single-consumer ring of capacity 4. Shared: head, tail: nat and buf: Seq<int> (len 4). Ghost: produced, consumed: Seq<int>. Producer locals: ppc, ph (stale head snapshot), pval. Consumer locals: cpc, ct (stale tail snapshot), cval. Producer steps: read head into ph; if tail - ph < 4, write buf[tail % 4] = pval (any value); publish tail += 1 with produced.push(pval). Consumer steps: read tail into ct; if head < ct, read cval = buf[head % 4]; publish head += 1 with consumed.push(cval). Frozen (§3.7 hard form): `safe(s)` = (producer in its write phase && consumer in its read phase ==> s.tail % 4 != s.head % 4) && s.consumed == s.produced.subrange(0, s.consumed.len() as int), `valid_trace(t, who)`, and `proof fn spsc_safe(t, who) requires valid_trace(t, who) ensures safe(t.last())`. The learner writes `inv` (hole) and the proofs.
- **Constructs:** stale snapshots, ownership of slot ranges, quantified buffer-content invariant, % by a literal, trace induction
- **Milestones:**
  1. inv_init: init(s) ==> inv(s)
  2. inv_step: inv(s) && step(s, t, who) ==> inv(t), split into producer and consumer cases
  3. inv_safe: inv(s) ==> safe(s) (no_race from tail - head < 4 and head < tail; fifo from cval == produced[head])
  4. trace induction: valid_trace(t, who) ==> inv(t[k]) for all k < t.len()
- **Notes:** SKELETON names the roles of inv's conjuncts (snapshot bounds ph <= head <= tail <= head + 4 and head <= ct <= tail; history lengths; buffer content buf[k % 4] == produced[k] for head <= k < tail), never their formulas. This is the fine-grained counterpart of 'first under one big lock'. An exec SPSC with two atomics was not chosen: without tokenized_state_machine, each atomic's invariant would need the other's ghost value. % 4 by a literal is linear. Solution path: snapshots, then content, then the two safety facts, about 60-90 min.

#### H055 · Treiber stack without address reuse

`treiber_stack_model_no_reuse` · hard · 1-2 h

- **Spec:** A frozen N-thread Treiber stack model with fresh addresses only. Shared: head (0 = null), mem: Map<nat, (int, nat)>, fresh: nat (>= 1, the next unused address). Ghost: abs: Seq<int> (top first) and `bad: bool`. Per-thread locals: Idle, Push{node, v, seen}, PopSeen{h}, PopNext{h, n}, Done{ret: Option<int>}. Steps: push_alloc (mem[fresh] = (v, 0), fresh += 1); push_link (seen = head, mem[node].1 = seen); push_cas (if head == seen: head = node, abs = seq![v] + abs, else back to link); pop_read (h = head; h == 0 gives Done(None), setting bad if abs is non-empty); pop_next (n = mem[h].1); pop_cas (if head == h: head = n, ret = mem[h].0, setting bad unless abs.len() > 0 && mem[h].0 == abs[0], then abs = abs.drop_first(); else retry). Frozen: `spec fn list(mem, p, s: Seq<int>)` (recursive, decreases s.len()), `safe(s) = list(s.mem, s.head, s.abs) && !s.bad`, `valid_trace`, and `proof fn treiber_safe(t, who) requires valid_trace(t, who) ensures safe(t.last())`. The learner writes `inv` and the proofs.
- **Constructs:** heap as Map, recursive list representation, frame lemma, immutability of published nodes, linearization points at CAS, trace induction
- **Milestones:**
  1. frame lemma: list(mem, p, s) and address a not reachable from p ⇒ list(mem.insert(a, x), p, s)
  2. published-node invariant: every address reachable from head or remembered by a popper (h, n) is < fresh, not owned by a pusher, and never written again
  3. pop_next stability: if head == h still holds at pop_cas, then mem[h].1 == n, so the new head lists abs.drop_first()
  4. inv_init / inv_step / inv_safe and the trace induction (§3.7 milestones)
- **Notes:** Pure spec. No reuse is exactly why pop_next stays valid; the medium ABA problem shows the reuse case. The `bad` flag makes pop results part of safety (a linearizability witness) instead of a separate pop_ok theorem. The creative part is the invariant about pushers' private nodes. Solution path: frame lemma, then node ownership, then per-step cases, about 90 min.

#### H056 · Lamport's bakery for three threads

`bakery_mutual_exclusion_model` · hard · 45-75 min

- **Spec:** A frozen bakery model for N = 3 threads with an atomic doorway (a named simplification stated in the GOAL). State: num: Seq<nat>, pc: Seq<int> (0 idle, 1 waiting, 2 critical), and ghost passed: Seq<Set<int>> (the threads that i has already checked). Steps: doorway(i) (pc 0->1, num[i] = 1 + max of the three nums, passed[i] = {}); check(i, j) (j != i, j not in passed[i]: insert j when num[j] == 0 or lt((num[i], i), (num[j], j)) lexicographically); enter(i) (pc 1->2 when passed[i] contains both other threads); leave(i) (num[i] = 0, pc = 0). Frozen (§3.7 hard form): `safe(s) = forall i != j: !(s.pc[i] == 2 && s.pc[j] == 2)`, `valid_trace`, and `proof fn bakery_safe(t, who) requires valid_trace(t, who) ensures safe(t.last())`. The learner writes `inv` and the proofs.
- **Constructs:** pairwise ordering invariant, lexicographic order on (ticket, id), ghost 'passed' sets, trace induction
- **Milestones:**
  1. basic clauses: num[i] != 0 <==> pc[i] != 0; passed[i] holds only ids of other threads; pc[i] == 2 ==> passed[i] contains both others
  2. pair invariant: pc[i] >= 1 && j in passed[i] && num[j] != 0 ==> lt((num[i], i), (num[j], j)); doorway(j) after i passed j keeps it because num[j] becomes > num[i]
  3. inv_init / inv_step / inv_safe (mutex: apply the pair invariant in both directions) and the trace induction
- **Notes:** N fixed at 3 keeps max() a closed formula. It differs from the ticket lock: there is no shared counter, and the invariant is pairwise ordering with ghost passed sets. The non-atomic doorway (choosing[] flags) is a separate, much harder model (2-4 h for this learner) and is not a milestone. Solution path: the two invariant clauses, then the per-step case split, about 60 min.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| vstd::thread::spawn + closure ensures; learner fn returning JoinHandle with predicate ensures (reviewer, r01) | yes | use vstd::thread::{spawn, JoinHandle}; fn spawn_double(x: u32) -> (h: JoinHandle<u64>) ensures forall\|v: u64\| #[trigger] h.predicate(v) ==> v == 2 * x { spawn(move \|\| -> (out: u64) ensures out == 2 * x { x as u64 + x as u64 }) } verifies; the stub `spawn(move \|\| -> (out: u64) { 0 })` fails the postcondition; a client doing match h.join() { Ok(v) => Some(v), Err(_) => None } verifies |
| join can return Err (reviewer, r01) | yes | let r = spawn_double(x).join(); assert(r is Ok); -> 'assertion failed'. So None/Err is always a legal outcome, and it is confined to frozen drivers |
| editable line inside a frozen driver body (reviewer, r02) | **no** | In the draft's split-region layout, writing `{ 0 }); return None; let h = spawn(move \|\| -> (out: u64)` on the editable line gives '1 verified, 0 errors' (only an unreachable-code warning). So drivers are frozen whole, and no learner hole sits inside a frozen exec body |
| glob import of vstd::thread lets a learner item shadow spawn (reviewer, r03-r06) | **no** | With `use vstd::thread::*;`, a learner `pub fn spawn<F: FnOnce() -> u64>(f: F) -> Fake` with `Fake::join ensures r is Err` makes the trivial driver verify (3 verified). `use vstd::thread::{spawn, JoinHandle};` -> error[E0255] the name `spawn` is defined multiple times; calling `vstd::thread::spawn(..)` by full path ignores the fake; a learner `mod vstd` -> error[E0659] `vstd` is ambiguous |
| Tracked value returned from a spawned thread | yes | closure `-> (out: Tracked<GhostVar<int>>) requires .. ensures out@@ == 1`; after join `Result::Ok(t) => { let Tracked(fb1) = t; .. }`. The pattern `Result::Ok(Tracked(x))` is rejected with E0532 (p11, re-run by reviewer: 3 verified) |
| JoinHandle::predicate in loop invariants (spawn loop) | yes | invariant forall\|j: int, v: u64\| 0 <= j < i && #[trigger] hs[j].predicate(v) ==> v == 2 * j (p16, re-run by reviewer: 4 verified). The nested forall form gives 'Could not automatically infer triggers' |
| Vec::split_off spec, ghost snapshot before a move, two handles with predicate ensures (reviewer, r09) | yes | let mut left = v; let ghost all = left@; let right = left.split_off(left.len() / 2); assert(left@ == all.subrange(0, (all.len() / 2) as int)); spawn(move \|\| -> (out: u64) ensures out == sum(left@) { seq_sum(&left) }) and the fn ensures over r.0.predicate / r.1.predicate verify. Needs `(x / 2) as int` casts in subrange (E0308 otherwise) |
| std::sync::Arc new/clone/deref across spawn | yes | let s = Arc::new(mk()); let s1 = s.clone(); spawn(move \|\| { add2(&*s1); }); (p03, p11, p12) |
| vstd::atomic_ghost struct_with_invariants! with deps and predicate clause | yes | invariant on atomic with (ida, idb) is (v: u64, g: (GhostVarAuth<int>, GhostVarAuth<int>)) { .. } with Ghost<Loc> fields as deps (p11); `predicate { self.cells.len() == 4 }` clause (p14); AtomicU32/AtomicBool (p09, p12). Re-run by reviewer: p02 5 verified, p09 5 verified |
| atomic_with_ghost! operations and clauses | yes | Valid ops per the macro error: load, store, swap, compare_exchange, compare_exchange_weak, fetch_add, fetch_add_wrapping, fetch_sub, fetch_sub_wrapping, fetch_or, fetch_and, fetch_xor, fetch_nand, fetch_max, fetch_min, no_op (NOT fetch_update). `returning res;` and `update prev -> next;` work (p09, p17, p20) |
| solo acquisition: GhostSingleton disjointness inside a CAS ghost block forces success (reviewer, r07) | yes | AtomicBool<_, (Option<PointsTo<u64>>, Option<GhostSingleton<nat>>), _> with the invariant (Some(p), None) => !v, (None, Some(t)) => v && t.id() == uid@ && t@ < 2. In lock_solo(Tracked(a), Tracked(b): Tracked<&GhostSingleton<nat>>) with a@ == 0 and b@ == 1, the ghost block does `if to is Some { let tracked mut t = to.tracked_unwrap(); if t@ == 0 { t.disjoint(mine.tracked_borrow()); } else { t.disjoint(b); } to = Some(t); } assert(res is Ok);` and then deposits a with tracked_swap: 1 verified under --no-cheating, and the result type is a plain Tracked<PointsTo<u64>> |
| vstd::atomic PAtomicU64 + PermissionU64 + AtomicInvariant + open_atomic_invariant! | yes | impl InvariantPredicate<(int, PAtomicU64), PermissionU64> for EvenPred; let tracked inv = AtomicInvariant::new((0int, at), perm, 0); open_atomic_invariant!(s.inv.borrow() => perm => { r = s.at.load(Tracked(&perm)); }) (p03) |
| ghost-only open_atomic_invariant! spanning two RwLocks (fine-grained bank core, reviewer, r08) | yes | Two RwLock<(u64, Tracked<GhostVarAuth<int>>), Acct> plus AtomicInvariant<(Loc, Loc, int), (GhostVar<int>, GhostVar<int>), Total>. In transfer: acquire_write both; open_atomic_invariant!(bk.inv.borrow() => g => { proof { let tracked (mut f0, mut f1) = g; ax.agree(&f0); ay.agree(&f1); ax.update(&mut f0, x - amt); ay.update(&mut f1, y + amt); g = (f0, f1); } }); then exec `y + amt` has no overflow error (a fact learned inside the block). audit: `let va = ra.borrow();` in exec, then `va.1.borrow().agree(&f0)` in proof, `x + y` returned with `ensures s == bk.total()`: 2 verified. Calling ReadHandle::borrow inside proof is an error ('cannot call function ... with mode exec') |
| vstd::rwlock RwLock + RwLockPredicate | yes | RwLock::new(v, Ghost(pred)); let (v, handle) = l.acquire_write(); handle.release_write(nv); let h = l.acquire_read(); let v = *h.borrow(); h.release_read(); l.pred(); a predicate struct with data fields works (p04, re-run by reviewer: 4 verified) |
| RwLock value containing Tracked<GhostVarAuth> (logically atomic transfer) | yes | impl RwLockPredicate<(u64, u64, Tracked<GhostVarAuth<(int, int)>>)> for Bank; let ((a, b, Tracked(mut auth)), handle) = l.acquire_write(); proof { auth.agree(view); auth.update(view, ..); } (p16). `b + amt` overflows until the predicate carries `self.total <= u64::MAX` |
| vstd::cell::pcell::{PCell, PointsTo} | yes | let (cell, Tracked(perm)) = PCell::new(0u64); perm.id() == cell.id(); *self.cell.borrow(Tracked(&perm)); self.cell.replace(Tracked(&mut perm), nv) (p09). vstd::cell::PCell works but warns: deprecated |
| vstd::simple_pptr PPtr | yes | let (p, Tracked(perm)) = PPtr::<u64>::new(5); perm.pptr() == p; p.borrow/write/take/put/into_inner(Tracked(..)) (p14) |
| tracked helpers: tracked_swap, tracked_unwrap, Map tracked_remove/tracked_borrow | yes | use vstd::modes::tracked_swap; (not in the prelude: E0425 without it); g.tracked_remove(k) inside an atomic ghost block (p14); recursive proof fn over tracked maps called from inside atomic_with_ghost! (p23, re-run by reviewer: 3 verified) |
| #[verifier::type_invariant] + use_type_invariant | yes | #[verifier::type_invariant] spec fn inv(&self) -> bool { self.m.wf() } and proof { use_type_invariant(self); } before an atomic_with_ghost! load (p12) |
| vstd::resource::ghost_var GhostVar/GhostVarAuth (reviewer, r09) | yes | proof fn bump(tracked auth: &mut GhostVarAuth<int>, tracked frag: &mut GhostVar<int>) requires old(auth).id() == old(frag).id() ensures final(auth)@ == old(frag)@ + 1, final(frag)@ == final(auth)@, ids unchanged { auth.agree(frag); let ghost x = frag@; auth.update(frag, x + 1); } verifies; the empty body fails 2 postconditions. In ensures, a `final(x)` result must be dereferenced or field-accessed (`final(a) == old(a)` is an error). The path vstd::tokens::frac does not exist |
| vstd::resource::set GhostSetAuth/GhostSingleton | yes | let tracked (mut auth, sub) = GhostSetAuth::<nat>::new(Set::empty()); let tracked mut t0 = auth.insert(0nat); t0.disjoint(&t1) (needs &mut on t0) gives t0@ != t1@; two singletons with the same id and value => ensures false (p19, re-run by reviewer: 2 verified) |
| custom PCM via vstd::resource::pcm + algebra | yes | use vstd::resource::pcm::{PCM, Resource}; use vstd::resource::algebra::ResourceAlgebra; impl ResourceAlgebra { valid, op, associative, commutative, valid_op } + impl PCM { unit, op_unit, unit_valid }; Resource::alloc/split/join/update/validate/validate_2/value/loc (p10, p13, p20; reviewer re-ran p13: 7 verified, p20: 7 verified). Globbing both pcm::* and algebra::* makes Resource ambiguous (E0659); Resource::weaken returns a reference |
| Arc-refcount mechanics: PCM resource + Option<PointsTo> in an atomic_ghost invariant | yes | AtomicU64<_, (Resource<RcC>, Option<PointsTo<u64>>), _>; fetch_sub_wrapping(1) with update prev -> next, validate_2/join/update and tracked_swap of the perm when prev == 1 (p17, re-run by reviewer: 6 verified). The receipt carrier RcP of the hard problem was not probed |
| verus_state_machines_macros::tokenized_state_machine! and state_machine! | **no** | Re-run by reviewer with --no-cheating: p05 gives 'error: external_body/assume_specification not allowed with --no-cheating' plus 3x 'assume/admit not allowed'; p06 (minimal tokenized) and p07 (plain state_machine!) give 'external_body/assume_specification not allowed'. Unusable under the checker; the `state_machines_macros::` path is unresolved (E0432) |
| hand-written spec transition system, learner-written inv (Peterson) | yes | With the 4-clause inv (lengths; turn in {0,1}; flag[i] <==> pc[i] != 0 and 0 <= pc[i] <= 3; pc[i] == 3 && pc[1-i] >= 2 ==> turn == i), inv_init / inv_step / mutex verify with EMPTY bodies (p15, re-run by reviewer: 3 verified). So the frozen-Inv form of §3.7 would already pass as a stub here |
| frozen-Inv model whose obligations are not automatic (RW word, reviewer, r10) | yes | S { w: int, pc: Seq<int> } with a recursive `count(pc, x)` on drop_last and a frozen counting inv: inv_init, inv_step and exclusion with empty bodies -> 3 'postcondition not satisfied' (1 verified, 3 errors). Count-after-update lemmas are needed, so the §3.7 medium form works here |
| #[verifier::exec_allows_no_decreases_clause] | **no** | Verus accepts it under --no-cheating (p09, 5 verified). tools/check.py line 104 forbids the regex `exec_allows_no_decreases_clause` anywhere in the source (forbidden_hits scans the whole file, spec regions included), so neither the learner nor the author can write an unbounded spin |
| check.py treats spec regions as text | yes | spec_regions/spec_problems hash the normalized text of each region and compare the count; nothing parses the region. So a frozen exec driver body inside a region is fine for check.py (guide_sync.py not checked) |
| typed hole for tracked-returning exec fns | yes | let tracked none: Option<GhostVar<int>> = None; Tracked(none.tracked_unwrap()) // TODO passes --no-verify and fails verification with 'precondition not satisfied' (p21) |
| old/other vstd paths | **no** | Unresolved (E0432): vstd::pcm, vstd::tokens::frac, vstd::tokens::{map,set,seq}, vstd::lock, vstd::resource::Resource, vstd::thread::Tid. Present: vstd::thread::{thread_id, IsThread, ThreadId}, vstd::tokens::{InstanceId, CountToken, MonotonicCountToken, MapToken, SetToken, MultisetToken}, vstd::shared::Shared, vstd::hash_map::HashMapWithView, vstd::proph::Prophecy |

**Open questions for the topic pilot:**

- 1. Unbounded spinning: tools/check.py forbids `exec_allows_no_decreases_clause` anywhere in the file, spec regions included. So hand-built locks are try-locks, and this catalog uses the forced-success rule (solo variants, receipts, total primitives) to rule out 'always fail'. Verus accepts the attribute under --no-cheating, and it is sound for partial correctness. If the owner allows it for 08 (author code only, inside spec regions), a blocking `lock()` becomes possible and the dropped exec ticket lock (take_ticket would spin instead of failing) can return. This needs a checker change, which an agent must not make.
- 2. Both tokenized_state_machine! and plain state_machine! are rejected by --no-cheating (macro-generated external_body; re-probed). Allowing them would need a checker opt-in. Without it, the brief's 'tokenized counter protocol' is replaced by two_thread_counter_contributions, and protocols are hand-written transition systems.
- 3. Frozen drivers: check.py only text-hashes spec regions, so a whole exec driver body inside a region is fine for it. Still to confirm: guide_sync.py's spoiler check (no restated spec declaration) with large frozen exec bodies, and that SKELETONs can point at learner fns called from a frozen driver.
- 4. Glob imports and frozen meaning (all Verus topics, not only 08): a learner item can shadow anything a frozen spec takes from a glob import (probed with `use vstd::thread::*` and a fake `spawn`). This catalog requires explicit imports for frozen library names. `use vstd::prelude::*` is still a glob, so a learner could in principle define their own `Seq`/`Map`. Should check.py forbid learner items whose names collide with prelude or frozen-imported names, or should every Verus topic adopt explicit imports?
- 5. BUILD_SPEC §3.7 says medium protocol problems freeze Inv. For Peterson (probed), and likely the ticket and seqlock models, the obligations verify with EMPTY bodies once Inv is given, so the frozen-Inv stub would already pass. Proposed amendment: 'Verus/Dafny medium models whose obligations are automatic given Inv make Inv the hole, keeping the three theorems in one region'. RW word and barrier keep the §3.7 frozen-Inv form, and the hard models use the §3.7 trace form. Dafny 12's catalog already uses learner-written Inv in mediums.
- 6. Overlap: the generic seqlock model here versus Verus 18 'seqlock RDMA read' and 20 'seqlock top of book'. Keep it here and have 18/20 cite it, or drop it?
- 7. Placement: 07_ghost_and_tracked_resources (catalog run failed) should teach PCell/PointsTo and GhostVar basics. The warm-up ghost_var_agree_update is conditional: drop it if 07 covers GhostVar.
- 8. Unprobed risk: the ABA witness proof (about 8 explicit states with Map updates) and ticket_lock_model_fifo's ghost-history invariant. Probe both before freezing; retier ABA to hard if it exceeds 20 min.
- 9. One-shot message passing (data then flag) stays dropped: a receiver's 'never receive' is a valid try-semantics answer, and a solo variant would need the sender to have finished, which needs join. The spinlock and the fine-grained bank cover the ownership hand-off it would teach.

<details><summary>Reviewer's changes to the draft</summary>

- Easy closure_ensures_through_join -> spawn_handle_predicate: the learner fn now returns a JoinHandle with an ensures over h.predicate(v), and the Option client is frozen whole. The draft's editable line inside a frozen driver allowed injecting `{ 0 }); return None; ...` (probed r02: verifies).
- New modeling rule on imports: probed that with `use vstd::thread::*` a learner-defined `spawn` shadows vstd's and a trivial driver verifies (r03). Explicit imports give E0255 (r04). Every frozen library name is now imported explicitly or written by full path.
- New forced-success rule: every try-operation problem has a non-failing path (total primitive, receipts, or a solo variant using GhostSingleton disjointness). Probed the solo-acquire argument inside a CAS ghost block (r07).
- Thread-model rule rewritten: Option/None only in frozen drivers, whose whole body sits inside a spec region; no editable lines inside frozen exec bodies (affects every driver in the catalog).
- fork_join_parallel_sum -> fork_join_two_halves: the sum lemmas and seq_sum are now frozen and proved, since they duplicated existing M31 (sum distributes over concat) and M15/M39 (sum loops). The learner writes only the fork contract (split_off, ghost snapshot, two handles). Probed (r09). Retimed to 8-12 min.
- n_thread_counter_contributions: the editable loop invariants inside the frozen driver are moved into learner fns with pinned contracts (new_counter, spawn_all); only the join loop is frozen.
- spinlock_pcell_no_lost_updates reshaped: user GhostSingleton tokens are deposited while locked, and lock_solo/solo_inc/solo_read cannot fail. The draft passed with try_lock always failing; the driver now ensures total == 1 + sa + sb. Retimed to 1-2 h.
- Dropped ticket_lock_exec_tokens: take_ticket (bounded CAS) and try_enter could always fail, and leave had no ensures, so a near-empty solution passed. No sound forced-success path was found without unbounded spinning (open question 1). Exclusion and FIFO stay covered by the ticket-lock model.
- Added hard fine_grained_bank_audit (BUILD_SPEC's 'then fine-grained'): per-account RwLocks, a global AtomicInvariant opened in a ghost-only block, GhostVar budgets that force real transfers, and a concurrent audit with the non-Option `s == total`. Core probed (r08: 2 verified).
- Added easy ghost_var_agree_update (conditional on 07), because 07's catalog failed and five problems here depend on GhostVar. Probed (r09).
- ticket_lock_model_fifo: replaced the nearly definitional `last_in` FIFO theorem with ghost histories taken/entered and `entered == taken.subrange(0, entered.len())` (entry order equals ticket order).
- rw_word_lock_model and sense_reversing_barrier_model switched to the BUILD_SPEC §3.7 medium form (frozen Inv; learner proves the obligations and count lemmas). Probed that the obligations are not automatic (r10).
- sense_reversing_barrier_model: the safety theorem changed from 'phase[i] <= phase[j] + 1' (immediate from the phase clause) to no_early_exit (a leaving thread sees every thread at its episode).
- Hard models (SPSC, Treiber, bakery) moved to the §3.7 hard form: a frozen valid_trace theorem `ensures safe(t.last())`, Inv as a hole, and milestones being the obligations plus trace induction.
- Treiber hard: the separate pop_ok/pop_empty theorems are folded into a ghost `bad` flag set by wrong pop results, so safety is one predicate.
- Bakery: retimed to 45-75 min; the non-atomic doorway stretch is removed from the milestones (a separate, much harder model).
- atomic_invariant_striped_ids: the driver now proves something domain-meaningful (ids from lanes 1 and 2 differ).
- ABA counterexample: retimed to 15-20 min, marked unprobed, with a retier rule.
- features_checked: re-verified tokenized/state_machine rejection (p05, p06, p07), RwLock (p04), GhostSet (p19), PCM (p13, p20), atomic_ghost (p02, p09), Peterson empty bodies (p15), spawn loop (p16), and the check.py forbidden regex and text-only region hashing. Added the reviewer probes r01-r10 (handle predicates, join Err, injection, shadowing, solo lock, fine-grained bank, split_off halves, GhostVar, frozen-Inv RW word).
- Open questions revised: Q3 is partly answered (check.py is text-only); new Q4 (glob shadowing across all Verus topics), Q5 (the §3.7 amendment), Q8 (unprobed risks).

</details>
