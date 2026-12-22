# Lean 25 · Operating-systems theory

Catalog section for `lean/medium|hard/25_os_theory/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions (lean 25_os_theory)**, from the pilot E182, E183 and M359. Learner run on M359: solved, no hints, first `./check` passed (weak evidence of difficulty). The pilot has **no** step relation, trace, crash or leakage model. Items marked ‡ are proposals from the Modeling rules; the first problem that uses one fixes it. Items marked † were compiled at the pin on trial models while writing this block.

- **Files, imports, names.** Four files per folder. Imports follow the header comment, then `namespace <ID>` (guide: `<ID>Guide`). Import the narrowest module: none (E183), `Mathlib.Logic.Function.Basic` (M359), plus `Mathlib.Data.Int.Notation` for `ℤ` (E182). Theorems are `<def>_<fact>`: `store_other_process`, `walk2_eq_some`, `walk_map`.
- **Import traps†.** `Mathlib.Logic.Relation` alone gives neither `Function.update` nor `ℤ`; add the two modules above (this corrects "comes in transitively" for that module). `ℕ` needs `Mathlib.Data.Nat.Notation`; without it `ℕ` silently became an auto-bound variable (`ℕ : Prop` in the context). Otherwise write `Nat`, as E183 and M359 do.
- **Memory.** `Mem := Proc → Fin 4 → ℤ` with `inductive Proc | A | B deriving DecidableEq`; `store m p a v := Function.update m p (Function.update (m p) a v)`. A frame law is an equality of whole memories, `store m p a v q = m q` given `h : q ≠ p` (read ≠ written, the order `Function.update_of_ne` wants).
- **Partial maps.** `α → Option β`, where `none` is a fault. Lookups chain with `Option.bind`: `walk2 gpt hpt va := (gpt va).bind hpt`. Tables: `L2 := Fin 4 → Option Nat`, `L1 := Fin 4 → Option L2` (both `abbrev`), `hi`, `lo`, `walk`, `map`, `unmap`, on `va : Fin 16`. If a later problem needs the tree, copy M359's block verbatim. M360 uses a flat `pt`, not the tree.
- **State machines‡.** `structure St`, `def init : St`, `inductive Step (s : St) : St → Prop`: old state as a parameter, one constructor per atomic action, guard named `h`, new state `{ s with … }` on one line. The buggy relation is a separate inductive. Write `Relation.ReflTransGen Step init s` in full. Invariant: `def Inv (s : St) : Prop`.
- **Deterministic protocols‡ (M364, H215).** `inductive Th | W | S`, `next (th : Th) (s : St) : St` by `match` on the pc, a blocked step returns `s`, and `Step s t := ∃ th, t = next th s`. H215 copies M364's `St`, `init` and `next` verbatim.
- **Crash‡ (M369 only):** the prefix `(update a b).take k`; recovery reads only the disk. **Leakage‡ (M361, H212):** no trace model; isolation means that a domain's view `fun v => phys (pt v)` is unchanged. H212 copies M361's `Instr` and its semantics.
- **GOAL.** Define each OS word in place (page, frame, fault, TLB). End with `Model:` or `Modeled subset of …`: what is atomic, then what is left out. Say what each index means and whether an "address" is a page number.
- **SPEC.** One comment per definition. Theorem statements sit in their own SPEC region and end in `:=`; the hole is a term-mode `sorry` after `-- END SPEC`. Milestones are outside SPEC, marked `-- MILESTONE (optional: change or delete)`, and end in `:= by`.
- **SKELETON.** One per theorem, `/- SKELETON · <name>`, numbered plain-word steps, right-aligned R-refs. Easy problems show each state as a `⊢ …` line. Medium ones use `Checkpoint:` with the exact printed goal, or the number of goals and the hypotheses that tell them apart (M359: four goals, `h` and `hh`). Give names the later steps rely on ("Name it `hh`").
- **HINTS** after `end <ID>`: H1 the idea, H2 the route with R-refs, H3 near-code.
- **Guide toys (never the exercise's objects).** `mute f r` (room volumes) for a definition that is an update; `half`/`quarter` for `bind`; `back i` (reversed `Fin 8` index) for `Fin` arithmetic; `visits`/`visit` (visit counter) for a `match` plus update. Reuse these. Step relations, traces, locks and journals need new toys that are not OS objects. `P` is "the rest of your goal"; a hypothesis `k`/`g`/`hP` finishes the example.
- **Cheatsheet order.** Assumed / New here; How to read an entry; Reading the goals; one Part per theorem (statement in words, R entries, W combinations); Traps; Cheatsheet table. Quote real error text in Traps.
- **Update facts.** `rw [Function.update_of_ne h]` skips an update, `rw [Function.update_self]` reads it (once per nested update), `simp only [Function.update_apply]` turns a read into an `if`. Unfold the definition first, or `rw` reports "Did not find an occurrence of the pattern".
- **`if` conditions.** `rw [e]` with `e : p ↔ q` can fail with "motive is not type correct"; use `simp only [e]`.
- **`Fin` facts.** `simp only [Fin.ext_iff, hi, lo]`, then `omega`. After `unfold hi lo`, `omega` fails. `grind [hi, lo]` also closes `va_eq_iff`†.
- **Table proofs.** `funext x`, update to `if`, unfold, `cases h : t (hi va)` (keep `h :`), `by_cases hh`, then `simp [hh, h, Function.update_apply]`. On `walk_map`, `grind` with the definitions failed alone, after `funext`, and after `funext`, unfolding and `split`†.
- **Reachability facts†.** Use `induction h with | refl | tail _ hs ih`, then `cases hs`. On a trial M360 model, `grind [Coh, Function.update_apply]` and `simp_all` failed right after `cases hs` (`Coh` = the coherence property), but `intro c v f; simp only [Function.update_apply]; grind [Coh]` closed every case. So the work there is small; the trace must carry weight.
- **Traces†.** Give the steps as `.head (.map 0 7 rfl) (.head … .refl)`, or one `refine .head (.check rfl) ?_` per step with the final state stated in full. `grind [Bug, init]` did not find the trial M360 bug trace. "Stuck forever" (trial M363) closes by `induction h <;> grind [Step]`; the schedule is the lesson.
- **Invariants†.** On a trial M364 model, the target property alone is not inductive (`grind` fails). With a five-clause `Inv` (lock owner ↔ pcs, flag ↔ signaler pc), `cases th <;> unfold next <;> dsimp only <;> split <;> grind [Inv]` closes all steps. The difficulty is finding `Inv`: name its role in the SKELETON, not its formula, unless the card freezes it.
- **List programs†.** On a trial M361 model, `induction prog generalizing phys`, then `cases i <;> simp [runB, exec, ih, h]` closes the frame theorem; `grind` in its place fails.
- **Learner feedback to act on.** (a) Say in the GUIDE block that a `sorry` after `:=` is replaced by `by` and a tactic block. (b) If a step says "close all goals with one `simp`", give an R entry for `<;>` or `all_goals`; `TACTIC_STATES.md` alone is not enough. (c) M359's SKELETON is almost a script; in later mediums leave one decision open (a case split, a witness or an invariant clause).
- **Non-claims.** State in Traps what the theorem does not say (M359: `unmap` does not restore the tree, only the walk) and which wrong model would make it false.


**Scope:** Topic 25 proves correctness facts about operating-system kernel mechanisms, each modelled as a small spec-level state machine. It covers memory isolation (frame lemmas, noninterference, unwinding), capability derivation and revocation, virtual memory (two-stage and multi-level translation, TLB coherence, copy-on-write, page replacement), synchronisation protocols (lost wakeup, sleeping under the lock, seqlocks, RCU grace periods, lock ordering), priority inheritance as a qualitative state property, and crash-consistent journaling. Timing bounds, response-time analysis and schedulability belong to topic 20. Generic operational semantics and Hoare logic (IMP) belong to topic 03. This topic proves invariants over reachable states, counterexample traces for the buggy variants, refinement, and qualitative liveness under a frozen fairness assumption.

**Libraries and features:** Mathlib, imported as small modules: Mathlib.Logic.Relation (Relation.ReflTransGen, Relation.TransGen), Mathlib.Data.Fintype.Card, Mathlib.Data.Finset.Lattice.Fold (Finset.sup), Mathlib.Order.WellFoundedSet (Finite.wellFounded_of_trans_of_irrefl), plus Mathlib.Tactic.IntervalCases for journaling. Also used: Function.update (comes in transitively), core Option.bind/Option.map, core List (take, erase, foldl), and Fin arithmetic with omega. `Even` is NOT available from these four modules; it needs Mathlib.Algebra.Group.Nat.Even, and this topic avoids it by writing parity as `% 2 = 0`. No physlib. Tag every header `mathlib`.

**Modeling rules** (every problem in this topic states these):

- Every system is a frozen spec-level state machine. It is a `structure St`, a concrete `init`, and either an inductive step relation `Step : St → St → Prop` with one constructor per atomic action, or a deterministic per-thread `next : Th → St → St`. 'Reachable' always means `Relation.ReflTransGen Step init s`. The state machine, steps, init, observation functions and abstraction functions sit in SPEC regions.
- Interleaving semantics: exactly one atomic action per step. Each card lists which actions are atomic (for example 'wait atomically releases the lock and sleeps', 'a block write is atomic', 'a global TLB shootdown is atomic'). Nothing else is atomic.
- Time is a natural-number step index or trace position (`trace : ℕ → St`). There are no real-valued clocks. Liveness problems use `next : Th → St → St`, where a blocked thread's step is a no-op, together with a schedule `sched : ℕ → Th`. The trace is `trace sched 0 = init` and `trace sched (n+1) = next (sched n) (trace sched n)`. Fairness is frozen as `Fair sched := ∀ t n, ∃ m ≥ n, sched m = t`: every thread is scheduled infinitely often, and a thread scheduled while blocked does nothing.
- Values are ℤ or ℕ, never floats. Identifiers are a finite type (`Fin n`, a small inductive, or a `Fintype` parameter) or ℕ with a monotone `fresh` counter. A virtual address is `Fin 16` (4-bit), split into `va.val / 4` and `va.val % 4`. Nothing overflows unless the card says so. Parity is written `n % 2 = 0`, not `Even n`.
- Memory is a total function updated with `Function.update`. Page tables and other partial maps have type `α → Option β`. Capability rights are a `Finset` of a small inductive `Right`.
- Fixed small instances come first: 2 processes, 2 CPUs, 2 readers, 3 threads, 4 pages, 4-bit addresses. General versions over a `Fintype` parameter are hard problems.
- Each real mechanism is reduced to the named subset on its card: seL4 CDT, Linux RCU and seqlock, x86 INVLPG plus IPI shootdown, EPT/NPT two-stage translation, ext3-style journaling, Mars-Pathfinder priority inheritance. The card lists what is left out: refcounts, ASIDs, huge pages, memory barriers and reordering, preemptible RCU readers, nested critical sections, torn writes.
- Crash model (journaling only): a crash can happen after any prefix `ws.take k` (k : ℕ) of the issued block-write list. Writes persist in program order. Each block write is atomic, so there are no torn blocks. Volatile state is lost. Recovery reads only the disk.
- Every bug claim is a counterexample stated as a reachable bad state, `∃ t, ReflTransGen Step' init t ∧ Bad t`. Where the bug is a hang, the card adds a proof that the bad state is stuck (`∀ u, ReflTransGen Step' t u → u = t`) or that a fair schedule never reaches the goal. A bare `¬ ∀` is never used.
- Specs rule out vacuity. `init` is concrete. A safety claim of the form 'whenever P holds, Q holds' also requires a reachable state where P holds, if P could plausibly be unreachable. Hypotheses of general theorems (well-formedness, acyclicity, `Inv c`, Closed) must be satisfiable, and the card names an instance. Priorities and data values are symbolic parameters (`pL < pM < pH : ℕ`, `a b : ℤ`, unbounded counters), so `decide` cannot enumerate the problem away.
- A medium problem may freeze the inductive invariant only where its card says so. A hard problem never freezes it: inventing it is a milestone.
- Avoid `let` inside spec statements, because it blocks `interval_cases` and `subst` in the solution. Name the subterm with a frozen `def` instead.
- Keep each `{s with a := x, b := y}` update inside an inductive constructor type on one line. In a probe, a structure-instance update split across lines failed to parse ('unexpected identifier; expected }').

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E182 | A store changes only its own process's memory | easy | 2-3 min |  |
| E183 | Two-stage lookup with Option.bind | easy | 2-3 min |  |
| M359 | A two-level page table implements its map | medium | 15-20 min |  |
| M360 | TLB shootdown keeps every CPU coherent | medium | 15-20 min |  |
| M361 | Disjoint page tables isolate processes | medium | 10-15 min |  |
| M362 | Capability derivation only shrinks rights | medium | 15-20 min |  |
| M363 | Check-then-sleep without the lock loses the wakeup | medium | 10-15 min |  |
| M364 | Sleeping under the lock never loses the wakeup | medium | 15-20 min |  |
| M365 | A seqlock reader never accepts a torn snapshot | medium | 15-20 min |  |
| M366 | RCU: one update, two readers, one grace period | medium | 15-20 min |  |
| M367 | Acquiring locks in order prevents circular wait | medium | 10-15 min |  |
| M368 | Priority inheritance stops the medium thread | medium | 15-20 min |  |
| M369 | Write-ahead journaling makes a two-block update atomic | medium | 10-15 min |  |
| H212 | The unwinding theorem for noninterference | hard | 1-1.5 h |  |
| H213 | Preemptible revocation removes exactly the derived capabilities | hard | 1.5-2 h |  |
| H214 | Copy-on-write fork refines eager copying | hard | 1-1.5 h |  |
| H215 | Under fair scheduling the waiter always wakes | hard | 1.5-2 h |  |
| H216 | RCU grace periods: no reader touches freed memory | hard | 1-1.5 h |  |
| H217 | Transitive priority inheritance: the CPU always serves an urgent thread | hard | 1-1.5 h |  |

#### E182 · A store changes only its own process's memory

`process_memory_frame` · easy · 2-3 min

- **Spec:** The frozen definitions are `inductive Proc | A | B`, `abbrev Mem := Proc → Fin 4 → ℤ` and `store m p a v := Function.update m p (Function.update (m p) a v)`. Prove `store m .B a v .A = m .A`: B's store leaves A's whole memory unchanged. Also prove `store m p a v p a = v`: the store took effect.
- **Constructs:** Function.update, Function.update_of_ne, Function.update_self
- **Notes:** This introduces the memory-as-total-function convention used by disjoint_page_tables_isolate, unwinding_noninterference and cow_fork_refines_eager_copy. simp may close it, which is fine for easy. The card shows the argument order of `update_of_ne`: the inequality comes first.

#### E183 · Two-stage lookup with Option.bind

`two_stage_lookup_bind` · easy · 2-3 min

- **Spec:** Frozen: a guest table `gpt : Fin 16 → Option ℕ` (guest-virtual page to guest-physical page), a host table `hpt : ℕ → Option ℕ` (guest-physical to host-physical), and `walk2 gpt hpt va := (gpt va).bind hpt`. Prove `walk2 gpt hpt va = some pa ↔ ∃ g, gpt va = some g ∧ hpt g = some pa`. Also prove that a guest fault (`gpt va = none`) gives `walk2 gpt hpt va = none`.
- **Constructs:** Option.bind, Option.bind_eq_some_iff, partial maps as α → Option β
- **Notes:** This is the brief's 'two-stage translation is the composition of maps', at its honest tier: `simp [walk2, Option.bind_eq_some_iff]` closes it (probed). It is a warm-up for two_level_page_table_walk and tlb_shootdown_coherence. The card names the frozen subset: EPT/NPT with single-level tables, no permissions and no TLB.

#### M359 · A two-level page table implements its map

`two_level_page_table_walk` · medium · 15-20 min

- **Spec:** Frozen definitions: 4-bit virtual addresses `va : Fin 16` with `hi va := ⟨va / 4, _⟩ : Fin 4` and `lo va := ⟨va % 4, _⟩ : Fin 4`; `L1 := Fin 4 → Option (Fin 4 → Option ℕ)`; and `walk t va := (t (hi va)).bind fun l2 => l2 (lo va)`. `map t va f` updates the existing L2 table, or, if there is none, allocates a fresh L2 table that maps only lo va. `unmap t va` clears the leaf and keeps the L2 table. Prove `walk (map t va f) = Function.update (walk t) va (some f)` and `walk (unmap t va) = Function.update (walk t) va none`, both as equalities of functions over all 16 addresses.
- **Constructs:** radix-table address split with Fin.ext + omega, funext, Function.update_apply with case splits, Option match on the allocate and existing-table cases
- **Notes:** This teaches the radix-table structure versus the abstract map. The key fact is `va = va' ↔ hi va = hi va' ∧ lo va = lo va'`, proved by `Fin.ext; omega`. Tier check (probed): `grind [walk, map, hi, lo]` fails and `funext; simp; aesop` fails. Use Fin div/mod, not bv_decide, which the axiom gate rejects. Trap: a fresh L2 table must map only lo va (all other entries none), not copy a neighbour. Two cases are left out of the frozen subset: freeing an empty L2 table, and huge pages.

#### M360 · TLB shootdown keeps every CPU coherent

`tlb_shootdown_coherence` · medium · 15-20 min

- **Spec:** State: two CPUs (`Fin 2`), `pt : Fin 4 → Option ℕ` and `tlb : Fin 2 → Fin 4 → Option ℕ`, with all entries none in init. Frozen steps: `fill c v` sets `tlb c v := pt v` when `pt v` is some; `map v f` is allowed only when `pt v = none`; `unmap v` with global shootdown clears `pt v` and `tlb c v` for every c, atomically. Prove that every reachable state is coherent: `tlb c v = some f → pt v = some f`. For the buggy relation, whose `unmapLocal c v` invalidates only CPU c's TLB, exhibit a reachable state with `tlb 1 v = some f ∧ pt v = none` (a use after unmap).
- **Constructs:** ReflTransGen induction with an inductive invariant, Function.update case splits over Fin 2 × Fin 4, explicit counterexample trace via ReflTransGen.head
- **Notes:** The frozen subset of x86 INVLPG plus IPI shootdown has no ASIDs, no huge pages and no in-flight IPIs (the shootdown is atomic). The lesson is caching across CPUs and why a local flush is not enough. The coherence property is itself inductive, so the work is the case analysis plus the trace. grind may close one-step preservation; the main spec is the reachable statement plus the counterexample. Witness: map v f, fill 1 v, unmapLocal 0 v.

#### M361 · Disjoint page tables isolate processes

`disjoint_page_tables_isolate` · medium · 10-15 min

- **Spec:** Frozen definitions: physical memory `phys : ℕ → ℤ`; total page tables `ptA ptB : Fin 4 → ℕ`; instructions `Instr := store (v : Fin 4) (x : ℤ) | copy (dst src : Fin 4)`, run through B's table by `runB ptB : List Instr → (ℕ → ℤ) → (ℕ → ℤ)`. Prove that if `∀ v w, ptA v ≠ ptB w`, then `runB ptB prog phys (ptA v) = phys (ptA v)` for every program, every phys and every v: A's view is untouched. Also prove that if `ptA 0 = ptB 0`, there exist a program and a phys where A's view of page 0 changes.
- **Constructs:** list induction generalizing the memory, Function.update_of_ne with the disjointness hypothesis, existential counterexample
- **Notes:** This is the concrete mechanism behind isolation. unwinding_noninterference reuses this instruction set for its two-domain instance. Trap: the induction must generalize `phys`. It is distinct from process_memory_frame because whole programs run through a page table, and B's `copy` reads B's pages only.

#### M362 · Capability derivation only shrinks rights

`capability_rights_only_shrink` · medium · 15-20 min

- **Spec:** Frozen types: `inductive Right | read | write | grant`, `CapId := Fin 8`, and state `{live : Finset CapId, parent : CapId → Option CapId, obj : CapId → ℕ, rights : CapId → Finset Right}`. Frozen steps: `derive p c mask` requires p ∈ live and c ∉ live, and gives c parent p, the same obj, and rights `rights p ∩ mask`; `deleteLeaf c` requires that no live x has parent x = some c. init has the single live root cap 0 with parent none and all rights. Prove that in every reachable state, for every live c and every ancestor a (`Relation.TransGen (fun x y => s.parent x = some y) c a`): a is live, `s.obj c = s.obj a`, and `s.rights c ⊆ s.rights a`.
- **Constructs:** invariant strengthening to the one-step parent relation, ReflTransGen induction, TransGen induction, Finset.Subset.trans and Finset.inter_subset_left, Function.update over the derivation tree
- **Notes:** The frozen subset of the seL4 capability derivation tree has no badges and no untyped retype, and mint is derive with a mask. grind closes one-step preservation of 'live parent ∧ same obj ∧ rights ⊆ parent rights' (probed). The learner must find that invariant and lift it to ancestor chains (TransGen) and to reachable states, which grind does not do. Trap: dead caps keep stale parent pointers, and derive can reuse a dead id, so the invariant quantifies over live caps only. Revocation is the hard problem preemptible_revocation.

#### M363 · Check-then-sleep without the lock loses the wakeup

`lost_wakeup_counterexample` · medium · 10-15 min

- **Spec:** Frozen state: waiter pc ∈ Fin 4 (0 check flag, 1 decided to sleep, 2 asleep, 3 done), signaler pc ∈ Fin 3 (0 set flag, 1 wake sleepers, 2 done), and shared `flag : Bool` (false in init). Frozen steps: check (flag set → 3, unset → 1), sleep (1 → 2), setFlag (signaler 0 → 1), and wake (signaler 1 → 2; if the waiter is at 2, it moves to 3). Prove `∃ t, ReflTransGen Step init t ∧ t.w = 2 ∧ t.s = 2`: the waiter is asleep after the signaler has finished. Prove that such a state is stuck forever: `∀ u, ReflTransGen Step t u → u = t`.
- **Constructs:** explicit trace with ReflTransGen.head, cases on Step to show that no step is enabled, ReflTransGen.head_induction_on for 'stuck forever'
- **Notes:** The 4-step witness check(unset), setFlag, wake, sleep compiles (probed). aesop, grind, simp_all and exact? all fail on the existence goal. The point of the problem is the schedule: the wakeup must fall between the check and the sleep. condvar_liveness_under_fairness reuses this protocol for its fair-schedule counterexample.

#### M364 · Sleeping under the lock never loses the wakeup

`sleep_under_lock_no_lost_wakeup` · medium · 15-20 min

- **Spec:** The waiter/signaler pair gains `lock : Option Th` and `sleeping : Bool`, with a frozen deterministic `next : Th → St → St` in which a blocked thread's step is a no-op. Waiter: 0 acquire; 1 check flag while holding the lock (set → 4, unset → 2); 2 wait, which atomically releases the lock, sets sleeping and goes to 3; 3 asleep, which once sleeping = false reacquires the lock (when free) and returns to 1; 4 release; 5 done. Signaler: 0 acquire; 1 set flag; 2 signal (sleeping := false); 3 release; 4 done. `Step s t := ∃ th, t = next th s`. Prove that every reachable state satisfies `s.w = 3 ∧ s.sleeping = true → s.s ≤ 2` (the waiter never sleeps after the signal was sent). Also prove that a state with `s.w = 3 ∧ s.sleeping = true` is reachable.
- **Constructs:** invariant strengthening (lock ownership ↔ pcs, flag ↔ signaler pc), ReflTransGen induction, case analysis on a pc match in next
- **Notes:** The contrast with lost_wakeup_counterexample is the atomic release-and-sleep under the lock. The stated property is not inductive by itself. The learner adds facts such as `w ∈ {1,2,4} → lock = some W`, `s ∈ {1,2,3} → lock = some S`, and `s ≥ 2 → flag`. grind and aesop fail on the reachable statement (probed with this model). The reachability clause blocks a vacuous model. condvar_liveness_under_fairness reuses this invariant.

#### M365 · A seqlock reader never accepts a torn snapshot

`seqlock_reader_consistency` · medium · 15-20 min

- **Spec:** Frozen state: `seq : ℕ`; data words `x y : ℤ` (equal to a in init); writer pc ∈ Fin 3; reader pc ∈ Fin 5 with registers `s1 : ℕ` and `rx ry : ℤ`. The writer loops: begin (seq+1), write x := x+1, then end (y := y+1 and seq+1). The reader: read s1 := seq, read rx := x, read ry := y, then validate. Validation accepts (pc 4) iff `seq = s1 ∧ s1 % 2 = 0`, and otherwise retries (pc 0). Prove that every reachable state with reader pc = 4 has `rx = ry`. For the buggy reader that accepts on `seq = s1` alone, exhibit a reachable accepted state with `rx ≠ ry`.
- **Constructs:** reachable-state invariant relating reader registers to the writer's phase, parity reasoning with % and omega, explicit counterexample trace
- **Notes:** The frozen subset of the Linux seqlock has a single writer, no memory barriers or reordering, and no writer-side lock. Unbounded counters stop decide. The invariant to invent: `seq % 2 = 0 ↔ wpc = 0`; `wpc = 0 → x = y`; `wpc ≠ 0 → x = y + (1 or 0)`; and, for reader pc ≥ 2 with `seq = s1` and `s1 % 2 = 0`, `rx = x` (pc ≥ 3 also gives `ry = y`). The buggy trace (wBegin, wX, rS1, rX, rY, accept) compiles, and grind fails on it (probed). This teaches optimistic concurrency, which differs from the lock-based and RCU problems.

#### M366 · RCU: one update, two readers, one grace period

`rcu_one_update_two_readers` · medium · 15-20 min

- **Spec:** Readers `Fin 2`, each idle or in a critical section `cs (ref : Option Obj)`, where Obj is old = 0 or new = 1. The writer publishes (gp := 1; the waitset becomes the readers currently in CS) and then frees 0, which is allowed only when the waitset is empty. Reader steps: lock (enter cs none), deref (ref := gp), unlock (leave CS and erase self from the waitset). All are frozen, and init has gp = 0. Prove that no reachable state has a reader in CS holding a ref to a freed object. For the buggy writer that frees 0 right after publishing, exhibit a reachable state where reader 0 holds a ref to the freed old object.
- **Constructs:** ReflTransGen induction, invariant (holding old ⇒ not yet published, or reader in waitset), Finset.erase and Finset.filter over Fin 2, counterexample trace
- **Notes:** The frozen subset of Linux RCU models synchronize_rcu as a waitset snapshot. It has no memory barriers, no preemptible readers and no call_rcu. The learner invents a small invariant over a tiny state space. rcu_grace_period_safety generalizes this to n readers and unbounded updates. Buggy witness: lock 0, deref 0, publish, free.

#### M367 · Acquiring locks in order prevents circular wait

`lock_ordering_prevents_deadlock` · medium · 10-15 min

- **Spec:** Fix a thread type T and locks ℕ, with `held : T → Finset ℕ`, `want : T → Option ℕ` and `owner : ℕ → Option T`. Consistency: `owner l = some u → l ∈ held u`. Define `waitsFor t u := ∃ l, want t = some l ∧ owner l = some u`. The ordering discipline is `want t = some l → ∀ l' ∈ held t, l' < l`. Under consistency and the discipline, prove `∀ t, ¬ Relation.TransGen waitsFor t t`. Also prove that the concrete AB-BA state (2 threads and 2 locks, each thread holding one lock and wanting the other) is consistent, violates the discipline, and has a 2-cycle in waitsFor.
- **Constructs:** TransGen induction with a strengthened statement (wanted locks strictly increase along a chain), Finset membership, lt_irrefl, explicit counterexample
- **Notes:** This is the Coffman circular-wait condition as a state property, not a reachability claim. Trap: induct on `TransGen waitsFor t u → want t = some l → ∀ l', want u = some l' → l < l'`, not on the cycle directly. It overlaps transitive_priority_inheritance only in using TransGen over a blocking relation; the lesson here is the ordering argument.

#### M368 · Priority inheritance stops the medium thread

`priority_inheritance_three_threads` · medium · 15-20 min

- **Spec:** Threads L, M, H have symbolic base priorities `pL < pM < pH : ℕ`, and there is one mutex. L: acquire, critical section, release, done; it is runnable from init. M: an environment step `arriveM` makes it runnable, and its own step then changes nothing (it is CPU-bound forever). H: an environment step `arriveH`, then acquire (H becomes blocked if L holds the mutex), critical section, done. A frozen step is either an enabled arrival or the action of `pick s`, the runnable thread of highest effective priority. Under PI, the holder's effective priority is the max of its base and the bases of its blocked waiters; under the base policy it is just its base. Prove: (a) under PI, some reachable state has H blocked, and every reachable state with H blocked has `pick s = L`; (b) under the base policy, some reachable state s has H blocked and `pick s = M`, and `∀ u, ReflTransGen StepBase s u → u = s` (M runs forever and H never runs again).
- **Constructs:** reachable-state invariant on mutex ownership and pcs, max reasoning with omega on symbolic priorities, explicit trace, stuck-state proof by cases on the step
- **Notes:** This is a fixed instance of the Mars Pathfinder inversion. The claim is qualitative (who runs), and every blocking-time bound belongs to topic 20. Unlike the draft, M is NOT runnable from init. If it were, pM > pL would mean L never acquires before H arrives, H would never block, part (a) would be vacuous and part (b) false. Witness: L acquires, arriveM, arriveH, H tries to acquire. Run the full tier check on the final spec; the invariant 'H blocked → L holds the mutex and is runnable' needs ReflTransGen induction.

#### M369 · Write-ahead journaling makes a two-block update atomic

`journaled_two_block_update` · medium · 10-15 min

- **Spec:** Frozen definitions: `structure Disk where d0 d1 l0 l1 : ℤ; commit : Bool`; block writes `W`, applied by `applyAll d ws := ws.foldl apply1 d`; `update a b := [l0 := a, l1 := b, commit := true, d0 := a, d1 := b, commit := false]`; and `recover d := if d.commit then (replay the log into d0, d1 and clear commit) else d`. For d with `d.commit = false` and every crash point `k : ℕ`, prove that `recover (applyAll d ((update a b).take k))` has (d0, d1) equal either to (d.d0, d.d1) or to (a, b). Also prove `recover (recover d) = recover d`. For the in-place update `[d0 := a, d1 := b]` with no journal, prove that if a ≠ d.d0 and b ≠ d.d1, some k gives the torn state (a, d.d1).
- **Constructs:** List.take as a crash prefix, List.foldl, by_cases k ≤ 6 with interval_cases, List.take_of_length_le, structure-update simp
- **Notes:** The crash model is frozen (see the modeling rules): a prefix of in-order atomic block writes, with no reordering and no barriers. Probed solution path: `interval_cases k <;> simp_all [...]`, plus `List.take_of_length_le` for k > 6; grind fails. There is no `let` in the statement. This is the topic's single crash-consistency problem (see open questions on overlap).

#### H212 · The unwinding theorem for noninterference

`unwinding_noninterference` · hard · 1-1.5 h

- **Spec:** Generic frozen machine: `step : S → A → S`, `dom : A → D`, `obs : D → S → O`, a decidable reflexive policy `ifr : D → D → Prop`, `run s as := as.foldl step s`, and `purge u as := as.filter (fun a => ifr (dom a) u)`. Noninterference is `NI s0 := ∀ as u, obs u (run s0 as) = obs u (run s0 (purge u as))`. Prove Rushby's unwinding theorem: given `eqv : D → S → S → Prop` with `∀ u, Equivalence (eqv u)`, output consistency (eqv u s t → obs u s = obs u t), step consistency (eqv u s t → eqv u (step s a) (step t a)) and local respect (¬ ifr (dom a) u → eqv u s (step s a)), NI s0 holds for every s0. Then instantiate it with the two-domain machine over disjoint_page_tables_isolate's instructions: actions are `(d, i) : Dom × Instr`, executed through pt d; obs d s := fun v => s (pt d v); and ifr := Eq. The result is NI for that machine whenever `∀ v w, pt .A v ≠ pt .B w`.
- **Constructs:** list induction generalizing two states, Equivalence (symm/trans), decidable if-splits in List.filter, instantiating a general theorem with a concrete model, Function.update_of_ne
- **Milestones:**
  1. run_respects: eqv u s t → eqv u (run s as) (run t (purge u as)), by induction on as generalizing s and t
  2. NI follows from run_respects with s = t = s0 (reflexivity) and output consistency
  3. for the page-table machine, take eqv d s t := ∀ v, s (pt d v) = t (pt d v), then prove step consistency, and local respect from disjointness in both directions
- **Notes:** Solution path: induct on as, splitting on `ifr (dom a) u`. If a interferes, use step consistency; otherwise use local respect with symm/trans. The instance needs only Function.update_of_ne, plus the fact that `copy` reads a value that eqv makes equal. Only transitive policies with purge are covered; intransitive ipurge is out of scope. This builds on disjoint_page_tables_isolate.

#### H213 · Preemptible revocation removes exactly the derived capabilities

`preemptible_revocation` · hard · 1.5-2 h

- **Spec:** Frozen definitions, over a Fintype C with DecidableEq: state `{live : Finset C, parent : C → Option C}`; `Closed s := ∀ x ∈ s.live, ∀ p, s.parent x = some p → p ∈ s.live`; `desc s x c := TransGen (fun a b => s.parent a = some b) x c`; and `RevStep c s s'`, which holds when `s'.parent = s.parent` and `s'.live = s.live.erase x` for some live x with `desc s x c` and no live child. Assume Closed s, acyclicity `∀ x, ¬ desc s x x`, and c ∈ s.live. Prove (1) a run to a stuck state exists: `∃ s', ReflTransGen (RevStep c) s s' ∧ ∀ s'', ¬ RevStep c s' s''`. Prove (2) every stuck s' reachable from s satisfies `∀ x, x ∈ s'.live ↔ x ∈ s.live ∧ ¬ desc s x c`, so c stays live and nothing derived from c survives.
- **Constructs:** TransGen, Finite.wellFounded_of_trans_of_irrefl (Std.Irrefl), WellFounded.has_min, strong induction on Finset.card with Finset.card_erase_lt_of_mem, ReflTransGen.head_induction_on, invariant preservation
- **Milestones:**
  1. Closed is preserved by RevStep (deleting a leaf never orphans a live cap)
  2. a live child of a descendant of c is itself a descendant of c
  3. leaf existence: if some live x has desc s x c, then some live y with desc s y c has no live child (well-founded child relation on a finite, acyclic type)
  4. each RevStep decreases live.card, removes only descendants of c, and preserves parent
- **Notes:** This mirrors seL4's preemptible cteRevoke: one leaf is deleted per step, so the kernel can be preempted between steps. Solution path: (1) strong induction on live.card using leaf existence; (2) ReflTransGen induction keeping 'removed ⊆ descendants of c, and parent unchanged', then, at a stuck state, the contrapositive of leaf existence. Acyclicity is a hypothesis; derive's freshness would guarantee it, and the card says so. The capability_rights_only_shrink tree satisfies the hypotheses.

#### H214 · Copy-on-write fork refines eager copying

`cow_fork_refines_eager_copy` · hard · 1-1.5 h

- **Spec:** Abstract memory `AMem := P → Pg → ℤ` over Fintype, DecidableEq P and Pg, with `awrite` and `afork p q` (q's memory := p's). Concrete state `{pt : P → Pg → ℕ, frames : ℕ → ℤ, fresh : ℕ}`. `cfork p q` sets `pt q := pt p` without copying. `cwrite p v x` writes in place when no other (q, w) maps the same frame. Otherwise it copies on write: it writes x into frame `fresh`, remaps (p, v) to it, and bumps fresh. The abstraction is `α c p v := c.frames (c.pt p v)`, with `Inv c := ∀ p v, c.pt p v < c.fresh`. For ops a List of write/fork, prove `Inv c → α (crun c ops) = arun (α c) ops ∧ Inv (crun c ops)`.
- **Constructs:** abstraction function and simulation (refinement), decidable ∃ over a Fintype product, Function.update on two levels, freshness invariant, list induction generalizing the state
- **Milestones:**
  1. write refinement: Inv c → α (cwrite c p v x) = Function.update (α c) p (Function.update (α c p) v x)
  2. fork refinement: α (cfork c p q) = afork (α c) p q
  3. Inv is preserved by cwrite and cfork
  4. run refinement by induction on ops generalizing c
- **Notes:** In the frozen subset, sharing is computed from the page tables. There are no reference counts, frames are never reclaimed, and page-fault timing is not modelled; the card says real kernels keep refcounts. Solution path: in the write lemma, split on shared. If not shared, every other (q, w) maps a different frame. If shared, Inv says no one maps fresh, so the others are unchanged. Trap: the copy must leave (p, v)'s old frame intact for the sharers.

#### H215 · Under fair scheduling the waiter always wakes

`condvar_liveness_under_fairness` · hard · 1.5-2 h

- **Spec:** Take the locked waiter/signaler protocol of sleep_under_lock_no_lost_wakeup, frozen as `next : Th → St → St`, in which a blocked thread's step is a no-op. The trace is `trace sched 0 = init` and `trace sched (n+1) = next (sched n) (trace sched n)`, and fairness is `Fair sched := ∀ t n, ∃ m ≥ n, sched m = t`. Prove `∀ sched, Fair sched → ∃ n, (trace sched n).w = 5`. For the unlocked protocol of lost_wakeup_counterexample, frozen in next-function form, give an explicit fair schedule and prove `∀ n, (trace sched n).w ≠ 3` (the waiter is never done).
- **Constructs:** traces as ℕ → St, fairness as infinitely-often scheduling, ranking function, strong induction on a natural-number variant, reuse of a safety invariant, explicit periodic schedule
- **Milestones:**
  1. safety: every trace state satisfies the lock/pc invariant of sleep_under_lock_no_lost_wakeup
  2. progress: in every invariant state with w ≠ 5, some thread t has next t st ≠ st
  3. ranking: a V : St → ℕ that never increases along next on invariant states and strictly decreases whenever next t st ≠ st
  4. fair descent: from any n with w ≠ 5 there is an m > n with V (trace m) < V (trace n); conclude by strong induction on V
- **Notes:** Solution path: if V stayed constant forever after n, every step would stutter, so the state would be constant. By progress some thread is enabled there, and fairness schedules it, which is a contradiction. A working V is the waiter rank plus 10 × the signaler rank, where the waiter rank depends on flag, since the 1→2→3→1 loop happens at most once. #eval of two alternating schedules reaches w = 5 (probed). Counterexample: the schedule check, setFlag, wake, sleep, then alternating, is fair because stuck threads no-op.

#### H216 · RCU grace periods: no reader touches freed memory

`rcu_grace_period_safety` · hard · 1-1.5 h

- **Spec:** Frozen model. Readers `Fin n`, each idle or `cs (ref : Option ℕ)`. Writer state: `gp` (the published object id), `fresh` (allocation counter), `waitset : ℕ → Finset (Fin n)`, and `retired freed : Finset ℕ`. Init: gp = 0, fresh = 1, all readers idle, everything else empty. Steps: lock (idle → cs none), deref (ref := some gp), unlock (back to idle, and erase self from every waitset), publish (gp := fresh, fresh := fresh + 1, the old gp joins retired, and waitset old := the readers currently in CS), and free o (requires o ∈ retired and waitset o = ∅; moves o from retired to freed). Prove that every reachable state with `reader r = cs (some o)` has `o ∉ freed`. Also prove that for n = 2, a state with one object freed while a reader holds the current gp is reachable (non-vacuity).
- **Constructs:** invention of a multi-clause inductive invariant, freshness (all ids < fresh), Finset.filter over Fin n, Function.update on reader states, ReflTransGen induction over five step cases
- **Milestones:**
  1. state the invariant: a held ref o is gp, or (o ∈ retired ∧ r ∈ waitset o); freed is disjoint from retired ∪ {gp}; gp and every element of retired and freed is < fresh
  2. the invariant holds at init and is preserved by lock, deref and unlock
  3. the invariant is preserved by publish (using freshness) and by free
  4. safety follows from the invariant
- **Notes:** The model compiled at the pin (probed). The frozen subset of Linux RCU has synchronize_rcu as a waitset snapshot, no memory ordering, no nested read sections and no call_rcu. This generalizes rcu_one_update_two_readers to n readers and unbounded updates. The draft's optional ghost-field claim was dropped so the spec is fully frozen. Solution path: the milestone-1 invariant, then a case split per step; the publish case uses freshness to rule out id reuse.

#### H217 · Transitive priority inheritance: the CPU always serves an urgent thread

`transitive_priority_inheritance` · hard · 1-1.5 h

- **Spec:** Frozen definitions, over threads `T` (Fintype, DecidableEq) and locks L: `base : T → ℕ`, `waitsOn : T → Option L`, `holder : L → Option T`; `blockedBy t u := ∃ l, waitsOn t = some l ∧ holder l = some u`; `eff t := (univ.filter (fun w => w = t ∨ TransGen blockedBy w t)).sup base`; and `Scheduled s := waitsOn s = none ∧ ∀ t, waitsOn t = none → eff t ≤ eff s`. Assume well-formedness (`waitsOn t = some l → ∃ u, holder l = some u ∧ u ≠ t`) and acyclicity (`∀ t, ¬ TransGen blockedBy t t`). Prove that a scheduled thread always exists. Prove that for every h with `waitsOn h ≠ none` and every scheduled s: `base h ≤ eff s ∧ ∃ w, (w = s ∨ TransGen blockedBy w s) ∧ base h ≤ base w`. Also give a concrete 3-thread, 2-lock instance satisfying both assumptions in which, with eff replaced by base, the scheduled thread s has base s < base h for a blocked h.
- **Constructs:** Finset.sup over a filtered univ (classical), Finset.le_sup, Finset.exists_mem_eq_sup, well-founded induction from Finite.wellFounded_of_trans_of_irrefl, TransGen.tail and TransGen.trans
- **Milestones:**
  1. chain end: every blocked h has some r with waitsOn r = none ∧ TransGen blockedBy h r
  2. dependents raise priority: TransGen blockedBy w t → base w ≤ eff t
  3. eff is attained: ∃ w, (w = t ∨ TransGen blockedBy w t) ∧ eff t = base w
  4. combine: base h ≤ eff r ≤ eff s, then apply milestone 3 at s
- **Notes:** This is the general version of priority_inheritance_three_threads, with any number of threads and locks and nested blocking chains. It is a state property only; blocking-time bounds belong to topic 20. Solution path: milestone 1 by well-founded induction on the flipped TransGen (transitive, irreflexive by acyclicity, finite). The learner builds the IsTrans and Std.Irrefl instances. Scheduled existence takes exists_max_image over the nonempty set of non-waiting threads, which is nonempty by milestone 1. eff compiled at the pin under `open Classical` (probed). The 3-thread witness also shows the hypotheses are satisfiable.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Function.update frame lemmas (argument order) | yes | Re-checked: `@Function.update_of_ne : ∀ {α β} [DecidableEq α] {a a' : α}, a ≠ a' → ∀ (v : β a') (f), Function.update f a' v a = f a`, so the inequality argument comes first. The draft also checked update_self, update_apply, update_idem and update_comm, and proved `store m .B a v .A = m .A` by `exact Function.update_of_ne (by decide) _ _`. |
| Option.bind lemmas for translation | yes | Re-checked: `@Option.bind_eq_some_iff : x.bind f = some b ↔ ∃ a, x = some a ∧ f a = some b`. `simp [walk2, Option.bind_eq_some_iff]` closes the plain two-stage iff, so it is easy-tier (E2). |
| Tier honesty: two-stage translation with permissions (draft medium) | **no** | Re-probed in r1.lean. Part (1), the permission iff: `simp [walk2, Option.bind_eq_some_iff]; aesop` CLOSES it. Part (3), the guest remap lemma: `grind [walk2]` CLOSES it, and so does `funext x; by_cases h : x = va <;> simp [walk2, h]`. Only part (2), the host frame lemma, resisted `funext; simp; grind`, and that part is a one-case-split proof. The medium is too thin and was dropped (its content is covered by E2 and the two-level walk). |
| Tier honesty: two-level page table walk | yes | Re-probed: on `walk (map t va f) = Function.update (walk t) va (some f)` and on the unmap version, `grind [walk, map, hi, lo]` failed and `funext x; simp [walk, map, hi, lo]; aesop` failed ('made no progress'). The hi/lo injectivity step needs a manual `Fin.ext; omega`. |
| Relation.ReflTransGen API | yes | #check of @Relation.ReflTransGen.head_induction_on, .head, .tail, .single, .trans and .refl all ok. The seqlock counterexample was built in term mode as a chain `ReflTransGen.head (BStep.c _ rfl) <\| ... ReflTransGen.refl` (r4.lean, re-probed). |
| Relation.TransGen API | yes | Re-checked: `@Relation.TransGen.head_induction_on` has the expected motive form. The draft also checked .trans_induction_on, .tail, .single, .trans, .head, .lift and Relation.transGen_iff. |
| Well-foundedness from finiteness plus acyclicity | yes | Re-checked: `@Finite.wellFounded_of_trans_of_irrefl : ∀ {α} [Finite α] (r) [IsTrans α r] [Std.Irrefl r], WellFounded r`. The class is `Std.Irrefl`, not `IsIrrefl`, and learners build the IsTrans and Std.Irrefl instances for flipped TransGen by hand. `@WellFounded.has_min : WellFounded r → ∀ s : Set α, s.Nonempty → ∃ a ∈ s, ∀ x ∈ s, ¬ r x a` ok. |
| Finset.sup for effective priority | yes | Re-checked: `@Finset.exists_mem_eq_sup : [LinearOrder α] [OrderBot α] (s : Finset ι) → s.Nonempty → ∀ f, ∃ i ∈ s, s.sup f = f i`. The draft compiled `noncomputable def eff := (Finset.univ.filter (fun w => w = t ∨ TransGen (blockedBy waitsOn holder) w t)).sup base` under `open Classical`. |
| Finset operations (rights, live sets, termination measure) | yes | Re-checked `@Finset.card_erase_lt_of_mem : a ∈ s → (s.erase a).card < s.card`. The draft checked Finset.Subset.trans, inter_subset_left, mem_filter, filter_subset, card_lt_card, filter_ssubset, erase_ssubset, exists_max_image and exists_min_image. |
| List lemmas for LRU stack simulation | yes | Re-checked `@List.take_subset_take_left : (l) {i j} → i ≤ j → take i l ⊆ take j l`, `@List.mem_of_mem_take` and `@List.take_add_one : take (i+1) l = take i l ++ l[i]?.toList`. The draft checked erase_cons_head, erase_of_not_mem, Nodup.erase, mem_erase_of_ne, Nodup.mem_erase_iff, take_take and take_of_length_le. |
| Deprecated or unknown List names | **no** | Re-confirmed: `List.take_succ` warns 'deprecated: Use List.take_add_one', and `#check @List.mem_take` gives 'Unknown constant'. `List.IsChain` exists (#check ok). Cards must name only take_add_one, mem_of_mem_take and IsChain. |
| Even / parity | **no** | Re-probed. With only the four small imports, `#check @Even` gives 'Unknown identifier `Even`', so the draft's 'Even ok' is wrong for its own import set. With `import Mathlib.Algebra.Group.Nat.Even`, `@Even : {α} → [Add α] → α → Prop` is ok. `Nat.Even` does not exist. The seqlock medium writes parity as `% 2 = 0` instead. |
| LRU stack property, sanity by #eval | yes | In r2.lean, an exhaustive #eval over all reference strings of length ≤ 7 on 4 pages, k ≤ 4, gave `faults (k+1) [] rs ≤ faults k [] rs` = true. The take-erase milestone `(r :: (s.take k).erase r).take k = (r :: s.erase r).take k` = true for all s of length ≤ 6, k ≤ 4, r < 4. So the hard theorem and its first milestone are true as stated. |
| decide for the FIFO Belady anomaly | yes | Draft probe: `faults 3 [1,2,3,4,1,2,5,1,2,3,4,5] = 9 ∧ faults 4 [...] = 10 := by decide` compiles (FIFO as a List queue). |
| Seqlock model and counterexample trace | yes | r4.lean: an inductive `BStep` with 8 single-line `{s with ...}` constructors compiles. The torn-read trace wBegin, wX, rS1, rX, rY, rOk (buggy accept without the parity check) is accepted as a term, leaving `¬ a + 1 = a` for omega. `grind` FAILS on `∃ t, ReflTransGen BStep (init a) t ∧ t.rpc = 4 ∧ t.rx ≠ t.ry`. |
| 4-bit address split: Fin 16 and BitVec 4 | yes | Draft probe: `(a b : Fin 16) (h1 : a.val / 4 = b.val / 4) (h2 : a.val % 4 = b.val % 4) : a = b := by ext; omega` compiles. bv_decide is not used, because it relies on Lean.ofReduceBool, which the axiom gate rejects. |
| interval_cases on a crash point (journaling) | yes | Draft probe with `import Mathlib.Tactic.IntervalCases`: `by_cases hk : k ≤ 6; interval_cases k <;> simp_all [...]`, plus `List.take_of_length_le` for k > 6, proves two-block atomicity. The same statement with `let` failed. |
| Decidable sharing check for COW over Fintype | yes | Draft probe: `def shared (pt : P → G → ℕ) (p v) : Bool := decide (∃ q w, (q, w) ≠ (p, v) ∧ pt q w = pt p v)` compiles with [Fintype P] [Fintype G] [DecidableEq P] [DecidableEq G]. |
| RCU state machine with Fin n readers | yes | Draft probe: a structure with reader : Fin n → RS, gp fresh : ℕ, waitset : ℕ → Finset (Fin n) and retired freed : Finset ℕ compiles, with `Finset.univ.filter (fun r => s.reader r ≠ .idle)` in publish. |
| Liveness model: deterministic next, schedule, trace | yes | Draft probe: `next : Th → St → St`, `trace sched : ℕ → St` and `Fair` compile. #eval of the alternating schedules reaches waiter pc 5, so the locked protocol is not vacuously stuck. |
| Tier honesty: counterexample traces and reachable invariants resist automation | yes | Draft: on the lost-wakeup existence goal, aesop, grind, simp_all and exact? all fail. On the sleep-under-lock reachable invariant, grind and aesop fail. On journaling atomicity, grind fails. Re-probe: grind fails on the seqlock existence goal. |
| Tier honesty: one-step capability invariant IS closed by grind | yes | Draft: `cases h <;> grind [Inv]` closes one-step preservation, so the capability medium's spec is the reachable-state ancestor-chain statement (TransGen), not the one-step lemma. |
| Minimal imports | yes | Re-probed: the four imports Mathlib.Logic.Relation, Mathlib.Data.Fintype.Card, Mathlib.Data.Finset.Lattice.Fold and Mathlib.Order.WellFoundedSet elaborate every name above except `Even`. Each probe ran in about 2 s. |

**Open questions for the topic pilot:**

- journaled_two_block_update might overlap a storage, database or distributed-systems topic whose catalog I could not see. Keep it here as the single crash-consistency problem, or move it?
- Priority inheritance stays qualitative here, and every blocking-time bound goes to topic 20. Please confirm topic 20's author does not also plan a PI state-machine problem.
- Fairness is frozen as 'each thread is scheduled infinitely often, and blocked threads no-op'. A thread may then be scheduled only at moments when it is blocked, so this is weaker than strong fairness. The liveness proof still works because of the stutter argument (a constant state keeps its enabled thread enabled). Should this become the shared liveness convention across the concurrency topics?
- Imports: should the topic standardize on the four small Mathlib modules (plus IntervalCases for journaling), or use `import Mathlib` for simpler cards? Note that `Even` needs Mathlib.Algebra.Group.Nat.Even if any card ever wants it.
- The full tier-honesty sweep must be run on every final spec by the authoring agent. Riskiest remaining entries: tlb_shootdown_coherence (its invariant is the property itself), lock_ordering_prevents_deadlock (short TransGen argument), and priority_inheritance_three_threads (re-sweep after the arriveM reshape).
- Still left out to avoid padding: the Banker's algorithm (safe state implies no deadlock), Peterson's mutual exclusion (it may belong to a concurrency topic), intransitive noninterference (ipurge), and the nested-paging 2D walk (guest page-table pointers translated through the host). The 2D walk would be the natural replacement for the dropped two-stage medium if the topic should keep a medium on two-stage translation.

<details><summary>Reviewer's changes to the draft</summary>

- Dropped the medium two_stage_translation_composes. Re-probing showed `simp [walk2, Option.bind_eq_some_iff]; aesop` closes its permission iff and `grind [walk2]` closes its guest-remap lemma. Only the host frame lemma resisted automation, and that is a single case split. E2 two_stage_lookup_bind now carries the brief's 'composition of maps' item at its honest tier.
- Added the medium seqlock_reader_consistency (Linux seqlock: an optimistic reader with sequence parity validation, plus a torn-read counterexample for the buggy reader). It replaces the dropped medium with a mechanism no other entry teaches. Its model and counterexample trace compile, and grind fails on the counterexample (probed r4.lean).
- Fixed a vacuity bug in priority_inheritance_three_threads. With M runnable from init and pM > pL, L never acquires before H arrives, so 'H blocked' is unreachable: the PI claim was vacuous and the base-policy counterexample was false. M now has an `arriveM` environment step. The spec also requires a reachable H-blocked state under PI and states the base-policy hang as stuck-forever (`∀ u, ReflTransGen StepBase s u → u = s`) instead of `nextBase s = s`.
- rcu_grace_period_safety: removed the unfrozen optional ghost-field claim ('or drop this part'), because specs must be frozen. Added a non-vacuity clause for n = 2 and pinned init, plus free moving o from retired to freed.
- unwinding_noninterference: froze `run` as foldl, `purge` as filter, the `Equivalence (eqv u)` hypothesis, and the instance's policy (ifr := Eq, with disjointness in both directions), so the instance is fully specified.
- preemptible_revocation: RevStep now explicitly keeps `parent` and erases exactly one live leaf descendant. desc is defined relative to the state, so the ↔ in part (2) is well-defined. Added the milestone 'a live child of a descendant is a descendant'.
- sleep_under_lock_no_lost_wakeup: pinned that waiter pc 3 returns to pc 1 after reacquiring, and added a reachability clause so the invariant is not vacuous. condvar_liveness_under_fairness: its counterexample now states `∀ n, (trace sched n).w ≠ 3` using the unlocked protocol's done pc.
- transitive_priority_inheritance: added existence of a scheduled thread (otherwise the main claim could be vacuous) and required the 3-thread counterexample to satisfy well-formedness and acyclicity.
- Two features_checked entries were wrong for the draft's own import set. `Even` is unknown with the four small imports and needs Mathlib.Algebra.Group.Nat.Even, so modeling rules now say to write parity with `% 2 = 0`. The two-stage tier-honesty entry was marked failed, since those statements are automation-closable. Re-verified Finite.wellFounded_of_trans_of_irrefl (class Std.Irrefl), Finset.exists_mem_eq_sup, List.take_subset_take_left, Option.bind_eq_some_iff, Function.update_of_ne argument order, card_erase_lt_of_mem, WellFounded.has_min, the deprecation of List.take_succ and the absence of List.mem_take.
- Added evidence for the hard LRU problem: an exhaustive #eval confirmed the theorem and the take-erase milestone on small cases. Re-probed two_level_page_table_walk: grind and simp+aesop both fail, so its medium tier stands.
- Changed tlb_shootdown_coherence to name its counterexample witness and to drop its cross-reference to the removed two-stage medium. Changed lock_ordering_prevents_deadlock to require the AB-BA state to satisfy consistency, and moved its time to 10-15 min. Ordered the mediums by teaching dependency: lost wakeup, then sleep under the lock, then seqlock, then RCU.
- Duplicate check: nothing in lean/INDEX.md (topics 01-10) covers locks, paging, capabilities, RCU, journaling, caching or noninterference. The closest is H017 interval scheduling, which is unrelated. Within the topic, the three protocol problems (counterexample, invariant, liveness) and the two RCU problems (fixed instance, general case) each teach a distinct technique. Final count: 3 easy, 11 medium, 7 hard.

</details>
