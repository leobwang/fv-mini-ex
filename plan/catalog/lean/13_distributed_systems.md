# Lean 13 · Distributed systems

Catalog section for `lean/medium|hard/13_distributed_systems/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions (lean 13_distributed_systems)**, from the pilot E135–E138 and M215. Learner run on M215: solved, no hints, first `./check` passed (weak evidence of difficulty). Items marked † were re-probed at the pin while writing this block.

- **Files.** Four per folder: `problem.lean`, `solution.lean`, `guide.lean`, `cheatsheet.md`. Easies go in `lean/easy/`, the rest in `lean/<tier>/13_distributed_systems/<ID>_<slug>/`. `import Mathlib` comes right after the header comment, then `namespace <ID>` (guide: `<ID>Guide`). Tags start with `distributed` and end with `mathlib`, followed by `[Rnn]` if shared. Folders are standalone: copy spec blocks, never import another problem.
- **Quorums (E135, M215).** `def IsMajority {n : ℕ} (Q : Finset (Fin n)) : Prop := n < 2 * Q.card`, never `n / 2`. `IsReadQuorum R Q := R ≤ Q.card` and `IsWriteQuorum W Q := W ≤ Q.card`. H133/H134 copy `IsMajority` verbatim and re-prove the intersection as a milestone.
- **Event model (E136).** M216, M217 and H131 copy the first SPEC block verbatim: `abbrev Ev (n : ℕ) := Fin n × ℕ`; `structure Exec (n : ℕ)` with `src time time_local time_msg`; `inductive Step {n : ℕ} (X : Exec n) : Ev n → Ev n → Prop` with `loc (p) (k)` and `msg (e f) (h : X.src f = some e)`; `def HB X := Relation.TransGen (Step X)`. A concrete execution is named `X₁`, and its `time_local`/`time_msg` are proved inside the spec (`by simp`, `by grind`).
- **CRDTs (E137).** `abbrev GCounter (n : ℕ) := Fin n → ℕ`, `merge a b := a ⊔ b`, `value c := ∑ i, c i`. Merge is always `⊔` or `∪`.
- **State machines (E138).** `structure St`; `def Init (s : St) : Prop`; `inductive Next (s : St) : St → Prop`, with the old state as a **parameter**, one constructor per action, a guard named `h`, the new state as a structure literal, and per-process fields set by `Function.update`; `def Reachable (s : St) : Prop := ∃ s₀, Init s₀ ∧ Relation.ReflTransGen Next s₀ s`. This refines the catalog's `Next : St → St → Prop`. Theorems take `(s : St) (hs : Reachable s)`. Never name a field `rec`.
- **Invariant: conflict to settle before M219–M221.** BUILD_SPEC §3.7 says a medium freezes `Inv` in the spec; this file says the learner invents it from medium up. Suggested default: follow the catalog entries, which were reshaped so that finding `Inv` is the lesson. Declare `def Inv … := sorry` outside the SPEC as a `MILESTONE`; the SKELETON names the roles of its conjuncts, never their formulas. Only E138 gives `Inv`.
- **Channels, crashes, time.** The pilot has no channel or crash model: E138 is one atomic step per action. The first problem that needs one uses exactly one model from the Modeling rules (FIFO `List Msg`; lossy FIFO; or a `Finset` of all packets ever sent) and names it in the GOAL and in a spec comment. Crash-stop means "takes no more steps", with no crash action. An atomic read that replaces a message round gets a one-line justification. The topic has no leakage model.
- **Spec text.** The GOAL defines every domain word and symbol in place and says why the fact matters to a protocol. Each spec definition has a one- or two-line comment. Theorem statements end in `:=` inside the SPEC, with the hole after `-- END SPEC`.
- **SKELETONs.** One per theorem, `/- SKELETON · <name>`, with numbered steps in plain words and right-aligned refs (`R4 → R5`). For one goal, write a bare `⊢ …` line under the step. For several goals or cases, write `Checkpoint:` and name each case. Quote states exactly as Lean prints them (`b✝`, `if i = k then …`). State any `have` the learner must introduce in full, as M215 does with `hcard`. A second theorem says "no induction here: use the theorem above".
- **HINTS.** After `end <ID>`: H1 the idea, H2 lemma names with R-refs, H3 near-code.
- **Guide toys (never the exercise's objects).** Quorums: `Big S := 5 < S.card` on `Finset (Fin 10)`. Happens-before: `Roads`/`Move` (`drive`, `sail`)/`Reach`/`R₀`. CRDT: `cheapest p q := p ⊓ q` and `bill` over ℤ. Protocols: `Tanks`/`Start`/`Pump` (`fill`, `raise`)/`CanReach`/`Safe` on `Fin 4`. Reuse them for the same strand; add a new toy for channels or traces. The cheatsheet says which toy constructor matches which exercise constructor.
- **Invariant proof.** `obtain ⟨s₀, h₀, hr⟩ := hs`; `induction hr with | refl | tail _ hstep ih`; `cases hstep with | grant k h …`; then per action `intro i; have hi := ih i; simp only [Function.update_apply]; grind`. Induct on `hr`, not `hs`, and keep other hypotheses about `s` out of the context, or `ih` is weakened.
- **What automation closes in E138†.** After `cases hstep`, `grind [Inv, Function.update_apply]` closes both actions with no `intro` or `ih i`. Without the `cases`, `grind [Inv, Next, …]` fails. `grind [lock_server_inv, Inv]` fails on mutual exclusion. So preservation is cheap once `Inv` is known: medium difficulty must come from finding `Inv` or from the safety step.
- **Quorum facts.** `apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ _) (Finset.subset_univ _)`, then `rw [Finset.card_univ, Fintype.card_fin]`, then `omega` (after unfolding the quorum hypotheses). `grind` with the definitions fails on both M215 theorems, and `aesop` fails on the tightness one†. `omega` reads `min`/`max` but not folded definitions. After `Finset.card_compl`, use `Fintype.card_fin` directly.
- **Finset witnesses.** Write `Finset.univ.filter (fun i : Fin n => i.val < m)`. Set-builder braces fail in `refine`, although the infoview prints `{i | ↑i < m}`.
- **HB facts.** Build chains with `apply Relation.TransGen.head (b := m)`, `.single`, `exact Step.loc p k`, and `apply Step.msg; simp [X₁]`. `induction h with | single hs | tail _ hs ih` works on a folded `HB X e f`†. With concrete endpoints it fails: "Index in target's type is not a variable"†; generalize the endpoints or prove a general lemma first. `grind [HB]` does not do the induction†.
- **Constructor patterns†.** `Next` patterns omit the parameter `s` (`| grant k h`). `Step`'s `e f` are indices, so write `| msg _ _ h`; `| msg h` leaves the premise unnamed as `h✝`.
- **CRDT facts.** `unfold merge; rw [Pi.sup_apply]` evaluates one slot (`rfl` also closes `merge_apply`†). Compare sums with `Finset.sum_le_sum` and `intro i hi`, or `gcongr with i`. `rw` cannot rewrite under `∑`: fix the slot first. `grind [value, merge]` fails on the sum inequality†.
- **Learner feedback to act on.** (a) When an error is followed by a long suggestion list (about 70 unrelated `.val` names in M215), tell the reader to ignore it. (b) A trap lists **all** goals a wrong step leaves: bare `apply` on the overlap lemma also leaves the size goal and `s : Finset (Fin n)`. (c) If the proof needs a `have h : … := by` block, show one in a W-example.
- **Cheatsheet.** Use "no goals" for a closed cell (E138's "closed" is the outlier). Run every trap and quote its real error text. The final table gives shapes, not a line-by-line transcript of the solution; E138's table is close to one, so do not copy that style in mediums or hards.
- **Not covered by the pilot:** traces and fairness (M223, M224, H136), linearizability (M222, H135), FIFO channels (H132), hashing (M225). The first problem in each strand fixes its names from the Modeling rules, and later ones copy them verbatim.


**Scope:** Topic 13 covers distributed systems as Lean state machines, event structures and traces. It includes quorum systems, logical clocks and happens-before, consistent cuts and the Chandy-Lamport snapshot, state-based CRDTs (G-counter, PN-counter, OR-set) and their convergence, two-phase commit and Paxos safety, reliable delivery over unreliable channels (unbounded sequence numbers, the alternating bit protocol), linearizability of a register, and liveness over infinite traces under explicit fairness. It is not program semantics: topic 03 owns small-step, Hoare logic and IMP, and here a transition relation is only a protocol model. It is not probability: there are no randomized protocols, so no topic 06 machinery. Liveness is proved only in the trace problems here (token ring, gossip, starvation freedom) and in topics 14 and 20.

**Libraries and features:** Mathlib (`import Mathlib`, tag `mathlib`). Parts used: Finset (card, filter, inter, compl, sup, univ) for quorums and CRDT states. Order lattices (SemilatticeSup, OrderBot, the Pi lattice, Pi.lt_def / Pi.le_def). Relation.TransGen and Relation.ReflTransGen for happens-before and reachability. List (Perm, permutations, Pairwise, replicate, append, range, map, finRange, filterMap) for channels, histories and logs. Function.update for per-process state. Nat.find, Nat.strong_induction_on, Nat.le_induction, Fin arithmetic (`open Fin.NatCast` for ℕ→Fin casts) and the `choose` tactic for trace liveness. No physlib.

**Modeling rules** (every problem in this topic states these):

- Processes, replicas and acceptors are `Fin n`. Medium problems fix a small instance where size matters: `Fin 3` replicas and participants, and a 3-node token ring. General `n` appears only in the easy quorum fact, the CRDT lattice facts, the clock/cut event model and hard problems. Every spec states `n`, and adds `[NeZero n]` when the ring needs `+ 1` on `Fin n`.
- Time is a natural number: a step index of a trace `σ : ℕ → St`, a step-counter field in the state, or the abstract `time` field of the event model. There are no reals, floats or clocks with drift. Counter values are stated over ℕ or ℤ (the PN-counter value is ℤ).
- Shared event model, frozen identically in every file that uses it (E-hb, M-Lamport, M-cuts, H-vector-clocks; copied verbatim so folders stay standalone). `abbrev Ev n := Fin n × ℕ` (process, local index; every process has infinitely many events). `structure Exec n` has `src : Ev n → Option (Ev n)` (the send event that a receive matches; none = local or send event), `time : Ev n → ℕ`, `time_local : ∀ p k, time (p,k) < time (p,k+1)` and `time_msg : ∀ e f, src f = some e → time e < time f` (the acyclicity witness). `inductive Step X` has two constructors: `loc p k : Step X (p,k) (p,k+1)` and `msg e f (h : X.src f = some e) : Step X e f`. The `msg` hypothesis must be NAMED, otherwise `cases` binds it anonymously. `HB X := Relation.TransGen (Step X)`. Clocks are functions given as hypotheses that satisfy their update rule (`IsLamport`, `IsVC`). They are not computed by recursion.
- Protocols are state machines: a `structure St`, an `Init : St → Prop`, and an `inductive Next : St → St → Prop` with one constructor per action and a named hypothesis for every guard. `Reachable s := ∃ s₀, Init s₀ ∧ Relation.ReflTransGen Next s₀ s`. Safety means a property holds in every reachable state. From medium up, the learner invents the inductive invariant and the spec never states it. The only exception is the easy warm-up E-lock-server, whose spec gives `Inv`.
- Liveness is stated over traces `σ : ℕ → St` (or `ℕ → Fin n` for a bare token). The step condition is `∀ t, Next (σ t) (σ (t+1)) ∨ σ (t+1) = σ t` (stuttering allowed). Fairness is an explicit hypothesis written out with ∀/∃ over ℕ, for example `∀ t, ∃ t' ≥ t, …`. Weak fairness of action A is `∀ t, (∀ t' ≥ t, Enabled A (σ t')) → ∃ t' ≥ t, A (σ t') (σ (t'+1))`. There is no temporal-logic library and no LTL notation beyond local `def`s.
- Each problem freezes one explicit channel model. (a) Reliable FIFO: a `List Msg`, append at the tail, receive the head. (b) Lossy FIFO: as (a), plus `drop` of any element, `xs ++ m :: ys ↦ xs ++ ys`, with no duplication or reordering. (c) Lossy, duplicating and reordering: a `Finset` of every packet ever sent, never removed, where delivery picks any member any number of times. Shared-memory abstractions of message rounds (Paxos 1b replies, 2PC votes) are atomic reads of the other processes' current state, and the card justifies each one in one line.
- Crash model: crash-stop only, and only where stated. A crashed process takes no further steps, which the nondeterministic `Next` already allows, so the safety theorems cover crashes. 2PC: the coordinator never crashes, and its spontaneous `abort` models a timeout. There are no Byzantine faults and no process recovery anywhere.
- Quorums are `Finset (Fin n)`. A majority quorum satisfies `n < 2 * Q.card`. Read/write quorums satisfy `R ≤ Q.card` and `W ≤ Q.card`. Ballots and tags are ℕ. Protocol values are a type parameter `V` (ℕ in histories).
- CRDT states are lattice elements. The G-counter is `Fin n → ℕ` with `⊔` = pointwise max. A PN-counter replica is a structure with two separate `Fin n → ℕ` fields `P`, `N`, not a Prod, because Mathlib has no `Finset.sup` lemma for Prod components. An OR-set is two `Finset (α × ℕ)`: tagged adds and tombstones. Merge is `⊔` or union. Convergence is stated as equality of states.
- Linearizability (one register): `Rec := {id : ℕ, op : Op, inv : ℕ, res : …}` with `Op := wr v | rd v`. A history is a `List Rec` with distinct ids. `legal : ℕ → List Rec → Bool` replays the sequential register from initial value 0. It is Bool, because a Prop version with a hand-written Decidable instance failed. `Linearizable h := ∃ σ, σ.Perm h ∧ σ.Pairwise (fun a b => ¬ precedes b a) ∧ legal 0 σ = true`. In the medium, `res : ℕ` and `precedes a b := a.res < b.inv`. In the hard, `res : Option ℕ` and `precedes a b := ∃ t, a.res = some t ∧ t < b.inv`, so a pending operation is `none`.
- Naming and instance traps: never name a structure field `rec`, because it clashes with the generated recursor `St.rec` (use `recd`). Do not name a structure after its enclosing namespace (`PN.PN` triggers the dupNamespace linter). Use `open Fin.NatCast` whenever a spec or proof casts ℕ into `Fin n`. `<` and `≤` on `Fin k → ℕ` have no Decidable instance, so concrete clock comparisons go through `Pi.lt_def` / `Pi.le_def`.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E135 | Majority quorums intersect | easy | 2-3 min |  |
| E136 | Happens-before through a message | easy | 2-3 min |  |
| E137 | G-counter merge keeps every increment | easy | 2-3 min |  |
| E138 | A lock server: an inductive invariant over reachable states | easy | 3 min |  |
| M215 | Read/write quorums: R + W > N, and it is tight | medium | 10-15 min |  |
| M216 | Lamport clocks: the clock condition and its failed converse | medium | 15-20 min |  |
| M217 | Consistent cuts form a lattice | medium | 15 min |  |
| M218 | State-based CRDTs: any merge pattern converges | medium | 10-15 min |  |
| M219 | PN-counter: the full merge is exact, a single replica is not | medium | 15-20 min |  |
| M220 | OR-set: fresh tags make a concurrent add win | medium | 15 min |  |
| M221 | Two-phase commit is atomic | medium | 15-20 min |  |
| M222 | A regular register history that is not linearizable | medium | 15-20 min |  |
| M223 | Fair token ring: every node gets the token infinitely often | medium | 20 min |  |
| M224 | Fair gossip makes CRDT replicas converge | medium | 15-20 min |  |
| M225 | Consistent hashing: a join moves keys only to the new node | medium | 15-20 min |  |
| H131 | Vector clocks characterize happens-before | hard | 1.5-2 h |  |
| H132 | Chandy-Lamport snapshots are consistent | hard | 1.5-2 h |  |
| H133 | Paxos voting: chosen values agree | hard | 1-1.5 h |  |
| H134 | Paxos: the phase-1 max-vote rule proposes safe values | hard | 1.5-2 h |  |
| H135 | A single-server register is linearizable | hard | 1.5-2 h |  |
| H136 | Token-ring mutual exclusion is starvation-free | hard | 1.5-2 h |  |

#### E135 · Majority quorums intersect

`majority_quorums_intersect` · easy · 2-3 min

- **Spec:** Define `IsMajority (Q : Finset (Fin n)) : Prop := n < 2 * Q.card`. For arbitrary `n`, prove `IsMajority Q₁ → IsMajority Q₂ → (Q₁ ∩ Q₂).Nonempty`. Every majority-quorum protocol (Paxos, ABD) rests on this fact.
- **Constructs:** Finset (Fin n) as a quorum, Finset.card, Finset.inter_nonempty_of_card_lt_card_add_card, Finset.subset_univ, Fintype.card_fin, omega
- **Notes:** The statement must be for general n: for Fin 3, `decide` closes it (draft probe). The 3-line proof was re-verified. The cheatsheet introduces the topic's quorum vocabulary.

#### E136 · Happens-before through a message

`happens_before_through_a_message` · easy · 2-3 min

- **Spec:** Introduce the frozen event model (`Ev`, `Exec`, `Step` with its named `msg` hypothesis, `HB := Relation.TransGen (Step X)`). The spec gives a concrete `X₁ : Exec 2` with `src e := if e = (1,1) then some (0,0) else none` and `time e := e.2`, and the spec itself proves `time_local` and `time_msg`. Prove `HB X₁ (0,0) (1,2)` (a send on process 0, its receive on process 1, then a local step) and `HB X₁ (0,0) (0,2)`.
- **Constructs:** Relation.TransGen (single, head), constructors of an inductive step relation, the frozen Exec structure
- **Notes:** Warm-up for M-Lamport, M-cuts and H-vector-clocks, which copy the same model verbatim. Re-verified: the term `TransGen.head (Step.msg _ _ (by simp [X₁])) (TransGen.single (Step.loc 1 1))` works and `try?` fails.

#### E137 · G-counter merge keeps every increment

`gcounter_merge_keeps_increments` · easy · 2-3 min

- **Spec:** Let `GCounter n := Fin n → ℕ`, `merge a b := a ⊔ b` (Pi lattice) and `value c := ∑ i, c i`. Prove `merge a b i = max (a i) (b i)` and `value a ≤ value (merge a b)`: merging never loses an increment that a replica already saw.
- **Constructs:** Pi lattice ⊔, Pi.sup_apply, le_sup_left, Finset.sum_le_sum
- **Notes:** Introduces the CRDT-as-lattice view used by M-merge-trees, M-PN-counter and M-gossip. `gcongr` may shortcut the sum step, which is fine for an easy.

#### E138 · A lock server: an inductive invariant over reachable states

`lock_server_mutual_exclusion` · easy · 3 min

- **Spec:** State `St := {holder : Option (Fin 3), inCS : Fin 3 → Bool}`. Actions: `grant i` when `holder = none` (sets `holder := some i` and `inCS i := true`), and `release i` when `holder = some i` (sets `holder := none` and `inCS i := false`). `Init`: no holder and nobody in the critical section. `Reachable` is the frozen ReflTransGen definition. The spec GIVES `Inv s := ∀ i, s.inCS i = true ↔ s.holder = some i`. Prove `Reachable s → Inv s` and mutual exclusion: `Reachable s → s.inCS i = true → s.inCS j = true → i = j`.
- **Constructs:** Reachable via Relation.ReflTransGen, induction on reachability, cases on Next, Function.update_apply
- **Notes:** NEW, replacing the draft's trace-logic easy. This warm-up introduces the Init/Next/Reachable pattern that about nine later problems use (2PC, OR-set, PN, exactly-once, ABP, both Paxos, Chandy-Lamport, server). It is the only spec that gives the invariant. Verified: `try?` fails on mutex, and `induction hr` + `cases hstep <;> intro i <;> simp_all [Function.update_apply, Inv] <;> grind` proves Inv. Card trap: write `| grant k h` (constructor parameters are not re-bound), and clear the hypotheses about s before inducting.

#### M215 · Read/write quorums: R + W > N, and it is tight

`read_write_quorums_tight` · medium · 10-15 min

- **Spec:** For `n R W : ℕ`, a read quorum is a `Q : Finset (Fin n)` with `R ≤ Q.card`, and a write quorum is one with `W ≤ Q.card`. Prove (1) `n < R + W →` every read quorum meets every write quorum (a read sees the latest write). Prove (2) tightness: `R + W ≤ n → ∃ Qr Qw : Finset (Fin n), R ≤ Qr.card ∧ W ≤ Qw.card ∧ Disjoint Qr Qw`.
- **Constructs:** Finset.inter_nonempty_of_card_lt_card_add_card, Finset.univ.filter on Fin.val, Fin.card_filter_val_lt, Finset.card_compl, disjoint_compl_right
- **Notes:** Part (2) carries the medium: build the disjoint pair from the first R indices and their complement. Draft probe compiled the solution path, and grind/aesop fail on (2). Card trap: use `Finset.univ.filter`, not set-builder, inside `refine`.

#### M216 · Lamport clocks: the clock condition and its failed converse

`lamport_clock_condition` · medium · 15-20 min

- **Spec:** In the frozen event model, `prevL L (p,0) = 0`, `prevL L (p,k+1) = L (p,k)` and `IsLamport X L := ∀ e, L e = max (prevL L e) ((X.src e).elim 0 L) + 1`. Prove (1) the clock condition `IsLamport X L → HB X e f → L e < L f`. Prove (2) that the converse fails: `∃ (X : Exec 2) (L : Ev 2 → ℕ) e f, IsLamport X L ∧ L e < L f ∧ ¬ HB X e f ∧ ¬ HB X f e`.
- **Constructs:** TransGen induction, cases on Step, max/omega, a process-preservation invariant to refute HB, building a concrete Exec
- **Notes:** Draft probe proved both parts: a step lemma plus TransGen induction, and the counterexample X0 with no messages and the invariant `HB e f → e.1 = f.1`. grind fails on (1).

#### M217 · Consistent cuts form a lattice

`consistent_cuts_form_a_lattice` · medium · 15 min

- **Spec:** In the frozen event model, a cut is `c : Fin n → ℕ` with `InCut c e := e.2 < c e.1`, and `Consistent X c := ∀ e f, X.src f = some e → InCut c f → InCut c e` (no message received inside the cut was sent outside it). Prove (1) `Consistent X c ↔ ∀ e f, HB X e f → InCut c f → InCut c e` (closure under happens-before). Prove (2) that consistent cuts are closed under pointwise `⊔` and `⊓`.
- **Constructs:** TransGen induction, local-step downward closure via omega, Pi.sup_apply / Pi.inf_apply, lt_max_iff / lt_min_iff
- **Notes:** Tier check re-run: try? fails on both parts. Part (2) closes with unfold + simp only [Pi.sup_apply, …, lt_max_iff, lt_min_iff] + grind, so it is the 3-minute half. Part (1), the induction, carries the medium. Prepares H-Chandy-Lamport without its channel machinery.

#### M218 · State-based CRDTs: any merge pattern converges

`crdt_merge_trees_converge` · medium · 10-15 min

- **Spec:** For any `[SemilatticeSup α]` (a state-based CRDT), model how states reach a replica through relays as a merge tree `inductive MTree α | leaf (x : α) | node (l r : MTree α)`, with `eval` (leaf ↦ x, node ↦ eval l ⊔ eval r) and `leaves` (a list). Prove `(∀ x, x ∈ t₁.leaves ↔ x ∈ t₂.leaves) → t₁.eval = t₂.eval`: replicas that received the same set of states converge to the same state, whatever the order, nesting or duplication (strong eventual consistency).
- **Constructs:** induction on an inductive tree, least-upper-bound characterization (sup_le_iff), le_antisymm
- **Notes:** RESHAPED from the foldl version. `l₁.foldl (·⊔·) ⊥ = l₂.foldl (·⊔·) ⊥` has a 3-line library proof (`List.foldl_eq_foldr` + `List.foldr_sup_eq_sup_toFinset`, verified), which makes it an easy in disguise. The tree version has no such shortcut: try? fails (verified). Solution path compiled: the lemma `t.eval ≤ c ↔ ∀ x ∈ t.leaves, x ≤ c` by induction and simp, then le_antisymm. The card may mention the foldl library lemma as a remark.

#### M219 · PN-counter: the full merge is exact, a single replica is not

`pn_counter_full_merge_is_exact` · medium · 15-20 min

- **Spec:** Three replicas. A replica is `structure PNState where P N : Fin 3 → ℕ` with `value s : ℤ := ∑ j, (s.P j : ℤ) - ∑ j, (s.N j : ℤ)`, and merge is fieldwise ⊔. System state `{r : Fin 3 → PNState, inc dec : Fin 3 → ℕ}`, where inc and dec are ghost per-replica totals. Actions: `inc i` bumps `(r i).P i` and `inc i`; `dec i` bumps `(r i).N i` and `dec i`; `merge i j` sets `r i := merge (r i) (r j)`. Init is all zeros. Prove (1) for reachable s, `value ⟨univ.sup (fun i => (s.r i).P), univ.sup (fun i => (s.r i).N)⟩ = ∑ j, (s.inc j : ℤ) - ∑ j, (s.dec j : ℤ)`. Prove (2) that some reachable s and replica i have `value (s.r i) > ∑ j, (s.inc j : ℤ) - ∑ j, (s.dec j : ℤ)` (a replica that has not seen a decrement over-reports).
- **Constructs:** invented invariant (knowledge bounds and exact own slot), ReflTransGen induction, Finset.sup over replicas, Finset.sup_le / Finset.le_sup, funext, push_cast to ℤ, a concrete two-step execution
- **Notes:** RESHAPED: the draft handed the learner the knowledge-bound and own-slot facts as hypotheses, so the CRDT content was given away. Now they are the invariant to find: `(s.r i).P j ≤ s.inc j`, `(s.r j).P j = s.inc j`, and the same for N. The statement compiles and try? fails (verified). Use two fields, because `Finset.fst_sup` does not exist (verified). Do not name the structure `PN` inside `namespace PN`. Part (2): inc at 0, then dec at 1, look at replica 0.

#### M220 · OR-set: fresh tags make a concurrent add win

`orset_fresh_tags_add_wins` · medium · 15 min

- **Spec:** `ORSet α := {adds rems : Finset (α × ℕ)}` with `lookup x s := ∃ t, (x,t) ∈ s.adds ∧ (x,t) ∉ s.rems`. `add x t` inserts `(x,t)` into adds. `remove x` adds `s.adds.filter (·.1 = x)` to rems (it tombstones the observed tags). `merge` is componentwise union. The system has `rep : Fin 3 → ORSet α` and a global tag counter `clock`. Actions: add at i uses tag `clock` and increments it; remove at i; merge j into i. Init: clock 0 and all replicas empty. Prove that from any reachable s with `i ≠ j`, the sequence add x at i, then remove x at j, then merge j into i yields `lookup x` at replica i (the remove did not see the add, so the add wins).
- **Constructs:** invented freshness invariant over ReflTransGen, Function.update over Fin 3, Finset.mem_union / mem_insert / mem_filter
- **Notes:** RESHAPED: the draft stated the freshness invariant as part (1), which handed it out. Now only add-wins is frozen, and the learner must invent `∀ i p, p ∈ adds ∨ p ∈ rems → p.2 < clock`. Verified: try? fails on the invariant. With it, the induction closes by simp_all [Function.update_apply, add, remove, merge] <;> grind, and add-wins by simp + grind. The bare lemma with freshness as a hypothesis is closed by simp_all (draft probe).

#### M221 · Two-phase commit is atomic

`two_phase_commit_safety` · medium · 15-20 min

- **Spec:** Three participants. State: `vote : Fin 3 → Option Bool`, coordinator decision `coord : Option Bool`, participant decisions `dec : Fin 3 → Option Bool`, all `none` initially. Actions: a participant votes once; the coordinator commits only if all voted yes; the coordinator may abort at any time before deciding (timeout); a participant with `dec = none` copies a decided `coord`; a participant that voted no may abort unilaterally. Prove for reachable states: (1) `dec p = some a → dec q = some b → a = b`; (2) `dec p = some true → ∀ q, vote q = some true`.
- **Constructs:** inductive Next with named guards, ReflTransGen induction, inventing an inductive invariant, Function.update_apply
- **Notes:** Crash model frozen on the card: participants crash-stop (they simply stop acting), the coordinator never crashes, and abort models its timeout. The invariant is: coord = some true → all voted yes; every decision equals coord or is a no-voter's abort; and a no vote rules out coord = some true. Once it is given, `cases h <;> simp_all [Inv, Function.update_apply] <;> grind` closes preservation (draft probe). Finding it is the lesson.

#### M222 · A regular register history that is not linearizable

`regular_but_not_linearizable` · medium · 15-20 min

- **Spec:** With the frozen medium `Rec` (`res : ℕ`), Bool `legal`, `precedes a b := a.res < b.inv` and `Linearizable`, take the new-old inversion history `H = [⟨0, wr 1, 0, 10⟩, ⟨1, rd 1, 1, 2⟩, ⟨2, rd 0, 3, 4⟩]`. Single-writer `Regular h` means: for every `r ∈ h` with `r.op = rd v`, either there is `w ∈ h` with `w.op = wr v`, `¬ precedes r w`, and no write w' with `precedes w w' ∧ precedes w' r`; or `v = 0` and no write precedes r. Prove `¬ Linearizable H ∧ Regular H`.
- **Constructs:** List.Perm, List.mem_permutations, unfolding List.permutations with simp, rcases over the 6 orders, List.Pairwise, Bool-valued sequential spec
- **Notes:** Re-verified: the ¬Linearizable proof via `List.mem_permutations` → `simp [H, List.permutations, List.permutationsAux, List.permutationsAux.rec]` → `rcases` 6 ways → `simp_all [precedes, legal]` compiles, and try? fails. `Regular H` closes by `simp [Regular, H, precedes, isWrite]` (verified), so the medium content is the refutation. The card's H2 should give the permutations unfolding. It teaches the difference between regular and atomic registers.

#### M223 · Fair token ring: every node gets the token infinitely often

`token_ring_fair_liveness` · medium · 20 min

- **Spec:** Three nodes. A trace `σ : ℕ → Fin 3` of token holders moves by `∀ t, σ (t+1) = σ t ∨ σ (t+1) = σ t + 1` (stutter, or pass to the next node). Fairness: `∀ t, ∃ t' ≥ t, σ (t'+1) ≠ σ t'` (the token is never held forever). Prove `∀ p t, ∃ t' ≥ t, σ t' = p`.
- **Constructs:** ∀t ∃t'≥t liveness shape, Nat.find for the first move after t, Nat.find_min, induction showing the holder is constant before it, Fin 3 arithmetic by decide, chaining a leads-to step twice
- **Notes:** This is the topic's first liveness problem. The card introduces the ∀t ∃t'≥t vocabulary that the dropped trace easy used to carry. Draft probe: the key lemma `∀ t, ∃ t' ≥ t, σ t' = σ t + 1` compiled via Nat.find. The general-n version with requests and weak fairness is H-starvation-freedom.

#### M224 · Fair gossip makes CRDT replicas converge

`gossip_eventual_convergence` · medium · 15-20 min

- **Spec:** Replicas `Fin n` hold states in `[SemilatticeSup α] [OrderBot α]`. A trace `σ : ℕ → Fin n → α` and a schedule `sch : ℕ → Fin n × Fin n` satisfy `σ (t+1) = Function.update (σ t) (sch t).2 (σ t (sch t).2 ⊔ σ t (sch t).1)` (replica i pushes its state to j, and no new updates arrive). Fairness: every ordered pair is scheduled at least once, `∀ i j, ∃ t, sch t = (i,j)`. Prove `∃ T, ∀ t ≥ T, ∀ j, σ t j = Finset.univ.sup (σ 0)` (eventually and forever converged).
- **Constructs:** monotonicity along the trace (Nat.le_induction), an upper-bound invariant, choose, Finset.sup of the chosen times as T, Finset.sup_le / Finset.le_sup, le_antisymm
- **Notes:** The liveness counterpart of M-merge-trees. The fairness hypothesis is one-shot on purpose, because no new updates arrive. Correctness was checked by hand: the direct push i→j at time t gives j at least σ t i ≥ σ 0 i. The definitions compile (draft probe).

#### M225 · Consistent hashing: a join moves keys only to the new node

`consistent_hashing_join` · medium · 15-20 min, moved here from topic 21

- **Spec:** Ring of m positions, with all positions < m, cw m p q := (q + m - p) % m, and IsOwner m N p q := q ∈ N ∧ ∀ q' ∈ N, cw m p q ≤ cw m p q'. Prove four facts. (a) N.Nonempty → ∃ q, IsOwner m N p q. (b) Owners are unique. (c) If IsOwner m N p q and IsOwner m (insert n N) p q', then q' = q ∨ q' = n. (d) For n ∉ N with IsOwner m N p q, IsOwner m (insert n N) p n ↔ cw m p n < cw m p q. So exactly the keys in the arc that the new node splits off move, and they all move to n.
- **Constructs:** Finset.exists_min_image, injectivity of q ↦ (q + m - p) % m on [0,m) (case split q ≥ p, Nat.mod_eq_of_lt), Finset.mem_insert case split, le_antisymm, lt_of_le_of_ne
- **Notes:** Owner existence (a) is added so the relation-based statements are not vacuous. Injectivity of cw p · is the one real lemma. The sweep (re-run) fails on uniqueness, join and existence.

#### H131 · Vector clocks characterize happens-before

`vector_clocks_characterize_happens_before` · hard · 1.5-2 h

- **Spec:** In the frozen event model, take `V : Ev n → Fin n → ℕ`, `prevV V (p,0) = 0`, `prevV V (p,k+1) = V (p,k)`, and `IsVC X V := ∀ e, V e = (prevV V e ⊔ (X.src e).elim 0 V) + Pi.single e.1 1`. Prove `IsVC X V → ∀ e f, HB X e f ↔ V e < V f`, where `<` is the Pi strict order.
- **Constructs:** Pi.lt_def / Pi.le_def, Pi.single_apply, TransGen induction, Nat.strong_induction_on on X.time, witness lemma, strict monotonicity of a clock component along a process
- **Milestones:**
  1. Step X e f → V e < V f, hence HB X e f → V e < V f (the → direction).
  2. Along one process: k < k' → V (p,k) p < V (p,k') p and HB X (p,k) (p,k').
  3. Witness: 0 < V f p → ∃ k, V (p,k) p = V f p ∧ ((p,k) = f ∨ HB X (p,k) f), by strong induction on X.time f.
  4. ← direction: with p = e.1, take the witness w = (p,k') of V f p ≥ V e p. Milestone 2 gives k' ≥ k: if k' = k then e = w, and if k' > k then e happens before w, which precedes f. The case e = f is ruled out by irreflexivity of <.
- **Notes:** Solution path: milestones 1-4 in order, 15-30 min each. The clock is a hypothesis that satisfies its update rule, so the spec needs no well-founded recursion. Pi < and ≤ have no Decidable instance (re-verified), so concrete checks go through Pi.lt_def.

#### H132 · Chandy-Lamport snapshots are consistent

`chandy_lamport_no_orphan_messages` · hard · 1.5-2 h

- **Spec:** `n` processes on a complete graph with reliable FIFO channels `ch : Fin n → Fin n → List Msg`, where `Msg := data (late : Bool) | marker`. Recorded flags `recd : Fin n → Bool` and a ghost `orphan : Bool`. Actions: send p→q (p ≠ q) appends `data (recd p)`. Receive data at q pops the head and sets `orphan := orphan || (late && !recd q)`. Receive marker at q pops it, and if q has not recorded, q records and appends a marker to every channel q→x with x ≠ q. Initiate makes an unrecorded p record and broadcast markers to every channel p→x with x ≠ p (any number of initiators). Prove that every state reachable from empty channels, no recordings and `orphan = false` has `orphan = false`: no message is received before its receiver records but sent after its sender recorded, so the recorded cut is consistent.
- **Constructs:** FIFO channels as lists, Function.update on a doubly indexed channel map, list-shape invariants (xs ++ marker :: ys), ReflTransGen induction, case analysis per action and per channel
- **Milestones:**
  1. Channel invariant ChanOK s p q: if ¬recd p, then ch p q contains only `data false`; if recd p ∧ ¬recd q, then `ch p q = xs ++ marker :: ys` with xs all `data false`; channels p→p are empty.
  2. ChanOK holds initially and is preserved by send and initiate.
  3. ChanOK is preserved by both receive actions (popping the head of xs, or reaching the marker, which makes q record).
  4. orphan stays false: a data message received by an unrecorded q comes from xs or from an unrecorded sender, so `late = false`.
- **Notes:** Solution path: the invariant of milestone 1, then one lemma per action. The pain is Function.update bookkeeping over (p,q) pairs, so the card suggests ChanOK as a ∀ p q predicate plus `Function.update_apply` + `split_ifs`. The ghost `late` tag is frozen in the spec. Recorded channel states are out of scope. Never name a field `rec`.

#### H133 · Paxos voting: chosen values agree

`paxos_voting_agreement` · hard · 1-1.5 h

- **Spec:** Lamport's Voting abstraction of Paxos over acceptors `Fin n` with majority quorums. State: `maxBal : Fin n → ℕ` and `votes : Fin n → ℕ → Option V`. `SafeAt s b v := ∀ c < b, ∃ Q, IsMajority Q ∧ ∀ a ∈ Q, votes a c = some v ∨ (votes a c = none ∧ c < maxBal a)`. Actions: increase `maxBal a` to any larger b. Acceptor a votes v at b if `maxBal a ≤ b`, `votes a b = none`, every existing vote at b is for v, and `SafeAt s b v`; then `votes a b := some v` and `maxBal a := b`. `ChosenAt s b v := ∃ Q, IsMajority Q ∧ ∀ a ∈ Q, votes a b = some v`. Prove for reachable s: `ChosenAt s b v → ChosenAt s b' v' → v = v'`.
- **Constructs:** majority quorum intersection, stability of a predicate under all actions, invariant (VotesSafe ∧ OneValuePerBallot), ReflTransGen induction, trichotomy on ballots
- **Milestones:**
  1. Two majority quorums intersect.
  2. SafeAt s c w is stable under Next: votes only grow, at ballots ≥ maxBal, and maxBal only grows.
  3. Invariant: every vote (a, b, w) has SafeAt s b w, and two votes at the same ballot have the same value.
  4. b < b', ChosenAt s b v and SafeAt s b' v' imply v = v'.
- **Notes:** Solution path: milestones 1-4, then the main theorem by cases. If b = b', use one value per ballot plus intersection. If b < b', apply milestone 4 with SafeAt taken from a vote in the b' quorum. The draft probe checked the model and milestone 4 at the pin. The vote guard is the abstract global SafeAt, and H-paxos-proposals implements it.

#### H134 · Paxos: the phase-1 max-vote rule proposes safe values

`paxos_phase1_proposals_are_safe` · hard · 1.5-2 h

- **Spec:** Paxos with proposals: the Voting state plus `prop : ℕ → Option V` (one proposal per ballot). Actions: promise (raise `maxBal a` to a larger b). Propose v at b if `prop b = none` and some majority Q with `∀ a ∈ Q, b ≤ maxBal a` has `ShowsSafe s Q b v`. ShowsSafe holds when either `∀ a ∈ Q, ∀ c < b, votes a c = none`, or there is `k < b` with `∃ a ∈ Q, votes a k = some v` and `∀ a ∈ Q, ∀ c, k < c → c < b → votes a c = none`. Vote v at b if `prop b = some v`, `maxBal a ≤ b` and `votes a b = none`; then `maxBal a := b`. Prove agreement on chosen values (as in H-paxos-voting) in reachable states.
- **Constructs:** the phase-1 lemma (ShowsSafe → SafeAt) by trichotomy c < k / c = k / k < c < b, SafeAt stability, an invariant linking votes to proposals to SafeAt, quorum intersection
- **Milestones:**
  1. Phase-1 lemma: assume every vote at c for w has prop c = some w, and every prop c = some w has SafeAt s c w. Then ShowsSafe s Q b v, with all of Q promised b, gives SafeAt s b v.
  2. SafeAt is stable under promise, propose and vote.
  3. Invariant: votes a b = some v → prop b = some v, and prop b = some v → SafeAt s b v.
  4. Agreement, reusing the quorum and chosen-vs-safe argument (copyable from H-paxos-voting).
- **Notes:** Solution path: milestone 1 is the new idea (30-40 min), and milestones 2-4 mirror H-paxos-voting. The phase-1 case analysis was checked by hand: for k < c < b, Q members did not vote and promised b > c; for c = k, Q members voted prop k = v or promised past k; for c < k, use SafeAt s k v. The card states the abstraction: a 1b message is an atomic read of the quorum's current votes below b. It is sound because promised acceptors can no longer vote below b. The overlap with H-paxos-voting is limited to stability and the final step.

#### H135 · A single-server register is linearizable

`linearizable_register_server` · hard · 1.5-2 h

- **Spec:** Clients `Fin c` talk to one server holding `reg : ℕ`. The state has a step counter `time` that increments on every step, a fresh-id counter, `hist : List Rec` (hard Rec, `res : Option ℕ`), and per-client status: idle, waiting `(id, op, inv)`, or applied `(id, op-with-result, inv)`. Actions: invoke (fresh id, inv := time); apply (the server executes the op atomically: a write sets reg, a read returns reg); respond (append `⟨id, op, inv, some time⟩` to hist and become idle). Prove that every reachable state has `Linearizable (s.hist ++ pending s)`, where `pending s` lists the applied-but-unanswered ops with `res := none` (via List.finRange/filterMap) and Linearizable uses `precedes a b := ∃ t, a.res = some t ∧ t < b.inv`.
- **Constructs:** ghost linearization log in an existential invariant, List.Perm, List.Pairwise for real-time order, sequential legality of an appended log, Function.update over clients, List.finRange / filterMap
- **Milestones:**
  1. legal append: legal 0 (σ ++ [r]) when legal 0 σ, σ leaves the register at reg, and r is the server's result on reg.
  2. Invariant: there is a log of (record, linearization time) in apply order with strictly increasing times, `inv ≤ lin`, and `lin < res` once responded, with `log.map fst ~ hist ++ pending` and legal 0 (log.map fst) ending in reg.
  3. Real-time order: strictly increasing lin times plus `inv ≤ lin < res` give the Pairwise condition.
  4. Main theorem: take σ := the log's records.
- **Notes:** Solution path: the witness is the apply order (linearization point = the apply step). Most of the time goes to Perm bookkeeping when respond turns a pending `none` record into `some time`. `res : Option ℕ` keeps pending records stable as time advances. The model compiles (draft probe). This is the heaviest hard: the author must time it before freezing and, if it runs over 2 h, freeze c = 2 (see open questions).

#### H136 · Token-ring mutual exclusion is starvation-free

`token_ring_starvation_freedom` · hard · 1.5-2 h

- **Spec:** `n` nodes with `[NeZero n]`. State `{holder : Fin n, inCS : Bool, req : Fin n → Bool}`. Actions: request (any node may set its own req); enter (`req holder ∧ ¬inCS → inCS := true`); exitPass (`inCS →` leave, clear `req holder`, `holder := holder + 1`); skip (`¬req holder ∧ ¬inCS → holder := holder + 1`). A trace σ steps by Next or stutters. Assume weak fairness, in the frozen form, for each of enter, exitPass and skip. Prove `∀ p t, (σ t).req p = true → ∃ t' ≥ t, (σ t').holder = p ∧ (σ t').inCS = true`.
- **Constructs:** weak fairness as a trace hypothesis, stable predicates, Nat.find for the first change, Fin n ring iteration with ℕ casts (open Fin.NatCast), proof by contradiction over infinite traces
- **Milestones:**
  1. req p stays true until p is the holder and in the CS (only p's exitPass clears it, and that needs holder = p ∧ inCS).
  2. The token always moves: ∀ t, ∃ t' ≥ t, holder (σ t') = holder (σ t) + 1. Case on inCS and req holder. Skip can be disabled only by the holder's request, which then enables enter.
  3. Iteration: ∀ k t, ∃ t' ≥ t, holder (σ t') = holder (σ t) + (k : Fin n), and holder + ((p - holder).val : Fin n) = p.
  4. Once holder = p with req p and ¬inCS, enter stays enabled (skip is disabled and the holder cannot change), so weak fairness makes p enter.
- **Notes:** Solution path: milestones 1-4, with a contradiction at the end. Design point frozen on the card: exitPass passes the token atomically, because with a separate exit a node could re-request and hog the token, and weak fairness would not prevent starvation. Re-verified: the Fin cast iteration (open Fin.NatCast + abel) works; omega/grind fail on a Fin distance measure (draft). Generalizes M-token-ring.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Majority quorum intersection (re-verified) | yes | `Finset.inter_nonempty_of_card_lt_card_add_card` (Mathlib/Data/Finset/Card.lean:634). This proof compiled for general n: `apply Finset.inter_nonempty_of_card_lt_card_add_card (Finset.subset_univ _) (Finset.subset_univ _); simp only [Finset.card_univ, Fintype.card_fin]; omega`. |
| decide on small fixed quorum systems | yes | Draft probe (not re-run): `∀ Q₁ Q₂ : Finset (Fin 3), 2 ≤ Q₁.card → 2 ≤ Q₂.card → (Q₁ ∩ Q₂).Nonempty := by decide` compiles, so the quorum easy uses general n. |
| Quorum tightness construction | yes | Re-verified that the lemma exists: `#check @Fin.card_filter_val_lt : ∀ {n m : ℕ}, {i \| ↑i < m}.card = min n m` (Mathlib/Data/Fintype/Fin.lean:47). Draft probe: the disjoint pair `Finset.univ.filter (fun i => i.val < R)` and its complement, using `Finset.card_compl` and `disjoint_compl_right`, compiled. Write `Finset.univ.filter` inside `refine`, because set-builder elaborated as a Set. `Fin.card_filter_lt` does not exist. |
| Happens-before warm-up on a concrete Exec (re-verified) | yes | `def X₁ : Exec 2` with `src e := if e = (1,1) then some (0,0) else none` and `time e := e.2`. Its `time_local` and `time_msg` were discharged by `simp` / `by_cases` + `subst`. `Relation.TransGen.head (Step.msg _ _ (by simp [X₁])) (Relation.TransGen.single (Step.loc 1 1)) : HB X₁ (0,0) (1,2)` compiles. `try?` FAILS on the goal. |
| Relation.TransGen / ReflTransGen API | yes | Draft #check OK: `Relation.TransGen.single/head/tail/trans/head_induction_on/trans_induction_on`, `Relation.ReflTransGen.refl/tail/trans/head_induction_on`. Re-verified by use: `induction hr with \| refl \| tail _ hstep ih` on ReflTransGen in the lock-server and OR-set probes. |
| Lock-server warm-up: invariant induction over Reachable (new, verified) | yes | Model `St := {holder : Option (Fin 3), inCS : Fin 3 → Bool}` with `Next.grant/release`. `try?` FAILS on `mutex`. This proof of the given Inv compiles: `obtain ⟨s₀, h0, hr⟩ := hs; induction hr with \| refl => intro i; simp [h0.1, h0.2] \| tail _ hstep ih => cases hstep <;> intro i <;> simp_all [Function.update_apply, Inv] <;> grind`. Trap: constructor patterns take only the non-parameter arguments (`\| grant k h`), and hypotheses about `s` must not stay in context during the induction. |
| Event model + Lamport clock condition | yes | Draft probe (not re-run): proved with a `step_lt` lemma and `induction h with \| single \| tail`. The converse counterexample `X0 : Exec 2` with no messages and `L e = e.2 + 1` uses the invariant `HB e f → e.1 = f.1`. `grind [HB, IsLamport, prevL]` FAILS. With an unnamed `msg` hypothesis, `\| msg hs` fails with 'Unknown identifier'. |
| Consistent cuts: tier honesty of both parts (re-verified) | yes | `try?` FAILS on the ↔-HB characterization and on the ⊔/⊓ closure. The closure part is closed by `unfold Consistent InCut at *; constructor <;> intro e f h1 h2 <;> simp only [Pi.sup_apply, Pi.inf_apply, lt_max_iff, lt_min_iff] at * <;> grind`, so it is the light half, and the TransGen induction carries the medium. |
| Vector clock rule and Pi order (re-verified decidability) | yes | `#check @Pi.lt_def : x < y ↔ x ≤ y ∧ ∃ i, x i < y i` OK. `decide` on `(![1,0,2] : Fin 3 → ℕ) < ![1,1,2]` FAILS ('failed to synthesize' Decidable), and so does `decide` on the `≤` component. Draft probe: `IsVC` and `vc_iff` type-check, as does the witness statement with `induction h : X.time f using Nat.strong_induction_on generalizing f`. |
| CRDT merge order: library shortcut for the foldl version (re-verified, CORRECTS draft) | yes | The draft said nothing in the library closes `l₁.foldl (·⊔·) ⊥ = l₂.foldl (·⊔·) ⊥`. But this 3-line proof compiles: `classical; rw [List.foldl_eq_foldr, List.foldl_eq_foldr, List.foldr_sup_eq_sup_toFinset, List.foldr_sup_eq_sup_toFinset]; congr 1; ext x; simp [h]` (`List.foldr_sup_eq_sup_toFinset` is in Mathlib/Data/Finset/Lattice/Fold.lean:206). The medium was therefore reshaped to merge trees. |
| CRDT merge trees (new, verified) | yes | `inductive MTree α \| leaf x \| node l r`, `eval` by ⊔, `leaves` by ++. `try?` FAILS on `(∀ x, x ∈ t₁.leaves ↔ x ∈ t₂.leaves) → t₁.eval = t₂.eval`. Solution path compiled: the lemma `t.eval ≤ c ↔ ∀ x ∈ t.leaves, x ≤ c` by `induction t` + `simp [eval, leaves, ihl, ihr, or_imp, forall_and]`, then `le_antisymm`. Only `[SemilatticeSup α]` is needed (no ⊥). |
| Finset.sup for Prod components (re-verified) | **no** | `#check @Finset.fst_sup` gives 'Unknown constant `Finset.fst_sup`'. The PN-counter therefore keeps two separate `Fin n → ℕ` fields. `#check @Finset.sup_apply : s.sup f b = s.sup fun a => f a b` OK. |
| PN-counter state machine (new, statement verified) | yes | `structure` with fields P N : Fin 3 → ℕ, `Sys := {r : Fin 3 → _, inc dec : Fin 3 → ℕ}` (ghost totals), `Next.inc/dec/merge` built with nested `Function.update`, and `fullMerge s := ⟨univ.sup (fun i => (s.r i).P), univ.sup (fun i => (s.r i).N)⟩` all elaborate. The theorem `Reachable s → value (fullMerge s) = ∑ j, (s.inc j : ℤ) - ∑ j, (s.dec j : ℤ)` type-checks, and `try?` FAILS on it. Draft probe: the key step `univ.sup P = inc` is proved by Finset.sup_le / Finset.le_sup, and grind fails on it. |
| OR-set fresh tags (re-verified, both parts) | yes | `try?` FAILS on the freshness invariant over Reachable. Given the invariant, its proof compiles as `induction hr` + `cases hstep <;> intro k p hp <;> by_cases hk : k = ‹Fin 3› <;> simp_all [Function.update_apply, add, remove, merge] <;> grind`. With the invariant in hand, the 3-step add-wins scenario compiles with `refine ⟨s.clock, ?_, ?_⟩` + `simp [..., Function.update_apply, hij, Ne.symm hij]` + `grind`. So only the add-wins theorem is the spec, and the learner must find freshness. |
| Refuting linearizability by enumerating permutations (re-verified) | yes | With Bool `legal`, this proof compiled: `rintro ⟨σ, hp, hrt, hl⟩; have hm := List.mem_permutations.2 hp; simp [H, List.permutations, List.permutationsAux, List.permutationsAux.rec] at hm; rcases hm with rfl\|rfl\|rfl\|rfl\|rfl\|rfl <;> simp_all [precedes, legal]`. `try?` FAILS on `¬ Linearizable H`. `Regular H` (the definition in the entry) is closed by `simp [Regular, H, precedes, isWrite]`, so it is the light half. |
| Sorting and list lemmas | yes | Draft #check (not re-run): `List.mergeSort_perm`, `List.pairwise_mergeSort`, `List.Perm.pairwise`, `List.pairwise_append`, `List.pairwise_map`, `List.replicate_append_replicate`, `List.eq_replicate_iff`, `List.append_eq_append_iff`, `List.range_succ`, `List.map_append`, `List.finRange`, `List.filterMap` OK. `List.sorted_mergeSort` does NOT exist. |
| Function.update for per-process state | yes | Re-verified by use: `Function.update_apply` in simp sets in the lock-server and OR-set probes. Draft: `Function.update_self`, `Function.update_of_ne`, `Function.update_comm` OK. |
| 2PC, Chandy-Lamport, Paxos, ABP, server models | yes | Draft probes (not re-run): all models compile. A field named `rec` FAILED with '(kernel) constant has already been declared CL.St.rec'. The Paxos step `b < b' → ChosenAt s b v → SafeAt s b' v' → v = v'` is proved. For 2PC, `cases h <;> simp_all [Inv, Function.update_apply] <;> grind` closes preservation once Inv is supplied. |
| Fin n ring arithmetic with ℕ casts (re-verified) | yes | Under `open Fin.NatCast`, `h + (((p - h).val : ℕ) : Fin n) = p` by `rw [Fin.cast_val_eq_self]; abel` and `h + ((k+1 : ℕ) : Fin n) = (h + (k : Fin n)) + 1` by `push_cast; abel` compile. Without the `open`, it fails with 'Type mismatch'. Draft: omega/grind FAIL on `(b - (a+1)).val < (b - a).val`. |
| Trace liveness tools | yes | Draft probe (not re-run): `Nat.find`, `Nat.find_spec`, `Nat.find_min`, `Nat.strong_induction_on`, `Nat.le_induction` and `choose` OK. The token-ring lemma `∀ t, ∃ t' ≥ t, σ t' = σ t + 1` on Fin 3 compiled via Nat.find of the first move, and `(2 : Fin 3) + 1 = 0` by decide. |

**Open questions for the topic pilot:**

- IDs: topics 11 and 12 are drafted in parallel, so this catalog assigns no E/M/H numbers. The 4 easies append after the last domain warm-up easy. Mediums and hards take the next contiguous block after topic 12, in the order listed.
- Easy count is 4 against a target of 3. Each one introduces a definition that 3 or more later problems use: quorums, HB, the Pi lattice, and Init/Next/Reachable. If a strict 3 is wanted, fold the G-counter easy into M-PN-counter's card.
- Hard count is 7 against a target of 6. If one must go, drop paxos_phase1_proposals_are_safe (it partly overlaps paxos_voting_agreement), not the server, which is the only linearizability proof.
- linearizable_register_server: the author should time it before freezing. If it runs over 2 h, freeze c = 2 clients or add a ghost apply-order log field to the state (allowed, since it is ghost). Decide before --freeze.
- Shared event model: the plan copies Exec/Step/HB verbatim into the 4 problems that use it (keeping folders standalone), because DESIGN.md has no precedent for topic-local shared Lean files.
- Tier honesty must be re-run on the authored stubs of two_phase_commit_safety and exactly_once_with_sequence_numbers (draft and review probes covered only invariant preservation). The other risky mediums (cuts, OR-set, regular, merge trees, PN) were checked with try? in this review.

<details><summary>Reviewer's changes to the draft</summary>

- Dropped the easy `infinitely_often_is_not_eventually_never`. It was pure quantifier logic, not domain content. Its ∀t ∃t'≥t vocabulary moves to the token-ring medium's card.
- Added the easy `lock_server_mutual_exclusion`, which introduces the Init/Next/Reachable/inductive-invariant pattern that about nine later problems rely on, and which no warm-up covered. Verified: try? fails, and the solution is `induction hr` + `cases hstep <;> … simp_all [Function.update_apply, Inv] <;> grind`.
- Reshaped `crdt_merge_order_irrelevant` into `crdt_merge_trees_converge`. The foldl statement has a 3-line library proof (`List.foldl_eq_foldr` + `List.foldr_sup_eq_sup_toFinset`, which I compiled), which contradicts the draft's claim that no library route exists. Merge trees have no shortcut (try? fails) and model relayed gossip better.
- Reshaped `pn_counter_value_after_full_gossip` into the state machine `pn_counter_full_merge_is_exact`. The draft gave the knowledge-bound and own-slot facts as hypotheses, which are the CRDT content. They are now the invariant the learner finds. Added part (2): a single replica over-reports. Renamed the structure to PNState to avoid the PN.PN dupNamespace lint.
- OR-set: removed the freshness invariant from the frozen statement (the draft's part (1) gave the invariant away). Only add-wins from a reachable state is frozen. I verified both the invariant and add-wins at the pin.
- exactly_once_with_sequence_numbers: added `s ≤ out.length ∧ out.length ≤ s + 1` to the conclusion. With only the prefix conjunct, the one-line invariant about net suffices, so the problem was an easy-medium.
- regular_but_not_linearizable: froze a precise definition of Regular and recorded that `simp` closes Regular H (verified), so the refutation carries the tier. I re-verified the permutation-enumeration proof.
- consistent_cuts_form_a_lattice: ran the tier check. try? fails on both parts. Part (2) is closed by unfold + simp only + grind, so the time drops to 15 min and part (1) carries the problem.
- Sharpened the paxos_phase1 ShowsSafe definition into explicit quantifiers and recorded the hand-checked trichotomy. Clarified that Chandy-Lamport markers go only to channels q→x with x ≠ q. Spelled out gossip's update with `(sch t).1/.2`.
- Retimed token_ring_fair_liveness to 20 min, which is more honest for Nat.find plus a constancy induction plus two iterations.
- features_checked: re-verified the quorum lemma, Fin.card_filter_val_lt, the HB term, lock-server induction, cut automation, Pi </≤ non-decidability (≤ also fails, which is new), the foldl library shortcut (a correction), merge trees, the absence of Finset.fst_sup, the PN statement, the OR-set invariant and add-wins, the linearizability refutation, Regular by simp, and Fin.NatCast casts. Claims I did not re-run are marked 'draft probe'.
- Modeling rules: added the lock-server exception to the rule that the spec never states the invariant, the dupNamespace naming trap, and Pi ≤ non-decidability. Explicitly split medium and hard Rec.res types. Duplicate check against lean/INDEX.md: none of the existing 434 problems covers distributed protocols, clocks, CRDTs or trace liveness. M005 (reflexive-transitive closure) is a prerequisite, not a duplicate.

</details>
