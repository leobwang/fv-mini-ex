# Lean 14 · Networks

Catalog section for `lean/medium|hard/14_networks/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions (lean 14_networks)**, from the pilot E139–E142 and M226. Learner run on M226: solved, no hints, first `./check` passed (weak evidence of difficulty). Items marked † were compiled at the pin while writing this block. Items marked ‡ are proposals the pilot did not build.

- **Files.** Four per folder: `problem.lean`, `solution.lean`, `guide.lean`, `cheatsheet.md`. Easies go in `lean/easy/`, the rest in `lean/<tier>/14_networks/<ID>_<slug>/`. `import Mathlib` follows the header comment, then `namespace <ID>` (guide: `<ID>Guide`). Tags end in `mathlib`. Copy spec blocks; never import another problem.
- **Protocol shape (E139, M226).** `structure St`; `def init : St`; `inductive Step (input : List α) (s : St α) : St α → Prop`. Protocol data and the old state are **parameters** (this refines the catalog's `St → St → Prop`). One lower-case constructor per action, guard named `h`, new state `{ s with … }`. Runs are `Relation.ReflTransGen (Step input) init s`, with no `Reachable` wrapper.
- **Names to repeat verbatim.** Fields: `i` (sender position), `out` (receiver output, oldest first), `dsent`/`asent` (history channels). Actions: `send`, `recv`, `ack`, `lose`. Predicates: `Safe input s`, `Inv input s`. Theorems: `inv_step (hs : Inv input s) (hst : Step input s t) : Inv input t`, and `safe (hr : …) : Safe input s`. Keep the catalog's `sb rb dch ach`, `loseD`/`loseA` for ABP (M227, H137).
- **Guards and updates.** Write the send guard as `input[s.i]? = some m`, not `i < length`. A receive always fires and puts the case split in the field: `out := if j = s.out.length then s.out ++ [m] else s.out`. Put several updated fields one per line without commas; a comma plus line break inside the braces does not parse.
- **Channels.** Use exactly one model per problem, named in the GOAL or in a `/- MODEL -/` comment before the SPEC. One slot: `ch : Option ℕ`, a send overwrites (E139). History: lists that only grow by `::`, receive by `∈`; say which freedom gives loss, duplication and reordering (M226). Bag (`List.erase`, M227) and FIFO-lossy (head plus `List.Sublist`, H137) are not built yet; follow the Modeling rules. State "never corrupted" and "endpoints do not crash". There is no crash or leakage model here.
- **Invariants (BUILD_SPEC §3.7).** Mediums freeze `Inv` in the SPEC, even where a catalog note puts it in H3. M226 also freezes `Safe` and opens with `safe_not_inductive`, a counterexample step; reuse that when the goal is not inductive. In H137, `def Inv … := sorry` sits outside the SPEC as a milestone, and the SKELETON names the roles of its conjuncts, never their formulas.
- **Routing (E140).** Copy `noncomputable def round {n : ℕ} (c : Fin n → Fin n → ℕ∞) (d : Fin n) (D : Fin n → ℕ∞) (v : Fin n) : ℕ∞` verbatim; `⊤` means no link. Keep the problem namespace: at top level it clashes with Mathlib's `round`†.
- **NetKAT (E141).** M232 and M233 copy `abbrev Packet (F : Type) := F → ℕ`, `Pol F` (`drop skip test mod union seq`) and `sem : Pol F → Packet F → Set (Packet F)`. Use `F := Fin 2` for concrete programs; M233 adds `star`. The GOAL maps each constructor to NetKAT notation (`f ← v`, `f = v`, `p ; q`).
- **Queues (E142).** A general statement uses `(ρ : ℝ)` with `0 ≤ ρ`, `ρ < 1` and the term order `(1 - ρ) * ρ ^ n`. With rates, use `lam` and `mu`.
- **Spec text.** The GOAL defines every domain word and symbol in place, in plain words. Each field and definition gets a short comment. Theorem statements end in `:=` inside the SPEC; the hole is the `sorry` after `-- END SPEC`. In multi-theorem mediums, the first SKELETON says to replace it by `by` and indented tactics.
- **SKELETONs.** One per theorem, `/- SKELETON · <name>`, numbered steps in plain words, right-aligned refs (`R7 → R8 → R9`), and one sub-list per action. Quote states as Lean prints them (`b✝`, `init.out`) on `checkpoint` lines. Say what to extract BEFORE a split (`hle`, `hm`, `hlt`). State in full every `have` the learner must introduce.
- **HINTS** after `end <ID>`: H1 the idea, H2 the route with R-refs, H3 near-code.
- **Guide toys (never the exercise's objects).** Runs: `Jar` (`coins`, `shut`), `new`, `Act` (`unlock`, `add`). Invariants: `Lift` (`floor`, `log`), `Move top` (`stop`, `climb`), `Below`, `LiftInv`. Minimum over nodes: shop prices `lowest`, `toPay`. Set semantics: counter programs `Prog` (`stay`, `add`, `both`), `ends`. Series: an arbitrary `f` with `HasSum f s`. Reuse them per strand. The cheatsheet says which toy action plays which exercise action (`send` like `stop`, `ack` like `climb`). FIFO channels, fairness, flow tables and network calculus need new toys.
- **Building runs.** Known endpoints: `refine .head (.send …) ?_`, ending in `.single`. Given run: `have h1 := h.tail .send`. Guards close by `rfl` or `(by decide)`. The 8-step ABP reordering trace closes this way with `_` as the final state, then `decide` for `¬ … <+: …`†.
- **Invariant proof.** `obtain ⟨hd, ha, hp, hi⟩ := hs`; `cases hst with | send m h => …`; `simp only [Inv, Safe]`; `split_ifs with hj`; then `omega` or list facts. `safe`: prove `hinv : Inv input s` by `induction hr with | refl | tail _ hst ih`, then project. Induction on `Safe` itself fails.
- **What automation closes in M226†.** After `cases hst`, `grind [Inv, Safe, List.prefix_iff_eq_take, List.take_add_one]` closes all of `inv_step`. Without the two list lemmas it fails, as do `grind [Inv, Safe, Step]` without the `cases` and `cases hst <;> simp_all [Inv, Safe]`. Hence `BANNED: grind, try?` there. For every protocol medium, test "cases, then grind with the list lemmas", not only one-shot tactics; if it closes the problem, add the ban and give the reason in the cheatsheet.
- **NetKAT automation†.** `funext pk; simp [sem]` closes both `mod_test` and seq associativity; `funext pk; ext x; simp [sem]; grind` closes `(p + q); r ≡ p; r + q; r`. Single axioms are easy-tier only; M232's difficulty must come from the derivation. By hand, the order is `Set.biUnion_singleton`, `Function.update_self`, `if_pos rfl`; `rfl` does not evaluate `Function.update pk f v f`.
- **ℕ∞ facts†.** `simp [round, hv]` and `grind [round, Finset.inf_le]` both fail on `round_le`; use `Finset.inf_le (Finset.mem_univ u)`. `decide` evaluates concrete `Fin 3` instances, including `(round c 0)^[2] D = ![0, 1, 2]`, although `round` is noncomputable.
- **Series facts.** Work forward from `hasSum_geometric_of_lt_one h0 h1` with `.mul_left c`; rewriting the goal fails. `linarith` proves `1 - ρ ≠ 0`; per E142's traps, `simp` and `norm_num` do not.
- **List and omega traps.** `omega` treats `(l ++ [m]).length` as an unknown: rewrite with `List.length_append, List.length_singleton` first. Do `subst hj` before `rw [hm]`. With `hp : s.out = List.take s.out.length input`, use `rw [← hp]`; `rw [hp]` also rewrites inside the length.
- **Learner feedback to act on** (already fixed in M226). (a) Do not overstate a trap: `omega` fails on `{ i := s.i + 1, … }.i`, but unchanged fields `{ i := s.i, … }.i` are fine. (b) List hidden steps such as `have hlt := ha k hk` before `omega`. (c) Show inline forms in the guide: `⟨by omega, h2⟩`, `⟨le_rfl, h2⟩`. (d) Say when the `: T` in `obtain … : T := …` can be dropped (the element is a variable, not a literal pair).
- **Cheatsheet order.** Assumed / New here, the model, How to read an entry, Reading the goals, one Part per theorem, Traps (run each one and quote the real error), Cheatsheet table. Write "no goals" for a closed cell (E139's "closed" is the outlier).
- **Not covered by the pilot‡:** liveness under bounded fairness (M228), next-hop tables (M229, M230), network calculus and backlog (M234–M236, H140), `geometricMeasure` (M238), flow tables (H139), AIMD (H142). The first problem in each strand takes its names from the Modeling rules and its catalog entry; later ones copy them verbatim.


**Scope:** Lean topic 14 is about networks. Protocols are modeled as transition systems over explicit channel models (lossy, reordering and duplicating; FIFO-lossy), with safety over reachable states and liveness under bounded fairness. It also covers routing (distance-vector rounds over ℕ∞ costs, next-hop tables, loop freedom, ordered table updates), NetKAT-style packet policies (set semantics, an equational theory, star, first-match flow tables), network calculus (token bucket, rate-latency service curves, min-plus concatenation), queueing (Lindley/Reich, Little's law, M/M/1 through generator balance equations plus Mathlib's geometricMeasure), a Clos switching fabric and AIMD congestion control. Boundaries: crash faults, consensus, clocks and quorums belong to topic 13 (distributed systems). Regex and automata belong to topic 11. Generic Markov-chain facts belong to topic 06 (M097 and H059 do the 2-state chain, and H055's milestone geometric_mean already proves the geometric mean, so this topic does not ask for the M/M/1 mean). This topic uses chains only as queue models.

**Libraries and features:** Mathlib: Relation.ReflTransGen; List (IsPrefix <+:, Sublist, Pairwise, take, erase, Nodup); Function.iterate (f^[k]), Function.iterate_add_apply / iterate_fixed, Function.update; ENat (ℕ∞) with Finset.inf, Finset.inf'/sup' and Finset.Ico sums; Set (⋃ x ∈ S, iUnion); Finset card/filter/image (pigeonhole); HasSum/tsum geometric series; ProbabilityTheory.geometricMeasure (unitInterval) with measureReal_compl and sum_measureReal_singleton; Filter.Tendsto, squeeze_zero, tendsto_pow_atTop_nhds_zero_of_lt_one. No physlib. Every file starts with `import Mathlib` (or the specific Mathlib modules it needs) and gets the `mathlib` tag.

**Modeling rules** (every problem in this topic states these):

- Time is discrete: every clock is a ℕ cycle or round counter. Synchronous-round problems say so and define one round as a total function `round : St → St` (or `round t : St → St` when an oracle is involved), iterated with `f^[t]` or a recursive `run`.
- Protocols are labelled transition systems: `structure St` plus `inductive Step : St → St → Prop`, with one constructor per action and a fixed `init`. Executions are `Relation.ReflTransGen Step init s`. Safety means a property of every reachable state.
- Liveness is stated only over a deterministic run driven by an environment oracle (a loss pattern `dOK aOK : ℕ → Bool`), with an explicit bounded-fairness hypothesis `∀ t, ∃ u, t ≤ u ∧ u ≤ t + K ∧ good u`. No temporal-logic library is used.
- Channel models are explicit and frozen per problem. (a) History channel: every packet ever sent stays deliverable, any number of times, in any order, or never (loss + duplication + reordering). (b) Bag channel: deliver or lose any one element (`List.erase`), so loss and reordering but no duplication. (c) FIFO-lossy channel: deliver only the head, and loss replaces the list by any `List.Sublist`. No corruption (checksums are out of scope). Endpoints never crash (crash faults are topic 13).
- Topologies are `Fin n` nodes, with fixed small instances first (3 nodes for count-to-infinity and the counterexamples) and general `n` (or a general type V) only where the argument is general. Link costs are `ℕ∞`, where `⊤` means no link. A distance-vector round is `if v = d then 0 else Finset.univ.inf (fun u => c v u + D u)` and must be a `noncomputable def` (instCompleteLinearOrderENat is noncomputable). `decide` still evaluates concrete Fin 3 instances.
- Forwarding tables are `nh : V → V` with the destination as a fixed point (`nh d = d`). Delivery means `∃ k, nh^[k] v = d`. Loop freedom is given by a rank, i.e. a potential `r` with `r (nh v) < r v` for `v ≠ d`.
- Packets are header records `F → ℕ` with `[DecidableEq F]` (concrete problems use `Fin 2`, field 0 = switch/dst, field 1 = port/vlan), and writes are `Function.update`. NetKAT semantics is `Pol → Packet → Set Packet`: seq is `⋃ x ∈ sem p pk, sem q x`, and star is `⋃ n, (fun S => ⋃ x ∈ S, sem p x)^[n] {pk}`.
- Flow tables use a named subset of OpenFlow: exact-match patterns `List (F × ℕ)` (a conjunction of field = value tests), priority = list order (first match wins), action = `Option (List (F × ℕ))` (a list of set-field writes, or `none` = drop), and a packet that matches nothing is dropped. There are no wildcards or masks, counters, multiple tables, or group/port actions.
- Amounts are ℕ (tokens, packets), ℤ (Lindley backlog) or ℝ (network calculus, rates, queue laws); never floats. In network calculus, cumulative arrival/departure functions are `ℕ → ℝ`, and a service curve is stated in ∃-form, `∀ t, ∃ s ≤ t, A s + β (t - s) ≤ D t` (ℕ subtraction, valid since s ≤ t). Min-plus convolution is `(range (t+1)).inf' nonempty_range_add_one (fun s => f s + g (t - s))`.
- Mathlib has no continuous-time Markov chains or queueing library. M/M/1 is therefore defined by the global balance equations of its generator, frozen in the spec: `Balance lam mu π := lam * π 0 = mu * π 1 ∧ ∀ n, (lam + mu) * π (n+1) = lam * π n + mu * π (n+2)`. A stationary law is a `π ≥ 0` with `HasSum π 1` that satisfies them. Rates are reals with `0 < lam`. Use the names `lam` and `mu` (λ is a keyword). The unitInterval parameter `p lam mu hl hlm := ⟨1 - lam/mu, _⟩` must be a `noncomputable def` (Real division).
- Each problem file defines its own model in its own `namespace <ID>`, with no imports between problem files. In `inductive Step` constructors and defs, write structure updates `{ s with ... }` either on one line or with one field per line and no commas: a comma followed by a line break inside the braces fails to parse at the pin.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E139 | A run through a lossy channel | easy | 2-3 min |  |
| E140 | A distance-vector round never beats a neighbour's offer | easy | 1-2 min |  |
| E141 | NetKAT: a write followed by its own test | easy | 2-3 min |  |
| E142 | The geometric queue-length law sums to one | easy | 2-3 min |  |
| M226 | Stop-and-wait with sequence numbers survives any channel | medium | 15-20 min |  |
| M227 | The alternating-bit protocol fails over a reordering channel | medium | 10-15 min |  |
| M228 | Stop-and-wait delivers everything under bounded loss | medium | 15-20 min |  |
| M229 | Next hops chosen on shortest paths cannot loop | medium | 10-15 min |  |
| M230 | Updating routes destination-first keeps every packet delivered | medium | 15-20 min |  |
| M231 | Count to infinity, and poisoned reverse | medium | 15-20 min |  |
| M232 | A NetKAT-style equational theory is sound | medium | 15-20 min |  |
| M233 | Multi-hop forwarding with NetKAT star | medium | 15-20 min |  |
| M234 | A token-bucket shaper's output conforms to (b, r) | medium | 15 min |  |
| M235 | Backlog and delay bounds for a rate-latency server | medium | 15-20 min |  |
| M236 | Lindley's recursion and Reich's backlog formula | medium | 15-20 min |  |
| M237 | Little's law on a finite sample path | medium | 15 min |  |
| M238 | M/M/1: the chance that k or more packets are waiting is ρ^k | medium | 15-20 min |  |
| H137 | Alternating-bit protocol over lossy FIFO channels | hard | 1-2 h |  |
| H138 | Bellman–Ford distance vectors converge in n − 1 rounds | hard | 1.5-2 h |  |
| H139 | Compiling conditional forwarding to a first-match flow table | hard | 45-75 min |  |
| H140 | Network calculus: tandem servers pay the burst only once | hard | 1-1.5 h |  |
| H141 | M/M/1 has a stationary law iff λ < μ, and it is geometric | hard | 45-75 min |  |
| H142 | AIMD congestion control converges to fairness | hard | 1-1.5 h |  |

#### E139 · A run through a lossy channel

`lossy_channel_run` · easy · 2-3 min

- **Spec:** Frozen: `structure St` with `ch : Option ℕ` (a one-slot lossy channel) and `got : Option ℕ` (receiver output). `inductive Step (m : ℕ) : St → St → Prop` has `send s` (ch := some m), `lose s` (ch := none) and `recv s x (h : s.ch = some x)` (ch := none, got := some x); `init := ⟨none, none⟩`. Prove `receiver_gets (m) : Relation.ReflTransGen (Step m) init ⟨none, some m⟩`.
- **Constructs:** Relation.ReflTransGen, ReflTransGen.single/.tail/.head, constructors of an inductive step relation, record update syntax
- **Notes:** Teaches building an execution step by step, reused by abp_breaks_under_reordering. Not decidable, so `decide` cannot close it. The guide shows .tail versus .head chaining with the intermediate states inferred. Write record updates on one line or newline-separated without commas.

#### E140 · A distance-vector round never beats a neighbour's offer

`distance_vector_relaxation` · easy · 1-2 min

- **Spec:** Frozen: `noncomputable def round (c : Fin n → Fin n → ℕ∞) (d : Fin n) (D : Fin n → ℕ∞) (v : Fin n) : ℕ∞ := if v = d then 0 else Finset.univ.inf (fun u => c v u + D u)`, where ⊤ = no link. Prove `round_le (hv : v ≠ d) (u) : round c d D v ≤ c v u + D u`.
- **Constructs:** ℕ∞ (ENat) costs with ⊤, Finset.inf, Finset.inf_le, if_neg
- **Notes:** Introduces the DV round used by count_to_infinity and the hard convergence problem. Solution re-verified: `unfold round; rw [if_neg hv]; exact Finset.inf_le (Finset.mem_univ u)`. The card must explain why the def is noncomputable and that `decide` still evaluates concrete instances.

#### E141 · NetKAT: a write followed by its own test

`netkat_mod_then_test` · easy · 2-3 min

- **Spec:** Frozen: `Packet F := F → ℕ` and `inductive Pol F` with drop | skip | test f v | mod f v | union | seq. `sem : Pol F → Packet F → Set (Packet F)` gives test = {pk} or ∅, mod = {Function.update pk f v}, union = ∪, and seq = ⋃ x ∈ sem p pk, sem q x. Prove the packet-algebra axiom PA-MOD-FILTER: `sem (.seq (.mod f v) (.test f v)) = sem (.mod f v)`.
- **Constructs:** Set-valued policy semantics, funext + Set.ext, Set.mem_iUnion₂ / biUnion over a singleton, Function.update_self
- **Notes:** `funext pk; ext x; simp [sem]` closes it, which is fine for an easy. Warm-up for both NetKAT mediums and the compiler hard. The other axioms appear only inside the Eqv medium.

#### E142 · The geometric queue-length law sums to one

`geometric_queue_law_normalized` · easy · 2-3 min

- **Spec:** For `0 ≤ ρ < 1` (ρ : ℝ), prove `HasSum (fun n : ℕ => (1 - ρ) * ρ ^ n) 1`. This is the normalization of the M/M/1 stationary distribution with utilisation ρ = λ/μ.
- **Constructs:** HasSum, hasSum_geometric_of_lt_one, HasSum.mul_left, mul_inv_cancel₀
- **Notes:** Two-line solution: `have := (hasSum_geometric_of_lt_one h0 h1).mul_left (1 - ρ); rwa [mul_inv_cancel₀ (by linarith)] at this`. Introduces the HasSum API that the M/M/1 hard needs. hasSum_one_geometricMeasure stays unbanned (different shape; using it is legitimate library search).

#### M226 · Stop-and-wait with sequence numbers survives any channel

`stop_and_wait_sequence_numbers` · medium · 15-20 min

- **Spec:** Frozen state `St α := {i : ℕ (sender's current index), out : List α (receiver output), dsent : List (ℕ × α) (every data packet ever sent), asent : List ℕ (every ack ever sent)}`, init all zero/empty. `Step input` has three actions. send: if i < input.length, prepend (i, input[i]) to dsent. recv j m: if (j, m) ∈ dsent, then out := (if j = out.length then out ++ [m] else out) and asent := j :: asent. ack j: if j ∈ asent and j = i, then i := i + 1. This is the history channel (loss + duplication + reordering). Prove `safe : ReflTransGen (Step input) init s → s.out <+: input ∧ s.i ≤ s.out.length`.
- **Constructs:** induction on ReflTransGen, cases on the step relation, strengthening to an inductive invariant, List.IsPrefix / prefix_iff_eq_take / take_add_one
- **Notes:** TRAP: the stated property is not inductive. H3 gives the invariant (corrected from the draft, which missed the index bound and was not inductive for recv with j > out.length): (∀ p ∈ dsent, p.1 ≤ i ∧ input[p.1]? = some p.2) ∧ (∀ j ∈ asent, j < out.length) ∧ out <+: input ∧ i ≤ out.length. Unbounded sequence numbers are why this works over the worst channel; contrast with ABP. No automation closes it.

#### M227 · The alternating-bit protocol fails over a reordering channel

`abp_breaks_under_reordering` · medium · 10-15 min

- **Spec:** Frozen ABP over bag channels: `St := {i : ℕ, sb rb : Bool, out : List ℕ, dch : List (Bool × ℕ), ach : List Bool}` (deriving DecidableEq), init = ⟨0, false, false, [], [], []⟩. send prepends (sb, input[i]) to dch when i < length. recv p for p ∈ dch erases p, prepends p.1 to ach, and if p.1 = rb appends p.2 to out and flips rb. ack b for b ∈ ach erases b, and if b = sb sets i := i+1 and flips sb. loseD p / loseA b erase one element. Prove `∃ s, ReflTransGen (Step [0,1,2]) init s ∧ ¬ s.out <+: [0,1,2]`.
- **Constructs:** existential witness traces, ReflTransGen.head chains with inferred intermediate states, decide for list membership and prefix
- **Notes:** Witness re-checked by hand: send, send (retransmit), recv (false,0), ack false, send, recv (true,1), ack true, recv the stale (false,0), giving out = [0,1,0]. Lesson: ABP's 1-bit sequence number needs FIFO; pair with the ABP safety hard. Distinct from the easy run: the point is a counterexample to safety. No automation finds the trace.

#### M228 · Stop-and-wait delivers everything under bounded loss

`stop_and_wait_bounded_loss_liveness` · medium · 15-20 min

- **Spec:** Synchronous rounds. State {i : ℕ, out : List α}. `round input dOK aOK t s`: if input[s.i]? = some m, the receiver appends m when dOK t ∧ s.out.length = s.i, and the sender advances i when dOK t ∧ aOK t; otherwise the state is unchanged. `run input dOK aOK : ℕ → St` with run 0 = ⟨0, []⟩ and run (t+1) = round … t (run t). Bounded fairness: `∀ t, ∃ u, t ≤ u ∧ u ≤ t + K ∧ dOK u ∧ aOK u`. Prove `∀ n, input.take n <+: (run … (n*(K+1))).out ∧ (run … (n*(K+1))).out <+: input`.
- **Constructs:** liveness as progress under bounded fairness, round counters, safety invariant out = take i ∨ out = take (i+1), monotonicity of i, induction on n
- **Notes:** The topic's only liveness medium. Solution path: invariant lemma by induction on t, monotonicity of i, and 'a good round in [t, t+K] increments i unless all is sent', then induction on n. Spec elaborates (draft). Nothing in the battery closes it.

#### M229 · Next hops chosen on shortest paths cannot loop

`loop_free_from_distance_labels` · medium · 10-15 min

- **Spec:** Given `c : V → V → ℕ` with `∀ u v, 0 < c u v`, labels `D : V → ℕ` with `D d = 0`, and a table `nh : V → V` with `nh d = d` that is consistent: `∀ v ≠ d, D v = c v (nh v) + D (nh v)`. Prove `(∀ v, nh^[D v] v = d) ∧ (∀ v k, 0 < k → nh^[k] v = v → v = d)`. Second theorem `zero_cost_loops`: ∃ c D nh on Fin 3 with `(∀ v ≠ 2, D v = c v (nh v) + D (nh v))`, `nh 2 = 2`, `D 2 = 0`, `nh 0 ≠ 0` and `nh^[2] 0 = 0`.
- **Constructs:** Function.iterate (f^[k]) and iterate_succ_apply', a decreasing potential D(nh^[k] v) + k ≤ D v, induction on k
- **Notes:** Key helper: `∀ k, nh^[k] v = d ∨ D (nh^[k] v) + k ≤ D v`; at k = D v the second case forces D w = 0 with w ≠ d, contradicting consistency and positive costs. Zero-cost witness `⟨fun _ _ => 0, fun _ => 0, ![1,0,2], ...⟩` (draft verified; `nh 0 ≠ 0` added so the witness is a genuine 2-cycle). Shows why positive link costs matter.

#### M230 · Updating routes destination-first keeps every packet delivered

`ordered_route_update` · medium · 15-20 min

- **Spec:** General type V with destination d. Old and new tables `old new : V → V` with `old d = d`, `new d = d` and ranks `ro rn : V → ℕ` with `∀ v ≠ d, ro (old v) < ro v` and `∀ v ≠ d, rn (new v) < rn v`. A set of updated switches `upd : V → Bool` is closed: `∀ v, upd v → v ≠ d → upd (new v) ∨ new v = d`. `mixed v := if upd v then new v else old v`. Prove `Delivers d mixed` where `Delivers d f := ∀ v, ∃ k, f^[k] v = d`. Second theorem: ∃ old new : Fin 3 → Fin 3 and upd with d = 2, Delivers 2 old ∧ Delivers 2 new ∧ ¬ Delivers 2 (mixed old new upd).
- **Constructs:** two-phase delivery argument, strong induction (Nat.strong_induction_on) on a rank, composing iterates (Function.iterate_add_apply), counterexample by an invariant on iterates
- **Notes:** Draft open question resolved: no bound on rn and no Fintype is needed. Phase 1: an updated node delivers by strong induction on rn (closure keeps it updated or at d). Phase 2: a non-updated node delivers by strong induction on ro (each hop reaches d, an updated node (phase 1), or a lower-ro non-updated node), gluing with iterate_add_apply. Witness: old = ![1,2,2], new = ![2,0,2], upd = (· = 1), giving the 0↔1 loop; non-delivery needs `∀ k, mixed^[k] 0 ∈ {0,1}`. Use a Bool predicate so the ∃ spec stays clean.

#### M231 · Count to infinity, and poisoned reverse

`count_to_infinity` · medium · 15-20 min

- **Spec:** Three nodes A=0, B=1, C=2 (the destination). After the B–C failure only A–B (cost 1) remains: `c u v := if (u.val,v.val) = (0,1) ∨ (u.val,v.val) = (1,0) then 1 else ⊤`. Plain DV starts from stale estimates `stale := ![2,1,0]`, `dv k := (round c 2)^[k] stale`. Prove `count_to_infinity : ∀ k, dv k 0 ≠ ⊤ ∧ dv k 1 ≠ ⊤ ∧ (k:ℕ∞)+1 ≤ dv k 0 ∧ (k:ℕ∞)+1 ≤ dv k 1`. Then with the frozen poisoned-reverse round `prRound nh D v := if v = 2 then 0 else univ.inf (fun u => c v u + (if nh u = v then ⊤ else D u))` and the frozen pre-failure next hops `nh := ![1,2,2]` (held fixed during the transient), prove `poisoned : ∀ k ≥ 2, (prRound nh)^[k] stale = ![⊤, ⊤, 0]`.
- **Constructs:** ℕ∞ arithmetic (WithTop.add_ne_top, gcongr, push_cast), Finset.inf over Fin 3 (Fin.univ_succ, Finset.inf_insert), Function.iterate_succ_apply', Function.iterate_add_apply, Function.iterate_fixed
- **Notes:** Reshaped prRound: the draft iterated (estimates, next hops) pairs without freezing a tie-break for the next-hop update; holding nh fixed is a frozen modeling choice (no alternative route exists, so next hops cannot change the outcome). Re-verified: `decide` proves the 2-round value and the fixed point, and the ∀ k ≥ 2 proof via Nat.exists_eq_add_of_le + iterate_add_apply + iterate_fixed compiles. count_to_infinity path (draft): `round D 0 = 1 + D 1`, `round D 1 = 1 + D 0` by simp, then induction. All 11 battery tactics fail separately on count_to_infinity (re-verified). try? per problem at authoring.

#### M232 · A NetKAT-style equational theory is sound

`netkat_equational_soundness` · medium · 15-20 min

- **Spec:** Over Packet := Fin 2 → ℕ with the set semantics of the warm-up (no star), frozen `inductive Eqv : Pol → Pol → Prop` has refl, symm, trans, union/seq congruence, seq_assoc, seq_union (left distributivity), union_drop, drop_seq, PA-MOD-FILTER (f←v; f=v ≡ f←v), PA-CONTRA (f←v; f=w ≡ drop for v≠w), PA-MOD-FILTER-COMM (f←v; g=w ≡ g=w; f←v for f≠g) and PA-MOD-MOD-COMM. Prove `Eqv.sound : Eqv p q → sem p = sem q`, and derive syntactically `rewrite : Eqv p₁ p₂` for p₁ = (dst←5; port←80); (dst=5 + dst=6) and p₂ = port←80; dst←5 (dst = field 0, port = field 1).
- **Constructs:** rule induction on an inductive equivalence, Set.ext under ⋃, Function.update_comm / update_of_ne, building a derivation from axioms (Eqv.trans chains)
- **Notes:** Re-verified: `induction h` with rfl/symm/trans, `simp [sem, ih1, ih2]` for congruences, `simp [sem, Function.update_comm h]` for mod_comm and `funext pk; ext x; simp [sem] <;> aesop` for the rest closes everything except mod_test_comm (needs Function.update_of_ne). So soundness is ~5-8 min; the derivation (seq_union, seq_assoc, mod_test_comm, mod_test, mod_test_ne, drop_seq, union_drop, mod_comm) carries the rest. grind and aesop on the whole theorem fail. Completeness is out of scope.

#### M233 · Multi-hop forwarding with NetKAT star

`netkat_star_reachability` · medium · 15-20 min

- **Spec:** Add `star p` with `sem (.star p) pk = ⋃ n, (fun S => ⋃ x ∈ S, sem p x)^[n] {pk}`. Prove `star_induct : pk ∈ S → (∀ x ∈ S, sem p x ⊆ S) → sem (.star p) pk ⊆ S`. On a 3-switch line with field 0 = switch and field 1 = vlan, take `hop := (sw=0; sw←1) + (sw=1; sw←2)` and prove `reach : pk 0 = 0 → Function.update pk 0 2 ∈ sem (.star hop) pk` and `isolation : pk 0 ≤ 2 → ∀ x ∈ sem (.star hop) pk, x 1 = pk 1 ∧ x 0 ≤ 2`.
- **Constructs:** Kleene star as a union of iterates, Set.mem_iUnion, induction over Function.iterate, invariant-based (safety) reasoning via star_induct, concrete reachability witnesses
- **Notes:** (draft) star_induct not closed by the battery. reach needs n = 2 explicitly plus Function.update_idem/update_comm. isolation is star_induct with S = {x | x 1 = pk 1 ∧ x 0 ≤ 2}.

#### M234 · A token-bucket shaper's output conforms to (b, r)

`token_bucket_shaper` · medium · 15 min

- **Spec:** Device state machine over the cycle counter t: `tok b r sent : ℕ → ℕ` with tok 0 = b and tok (t+1) = min b (tok t - sent t + r), where sent is any send pattern with `∀ t, sent t ≤ tok b r sent t`. Prove `∀ s t, s ≤ t → ∑ i ∈ Finset.Ico s t, sent i ≤ b + r * (t - s)`, i.e. the output has token-bucket arrival curve b + r·t.
- **Constructs:** recursively defined device state, ℕ subtraction under a ≤ hypothesis, Finset.sum_Ico_succ_top, Nat.le_induction with an accumulated invariant
- **Notes:** Strengthened claim: ∑ Ico s t sent + tok t ≤ tok s + r (t - s), by Nat.le_induction on t ≥ s, plus tok s ≤ b. TRAP: ℕ subtraction in tok. omega closes the arithmetic steps but not the induction. All 11 battery tactics fail separately (re-verified).

#### M235 · Backlog and delay bounds for a rate-latency server

`rate_latency_backlog_delay` · medium · 15-20 min

- **Spec:** Frozen: `Arrival A b r := ∀ s t, s ≤ t → A t - A s ≤ b + r*((t:ℝ) - s)`, `rl R T t := R * max ((t:ℝ) - T) 0`, and `Service A D β := ∀ t, ∃ s ≤ t, A s + β (t - s) ≤ D t` with A D : ℕ → ℝ. Assume 0 ≤ b, 0 ≤ r ≤ R and 0 ≤ T. Prove `backlog : A t - D t ≤ b + r*T`. With also 0 < R, Monotone A and τ : ℕ with `T + b/R ≤ τ`, prove `delay : A t ≤ D (t + τ)`.
- **Constructs:** ∃-form service curves, ℕ→ℝ casts (Nat.cast_sub, push_cast), case split on max, le_div_iff₀ / division bounds, monotone arrivals
- **Notes:** Backlog: case t − s ≤ T versus t − s > T (then (r − R)(t − s − T) ≤ 0). Delay: split on s > t (monotonicity, β ≥ 0) versus s ≤ t (R(t − s + τ − T) ≥ R(t − s) + b ≥ r(t − s) + b). Both fail try? and the battery (draft). The hard pay_bursts_only_once reuses delay as a milestone; it adds convolution and concatenation.

#### M236 · Lindley's recursion and Reich's backlog formula

`lindley_reich_backlog` · medium · 15-20 min

- **Spec:** A discrete-time queue drains c units per cycle: `lindley a c : ℕ → ℤ` (a : ℕ → ℤ, c : ℤ), with lindley 0 = 0 and lindley (t+1) = max (lindley t + a t - c) 0. Prove Reich's formula `lindley a c t = (range (t+1)).sup' nonempty_range_add_one (fun s => ∑ i ∈ Ico s t, (a i - c))`. Corollary: if `∀ s t, s ≤ t → ∑ i ∈ Ico s t, a i ≤ b + r*(t - s)` with 0 ≤ b and r ≤ c, then `lindley a c t ≤ b`.
- **Constructs:** Finset.sup' over range, Finset.le_sup' / sup'_le, Finset.sum_Ico_succ_top, le_antisymm induction over ℤ
- **Notes:** Path (draft, mostly verified): le_antisymm with sup'_le each way, le_sup', and shifting a t − c across sup' via `suffices … by linarith`. Use Finset.nonempty_range_add_one (nonempty_range_succ does not exist, re-verified). The max-of-suffix-sums shape is related to H018 (Kadane); the guide should point that out. What is new here is the queue reading and the token-bucket corollary. Not closed by try?.

#### M237 · Little's law on a finite sample path

`littles_law_sample_path` · medium · 15 min

- **Spec:** n customers with arrival and departure cycles `a d : Fin n → ℕ`, where `∀ i, a i ≤ d i ∧ d i ≤ T`. Prove the area identity `∑ t ∈ range T, (univ.filter (fun i => a i ≤ t ∧ t < d i)).card = ∑ i, (d i - a i)`: the time-integral of the number in system equals the total sojourn time (L·T = λT·W).
- **Constructs:** card as a sum of indicators (Finset.card_eq_sum_ones, sum_boole or card_filter), Finset.sum_comm, counting a filtered range as Ico (Nat.card_Ico)
- **Notes:** Double counting; per customer, (range T).filter (a i ≤ · ∧ · < d i) = Ico (a i) (d i). All 11 battery tactics fail separately (re-verified).

#### M238 · M/M/1: the chance that k or more packets are waiting is ρ^k

`mm1_queue_length_tail` · medium · 15-20 min

- **Spec:** Frozen: `noncomputable def p lam mu (hl : 0 < lam) (hlm : lam < mu) : unitInterval := ⟨1 - lam/mu, proof⟩`, so that `ProbabilityTheory.geometricMeasure (p …)` is the M/M/1 stationary queue-length law (P(N = n) = (1 − ρ) ρ^n with ρ = lam/mu; the hard proves this is the unique stationary law). Prove `tail : ∀ k : ℕ, (geometricMeasure (p lam mu hl hlm)).real {n | k ≤ n} = (lam/mu)^k`, the buffer-overflow law used to size a buffer.
- **Constructs:** ProbabilityTheory.geometricMeasure, Measure.real of a set, MeasureTheory.measureReal_compl, MeasureTheory.sum_measureReal_singleton, geometricMeasure_real_singleton, geom_sum_mul, unitInterval coercion
- **Notes:** RESHAPED from the draft's 'balance ∧ mean L = λ/(μ−λ)': the mean is exactly H055's milestone geometric_mean with p = 1 − λ/μ, and the balance half alone is closed by grind. Full solution compiled (~20 lines): {n | k ≤ n} = (↑(range k))ᶜ, measureReal_compl, ← sum_measureReal_singleton, geometricMeasure_real_singleton, real univ = 1 by simp, ← sum_mul, geom_sum_mul, linear_combination. TRAP: prove p ≠ 0 first (congrArg Subtype.val, div_eq_one_iff_eq). All 11 battery tactics fail (re-verified).

#### H137 · Alternating-bit protocol over lossy FIFO channels

`alternating_bit_protocol_safety` · hard · 1-2 h

- **Spec:** Frozen state {i : ℕ, sb rb : Bool, out : List α, dch : List (Bool × α), ach : List Bool}. Steps: send (i < length: dch := dch ++ [(sb, input[i])]); loseD/loseA (replace a channel by any Sublist); recv (dch = (b,m)::rest: dch := rest, ach := ach ++ [b], and if b = rb then out := out ++ [m] and flip rb); ack (ach = b::rest: ach := rest, and if b = sb then i := i+1 and flip sb). init = ⟨0, false, false, [], [], []⟩. Prove `abp_safe : ReflTransGen (Step input) init s → s.out <+: input ∧ s.out.length ≤ s.i + 1`.
- **Constructs:** inventing an inductive invariant, List.Pairwise as 'bits change at most once', Pairwise.sublist and pairwise_append, List.take/IsPrefix, a case split on rb = sb, induction on ReflTransGen
- **Milestones:**
  1. MILESTONE def Inv (input) (s) : Prop, the learner's invariant (body left as a hole), with inv_init : Inv input init
  2. pairwise_once : List.Pairwise (fun x y => x = b → y = b) is preserved by taking a Sublist and by appending b
  3. inv_step : Step input s t → Inv input s → Inv input t (six constructor cases)
  4. inv_safe : Inv input s → s.out <+: input ∧ s.out.length ≤ s.i + 1
- **Notes:** Solution path, one line: Inv = out = take out.length input ∧ i ≤ length ∧ (rb = sb → out.length = i ∧ all acks ≠ sb ∧ dch bits Pairwise(·=sb → ·=sb) ∧ every sb-bit packet carries input[i]) ∧ (rb ≠ sb → out.length = i+1 ∧ all dch bits = sb ∧ ach Pairwise(·=sb → ·=sb)); each step is list bookkeeping. Contrast with abp_breaks_under_reordering. Spec elaborates (draft); try? closed nothing.

#### H138 · Bellman–Ford distance vectors converge in n − 1 rounds

`distance_vector_convergence` · hard · 1.5-2 h

- **Spec:** General `n` nodes with costs `c : Fin n → Fin n → ℕ∞` and destination d. Frozen: `dv 0 v = if v = d then 0 else ⊤` and `dv (k+1) v = if v = d then 0 else univ.inf (fun u => c v u + dv k u)`; `pathCost : List (Fin n) → ℕ∞` (sum of c over consecutive pairs); `IsRoute d v p := p.head? = some v ∧ p.getLast? = some d`. Prove `dv_optimal k v : (∀ p, IsRoute d v p → p.length ≤ k+1 → dv k v ≤ pathCost p) ∧ (dv k v ≠ ⊤ → ∃ p, IsRoute d v p ∧ p.length ≤ k+1 ∧ pathCost p = dv k v)` and `dv_stable : n - 1 ≤ k → dv k = dv (n - 1)`.
- **Constructs:** induction on rounds with Finset.inf_le / exists_mem_eq_inf, ℕ∞ addition, list surgery to cut a cycle (nodup_iff_sublist, cons_sublist_iff, append_of_mem), pigeonhole List.Nodup.length_le_card, strong induction on route length
- **Milestones:**
  1. pathCost_append : pathCost (l ++ x :: m) = pathCost (l ++ [x]) + pathCost (x :: m)
  2. dv_antitone : dv (k+1) v ≤ dv k v
  3. cut_cycle : IsRoute d v p → ¬ p.Nodup → ∃ q, IsRoute d v q ∧ q.length < p.length ∧ pathCost q ≤ pathCost p
  4. simple_route : IsRoute d v p → ∃ q, IsRoute d v q ∧ q.Nodup ∧ pathCost q ≤ pathCost p (so q.length ≤ n)
- **Notes:** Solution path, one line: dv_optimal by induction on k (lower bound via inf_le on the first hop, attainment via exists_mem_eq_inf plus the IH); for k ≥ n−1 shorten the attained route to a simple one (≤ n nodes), so dv (n−1) ≤ dv k, and combine with antitone. List.not_nodup_iff does not exist (re-verified). Small fixed instance is count_to_infinity. Top of the band: if authoring runs over 2 h, ship pathCost_append proved or switch routes to `Fin (k+1) → Fin n`. Run try? per problem with a timeout at authoring.

#### H139 · Compiling conditional forwarding to a first-match flow table

`netkat_flow_table_compiler` · hard · 45-75 min

- **Spec:** Deterministic policies `Pol F := drop | act (mods : List (F × ℕ)) | ite f v p q` with `eval : Pol F → Packet F → Option (Packet F)` (applyMods folds Function.update). Flow table: `Rule := {pat : List (F × ℕ), action : Option (List (F × ℕ))}`, `Matches pat pk := ∀ fv ∈ pat, pk fv.1 = fv.2` (Decidable), `firstMatch` (first matching rule in list order), and `lookup tbl pk` (no match or a none action gives none, some ms gives some (applyMods ms pk)). The learner writes `compile : Pol F → List (Rule F)` (signature frozen, body a hole) and proves `compile_correct : ∀ p pk, lookup (compile p) pk = eval p pk`.
- **Constructs:** writing a compiler def, firstMatch over append (Option.or), guarding rules by prepending a test to every pattern, structural induction on policies, Decidable instance for a ∀-pattern
- **Milestones:**
  1. matches_cons : Matches ((f, v) :: pat) pk ↔ pk f = v ∧ Matches pat pk
  2. firstMatch_append : firstMatch (t₁ ++ t₂) pk = (firstMatch t₁ pk).or (firstMatch t₂ pk)
  3. firstMatch_guard : firstMatch (t.map (prepend (f, v))) pk = if pk f = v then (firstMatch t pk).map (prepend (f, v)) else none
- **Notes:** Solution path, one line: compile (ite f v p q) = guarded (compile p) ++ [⟨[(f,v)], none⟩] ++ compile q; the catch-all drop guard stops f=v packets falling through to q's rules. Verified in the draft. No trivial solution: table semantics is fixed and actions cannot depend on the packet. Battery and try? fail with compile as sorry.

#### H140 · Network calculus: tandem servers pay the burst only once

`pay_bursts_only_once` · hard · 1-1.5 h

- **Spec:** Arrival, rl and Service as in rate_latency_backlog_delay, plus `conv f g t := (range (t+1)).inf' nonempty_range_add_one (fun s => f s + g (t - s))`. Prove `concat : Service A D₁ β₁ → Service D₁ D₂ β₂ → Service A D₂ (conv β₁ β₂)`; `conv_rl (0 ≤ R₁) (0 ≤ R₂) (0 ≤ T₁) (0 ≤ T₂) : rl (min R₁ R₂) (T₁+T₂) t ≤ conv (rl R₁ T₁) (rl R₂ T₂) t`; and `e2e_delay`: if A is monotone with Arrival A b r, 0 ≤ r ≤ min R₁ R₂, 0 < min R₁ R₂, 0 ≤ T₁, T₂, 0 ≤ b, and τ : ℕ with τ ≥ T₁ + T₂ + b / min R₁ R₂, then `A t ≤ D₂ (t + τ)`.
- **Constructs:** min-plus convolution as Finset.inf', Finset.inf'_le / le_inf', composing ∃-form service guarantees, ℕ-subtraction reindexing (t − s₁) − (s₂ − s₁) = t − s₂, max-of-sums inequalities, reuse of a single-node bound
- **Milestones:**
  1. service_mono : Service A D β → (∀ t, β' t ≤ β t) → Service A D β'
  2. max_add_max : max (a + b) 0 ≤ max a 0 + max b 0, and rl monotone in the rate
  3. single_node_delay : the rate-latency delay bound (statement of the medium's delay theorem)
- **Notes:** Solution path, one line: concat by chaining the two witnesses and inf'_le at index s₂ − s₁; conv_rl by le_inf' and a two-case max argument; e2e = concat + conv_rl + service_mono + single_node_delay with R = min R₁ R₂, T = T₁ + T₂. Domain point: b appears once, not once per hop. All theorems fail try? (draft).

#### H141 · M/M/1 has a stationary law iff λ < μ, and it is geometric

`mm1_stability_and_uniqueness` · hard · 45-75 min

- **Spec:** Frozen Balance (generator balance equations, see modeling rules) and `IsStationary lam mu π := (∀ n, 0 ≤ π n) ∧ HasSum π 1 ∧ Balance lam mu π`. For 0 < lam and 0 < mu prove `mm1_stable_iff : (∃ π, IsStationary lam mu π) ↔ lam < mu`, and for lam < mu prove `mm1_unique : IsStationary lam mu π → π = fun n => (1 - lam/mu) * (lam/mu)^n`.
- **Constructs:** deriving cut equations from global balance by induction, closed form by induction, HasSum.unique, hasSum_geometric_of_lt_one.mul_left, non-summability via Summable.tendsto_atTop_zero, case split on π 0 = 0
- **Milestones:**
  1. geom_stationary : lam < mu → IsStationary lam mu (fun n => (1 - lam/mu) * (lam/mu)^n)
  2. cut : Balance lam mu π → ∀ n, mu * π (n+1) = lam * π n
  3. closed_form : Balance lam mu π → ∀ n, π n = (lam/mu)^n * π 0
  4. unstable : mu ≤ lam → ¬ ∃ π, IsStationary lam mu π (π 0 = 0 forces π ≡ 0, contradicting HasSum π 1; π 0 > 0 contradicts π n → 0 since π n ≥ π 0)
- **Notes:** Solution path, one line: cut by induction (n = 0 is the first balance equation, the step subtracts the IH), then closed_form; ⇐ by geom_stationary (normalization from the easy, balance by field_simp/ring; grind closes the balance part alone, fine for a milestone); uniqueness: HasSum π 1 and HasSum (ρ^n π0) (π0/(1−ρ)) give π0 = 1 − ρ by HasSum.unique. Since the medium no longer proves balance, geom_stationary is added as a milestone here. try? fails on both main theorems (draft). Differs from topic 06's 2-state chain (infinite state space, summability, stability threshold).

#### H142 · AIMD congestion control converges to fairness

`aimd_fairness` · hard · 1-1.5 h

- **Spec:** Two flows share a bottleneck of capacity C ≥ 0. Each cycle, `step α β C x := if C < x.1 + x.2 then (β * x.1, β * x.2) else (x.1 + α, x.2 + α)` (noncomputable def over ℝ × ℝ), and `run t := (step α β C)^[t] x₀`. For 0 < α, 0 < β < 1 and x₀ ≥ 0 componentwise, prove `aimd_fair : Tendsto (fun t => (run t).1 - (run t).2) atTop (𝓝 0)` and `aimd_bounded : ∀ t, (run t).1 + (run t).2 ≤ max (x₀.1 + x₀.2) (C + 2α)`.
- **Constructs:** an iterated state machine over ℝ × ℝ, invariants (nonnegativity, the difference evolves as δ or βδ), bounded-window liveness (a congestion event within N cycles), tendsto_pow_atTop_nhds_zero_of_lt_one, squeeze_zero / Metric.tendsto_atTop
- **Milestones:**
  1. nonneg : 0 ≤ (run t).1 ∧ 0 ≤ (run t).2
  2. diff_step : |δ (t+1)| = |δ t| ∨ |δ (t+1)| = β * |δ t|, where δ t = (run t).1 − (run t).2
  3. congestion_soon : ∀ t, ∃ u, t ≤ u ∧ u < t + N ∧ C < (run u).1 + (run u).2, with N = ⌈C / (2α)⌉₊ + 2
  4. contract : ∀ k t, k * N ≤ t → |δ t| ≤ β^k * |δ 0|
- **Notes:** Solution path, one line: without congestion the sum grows by 2α per cycle, so a decrease comes within N cycles; |δ| never increases and shrinks by β at each decrease; finish with exists_pow_lt_of_lt_one and an ε-N argument (or squeeze_zero). Chiu–Jain: AIAD and MIMD preserve unfairness (cheatsheet only). try? fails (draft). Defs need noncomputable (Real.decidableLT).

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| ReflTransGen API | yes | (draft) #check Relation.ReflTransGen.single / .tail / .head / .trans / .head_induction_on / .rec / .lift resolve; warm-up run `ReflTransGen.tail (... (ReflTransGen.single (Step.send init)) ...) (Step.recv _ m rfl)` compiled |
| Record-update syntax in Step constructors (re-verified) | yes | Re-verified: `{ s with a := 1, b := 2,\n  c := 3 }` gives 'unexpected identifier; expected }' both in a def and in an inductive constructor; `{ s with\n  a := 1\n  b := 2 }` (newline-separated, no commas) compiles |
| ABP-over-reordering counterexample trace (feasibility) | yes | (draft) 8-step `ReflTransGen.head (Step.send _ (by decide)) <\| ... <\| ReflTransGen.refl; exact ⟨_, h, by decide⟩` compiled; trace re-checked by hand: send, send, recv (false,0), ack false, send, recv (true,1), ack true, recv stale (false,0) gives out = [0,1,0] |
| Stop-and-wait / ABP / liveness specs typecheck | yes | (draft) M_sw.safe, M_live.all_delivered (round/run with `match input[s.i]? with`), H_abp.abp_safe (loseD via `l.Sublist s.dch`) elaborate with sorry |
| ENat and Finset.inf for distance vectors | yes | (draft) top_add, add_top, WithTop.add_ne_top, ENat.coe_le_coe, Finset.inf_le, Finset.le_inf, Finset.exists_mem_eq_inf, Finset.inf_insert, Fin.univ_succ resolve. Re-verified: `round_le` solution `unfold round; rw [if_neg hv]; exact Finset.inf_le (Finset.mem_univ u)` compiles |
| decide on small ℕ∞ instances (re-verified) | yes | Re-verified with `noncomputable def round` over Finset.univ.inf on ℕ∞: `example : dv 3 0 = 4 := by decide` and `example : dv 2 1 = 3 := by decide` compile |
| Poisoned reverse with frozen next hops (re-verified, reshaped) | yes | `noncomputable def prRound (nh) (D) (v) := if v = 2 then 0 else univ.inf (fun u => c3 v u + (if nh u = v then ⊤ else D u))`; `(prRound ![1,2,2])^[2] stale = ![⊤, ⊤, 0] := by decide` and the fixed point by decide compile; full `∀ k ≥ 2` proof via Nat.exists_eq_add_of_le, Function.iterate_add_apply, Function.iterate_fixed compiled |
| Count-to-infinity: automation battery (re-verified) | yes | Each of simp, simp_all, aesop, grind, norm_num, decide, omega, linarith, nlinarith, positivity, exact? run separately on `∀ k, dv k 0 ≠ ⊤ ∧ dv k 1 ≠ ⊤ ∧ (k:ℕ∞)+1 ≤ dv k 0 ∧ (k:ℕ∞)+1 ≤ dv k 1`: all fail (note: the draft's `first \| simp \| ...` style probe is unreliable because simp makes progress; run each tactic in its own example) |
| Iterates | yes | Function.iterate_succ_apply', iterate_add_apply, Function.iterate_fixed : f x = x → ∀ n, f^[n] x = x resolve (iterate_fixed re-checked) |
| List lemmas for protocol invariants and walks | yes | (draft) List.prefix_append, prefix_iff_eq_take, take_add_one, Pairwise.sublist, pairwise_append, Sublist.trans, erase_sublist, append_of_mem resolve. Re-verified: List.nodup_iff_sublist : l.Nodup ↔ ∀ a, ¬[a, a].Sublist l and List.Nodup.length_le_card : l.Nodup → l.length ≤ Fintype.card α |
| List.not_nodup_iff (re-verified) | **no** | Re-verified: Unknown constant `List.not_nodup_iff`; use List.nodup_iff_sublist + List.cons_sublist_iff + List.append_of_mem for cycle cutting |
| Finset.nonempty_range_succ / Finset.range_succ (re-verified) | **no** | Re-verified: both Unknown constant; `Finset.nonempty_range_add_one : (range (n + 1)).Nonempty` exists; use it and Finset.range_add_one |
| Finset.inf'/sup' over range (min-plus, Reich) | yes | (draft) Finset.inf'_le, le_inf', exists_mem_eq_inf', le_sup', sup'_le, Finset.sum_Ico_succ_top resolve; Reich induction compiled except one le_trans argument order |
| Sums, telescoping and double counting | yes | (draft) Finset.sum_range_succ, sum_Ico_consecutive, sum_comm, sum_boole, card_eq_sum_ones, Nat.card_Ico, card_filter resolve. Re-verified battery: all 11 tactics fail separately on the Little's-law area identity and on the token-bucket bound |
| Geometric series and HasSum (re-verified) | yes | Re-verified: hasSum_geometric_of_lt_one : 0 ≤ r → r < 1 → HasSum (fun n => r ^ n) (1 - r)⁻¹; tsum_coe_mul_geometric_of_norm_lt_one : ‖r‖ < 1 → ∑' n, ↑n * r ^ n = r / (1 - r) ^ 2 |
| Mathlib geometric law (re-verified, with correction) | yes | Re-verified: ProbabilityTheory.geometricMeasure : unitInterval → Measure ℕ; geometricMeasure_real_singleton : p ≠ 0 → (geometricMeasure p).real {n} = (1 - ↑p) ^ n * ↑p; hasSum_one_geometricMeasure; integral_geometricMeasure. CORRECTION: `def p lam mu hl hlm : unitInterval := ⟨1 - lam/mu, _⟩` fails with 'depends on Real.instDivInvMonoid'; it must be `noncomputable def` |
| M/M/1 tail law P(N ≥ k) = ρ^k (new, full solution compiled) | yes | Compiled: rewrite {n \| k ≤ n} = (↑(range k))ᶜ, then `MeasureTheory.measureReal_compl (Finset.measurableSet _)`, `← MeasureTheory.sum_measureReal_singleton`, geometricMeasure_real_singleton, `(geometricMeasure q).real Set.univ = 1 := by simp`, `← Finset.sum_mul`, geom_sum_mul, linear_combination; p ≠ 0 via congrArg Subtype.val + div_eq_one_iff_eq. All 11 battery tactics fail on the statement. (Finset.sum_measureReal_singleton does not exist; the name is MeasureTheory.sum_measureReal_singleton) |
| M/M/1 mean is already in topic 06 | **no** | lean/hard/06_probability_and_statistics/H055_.../problem.lean milestone `geometric_mean (p) (hp : p ≠ 0) : ∫ n, (n : ℝ) ∂(geometricMeasure p) = (1 - p) / p`; the draft medium's mean L = λ/(μ−λ) is this with p = 1 − λ/μ, so the medium was reshaped to the tail law |
| geometricPMFReal | yes | Re-verified: exists but deprecated ('Use ProbabilityTheory.geometricMeasure instead'); do not use in specs |
| CTMC / Markov chain / queueing in Mathlib | **no** | (draft) grep of Mathlib for MarkovChain\|BirthDeath\|ContinuousTimeMarkov\|queueing: no matches; M/M/1 is modeled through frozen balance equations |
| Limits for AIMD | yes | (draft) tendsto_pow_atTop_nhds_zero_of_lt_one, squeeze_zero, exists_pow_lt_of_lt_one, Metric.tendsto_atTop resolve; ℝ-branching defs need noncomputable |
| Set-valued NetKAT semantics | yes | Re-verified: `def sem : Pol → Packet → Set Packet` with seq `⋃ x ∈ sem p pk, sem q x` compiles over Packet := Fin 2 → ℕ |
| NetKAT Eqv soundness: how much automation does (re-verified) | yes | `induction h with \| refl => rfl \| symm _ ih => exact ih.symm \| trans _ _ ih1 ih2 => exact ih1.trans ih2 \| union_cong/seq_cong => simp [sem, ih1, ih2] \| mod_comm f g v w h => funext pk; simp [sem, Function.update_comm h] \| _ => funext pk; ext x; simp [sem] <;> aesop` closes every case except mod_test_comm (left goal `pk g = Function.update pk f v g`, needs Function.update_of_ne). grind and aesop on the whole theorem fail. So soundness is ~5-8 min and the derivation carries the rest of the medium |
| First-match flow-table compiler (feasibility) | yes | (draft) compile (.ite f v p q) := (compile p).map (prepend (f,v)) ++ [⟨[(f, v)], none⟩] ++ compile q; firstMatch_append and compile_correct proved |
| Pigeonhole / counting for Clos | yes | Re-verified: Finset.exists_mem_notMem_of_card_lt_card : #s < #t → ∃ e ∈ t, e ∉ s. (draft) card_union_le, card_image_le, filter_insert, card_insert_of_notMem resolve |
| Tier honesty battery (draft, partially re-run) | yes | Draft: no medium/hard main spec closed by simp, simp_all, aesop, grind, norm_num, decide, omega, linarith, nlinarith, positivity, fun_prop, exact?. Re-run here per tactic in separate examples on count_to_infinity, Little's law, token bucket, M/M/1 tail: all fail. try? on the routing file timed out in the draft; re-run per problem at authoring |
| NetKAT packet axioms as a standalone medium | **no** | (draft) `funext pk; ext x; simp [sem] <;> aesop` closes most single axioms, so one axiom is the easy warm-up and the medium is Eqv soundness by rule induction plus a derivation |

**Open questions for the topic pilot:**

- IDs: the 4 warm-ups need easy IDs after E127 and after the warm-ups of topics 11-13; mediums and hards are numbered after topic 13's block.
- 14 mediums is over the target of about 10. Each one teaches something distinct, so none is padding. If the set must shrink, the weakest are lindley_reich_backlog (its technique is close to H018 Kadane, and its theme to rate_latency_backlog_delay) and abp_breaks_under_reordering (it could become a second theorem of the ABP hard).
- try? timed out (>900 s) on the draft's combined routing file. Run try? per problem, with a timeout, at authoring time for count_to_infinity, loop_free_from_distance_labels, ordered_route_update and distance_vector_convergence. The other 11 battery tactics were re-run on count_to_infinity and all fail.
- distance_vector_convergence is at the top of the hard band. If authoring shows it runs over 2 h, ship pathCost_append proved or change the route representation.
- Overlap with the planned Dafny topic 12 (ABP, distance vector) is intentional, for cross-language comparison. Should these carry a shared [Rnn] tag, or stay language-specific because the Lean versions add liveness and convergence?
- M/M/1 is modeled through frozen generator balance equations, because Mathlib has no CTMCs. ProbabilityTheory.geometricMeasure appears in the tail medium. Confirm that this counts as 'using Mathlib probability'.

<details><summary>Reviewer's changes to the draft</summary>

- mm1_stationary_law_and_mean -> mm1_queue_length_tail (medium). The mean L = λ/(μ−λ) is H055's milestone geometric_mean with p = 1 − λ/μ, so asking for it again would duplicate H055. The balance half is closed by grind on its own. The new statement is the buffer-overflow law P(N ≥ k) = (λ/μ)^k under geometricMeasure. A full solution compiled, and all 11 battery tactics fail on it.
- mm1_stability_and_uniqueness: added the milestone geom_stationary, because the medium no longer proves that the geometric law satisfies balance.
- Corrected features_checked: the def `p : unitInterval := ⟨1 - lam/mu, _⟩` must be `noncomputable` (Real.instDivInvMonoid). The draft said it compiled as a plain def.
- stop_and_wait_sequence_numbers: the H3 invariant in the draft is not inductive. A recv of (j, m) with j > out.length would add j to asent. Added `p.1 ≤ i` for every p ∈ dsent, and wrote out the recv update exactly.
- ordered_route_update: closed the open question about the bound M. A two-phase strong induction (first on rn for updated nodes, then on ro for the rest) works for a general V with no Fintype and no bound, so the spec now states a general V and gives the exact rank hypotheses.
- count_to_infinity: froze the poisoned-reverse round with fixed pre-failure next hops (`prRound nh D`). The draft iterated (estimate, next-hop) pairs without saying how next hops update or how ties break. Re-verified: decide proves the 2-round value and the fixed point, and a full ∀ k ≥ 2 proof compiled.
- loop_free_from_distance_labels: added `nh 0 ≠ 0` to zero_cost_loops so the witness must be a genuine 2-cycle.
- netkat_equational_soundness: re-measured the automation. Rule induction with per-case simp/aesop closes everything except mod_test_comm (which needs Function.update_of_ne), and grind and aesop fail on the whole theorem. It stays medium because the syntactic derivation is most of the work. The card notes Function.update_of_ne.
- lindley_reich_backlog: noted the related technique in H018 (Kadane) so the guide can point to it. Kept, because the queue reading and the token-bucket corollary are new.
- clos_strict_nonblocking: the counting step needs only card_image_le, not link injectivity. Updated the constructs and notes.
- pay_bursts_only_once: added the missing sign hypotheses 0 ≤ T₁, T₂ and 0 ≤ r to conv_rl and e2e_delay. Also wrote max_add_max with the inequality in the direction the proof uses.
- Modeling rule on record updates: re-verified that a comma followed by a line break fails to parse, and recorded that the newline-separated form without commas works.
- features_checked: re-verified geometricMeasure_real_singleton, integral_geometricMeasure, hasSum_one_geometricMeasure, hasSum_geometric_of_lt_one, tsum_coe_mul_geometric_of_norm_lt_one, Function.iterate_fixed, List.nodup_iff_sublist, List.Nodup.length_le_card, Finset.exists_mem_notMem_of_card_lt_card and Finset.nonempty_range_add_one. Confirmed that List.not_nodup_iff, Finset.nonempty_range_succ, Finset.range_succ and Finset.sum_measureReal_singleton are missing; the measure lemma is MeasureTheory.sum_measureReal_singleton.
- Tier honesty: the draft's `first | simp | ...` style probes are unreliable, because simp makes progress and ends the `first` without closing the goal. Re-ran each of the 11 tactics in its own example on count_to_infinity, Little's law, the token bucket and the M/M/1 tail. None closed a goal.
- Scope: says that topic 06 already covers the geometric mean (H055).

</details>
