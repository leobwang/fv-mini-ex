# Lean 19 · Randomized algorithms and economics

Catalog section for `lean/medium|hard/19_randomized_algorithms_and_economics/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (fixed by the pilot: E157–E160, M289)

- **Layout.** Each problem has four files: `problem.lean`, `solution.lean`, `guide.lean`, `cheatsheet.md`. The only import is `import Mathlib`. Namespaces are `M###`/`H###`, and `M###Guide` for the guide. Header line: `ID | title | time | tags, mathlib`, then `GOAL`, `BANNED:` if needed, and `GUIDE`. The solution differs from the problem only after `-- END SPEC`: proofs, `-- WHY:` comments, optional extra `example`s.
- **Frozen spec.** Definitions and each theorem statement sit in their own `-- BEGIN SPEC`/`-- END SPEC` regions, and the SKELETON comment goes between them. Statements end in `:=` with `sorry` below `END SPEC`. The learner found the missing `by` unexplained, so say in Part 1 of the card: "replace `sorry` with `by`, and write the tactics indented below it".
- **Naming.** Types and Props are capitalized (`Tok`, `Blocks`, `Stable`), functions are camelCase (`naiveShuffle`, `copyN`, `util0`), theorems are snake_case. Do not shadow Mathlib names (`addItem`, not `insert`). Definitions that build a `PMF` or use `if` on `ℝ` are `noncomputable def`.
- **Randomized algorithms.** Write a pure function of the draws plus its output law, as in `naive r` and `naiveShuffle := (PMF.uniformOfFintype (Fin 3 → Fin 3)).map naive`. Independent uniform draws are one uniform function `Fin k → Fin n`. Loops use `PMF.bind`. The uniform target is `PMF.uniformOfFintype _`. A deck is `Equiv.Perm (Fin n)`; `*` applies its rightmost factor first, so state this and the direction of the permutation in the GOAL.
- **Matching.** Rank tables are `Fin k → Fin k → ℕ` as `![![..], ..]`, 0 = best. The ranker comes first: `mrank m w`, `wrank w m`. `μ` maps man → wife. `Blocks μ m w := μ m ≠ w ∧ mrank m w < mrank m (μ m) ∧ ∀ m', μ m' = w → wrank w m < wrank w m'`, and `Stable μ := ∀ m w, ¬ Blocks μ m w`. M300, M301 and H176 keep this vocabulary, with the definitions from their own catalog entries.
- **Auctions.** `util0 (v b0 b1 : ℝ) : ℝ := if b1 ≤ b0 then v - b1 else 0`: value first, then bids by index. Ties go to the lowest index, a loser gets 0, and values are not assumed nonnegative. Dominance is `util (deviation) ≤ util (truth)` under `∀` over value, deviation and rival bids. Follow the catalog where it changes the types or the order (M297 `util x pay v b`; H175 ℕ bids, ℤ utility).
- **LZ77.** M296 and H174 copy `Tok`, `copyN`, `step`, `decode` byte for byte from E160's SPEC region. `Tok (α : Type)` has `lit (a : α)` and `copy (dist len : ℕ)`. The functions take `{α : Type} [Inhabited α]`. `copyN out dist : ℕ → List α` recurses on the length, `step out : Tok α → Option (List α)`, and `decode ts := ts.foldlM step []`. An invalid copy gives `none`.
- **SKELETON.** Header `SKELETON · theorem_name`, then numbered steps in words with entry numbers right-aligned (`R3 → R4 → R5`). Give a checkpoint state after the hard steps, exactly as Lean prints it, with long parts as `(…)`. Mark optional steps "Optional" and say why. Never print a number or witness the learner must find.
- **Hints.** H1 is the idea, H2 the route by entry number, H3 near-code. The answer (such as a count) appears in H3 only. The learner took M289's count from a trap in the card, so check card traps and quoted states for such leaks.
- **Guide.** Part R has one `example` per tactic or lemma, with typed placeholders, `P (…)` for the rest of the goal, and `h` to finish. For context steps use a goal `G` and `g : … → G`. Part W has worked combinations. If most steps act on a hypothesis, say "add `at h1`" at the top of the guide and the card.
- **Placeholder objects** (never the exercise's own): `coin : PMF Bool`, two flips `Bool × Bool`, `Equiv.Perm Bool`; envy over three items (`value`, `Envies`, `EnvyFree`) for matching; `shipping c x` for `if` payoffs; a bank account (`Op`, `act`, `balance`) for `foldlM` in `Option`; `doubling` for lists that read their own end.
- **Card.** Order: Assumed/New here, How to read an entry, Reading the goals, one Part per theorem, Traps, Cheatsheet table. Every `⊢` cell must be a state reached in `guide.lean` (`tools/guide_sync.py` checks). Quote real error messages in Traps.
- **PMF route (M289).** `DFunLike.congr_fun h b` → `rw [PMF.map_apply, tsum_fintype]` → `simp only [PMF.uniformOfFintype_apply]` → `rw [← Finset.sum_filter, Finset.sum_const]` → count by `decide`. Use `simp only` for the uniform weight because `rw` cannot go under `∑`. `PMF.map_apply` gives `b = f a`, output on the left; a count stated as `f a = b` is true, but `rw [hc]` does not find it.
- **Finding a count.** `decide` on a wrong count says only that the proposition is false. The card must show `#eval (Finset.univ.filter fun r => …).card`, outside the SPEC regions, to be deleted afterwards.
- **`ℝ≥0∞`.** `norm_num` proves numeral equations such as `(↑(Nat.factorial 4))⁻¹ = 1 / 24`, but does not refute false ones: it stops at `4 * 27⁻¹ = 6⁻¹`. Apply `congrArg ENNReal.toReal h1` first, then `norm_num at h2`, which also moves `toReal` inwards. `norm_num` knows the sizes of `Fin 3` and `Fin 3 → Fin 3`, but not of `Equiv.Perm`: use `rw [Fintype.card_perm]`. After that, plain `simp` needs `Nat.factorial` by name.
- **`decide`.** It has no `Decidable` instance for a Prop you defined: `unfold` first, outer name first (`unfold Stable Blocks`). It refuses goals with variables; `rfl` still works if the computation never inspects them. On a false closed goal its message is clearer than `rfl`'s.
- **Payoffs.** `intro`, `unfold`, then `split_ifs <;> linarith` (not `;`, which reaches only the first goal). `split_ifs` fails before `unfold` or `intro`. `split_ifs with` hands out names in goal order, so two `if`s with four goals need three names. `linarith` reads `¬a ≤ b` as `b < a`.
- **Folds in `Option`.** One token: `rw [List.foldlM_cons, Option.bind_eq_bind, step, Option.bind_some]`; for a copy, put `if_pos hc` before `Option.bind_some`; a failed step ends with `if_neg hc`, then `Option.bind_none`. Plain `simp` makes no progress unless the definitions are named.
- **One-shot automation.** `aesop` closes E157; `grind` and `try?` each close E159, where they are banned. Test each new theorem against the tier tactics, then either ban what closes it or say in Traps why the manual route is worth doing.


**Scope:** Topic 19 covers randomized algorithms and algorithmic economics in Lean 4 + Mathlib. On the randomized side, the output distribution of a sampling or testing algorithm is written as a Mathlib `PMF` and proved uniform, or its error is bounded: shuffles, reservoir sampling, amplification, the von Neumann extractor, polynomial identity testing and Freivalds. The topic also covers sketches (count-min never underestimates, and its tail bound under a random hash) and lossless coding (Kraft sums, 3-symbol Huffman optimality, LZ77 with overlapping copies, the LZ77 round trip). On the economics side it covers mechanism design (second-price/Vickrey auctions, threshold/Myerson payments), matching markets (Gale–Shapley, stable roommates), mixed Nash equilibrium, fair division (cut-and-choose as a maxmin guarantee) and selfish routing (price of anarchy 4/3). Boundaries: generic measure-theoretic probability belongs to topic 06 (Markov/Chebyshev, LLN, H054 random-permutation fixed points, M083 the PMF monad). Prefix-free decoding from a code tree is already H016 (topic 02), so coding here means lengths, optimality and LZ77. One-time-pad secrecy is topic 16 and pricing/Kelly is topic 18; neither is used here.

**Libraries and features:** Mathlib only (`import Mathlib`, tag `mathlib`).
- PMF: `PMF`, `PMF.uniformOfFintype`, `PMF.uniformOfFintype_apply`, `PMF.pure`/`pure_apply`, `PMF.bind`/`bind_apply`, `PMF.map`/`map_apply`, `PMF.bind_pure_comp`, `PMF.map_comp`, `PMF.ext`, `PMF.tsum_coe`, `PMF.apply_ne_top`, `PMF.toOuterMeasure_uniformOfFintype_apply`, `tsum_fintype`, `tsum_bool`.
- ℝ≥0∞: `ENNReal.toReal_eq_toReal_iff'`, `ENNReal.toReal_add`, `ENNReal.div_le_iff`, `ENNReal.mul_inv`, `ENNReal.inv_two_add_inv_two`, `ENNReal.pow_le_pow_left` or `gcongr` (NOT `pow_le_pow_left`, which does not exist at the pin), `finiteness`.
- Permutations: `Equiv.Perm`, `Equiv.swap`, `Equiv.Perm.decomposeFin` (+ `_symm_apply_zero`/`_symm_apply_succ`), `Fintype.card_perm`, `Fintype.card_congr`.
- Counting: `Finset.filter`, `Finset.card_le_card`, `Finset.card_nbij'`, `Finset.card_le_card_of_injOn`, `Finset.card_filter_add_card_filter_not` (the old name `filter_card_add_filter_neg_card_eq_card` is deprecated), `Fintype.card_fun`, `Fintype.card_le_of_injective`, `Equiv.piSplitAt`, `Fin.addCommGroup`, `Finset.sum_comm`, `Finset.sum_boole`, `Finset.sum_update_of_mem`, `Finset.add_sum_erase`, `Finset.sum_nonpos`.
- Lattice ops: `Finset.inf'`/`le_inf'`/`inf'_le`, `Finset.sup`/`le_sup`/`sup_le`/`exists_mem_eq_sup`, `Finset.exists_max_image`.
- Polynomials: `Polynomial.card_roots'`, `Polynomial.mem_roots`, `Multiset.toFinset_card_le`, `Polynomial.natDegree_sub_le`.
- Matrices: `Matrix.mulVec` (`*ᵥ`), `⬝ᵥ` (needs `open Matrix`), `Matrix.mulVec_mulVec`, `Matrix.sub_mulVec`, `stdSimplex`.
- Analysis: `intermediate_value_Icc`, `ContinuousOn`, `MonotoneOn`.
- Lists and relations: `List.foldl`, `List.foldlM` (+ `foldlM_cons`/`foldlM_nil`), `List.count`, `List.countP`, `List.getD` (+ `getD_append`), `List.Perm.sum_eq`, `Relation.ReflTransGen` (+ `head_induction_on`, `tail`), `Function.update`.
- Do NOT use `PMF.bernoulli`: it is deprecated at the pin in favour of `ProbabilityTheory.bernoulliMeasure`.

**Modeling rules** (every problem in this topic states these):

- A randomized algorithm denotes a `PMF` (Mathlib's discrete distribution, values in ℝ≥0∞). Random choices are `PMF.uniformOfFintype` on a finite type. Sequencing is `PMF.bind`/`PMF.map` (or `do`). Uniformity is stated as equality with `PMF.uniformOfFintype _` or as pointwise values. Event probabilities are `(PMF.uniformOfFintype X).toOuterMeasure {x | ...}`.
- Never use floats. Probabilities are in ℝ≥0∞ (PMF) or in ℝ (explicit finite averages). Weights and counters are ℕ. Kraft sums are in ℚ. Money is ℝ, except in the n-bidder Vickrey problem, where bids and values are ℕ (integer cents) and utility is ℤ.
- Biased coins are an arbitrary `c : PMF Bool` with hypotheses such as `c true ≠ 0`. `PMF.bernoulli` is deprecated at the pin and must not appear.
- A loop that repeats until success (the von Neumann extractor) is modelled by its fixed-point equation: any `p : PMF Bool` with `step c p = p`. It is not a fuel loop. The card says so, and the solution shows that the hypothesis can be satisfied (the uniform coin is a fixed point).
- A random hash function is a uniformly random function `U → Fin w` over a `Fintype U` with `[NeZero w]`. It is fully random, not a pairwise-independent family. In the sketch-probability problem, `E` and `Pr` are spec-level finite averages over all such functions, in ℝ, defined in the frozen spec. Binders are annotated `fun h : U → Fin w => ...`.
- Solve fixed small instances first: a 3-card shuffle, a 2×2 marriage market, 4 roommates, 2 bidders, the 2-link Pigou network, 3-symbol Huffman. General n comes in the hard problems.
- Preferences are strict rankings with 0 = best. Fixed instances use explicit rank tables `Fin k → Fin k → ℕ` and a total matching function `Fin k → Fin k` (man → woman, or an involution for roommates). The Gale–Shapley machine uses `Fin n ≃ Fin n` per agent and stores the matching as woman → `Option` man. 'Blocking pair' and 'stable' are frozen spec definitions in each problem.
- Gale–Shapley is a nondeterministic state machine. The state is `next : Fin n → ℕ` (proposals made) and `fiance : Fin n → Option (Fin n)`. A `Step` lets any free man with `next m < n` propose to his next choice, and `next m` is incremented whether or not he is accepted. The woman accepts iff she is free or strictly prefers him (by `wrank`). Reachability is `Relation.ReflTransGen (Step P) init`. Termination is a progress bound plus a reachable stuck state; correctness holds at every reachable stuck state. The medium and the hard share this spec text byte for byte.
- Auctions are single-item with quasi-linear utility: (value − price) if the bidder wins, else 0. A dominant strategy is quantified over all other bids and all own deviations. Tie-breaking is frozen: the highest bid wins and ties go to the lowest index. The second price is `(univ.erase i).sup b` (0 when the bidder is alone).
- LZ77 is a frozen named subset. Tokens are `lit a | copy dist len`. A copy is valid iff 1 ≤ dist ≤ current output length, and it copies one symbol at a time from `dist` back, so it may overlap what it has just written. There is no window limit in the decoder. `decode` is `List.foldlM step []` in `Option`. These definitions are frozen once, in the LZ77 easy warm-up, and reused verbatim by the medium and the hard. The compressor (hard only) is greedy with window W, maximum match L and minimum match 2.
- Selfish routing: n parallel links, one unit of demand, affine latencies `a i * f i + c i` with `a i, c i ≥ 0`. A Wardrop equilibrium is a feasible flow in which every used link has latency ≤ every link's latency.
- Fair division: the cake is [0,1]. A valuation is `F : ℝ → ℝ`, continuous and monotone on [0,1], with F 0 = 0 and F 1 = 1. Piece [0,x] is worth F x and [x,1] is worth 1 − F x. The chooser B takes the piece B values more, taking [0,x] on ties.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E157 | A uniform shuffle of three cards | easy | 2-3 min |  |
| E158 | Blocking pairs in a 2×2 marriage market | easy | 2-3 min |  |
| E159 | Second-price auction with two bidders | easy | 2-3 min |  |
| E160 | Running the LZ77 decoder | easy | 2-3 min |  |
| M289 | The naive shuffle is biased | medium | 15-20 min |  |
| M290 | Amplifying a one-sided Monte Carlo test | medium | 10-15 min |  |
| M291 | Von Neumann's fair coin from a biased one | medium | 20 min |  |
| M292 | Polynomial identity testing at a random point | medium | 10-15 min |  |
| M293 | Count-min sketch never underestimates | medium | 15-20 min |  |
| M294 | Kraft's inequality for code trees | medium | 10-15 min |  |
| M295 | Huffman is optimal for three symbols | medium | 15-20 min |  |
| M296 | LZ77 back-references may overlap | medium | 15-20 min |  |
| M297 | Truthful payments are threshold prices | medium | 15-20 min |  |
| M298 | Matching pennies has a unique Nash equilibrium | medium | 20 min |  |
| M299 | Cut-and-choose: the median cut is the cutter's guarantee | medium | 10-15 min |  |
| M300 | Stable roommates can have no stable matching | medium | 15-20 min |  |
| M301 | Gale–Shapley terminates within n² proposals | medium | 20 min |  |
| M414 | A Bloom filter has no false negatives | medium | 15-20 min |  |
| H170 | Fisher–Yates produces a uniform permutation | hard | 45-75 min |  |
| H171 | Reservoir sampling picks a uniform item | hard | 45-75 min |  |
| H172 | Freivalds' algorithm checks matrix products | hard | 1-1.5 h |  |
| H173 | Count-min error bound with a random hash | hard | 1-1.5 h |  |
| H174 | LZ77 decompression inverts compression | hard | 1.5-2 h |  |
| H175 | Vickrey auction with n bidders | hard | 1-1.5 h |  |
| H176 | Gale–Shapley ends in a stable perfect matching | hard | 1.5-2 h |  |
| H177 | Selfish routing: price of anarchy 4/3 | hard | 45-75 min |  |

#### E157 · A uniform shuffle of three cards

`each_shuffle_has_probability_one_sixth` · easy · 2-3 min

- **Spec:** Prove `theorem each_perm (σ : Equiv.Perm (Fin 3)) : PMF.uniformOfFintype (Equiv.Perm (Fin 3)) σ = 1 / 6`. A deck of n cards is a permutation `Equiv.Perm (Fin n)`, and a perfect shuffle is the uniform PMF on permutations; this is the target distribution of every shuffle problem in the topic.
- **Constructs:** Equiv.Perm as a deck, PMF.uniformOfFintype on permutations, Fintype.card_perm, Nat.factorial, ℝ≥0∞ numerals
- **Notes:** Different from E098, the fair die, which uses Fin 6 and toMeasure. The new thing here is the permutation type and card_perm. `simp [PMF.uniformOfFintype_apply, Fintype.card_perm, Nat.factorial]` closes it (re-checked), which is fine for an easy problem.

#### E158 · Blocking pairs in a 2×2 marriage market

`blocking_pairs` · easy · 2-3 min

- **Spec:** Freeze rank tables `mrank := ![![0,1],![0,1]]` (both men prefer w0) and `wrank := ![![1,0],![0,1]]` (w0 prefers m1, w1 prefers m0), with 0 = best. Define `Blocks μ m w := μ m ≠ w ∧ mrank m w < mrank m (μ m) ∧ ∀ m', μ m' = w → wrank w m < wrank w m'` for a matching μ : Fin 2 → Fin 2 (man → woman). Prove `Blocks ![0,1] 1 0` (the pair (m1,w0) blocks the identity matching) and `∀ m w, ¬ Blocks ![1,0] m w` (the swapped matching is stable).
- **Constructs:** vector literals ![..] as rank tables, unfolding a Prop definition, decide on Fin quantifiers
- **Notes:** Introduces the vocabulary (rank table, blocking pair, stability) that the roommates and Gale–Shapley problems reuse. `unfold Blocks; decide` proves both (draft-checked). Without the unfold, decide cannot find a Decidable instance; the card must say this. Keep exactly this instance (a first draft's `Blocks ![1,0] 0 0` was refuted by decide).

#### E159 · Second-price auction with two bidders

`second_price_two_bidders` · easy · 2-3 min

- **Spec:** Define `util0 (v b0 b1 : ℝ) : ℝ := if b1 ≤ b0 then v - b1 else 0`: bidder 0's quasi-linear utility when he wins ties and pays the other bid. Prove `truthful0 : ∀ v b0 b1, util0 v b0 b1 ≤ util0 v v b1`, i.e. bidding one's true value is a dominant strategy.
- **Constructs:** noncomputable def with if, split_ifs, linarith; the definition of a dominant strategy
- **Notes:** Introduces quasi-linear utility and the definition of a dominant strategy: no loss against every opponent bid and every deviation. `unfold util0; split_ifs <;> linarith` proves it (draft-checked). The general version is the Vickrey hard problem.

#### E160 · Running the LZ77 decoder

`lz77_decoder` · easy · 2-3 min

- **Spec:** Freeze (with `[Inhabited α]`) `inductive Tok α | lit (a : α) | copy (dist len : ℕ)`. `copyN out dist : ℕ → List α` appends `out.getD (out.length - dist) default` one symbol at a time. `step out : Tok α → Option (List α)`: lit appends; copy d n gives `some (copyN out d n)` if `1 ≤ d ∧ d ≤ out.length`, else `none`. `decode ts := ts.foldlM step []`. Prove `ex_overlap : decode [.lit 'a', .lit 'b', .copy 2 3] = some ['a','b','a','b','a']` (the copy reads symbols it has just written) and `ex_invalid : decode [.lit 'a', .copy 2 1] = (none : Option (List Char))` (a reference before the start is rejected).
- **Constructs:** List.foldlM in the Option monad, evaluating a definition by rfl/decide, an inductive token type
- **Notes:** NEW warm-up. It freezes the decoder definitions once; the overlapping-copy medium and the round-trip hard reuse them verbatim. Both theorems are closed by `rfl` (re-checked), and `decide` also works. The card should ask the learner to predict the output before running rfl, and should point out that the copy of length 3 is longer than its distance 2.

#### M289 · The naive shuffle is biased

`naive_shuffle_is_biased` · medium · 15-20 min

- **Spec:** Freeze `naive (r : Fin 3 → Fin 3) : Equiv.Perm (Fin 3) := Equiv.swap 2 (r 2) * Equiv.swap 1 (r 1) * Equiv.swap 0 (r 0)`: swap each position i with a uniformly random position r i ∈ {0,1,2}. Freeze `naiveShuffle := (PMF.uniformOfFintype (Fin 3 → Fin 3)).map naive`. Prove `naive_biased : naiveShuffle ≠ PMF.uniformOfFintype (Equiv.Perm (Fin 3))`.
- **Constructs:** PMF.map_apply, tsum_fintype, Finset.sum_filter, counting a preimage by decide, ℝ≥0∞ → ℝ via toReal
- **Notes:** The classic shuffle bug: 27 equally likely outcomes cannot split evenly over 6 permutations. A full probe proof compiled (draft). It evaluates at σ = 1, where the preimage has 4 elements (by decide), so the probability is 4/27, and then refutes 4·27⁻¹ = 6⁻¹ after toReal. All tier tactics and try? fail. The guide can mention the divisibility argument as an alternative.

#### M290 · Amplifying a one-sided Monte Carlo test

`amplification_by_repetition` · medium · 10-15 min

- **Spec:** Freeze `repeatOr (test : PMF Bool) : ℕ → PMF Bool` with `repeatOr test 0 = PMF.pure false` and `repeatOr test (k+1) = test.bind fun b => if b then PMF.pure true else repeatOr test k`: run a test up to k times and accept on the first `true`. Prove `miss : repeatOr test k false = test false ^ k`, `miss_le : test false ≤ 1/2 → repeatOr test k false ≤ (1/2)^k`, and `noFalsePos : test true = 0 → repeatOr test k true = 0` (if the test never accepts wrongly, neither does the repetition).
- **Constructs:** recursive PMF definition, PMF.bind_apply, tsum_bool, PMF.pure_apply, induction on k, ENNReal.pow_le_pow_left or gcongr
- **Notes:** Teaches error amplification by independent repetition, and one-sided error. The draft named `pow_le_pow_left`, which does NOT exist at the pin. Use `ENNReal.pow_le_pow_left` or `gcongr` (re-checked). try? closes noFalsePos (`fun_induction repeatOr <;> simp_all`). That is acceptable for a side claim; miss and miss_le resist all automation.

#### M291 · Von Neumann's fair coin from a biased one

`von_neumann_fair_coin` · medium · 20 min

- **Spec:** Freeze `vnStep (c retry : PMF Bool) : PMF Bool := c.bind fun a => c.bind fun b => if a = b then retry else PMF.pure a`: flip the biased coin c twice, output the first flip if they differ, otherwise retry. Modelling choice: the output of the unbounded loop is any p with `vnStep c p = p`. Prove `vn_fair (c p : PMF Bool) (h1 : c true ≠ 0) (h0 : c false ≠ 0) (hp : vnStep c p = p) : p true = 1 / 2`.
- **Constructs:** fixed-point characterisation of a Las Vegas loop, PMF.bind_apply, tsum_bool, PMF.tsum_coe, PMF.apply_ne_top, ENNReal.toReal_add/toReal_mul, nlinarith, ENNReal.toReal_eq_toReal_iff'
- **Notes:** A full probe proof compiled (draft). Writing x = p true, y = p false, a = c true and b = c false, both equations reduce to x = ab + (a² + b²)x with a + b = 1, x + y = 1 and a, b > 0. The hypotheses h1 and h0 are essential: without them p = pure true is a fixed point. The solution file should also include an `example` showing that `PMF.uniformOfFintype Bool` is a fixed point for every c, so hp can be satisfied (not part of the spec). All tier tactics and try? fail.

#### M292 · Polynomial identity testing at a random point

`polynomial_identity_testing` · medium · 10-15 min

- **Spec:** Over `{F : Type} [Field F] [Fintype F] [DecidableEq F]` with `f g : Polynomial F`, `f ≠ g`, `f.natDegree ≤ d` and `g.natDegree ≤ d`, prove `pit_card : (Finset.univ.filter fun r => f.eval r = g.eval r).card ≤ d` and `pit_prob : (PMF.uniformOfFintype F).toOuterMeasure {r | f.eval r = g.eval r} ≤ d / Fintype.card F`. In words, a random evaluation point wrongly reports 'equal' with probability at most d/|F|.
- **Constructs:** Polynomial.mem_roots, Polynomial.card_roots', Multiset.toFinset_card_le, Polynomial.natDegree_sub_le, sub_ne_zero, PMF.toOuterMeasure_uniformOfFintype_apply, Set.toFinset_card, ENNReal.div_le_iff or gcongr
- **Notes:** BANNED: MvPolynomial.schwartz_zippel_totalDegree and every other `MvPolynomial.schwartz_zippel_*` name (they exist at the pin). The card proof was checked (~8 lines). The probability part rewrites the event to card/card and finishes with a division inequality in ℝ≥0∞. All tier tactics and try? fail.

#### M293 · Count-min sketch never underestimates

`count_min_never_underestimates` · medium · 15-20 min

- **Spec:** Fix `{U} [DecidableEq U] {d w : ℕ}` and hash rows `h : Fin d → U → Fin w`. Freeze `addItem h C x := fun r j => if h r x = j then C r j + 1 else C r j`, `build h s := s.foldl (addItem h) (fun _ _ => 0)`, and `estimate [NeZero d] h C x := Finset.univ.inf' Finset.univ_nonempty fun r => C r (h r x)`. Prove `never_under : s.count x ≤ estimate h (build h s) x`, and, for a given row r, `exact_of_no_collision : (∀ y ∈ s, y ≠ x → h r y ≠ h r x) → estimate h (build h s) x = s.count x`.
- **Constructs:** List.foldl with a generalized accumulator, List.countP / List.count, Finset.le_inf', Finset.inf'_le, le_antisymm
- **Notes:** Key lemma, stated by the learner: `(s.foldl (addItem h) C) r j = C r j + s.countP (fun y => h r y = j)` for every start table C. The exactness theorem rules out a reading in which the sketch is trivially an upper bound. The draft named the update `insert`, which shadows the global `insert` of the `Insert` class. It elaborated, but rename it to `addItem` to avoid confusion. All tier tactics and try? fail on both theorems.

#### M294 · Kraft's inequality for code trees

`kraft_sum_of_a_code_tree` · medium · 10-15 min

- **Spec:** Freeze `inductive CTree | empty | leaf | node (l r : CTree)`, where `empty` is an unused slot and `leaf` ends a code word. `lengths : CTree → List ℕ` gives the code-word lengths: empty ↦ [], leaf ↦ [0], node l r ↦ (lengths l ++ lengths r).map (·+1). `Full t` holds when no `empty` occurs in t. `kraftSum t := ((lengths t).map fun n => (1/2 : ℚ)^n).sum`. Prove `kraft_le : kraftSum t ≤ 1` and `kraft_full : Full t → kraftSum t = 1`.
- **Constructs:** structural induction on a tree, List.map_append, List.sum_append, List.map_map, pow_succ, scaling a list sum in ℚ, linarith
- **Notes:** Not a duplicate of H016, which covers prefix-freeness and decoding from a code tree; this problem is about which lengths a prefix code can have. Helper to state: `kraftSum (node l r) = (kraftSum l + kraftSum r) / 2`. All tier tactics and try? fail.

#### M295 · Huffman is optimal for three symbols

`huffman_three_symbols` · medium · 15-20 min

- **Spec:** Freeze `inductive WTree | leaf (w : ℕ) | node (l r : WTree)`, `leaves : WTree → List ℕ` (the leaf weights from left to right) and `cost : WTree → ℕ` with `cost (leaf _) = 0` and `cost (node l r) = cost l + cost r + (leaves l).sum + (leaves r).sum`, which equals Σ weight × depth. For `a ≤ b ≤ c`, prove `huffman3_optimal : (leaves t).Perm [a, b, c] → 2*a + 2*b + c ≤ cost t` and `huffman3_attains : cost (node (node (leaf a) (leaf b)) (leaf c)) = 2*a + 2*b + c` (Huffman's merge of the two lightest symbols).
- **Constructs:** case analysis on tree shape via leaf count, List.Perm.sum_eq, List.Perm.mem_iff, List.Perm.length_eq, omega
- **Notes:** Key idea: any 3-leaf tree costs 2(a+b+c) − x, where x ∈ {a,b,c} is the weight at depth 1, so x ≤ c. grind proves huffman3_attains (a side claim). huffman3_optimal resists all automation and try?. General Huffman optimality is NOT in this catalog (see open questions).

#### M296 · LZ77 back-references may overlap

`lz77_overlapping_copies` · medium · 15-20 min

- **Spec:** Reuse the frozen `Tok`, `copyN`, `step` and `decode` from the LZ77 decoder easy problem. Prove `run_length : decode [.lit a, .copy 1 n] = some (List.replicate (n+1) a)` and `period_two : decode [.lit a, .lit b, .copy 2 (2*k)] = some ((List.replicate (k+1) [a, b]).flatten)` for all a, b, n, k. In words, an overlapping copy acts as run-length or periodic extension.
- **Constructs:** List.foldlM_cons in Option, induction generalizing the output list, List.getD_append, List.replicate_succ', a copyN_add lemma
- **Notes:** Teaches the decoder semantics that the round-trip hard relies on, for general n and k rather than the concrete warm-up instance. Lemmas for the learner to state: `copyN (replicate (k+1) a) 1 n = replicate (k+1+n) a` and `copyN out d (m + n) = copyN (copyN out d m) d n`. Re-checked: every single tier tactic, exact? included, fails on run_length.

#### M297 · Truthful payments are threshold prices

`truthful_posted_prices` · medium · 15-20 min

- **Spec:** A single-bidder mechanism has an allocation rule `x : ℝ → Prop` with `[DecidablePred x]` (does bid b win?) and a payment rule `pay : ℝ → ℝ`. Define `util x pay v b := if x b then v - pay b else 0` and `Truthful x pay := ∀ v b, util x pay v b ≤ util x pay v v`. Prove `threshold_truthful θ : Truthful (fun b => θ ≤ b) (fun _ => θ)` and the converse `only_threshold : Truthful (fun b => θ ≤ b) pay → ∀ b, θ ≤ b → pay b = θ`.
- **Constructs:** DecidablePred argument in a def, split_ifs, choosing witness valuations, linarith, by_contra
- **Notes:** The single-parameter Myerson payment identity: for this allocation rule, the threshold is the only truthful payment on winning bids. Converse proof: pay is constant (= c) on winning bids, since otherwise a winner reports the cheaper winning bid. c ≤ θ by taking v = θ against losing. c ≥ θ, since otherwise some v ∈ (c, θ) profits by bidding θ. grind closes threshold_truthful (the easy half). only_threshold timed out under try? and fails every other tier tactic.

#### M298 · Matching pennies has a unique Nash equilibrium

`matching_pennies_nash` · medium · 20 min

- **Spec:** Freeze `A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]` and `payoff x y := x ⬝ᵥ (A *ᵥ y)`, the row player's expected payoff; the column player receives −payoff. `IsNash x y` means: x, y ∈ stdSimplex ℝ (Fin 2); `∀ x' ∈ stdSimplex ℝ (Fin 2), payoff x' y ≤ payoff x y`; and `∀ y' ∈ stdSimplex ℝ (Fin 2), payoff x y ≤ payoff x y'`. Prove `nash_iff : IsNash x y ↔ x = ![1/2, 1/2] ∧ y = ![1/2, 1/2]`.
- **Constructs:** stdSimplex membership, dotProduct/mulVec on Fin 2 (Fin.sum_univ_two, Matrix.cons_val), funext on Fin 2, testing against pure strategies, nlinarith
- **Notes:** Needs `open Matrix` for ⬝ᵥ. Teaches mixed strategies, best responses and the indifference principle. Forward direction: test against the pure deviations ![1,0] and ![0,1] to get (2y₀ − 1)(2x₀ − 1) constraints. If y₀ ≠ 1/2, row must play a pure strategy, which column exploits. Backward direction: the payoff is constant in the deviation. All tier tactics and try? fail (draft).

#### M299 · Cut-and-choose: the median cut is the cutter's guarantee

`cut_and_choose` · medium · 10-15 min

- **Spec:** Freeze `structure Val` with fields `F : ℝ → ℝ`, `ContinuousOn F (Icc 0 1)`, `MonotoneOn F (Icc 0 1)`, `F 0 = 0` and `F 1 = 1`. Freeze `shares A B x := if 1 - B.F x ≤ B.F x then (1 - A.F x, B.F x) else (A.F x, 1 - B.F x)`: A cuts at x, B takes the piece B prefers, and A gets the other. Prove `cut_exists : ∃ x ∈ Icc (0:ℝ) 1, A.F x = 1/2`, `chooser_proportional : A.F x = 1/2 → 1/2 ≤ (shares A B x).2`, and `median_cut_iff : (∀ B : Val, 1/2 ≤ (shares A B x).1) ↔ A.F x = 1/2`. The cutter is guaranteed half against every chooser exactly when she cuts at her own median.
- **Constructs:** intermediate_value_Icc, Set.mem_image, structure fields as hypotheses, instantiating a ∀ over structures (B := A), split_ifs at, linarith
- **Notes:** RESHAPED. In the draft, `proportional` fell to `unfold shares; grind` (one line, re-checked), so the drafted problem was about 5 minutes. The new median_cut_iff adds the maxmin direction: if A.F x ≠ 1/2, the chooser B := A takes A's better piece. Re-checked: the tier macro fails on median_cut_iff and cut_exists, and a ~6-line hand proof compiles. chooser_proportional (B gets ≥ 1/2 because B picks the larger piece) is a deliberately easy side claim. With two players, proportional and envy-free coincide; the card says so. The builder should run try? with a wall-clock cap (the draft's try? run on the old statement did not finish in 15 min).

#### M300 · Stable roommates can have no stable matching

`stable_roommates_counterexample` · medium · 15-20 min

- **Spec:** Freeze `rank : Fin 4 → Fin 4 → ℕ := ![![3,0,1,2], ![1,3,0,2], ![0,1,3,2], ![0,1,2,3]]`: persons 0, 1, 2 rank each other cyclically (0 prefers 1, 1 prefers 2, 2 prefers 0), and everyone ranks person 3 last. `IsPairing μ := ∀ i, μ i ≠ i ∧ μ (μ i) = i` and `Blocks μ i j := i ≠ j ∧ μ i ≠ j ∧ rank i j < rank i (μ i) ∧ rank j i < rank j (μ j)`. Prove `no_stable : ∀ μ : Fin 4 → Fin 4, IsPairing μ → ∃ i j, Blocks μ i j`.
- **Constructs:** case analysis on μ 3 (Fin cases), deriving the rest of μ from the involution laws, exhibiting a witness pair, simp [rank] on concrete entries
- **Notes:** BANNED: decide (including `decide +kernel`). With maxRecDepth raised, `unfold IsPairing Blocks; decide +kernel` brute-forces the theorem (draft-checked); try? fails. Example branch: μ 3 = 0 forces μ 0 = 3 and μ 1 = 2, and then (2,0) blocks. The guide must show `simp`/`omega`/`rfl` for small Fin facts the learner would otherwise prove with decide. This contrasts with Gale–Shapley: the bipartite structure is what guarantees a stable matching exists.

#### M301 · Gale–Shapley terminates within n² proposals

`gale_shapley_terminates` · medium · 20 min

- **Spec:** Freeze the following.
- `Prefs n`: `mpref m : Fin n ≃ Fin n` (man m's k-th choice) and `wrank w : Fin n ≃ Fin n` (the position of m on w's list).
- `State n`: `next : Fin n → ℕ` and `fiance : Fin n → Option (Fin n)`.
- `init`, `Free s m := ∀ w, s.fiance w ≠ some m`, and `accepts` (true when w is free or `wrank w m < wrank w m'`).
- The nondeterministic `Step P`: a free man with `hk : next m < n` proposes to `mpref m ⟨next m, hk⟩`, his `next` is incremented, and the fiancée is updated if she accepts.
- `Reachable := Relation.ReflTransGen (Step P) init`, `Stuck P s := ∀ s', ¬ Step P s s'`, and `progress s := ∑ m, s.next m`.
Prove `step_progress : Step P s s' → progress s' = progress s + 1`, `reach_bound : Reachable P s → progress s ≤ n * n`, and `terminates : ∃ s, Reachable P s ∧ Stuck P s`.
- **Constructs:** inductive step relation, Finset.sum_update_of_mem / Finset.add_sum_erase, invariant (∀ m, next m ≤ n) by ReflTransGen induction, strong induction on n*n − progress, by_contra/push_neg on Stuck
- **Notes:** Shares its frozen state machine byte for byte with the Gale–Shapley hard problem (Step as in the draft's p_hard.lean). Teaches a variant function on a nondeterministic transition system. Proof of terminates: induct on n*n − progress s from a reachable s; either s is stuck, or it steps to a reachable s' with larger progress. Together with step_progress, reach_bound says every run stops within n² steps. About 25-30 lines, at the top of the medium band. All tier tactics fail (draft).

#### M414 · A Bloom filter has no false negatives

`bloom_filter_no_false_negatives` · medium · 15-20 min

- **Spec:** Fix hash functions `h : Fin k → α → Fin m`; a filter is a bit vector `Fin m → Bool`. Freeze `empty := fun _ => false`; `addKey h B x := (List.finRange k).foldl (fun B i => Function.update B (h i x) true) B` (k single-bit writes, one per hash); `build h s := s.foldl (addKey h) empty`; and `query h B x := (List.finRange k).all fun i => B (h i x)`. Prove (1) `addKey_apply : addKey h B x j = true ↔ B j = true ∨ ∃ i, h i x = j` (inserting x sets exactly its k hashed bits and clears none); (2) `no_false_negatives : x ∈ s → query h (build h s) x = true`; and (3) `build_eq_union : build h s j = s.any fun x => build h [x] j` (the filter of a key list is the bitwise OR of the single-key filters). Holes: the three proofs.
- **Constructs:** `List.foldl` with a generalized accumulator (twice: over the hashes, then over the keys), `Function.update_of_ne`, `List.any_eq_true` / `List.all_eq_true`, `Bool.eq_iff_iff`, `List.mem_finRange`
- **Notes:** Header tag `mathlib`. Shared with Dafny M153 and Verus M163 (k = 2 there). (1) and (3) rule out a filter that is always true. `query = true` means only 'maybe': the GOAL says so. Lemmas for the learner to state: (1) for any list l of hash indices, folding the writes over l gives `B j = true ∨ ∃ i ∈ l, h i x = j`; and `s.foldl (addKey h) B j = true ↔ B j = true ∨ ∃ x ∈ s, ∃ i, h i x = j` for every start filter B, which gives (2) and (3). Probed: full proofs compile, about 30 lines in total. The whole DESIGN §11 list, with `simp`, `simp_all`, `grind` and `aesop` also given the definitions, fails on all three, and `induction s using List.reverseRecOn <;> grind […]`, given (1), fails on (2) and (3). Related to M293 (count-min) in the accumulator generalization; new here are the exact set of bits, the union law and one table shared by all hashes. No false-positive bound is frozen. The optional one, `(univ.filter fun g : Fin k → Fin m => ∀ i, build h s (g i) = true).card ≤ (k * s.length) ^ k`, that is, at most a (k·|s|/m)^k fraction of all hash vectors is accepted, was also proved in the probe, in about 17 more lines (`Fintype.card_piFinset_const`, `Finset.card_image_le`). With it the problem would exceed the medium budget, so it stays out.

#### H170 · Fisher–Yates produces a uniform permutation

`fisher_yates_is_uniform` · hard · 45-75 min

- **Spec:** Freeze `lift (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) := Equiv.Perm.decomposeFin.symm (0, σ)`, which applies σ to positions 1..n and fixes 0. Freeze `fy : (n : ℕ) → PMF (Equiv.Perm (Fin n))` with `fy 0 = PMF.pure 1` and `fy (n+1) = (fy n).bind fun σ => (PMF.uniformOfFintype (Fin (n+1))).map fun p => Equiv.swap 0 p * lift σ`: shuffle the other positions, then swap position 0 with a uniformly random position. Prove `fy_uniform : fy n = PMF.uniformOfFintype (Equiv.Perm (Fin n))`.
- **Constructs:** PMF.bind/map/ext, tsum_fintype, Equiv.Perm.decomposeFin (+ symm_apply_zero/succ), Fintype.card_perm, Fintype.card_prod, Fintype.card_congr, the unique preimage under an Equiv, ℝ≥0∞ inverse arithmetic (ENNReal.mul_inv)
- **Milestones:**
  1. swap_lift_eq : Equiv.swap 0 p * lift σ = Equiv.Perm.decomposeFin.symm (p, σ)
  2. map_equiv_uniform : for e : α ≃ β between nonempty Fintypes, PMF.map e (PMF.uniformOfFintype α) = PMF.uniformOfFintype β
  3. bind_uniform_pair : (uniformOfFintype A).bind (fun a => (uniformOfFintype B).map (fun b => f (b, a))) = (uniformOfFintype (B × A)).map f
  4. fy_succ : under the induction hypothesis, fy (n+1) = (uniformOfFintype (Fin (n+1) × Perm (Fin n))).map Equiv.Perm.decomposeFin.symm
- **Notes:** Feasibility: milestone 1 was proved in a probe (ext; Fin.cases; simp [decomposeFin_symm_apply_succ]). Mathlib has no 'map along an Equiv preserves uniform' lemma, so the learner proves milestone 2 with map_apply, tsum_fintype, the unique preimage e.symm b, and Fintype.card_congr. Solution path: induction on n; rewrite with milestones 1 and 3, then apply milestone 2 to decomposeFin.symm; ~40-60 lines. This is the correct counterpart of the naive-shuffle medium.

#### H171 · Reservoir sampling picks a uniform item

`reservoir_sampling_is_uniform` · hard · 45-75 min

- **Spec:** Freeze `reservoir : (n : ℕ) → PMF (Fin (n+1))`, the index held after seeing items 0..n. `reservoir 0 = PMF.pure 0` and `reservoir (n+1) = (reservoir n).bind fun s => (PMF.uniformOfFintype (Fin (n+2))).map fun j => if j = 0 then Fin.last (n+1) else s.castSucc`: the new item replaces the sample with probability 1/(n+2). Prove `res_uniform : reservoir n = PMF.uniformOfFintype (Fin (n+1))`.
- **Constructs:** induction with PMF.ext, Fin.lastCases, PMF.bind_apply, PMF.map_apply, tsum_fintype, Fin.castSucc_ne_last, Fin.castSucc_inj, card of {j | j ≠ 0}, ℝ≥0∞ arithmetic with inverses and the toReal transfer
- **Milestones:**
  1. take_new : whatever s is, the step map sends the uniform draw to Fin.last (n+1) with probability ((n:ℝ≥0∞)+2)⁻¹
  2. keep_old : the step map sends the draw to t.castSucc with probability (n+1)/(n+2) if s = t, and 0 otherwise
  3. res_step : if reservoir n is uniform, its next step gives every index probability ((n:ℝ≥0∞)+2)⁻¹
- **Notes:** Uses a uniform draw from Fin (n+2) instead of the deprecated PMF.bernoulli. Milestone 1 was proved in a probe (draft). The main difficulty is ℝ≥0∞ arithmetic, (n+1)⁻¹·(n+1)/(n+2) = (n+2)⁻¹; the guide should show the toReal transfer used in M083. Solution path: induction on n and Fin.lastCases on the index, then milestones 1-2 and the ℝ≥0∞ identity. Different from Fisher–Yates: here the argument is a one-step Bayes-style computation, not an Equiv decomposition. A k-slot reservoir is an open question.

#### H172 · Freivalds' algorithm checks matrix products

`freivalds_matrix_check` · hard · 1-1.5 h

- **Spec:** Over `{K : Type} [Field K] [DecidableEq K]` with square matrices `A B C : Matrix (Fin n) (Fin n) K`, freeze `bits r : Fin n → K` (true ↦ 1, false ↦ 0) and `Accepts A B C r := A *ᵥ (B *ᵥ bits r) = C *ᵥ bits r`, with its DecidablePred instance. Prove `complete : A * B = C → ∀ r, Accepts A B C r` and `sound : A * B ≠ C → (PMF.uniformOfFintype (Fin n → Bool)).toOuterMeasure {r | Accepts A B C r} ≤ 1 / 2`. In words, a random 0/1 vector exposes a wrong product with probability at least 1/2, using O(n²) work instead of recomputing A·B.
- **Constructs:** Matrix.mulVec_mulVec, Matrix.sub_mulVec, a nonzero entry D i j from D ≠ 0 (Matrix.ext / not_forall), flipping one bit as an involution (Function.update, Bool.not), Finset.card_le_card_of_injOn, Finset.card_filter_add_card_filter_not, Fintype.card_fun, PMF.toOuterMeasure_uniformOfFintype_apply, ENNReal.div_le_iff
- **Milestones:**
  1. accepts_iff : Accepts A B C r ↔ (A * B - C) *ᵥ bits r = 0
  2. flip_changes : if D i j ≠ 0 and (D *ᵥ bits r) i = 0, then (D *ᵥ bits (Function.update r j (!r j))) i ≠ 0
  3. card_half : 2 * (univ.filter (Accepts A B C)).card ≤ 2 ^ n, via the injection 'flip bit j' from accepting into rejecting vectors
  4. prob_of_card : 2 * card ≤ 2^n implies the toOuterMeasure bound
- **Notes:** Feasibility: the draft probed the probability rewrite (milestone 4) up to a final push_cast. Use `Finset.card_filter_add_card_filter_not`; the draft's `filter_card_add_filter_neg_card_eq_card` is deprecated (re-checked). Solution path: milestone 1 by mulVec_mulVec and sub_mulVec. Flipping bit j changes (D r)_i by ±D i j, so at most one of r and its flip is accepted; the injection gives the card bound, and then rewrite card/card. Different from PIT: it is the matrix version, and the argument is the flip pairing, not root counting.

#### H173 · Count-min error bound with a random hash

`count_min_error_bound` · hard · 1-1.5 h

- **Spec:** For one count-min row, with `{U} [Fintype U] [DecidableEq U] {w} [NeZero w]`, freeze `counter h s x := s.countP fun y => h y = h x`, `E X := (∑ h, X h) / Fintype.card (U → Fin w)` and `Pr A := ((univ.filter A).card : ℝ) / Fintype.card (U → Fin w)`; both are taken over all hash functions h : U → Fin w, in ℝ. Prove `expected_excess : E (fun h : U → Fin w => (counter h s x : ℝ) - s.count x) = ((s.length : ℝ) - s.count x) / w` and `tail : s ≠ [] → 0 < ε → Pr (fun h : U → Fin w => ε * s.length ≤ (counter h s x : ℝ) - s.count x) ≤ 1 / (ε * w)`.
- **Constructs:** List.countP split into y = x and y ≠ x, Finset.sum_comm (linearity), collision counting with Equiv.piSplitAt or the shift h ↦ update h y (h y + k) under Fin.addCommGroup, Finset.card_nbij', Markov's inequality for a finite uniform average, div/mul bookkeeping in ℝ
- **Milestones:**
  1. excess_eq : (counter h s x : ℝ) - s.count x = ((s.filter (· ≠ x)).map fun y => if h y = h x then (1:ℝ) else 0).sum
  2. collide : x ≠ y → w * (univ.filter fun h : U → Fin w => h y = h x).card = Fintype.card (U → Fin w)
  3. markov_finite : for X ≥ 0 and t > 0, Pr (fun h => t ≤ X h) ≤ E X / t
  4. tail from expected_excess and markov_finite with t = ε * s.length > 0
- **Notes:** FIXED. The draft's tail bound had no nonemptiness hypothesis and is FALSE at s = []: the event 0 ≤ 0 always holds, so Pr = 1 > 1/(εw) whenever εw > 1. A probe proves the negation for U = Unit, w = 2, ε = 1. Adding `s ≠ []` makes t = ε·length positive, so Markov applies. Modelling: hash functions are fully random, and E/Pr are explicit finite averages, so no Measure on function spaces is needed. Solution path: linearity over stream items plus the collision count 1/w, then a hand-proved finite Markov inequality. Complements the deterministic count-min medium.

#### H174 · LZ77 decompression inverts compression

`lz77_roundtrip` · hard · 1.5-2 h

- **Spec:** Reuse the frozen `Tok`, `copyN`, `step` and `decode` from the LZ77 decoder easy problem, now with `[Inhabited α] [DecidableEq α]`. Also freeze the compressor.
- `matchLen s d : ℕ → ℕ → ℕ`: from position i, count up to L symbols with `i < s.length ∧ s[i]? = s[i-d]?` (overlap allowed).
- `bestMatch s W L i`: fold over dist = 1..min W i, keeping the longest match; (0,0) if none.
- `compressFrom s W L i`: if i < s.length, emit `copy d l` and jump to i + l when l ≥ 2, otherwise emit `lit s[i]` and move to i + 1; `termination_by s.length - i`.
- `compress W L s := compressFrom s W L 0`.
Prove `roundtrip : ∀ W L s, decode (compress W L s) = some s`.
- **Constructs:** functional induction on compressFrom (fun_induction or the termination measure), List.foldlM_cons in Option, List.take/getElem? arithmetic, induction on match length generalizing the position, a fold invariant for bestMatch
- **Milestones:**
  1. copyN_take : 1 ≤ d → d ≤ i → (∀ t < l, i + t < s.length ∧ s[i+t]? = s[i+t-d]?) → copyN (s.take i) d l = s.take (i + l)
  2. matchLen_sound : ∀ t < matchLen s d i L, i + t < s.length ∧ s[i+t]? = s[i+t-d]?
  3. bestMatch_valid : bestMatch s W L i = (d, l) → l = 0 ∨ (1 ≤ d ∧ d ≤ i ∧ l = matchLen s d i L)
  4. compressFrom_correct : i ≤ s.length → (compressFrom s W L i).foldlM step (s.take i) = some s
- **Notes:** The spec defs compile (draft p_lz.lean). `#eval compress 4 8 "abababababc"` gives [lit a, lit b, copy 2 8, lit c] (an overlapping copy), and `decode (compress 4 8 "abracadabra abracadabra".toList) = some _` holds by `decide +kernel`. Freeze the compressor exactly as in that probe. Solution path: milestones 1-4 in order; the theorem is milestone 4 at i = 0. Trap for the card: in milestone 1, `s.take i` has length i only because i ≤ s.length.

#### H175 · Vickrey auction with n bidders

`vickrey_auction_is_truthful` · hard · 1-1.5 h

- **Spec:** For bids `b : Fin n → ℕ`, freeze `Wins b i := (∀ j, j < i → b j < b i) ∧ ∀ j, i < j → b j ≤ b i` (highest bid wins, ties go to the lowest index), with a Decidable instance. Freeze `price b i := (Finset.univ.erase i).sup b` and `util v b i : ℤ := if Wins b i then (v : ℤ) - price b i else 0`. Prove `truthful : ∀ v b i x, util v (Function.update b i x) i ≤ util v (Function.update b i v) i` and `unique_winner [NeZero n] : ∃! i, Wins b i`.
- **Constructs:** Function.update_self/update_of_ne, Finset.sup over ℕ (le_sup, sup_le, exists_mem_eq_sup), Finset.exists_max_image with a lowest-index tie-break, Fin order lemmas, push_cast to ℤ, win/lose case analysis, omega
- **Milestones:**
  1. price_update : price (Function.update b i x) i = price b i (the price ignores your own bid)
  2. wins_iff_threshold : Wins (update b i x) i ↔ (∀ j < i, b j < x) ∧ (∀ j > i, b j ≤ x)
  3. lose_means_high_rival : ¬ Wins (update b i v) i → v ≤ price b i
  4. win_means_price_le : Wins (update b i x) i → price b i ≤ x
- **Notes:** Re-checked: the spec elaborates (the Decidable instance comes from `unfold Wins; infer_instance`), and every tier tactic fails on truthful, unique_winner and price_update. Bids in ℕ avoid Finset.sup' nonemptiness and ℝ-max bookkeeping (frozen). unique_winner makes the auction well defined and rules out a vacuous Wins. Solution path: the four milestones, then four cases (truthful win/lose × deviation win/lose), each closed by omega after push_cast.

#### H176 · Gale–Shapley ends in a stable perfect matching

`gale_shapley_is_stable` · hard · 1.5-2 h

- **Spec:** Reuse the frozen Gale–Shapley state machine from the termination medium. Also freeze:
- `mrank P m w := (P.mpref m).symm w`.
- `Perfect f := (∀ w, f w ≠ none) ∧ ∀ w w' m, f w = some m → f w' = some m → w = w'`.
- `Blocking P f m w := f w ≠ some m ∧ (∃ w', f w' = some m ∧ mrank P m w < mrank P m w') ∧ ∀ m', f w = some m' → P.wrank w m < P.wrank w m'`.
- `StableMatching P f := Perfect f ∧ ∀ m w, ¬ Blocking P f m w`.
Prove `gs_stable : Reachable P s → Stuck P s → StableMatching P s.fiance`.
- **Constructs:** invariant preservation over Relation.ReflTransGen (head_induction_on or tail), Function.update reasoning, Equiv.symm_apply_apply on rankings, pigeonhole via Fintype.card_le_of_injective or Finset.card_le_card_of_injOn, by_contra on Stuck
- **Milestones:**
  1. Inv P s, with three parts: (a) f w = some m → f w' = some m → w = w'; (b) next m ≤ n; (c) for every k < next m, woman mpref m k is engaged to some m' with wrank (mpref m k) m' ≤ wrank (mpref m k) m. Prove Inv P init and Step P s s' → Inv P s → Inv P s'
  2. free_has_next : Inv P s → Free s m → s.next m < n (otherwise all n women are engaged, injectively, to men other than m: pigeonhole)
  3. stuck_perfect : Inv P s → Stuck P s → Perfect s.fiance
  4. no_blocking : Inv P s → Perfect s.fiance → ∀ m w, ¬ Blocking P s.fiance m w (m prefers w to his partner, so he proposed to w earlier, and by (c) she holds someone at least as good)
- **Notes:** Split from termination (the medium) so that each fits its budget; the two share their spec text. The spec elaborates (draft probe). The draft's invariant (d) is dropped as unnecessary. (c) is preserved because women only trade up. A rejected man still increments next, so (c) covers rejections too. (a) holds because only free men propose. Main risks: the pigeonhole in milestone 2, and the jilted man in Step. H3 should give invariant (c) verbatim. ~120-180 lines, at the top of the hard band.

#### H177 · Selfish routing: price of anarchy 4/3

`price_of_anarchy_affine_routing` · hard · 45-75 min

- **Spec:** There are n parallel links with `a c : Fin n → ℝ`, latency `lat a c f i := a i * f i + c i`, `Feasible f := (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1`, `cost a c f := ∑ i, f i * lat a c f i`, and `Wardrop a c f := Feasible f ∧ ∀ i j, 0 < f i → lat a c f i ≤ lat a c f j`. Prove `poa : (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ c i) → Wardrop a c f → Feasible g → cost a c f ≤ 4/3 * cost a c g`. Also prove tightness on Pigou's network: `pigou_tight : Wardrop ![0,1] ![1,0] ![0,1] ∧ Feasible ![1/2,1/2] ∧ cost ![0,1] ![1,0] ![0,1] = 4/3 * cost ![0,1] ![1,0] ![1/2,1/2]`.
- **Constructs:** Finset sums (sum_le_sum, mul_sum, sum_add_distrib), a used link from ∑ f = 1 (by_contra with Finset.sum_nonpos), the variational inequality, the pointwise bound via nlinarith [sq_nonneg (g - f/2)], Fin.sum_univ_two and fin_cases for the instance
- **Milestones:**
  1. eq_latency : Wardrop a c f → ∃ L, (∀ i, 0 < f i → lat a c f i = L) ∧ ∀ j, L ≤ lat a c f j
  2. variational : Wardrop a c f → Feasible g → cost a c f ≤ ∑ i, g i * lat a c f i
  3. pointwise : 0 ≤ a → 0 ≤ g → g * (a*f + c) ≤ g * (a*g + c) + a * f^2 / 4
  4. sum_bound : (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ c i) → Feasible f → ∑ i, a i * f i ^ 2 ≤ cost a c f
- **Notes:** The Roughgarden–Tardos bound restricted to parallel links, a named and frozen subset. Solution path: milestones 2 and 3 give cost f ≤ cost g + (1/4)∑ a f² ≤ cost g + cost f/4, hence cost f ≤ (4/3) cost g. Tightness (checked by hand): the Wardrop flow puts all traffic on link 1 at latency 1 and costs 1; the split flow costs 3/4. Prove it with simp [Fin.sum_univ_two], norm_num, and fin_cases for ∀ i j. Spec elaborates; all tier tactics fail (draft).

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| PMF core API | yes | #check PMF.uniformOfFintype, PMF.uniformOfFintype_apply, PMF.bind_apply, PMF.map_apply : (map f p) b = ∑' a, if b = f a then p a else 0, PMF.pure_apply, PMF.ext, PMF.bind_pure_comp, PMF.map_comp, PMF.tsum_coe all compile at the pin (re-verified bind_pure_comp, map_comp, map_apply, tsum_coe) |
| PMF.toOuterMeasure_uniformOfFintype_apply | yes | re-verified: @PMF.toOuterMeasure_uniformOfFintype_apply : ∀ {α} [Fintype α] [Nonempty α] (s : Set α), ... (event probability = card / card) |
| PMF.bernoulli | **no** | re-verified: warning `PMF.bernoulli` has been deprecated: Use `ProbabilityTheory.bernoulliMeasure` instead. It is avoided everywhere (reservoir uses a uniform Fin (n+2) draw; von Neumann uses an arbitrary c : PMF Bool) |
| pow_le_pow_left (draft named it for amplification) | **no** | error(lean.unknownIdentifier): Unknown identifier `pow_le_pow_left`. Replacements that compile: `ENNReal.pow_le_pow_left : a ≤ b → a ^ n ≤ b ^ n`, `pow_le_pow_left₀`, and `example (a : ℝ≥0∞) (k : ℕ) (h : a ≤ 1/2) : a ^ k ≤ (1/2) ^ k := by gcongr` passes |
| Finset.filter_card_add_filter_neg_card_eq_card (draft named it for Freivalds) | **no** | exists but warns: deprecated, Use `Finset.card_filter_add_card_filter_not` instead; #check @Finset.card_filter_add_card_filter_not compiles. The card uses the new name |
| No Mathlib lemma 'map of a uniform along an Equiv is uniform' | yes | draft grep of Mathlib/Probability/Distributions/Uniform.lean finds only uniformOfFintype_apply, support_*, toOuterMeasure_/toMeasure_uniformOfFintype_apply, so the learner proves it (Fisher–Yates milestone) |
| Equiv.Perm.decomposeFin symm lemmas | yes | re-verified #check @Equiv.Perm.decomposeFin_symm_apply_succ and _symm_apply_zero; draft proved swap 0 p * decomposeFin.symm (0, σ) = decomposeFin.symm (p, σ) by ext; Fin.cases; simp |
| Fisher–Yates warm-up each_perm | yes | re-verified: `PMF.uniformOfFintype (Equiv.Perm (Fin 3)) σ = 1 / 6 := by simp [PMF.uniformOfFintype_apply, Fintype.card_perm, Nat.factorial]` compiles, and the tier macro also closes it (fine for easy) |
| Naive-shuffle bias and von Neumann full proof paths | yes | draft compiled complete probe proofs (f_naive.lean: preimage card 4 by decide, then toReal refutes 4·27⁻¹ = 6⁻¹; f_vn.lean: bind_apply, tsum_bool, toReal, nlinarith) |
| Polynomial roots bound (PIT) and the Schwartz–Zippel ban target | yes | re-verified #check @Polynomial.card_roots' and @MvPolynomial.schwartz_zippel_totalDegree (exists, so it must be BANNED); the draft's card proof compiled |
| Matrix.mulVec_mulVec, sub_mulVec, ⬝ᵥ, stdSimplex | yes | re-verified #check @Matrix.mulVec_mulVec, @Matrix.sub_mulVec; stdSimplex : (𝕜 : Type u_2) → (ι : Type u_1) → [Semiring 𝕜] → [PartialOrder 𝕜] → [Fintype ι] → Set (ι → 𝕜); ⬝ᵥ needs `open Matrix` (draft) |
| intermediate_value_Icc | yes | re-verified #check @intermediate_value_Icc; used in the hand proof of the reshaped cake problem |
| Count-min tail bound as drafted | **no** | r_cm.lean proves `¬ TailClaim` (U = Unit, w = 2, s = [], ε = 1: Pr = 1 > 1/2) by `simp [Pr, counter] at this; norm_num at this`. The tail claim without s ≠ [] is FALSE; fixed by adding `hs : s ≠ []` |
| Random-hash collision tools | yes | re-verified Fin.addCommGroup : (n : ℕ) → [NeZero n] → AddCommGroup (Fin n), #check @Equiv.piSplitAt, @Finset.card_nbij', @Fintype.card_fun; draft's CMProb spec elaborates with annotated binders |
| LZ77 decoder warm-up (new easy) | yes | r_misc.lean: `decode [.lit 'a', .lit 'b', .copy 2 3] = some ['a','b','a','b','a'] := by rfl` (also `by decide`) and `decode [.lit 'a', .copy 2 1] = (none : Option (List Char)) := by rfl` compile with the draft's frozen Tok/copyN/step/decode |
| LZ77 compressor defs (hard) | yes | draft p_lz.lean: compressFrom with termination_by s.length - i / decreasing_by all_goals omega compiles; `decode (compress 4 8 "abracadabra abracadabra".toList) = some _ := by decide +kernel` passes |
| Tier honesty: LZ77 run_length (medium) | yes | re-verified: each of simp, simp_all, aesop, grind, norm_num, decide, omega, linarith, nlinarith, positivity, exact? fails on `decode [.lit a, .copy 1 n] = some (List.replicate (n+1) a)` |
| Tier honesty: cut-and-choose as drafted | **no** | every single tier tactic fails on `proportional`, but `unfold shares; grind` and `unfold shares; split_ifs <;> constructor <;> simp <;> linarith` close it in one line, and cut_exists is a single intermediate_value_Icc application. The drafted problem is about 5 min, so it was reshaped |
| Tier honesty: reshaped cake median_cut_iff | yes | r_vk.lean: tier macro fails on `(∀ B : Val, 1/2 ≤ (shares A B x).1) ↔ A.F x = 1/2` and on cut_exists; a hand proof (specialize B := A, split_ifs at, linarith; converse split_ifs/linarith) compiles |
| Vickrey spec elaborates; tier fails | yes | r_vk.lean: Wins/Decidable instance via `unfold Wins; infer_instance`, price := (Finset.univ.erase i).sup b, util : ℤ elaborate; tier macro (simp..fun_prop) fails on truthful, unique_winner and price_update |
| Gale–Shapley state machine and supporting lemmas | yes | draft p_hard.lean elaborates Step/Reachable/Stuck/Perfect/Blocking; re-verified #check @Finset.sum_update_of_mem, @Finset.add_sum_erase, @Relation.ReflTransGen.head_induction_on, @Relation.ReflTransGen.tail, @Fintype.card_le_of_injective, @Finite.injective_iff_surjective |
| Roommates brute force | **no** | draft: `unfold IsPairing Blocks; decide +kernel` with maxRecDepth 100000 closes no_stable; try? fails. So the problem must BAN decide |
| Vickrey and routing helper names | yes | re-verified #check @Finset.exists_max_image, @Finset.exists_mem_eq_sup, @Finset.sum_nonpos (for 'some link is used' via by_contra). The draft's vague 'Finset.exists_pos_of_sum...' is replaced |
| Reservoir helpers | yes | re-verified #check @Fin.lastCases, @Fin.castSucc_ne_last, @ENNReal.mul_inv, @ENNReal.toReal_add; draft probe proved the take_new milestone |

**Open questions for the topic pilot:**

- General Huffman optimality (the merge tree beats every full binary tree with the same leaf multiset) is left out. The textbook proof needs a sibling lemma, an exchange argument and merge/split reindexing, likely over 2 h for this learner. Should it become a two-part hard (sibling/exchange lemma as one problem, the induction using it as another), or stay covered by the 3-symbol medium?
- Kraft for prefix-free Finset (List Bool) and the Shannon lower bound (average length ≥ entropy, via log x ≤ x − 1) are both feasible hards. They were not added because the topic already has 8 hards against a target of 6.
- The catalog is above target: 4 easy, 13 medium and 8 hard against 3/10/6. Every entry teaches something distinct, but if the topic must shrink, the weakest overlaps are reservoir vs Fisher–Yates (both PMF-uniform by induction) and PIT vs Freivalds (both one-sided equality testing). Cut one of each pair rather than a domain.
- A reservoir with k > 1 slots, and the list-based inside-out Fisher–Yates on List α with List.Perm, are natural extensions. Both need a bijection between (tail shuffle, insertion index) and permutations, probably 2-3 h.
- The count-min hard covers one row. The d-row bound P(all rows bad) ≤ (1/(εw))^d needs independence across rows, as a product of uniform function spaces. Should it be a separate hard?
- Gale–Shapley stability is at the top of the hard band. If the reference solution goes over ~180 lines, consider giving the men an explicit `partner : Fin n → Option (Fin n)` array, so that Free and the jilted man are explicit, before freezing. That change would also alter the medium, since they share spec text.
- The roommates problem bans decide, so the guide must show simp/omega/rfl for small Fin facts. Confirm with the builder that BANNED: decide also blocks `decide +kernel` and `native_decide` in the checker.

<details><summary>Reviewer's changes to the draft</summary>

- count_min_error_bound: the tail theorem was FALSE as drafted (s = [] gives Pr = 1 > 1/(εw) when εw > 1; a probe proves the negation). Added the hypothesis `s ≠ []`, made milestone 1 a precise list-sum statement, and made milestone 4 use t = ε·length > 0.
- cut_and_choose: reshaped. `unfold shares; grind` closes the drafted `proportional` in one line, and cut_exists is one IVT application, so the problem was about 5 min. Added `median_cut_iff` (the cutter is guaranteed 1/2 against every chooser iff she cuts at her median; the forward direction uses B := A). Kept cut_exists and a chooser side claim. Re-probed: tier fails, a 6-line proof compiles.
- Added an easy warm-up, lz77_decoder. It freezes Tok/copyN/step/decode once (rfl/decide-checked examples, including an invalid copy that returns none). The LZ77 medium and hard now reuse it instead of the medium owning the definitions.
- amplification_by_repetition: replaced `pow_le_pow_left`, which is an unknown identifier at the pin, with `ENNReal.pow_le_pow_left` / `gcongr` (re-checked).
- Freivalds and libraries: replaced the deprecated `Finset.filter_card_add_filter_neg_card_eq_card` with `Finset.card_filter_add_card_filter_not`. Stated that A, B, C are square n×n matrices.
- price_of_anarchy: replaced the nonexistent `Finset.exists_pos_of_sum...` with by_contra + `Finset.sum_nonpos`. Gave sum_bound its hypotheses (a, c ≥ 0, f feasible).
- count_min_never_underestimates: renamed `insert` to `addItem` (avoids shadowing the global `insert`). Made r an explicit argument of exact_of_no_collision.
- von_neumann_fair_coin: the solution must show that the uniform coin is a fixed point, so the hypothesis hp can be satisfied; noted on the card.
- gale_shapley_is_stable: wrote out Perfect explicitly, dropped the unneeded invariant (d), and spelled out why (a) and (c) are preserved. gale_shapley_terminates: retimed to 20 min (about 25-30 lines) and wrote out Free/accepts/Stuck.
- matching_pennies_nash: wrote out both best-response conditions explicitly; retimed to 20 min.
- each_shuffle_has_probability_one_sixth: noted that it differs from E098 (permutation type and card_perm vs Fin 6 and toMeasure). truthful_posted_prices: corrected the converse proof sketch (c ≤ θ comes from v = θ against losing).
- Modeling rules: reconciled the matching representation (total functions for fixed instances, woman → Option man for the GS machine), placed the LZ77 definitions in the easy warm-up, and stated that Step increments next even on rejection.
- features_checked: re-verified about 50 library names at the pin and recorded the 3 corrections (pow_le_pow_left missing, filter_card deprecated, PMF.bernoulli deprecated), the count-min counterexample, the cake tier failure, and the Vickrey and LZ77 tier checks.
- Duplicate check vs lean/INDEX.md: no overlaps beyond the H016 (prefix decoding), H054 (random-permutation fixed points), M083 (PMF monad) and E098 (fair die) boundaries already stated in the scope. No existing problems are absorbed.

</details>
