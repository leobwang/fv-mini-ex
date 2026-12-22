# Lean 11 · Formal languages and compilers

Catalog section for `lean/medium|hard/11_formal_languages_and_compilers/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions (lean 11_formal_languages_and_compilers)**, from the pilot E128–E130 and M193. Learner run on M193: solved, no hints opened, first `./check` passed (weak evidence of difficulty). Items marked † were probed at the pin while writing this block.

- **Files and imports.** Four files per folder: `problem.lean`, `solution.lean`, `guide.lean`, `cheatsheet.md`. Easies go in `lean/easy/`, the rest in `lean/<tier>/11_formal_languages_and_compilers/<ID>_<slug>/`. Easies `import Mathlib`. Mediums and hards import the specific `Mathlib.Computability.*` modules plus `Mathlib.Tactic`; without the latter `linarith` and `ring` are unknown†. The guide has the same imports. Compiler problems (M201–M204, H122, H123) import nothing and drop the `mathlib` tag; `omega`, `grind`, `simp` and `decide` still work there†.
- **Namespaces.** `namespace <ID>` (guide: `<ID>Guide`). `open Computability` goes between the imports and the namespace, only where `∗` is used. Never `open RegularExpression`. Folders are standalone: copy spec blocks, never import another problem.
- **Words and languages.** A word is `w : List α`, head read first. A language is `def name : Language AB := {w | …}`. The two-letter alphabet is `inductive AB | a | b` with `deriving DecidableEq`, inside the SPEC.
- **Automata.** Mathlib's `DFA`/`NFA`/`εNFA` with `where step … / start := … / accept := …`, as in `parity` (E128) and `mod3` (M193). Theorems say `M.accepts = L`. Say in words that `accepts` holds words and `accept` holds states.
- **Grammar names: use the built ones, not the catalog's `R1`/`R0`.** H120 copies E130's SPEC block verbatim: `AB`, `abbrev ruleWrap` (S → a S b), `abbrev ruleEps` (S → ε), `abbrev g : ContextFreeGrammar AB := ⟨Unit, (), {ruleWrap, ruleEps}⟩`. All three must be `abbrev`.
- **Blocks to repeat verbatim.** The first problem fixes the text: `union` M195 → H117; `star` H118 → H117 (`hstar`); `CNF`/`Gen` M200 → H121; `anbn` H119 → H120; `AEnv`/`simpA`/`Agree` M202 → H122. The straight-line IR (`State`, `AExp` with `num var plus times`, `aeval`, `update`, `Prog`, `exec`, `fv`, `live`) comes from M047. Add `deriving DecidableEq` to `AExp` where a `decide` witness compares programs (M203).
- **No channel, crash or leakage model.** Failure appears only as `Option` (stack underflow, parse error). The GOAL says what `none` means.
- **State facts.** State an invariant for **every** word, not only accepted ones, as `∀ w, …` in a `have` (M193's `inv`) or a milestone. The spec does not state it; the SKELETON asks for it as a question ("which number is the state, in terms of `val w`?").
- **Spec text.** The GOAL defines every domain word in place (DFA, terminal, ε, most significant bit first) and expands abbreviations once. Give spec defs a one-line comment, as E130 does. Theorem statements end in `:=` inside the SPEC, with the hole after `-- END SPEC`.
- **SKELETONs.** One per theorem, `/- SKELETON · <name>`, numbered plain-word steps, refs right-aligned (`R3 → R4`). Easies put the expected goal on its own line under the step. Mediums name each `have` and describe it in words (`hs : the state after w ++ [b], from the state after w`), leaving the formula to the learner; the exact statement appears in H2. If a step is only for readability, say so (E129 step 1).
- **HINTS.** After `end <ID>`: H1 the idea, H2 the statements and lemma names with R-refs, H3 near-code.
- **Guide toys (never the exercise's objects).** DFA: `allA` over the guide's own `AB` with `isA` (E128), `len4 : DFA Bool (Fin 4)` with `fourfold` (M193). Fold: `total`. Regex: number words and `{[c, d]}∗`. Grammar: `k` with `ruleLoop`/`ruleStop` over `Bool`. No toys exist yet for NFA, εNFA paths, IRs, parsers or stack code; the first problem in each strand adds one.
- **Do not make the toy isomorphic to the exercise.** The learner found M193 "mostly a transfer of W1–W3": the invariant could be read off W2. In later mediums the W-examples show each technique separately, and the key generalisation (`Agree`, the `union` path lemma, the parser suffix `r`) stays out of the guide.
- **Induction on words.** For left-to-right runs and `foldl`, use `induction w using List.reverseRecOn with | nil | append_singleton w b ih` and `DFA.`/`NFA.eval_append_singleton`. For lemmas about `evalFrom s`, use plain induction `generalizing s` with `DFA.evalFrom_cons`. Plain `induction w` on `eval` gives an `ih` that does not fit.
- **What automation does on M193†.** On the main theorem, `simp_all`, `aesop` and `grind`, given the definitions, all fail. Once `inv` is stated, its step closes with `simp [val, mod3, DFA.eval_append_singleton] at *; omega`; `grind` with the same names fails. So the difficulty must sit in finding the invariant.
- **Concrete membership.** `decide` fails on `w ∈ M.accepts` and on `w ∈ L` for a set-builder `L` (no `Decidable`)†. Use `rw [DFA.mem_accepts]; rfl` for `∈`, and `simp [DFA.mem_accepts, DFA.eval, M]` for `∈` or `∉`. For a small concrete NFA, `simp [NFA.mem_accepts, NFA.evalFrom, NFA.stepSet, M]` works; without the last two lemma names it stops at `stepSet`†.
- **Unfolding membership in a `Language`†.** After unfolding the name, `rw [Set.mem_setOf_eq]` fails and `simp [L]` stops at `w ∈ {w | …}`, because the type is `Language`, not `Set`. Use `change`, `Iff.rfl`, or `obtain ⟨n, rfl⟩ := h` for an `∃`. Likewise `w ∈ {v}`: `rw [Set.mem_singleton_iff]` and `simp` fail; `rfl`, `Iff.rfl` or `exact Set.mem_singleton_iff` work.
- **Regex induction (M198, M199, H117)†.** Alternatives are `zero | epsilon | char a | plus P Q ihP ihQ | comp P Q ihP ihQ | star P ih`. Goals then show `P.plus Q`, `P.comp Q` and `RegularExpression.zero`, on which `rw [matches'_add]`, `rw [matches'_mul]` and `rw [matches'_zero]` fail. Use `change P.matches' + Q.matches' = _` or `simp only [RegularExpression.matches']`; `matches'_star` and `matches'_char` do rewrite. Plain `simp` turns `+` into `⊔`.
- **Path and derivation induction†.** `εNFA.IsPath`: `| nil s | cons t s u a x hstep hp ih` (the middle state `t` comes first). `g.Derives`: `induction h with | refl | tail h₁ h₂ ih`. For a rule, `simpa using h` turns `r ∈ g.rules` into `r = ruleWrap ∨ r = ruleEps`.
- **Choices Lean cannot make.** Where to cut a word (`show u ++ v ∈ _`, `show [[b], [b]].flatten ∈ _`) and the middle string (`trans_produces (v := …)`). Name them in the SKELETON as the learner's decision.
- **Unfolding traps.** `simp only [M]` also replaces `M` inside `M.eval w`, so `ih` stops matching; prove a one-step equation by `rfl` instead. `rw [f]` unfolds one instance, `unfold f` all of them. `rw [← inv w]` needs `change` first.
- **Traps section.** Compile every trap and quote the real error text. Say whether a wrong step is a dead end or only costs a step: `rw [val]` in M193 still leads to a proof with a final `rfl`, which its trap does not say. Two M193 traps (plain `induction w` on the exercise itself, and "accepted words only") were not tested by the learner.
- **Not covered by the pilot:** NFA set semantics, εNFA paths, quotients, Myhill–Nerode, CNF/CYK, parsers, all compiler passes, and any `MILESTONE`. The first problem in each strand fixes names from the Modeling rules; later ones copy them.


**Scope:** Topic 11 teaches finite automata, regular expressions, regularity and non-regularity, context-free grammars and parsing, all on Mathlib's own Computability definitions (DFA, NFA, εNFA, RegularExpression, Language, ContextFreeGrammar). It also proves classic compiler passes correct on small frozen IRs: constant propagation (straight-line and IMP with loops), dead-code elimination, peephole optimisation, register allocation by coloring, and a recursive-descent parser. Topic 03 (semantics) already has constant folding of one expression (M038), liveness soundness (M047), a stack-machine compiler (H019), a Brzozowski regex matcher (H022) and a sign-domain abstract interpreter (H025), and this topic does not repeat them. Its compiler problems are optimisations across statements (env or dataflow invariants, refinement, renaming simulation), and its regex problems go through Mathlib's `RegularExpression.matches'` and automata.

**Libraries and features:** Mathlib: Mathlib.Computability.DFA, .NFA, .EpsilonNFA, .RegularExpressions, .ContextFreeGrammar and .MyhillNerode (Language comes in transitively), plus Mathlib.Data.Finite.Prod for the `Pi.finite` instance used in Moore's pigeonhole step. The header tag is `mathlib`, with `open Computability` for the `∗` notation. The compiler problems (constant propagation, DCE, peephole, parser, register allocation, IMP constant propagation) need core Lean 4.32 only and import nothing. No physlib.

**Modeling rules** (every problem in this topic states these):

- Words are `List α`. Languages are Mathlib's `Language α` (a `Set (List α)`): `+` is union, `*` is concatenation and `∗` is Kleene star, which needs `open Computability`. Concrete alphabets are small named inductives (`Bool`, or `inductive AB | a | b deriving DecidableEq`) declared inside the problem namespace. Concrete languages are named `def … : Language AB := {w | …}`, never inline set-builders with ascriptions.
- Automata are Mathlib's `DFA α σ`, `NFA α σ` and `εNFA α σ`, never re-implemented. Whenever finiteness matters the statement says `[Fintype σ]` or `[Finite σ]`. Concrete automata use a named inductive state type with at most 4 states (or `Fin 3`). The general constructions (union, concat and star εNFA gadgets, quotient DFA, Moore relation) are frozen defs.
- Regular expressions are Mathlib's `RegularExpression α`, with meaning `matches'`. Frozen defs that pattern-match on them use the dot constructors (`.zero`, `.epsilon`, `.char a`, `.plus P Q`, `.comp P Q`, `.star P`). Under `open RegularExpression` the bare pattern `star` is ambiguous with `Star.star` (probed). Do not redo H022 (Brzozowski matcher) or Mathlib's `rmatch_iff_matches'`.
- Regularity means `Language.IsRegular` (there is a DFA with `Fintype` states). A non-regularity problem fixes its technique: the pumping problem bans the Myhill–Nerode names, and the Myhill–Nerode problem uses `isRegular_iff_finite_range_leftQuotient`.
- Context-free grammars are Mathlib's `ContextFreeGrammar` with a `Finset` of rules. A concrete grammar and its rules must be `abbrev`s: with a plain `def`, `g.NT` does not reduce and Finset rule membership fails (probed). CNF grammars (CYK, soundness) are a frozen local `structure CNF (N T)` with rule lists and an inductive `Gen`, linked to Mathlib by a frozen `toCFG`.
- Program state is `Nat → Int`. Variables are `Nat`, values are unbounded `Int`, and there is no overflow or float anywhere. Straight-line code is `List (Nat × AExp)` run front to back, with `exec`/`fv`/`live` as in M047. IMP has inductive big-step semantics. The stack machine returns `Option (List Int)`, where `none` means stack underflow.
- Every analysis and transformation (live, simpA, cp, dce, peep, interf, rename, CYK table, Thompson gadgets, Moore relation E) is a frozen def in the spec, and the learner proves theorems about it. Transformations are written by structural recursion, not `termination_by`, so that the concrete witness theorems evaluate under `decide` (a well-founded `peep` made the `decide` witness fail; probed). Each spec pins the meaning: a full-state equality when nothing is dropped, agreement on an explicit output list L when code is removed, and refinement (original succeeds implies optimised gives the same result) when the optimisation can turn a failure into a success. In that last case a frozen counterexample theorem shows that plain equality is false.
- Register allocation: registers are `Fin k` used through `.val`, and allocation is a total function from virtual variables to registers. Interference is Chaitin-style: a defined variable conflicts with every other variable live after its definition. No spilling, no move coalescing.
- Statements quantify over all initial states and all words. Concrete witness theorems (non-idempotent DCE, inexact peephole, a 3-register allocation) must be closable by `decide` on the frozen defs (probed). Concrete DFA/NFA membership is not decidable by `decide` (accept is a Set) and goes through `DFA.mem_accepts` plus `rfl`/`simp`.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E128 | Running a DFA on a word | easy | 1-2 min |  |
| E129 | A regular expression matches a word | easy | 2-3 min |  |
| E130 | A two-step context-free derivation | easy | 2-3 min |  |
| M193 | A DFA that computes a binary number mod 3 | medium | 10-15 min |  |
| M194 | An NFA guesses the second-from-last symbol | medium | 15-20 min |  |
| M195 | Union of two ε-NFAs | medium | 15-20 min |  |
| M196 | Quotienting a DFA by a congruence preserves its language | medium | 15-20 min |  |
| M197 | Equal counts is not regular (Myhill–Nerode) | medium | 15-20 min |  |
| M198 | Reversing a regular expression | medium | 5-10 min |  |
| M199 | Deciding whether a regular expression matches nothing | medium | 10-15 min |  |
| M200 | Chomsky-normal-form derivations are Mathlib derivations | medium | 15-20 min |  |
| M201 | A recursive-descent parser for prefix notation | medium | 15-20 min |  |
| M202 | Constant propagation through straight-line code | medium | 15-20 min |  |
| M203 | Dead-code elimination, and why one pass is not enough | medium | 15-20 min |  |
| M204 | Peephole optimisation of stack code is a refinement | medium | 15-20 min |  |
| M411 | UTF-8: the decoder accepts only shortest forms | medium | 15-20 min |  |
| H116 | Moore's partition refinement computes state equivalence | hard | 1-1.5 h |  |
| H117 | Thompson's construction: regex to ε-NFA | hard | 1-2 h |  |
| H118 | The Kleene-star gadget for ε-NFAs | hard | 1-1.5 h |  |
| H119 | aⁿbⁿ is not regular (pumping lemma) | hard | 45-75 min |  |
| H120 | The grammar S → aSb \| ε generates exactly aⁿbⁿ | hard | 1-1.5 h |  |
| H121 | The CYK table is correct | hard | 1-2 h |  |
| H122 | Constant propagation for IMP with loops | hard | 1-1.5 h |  |
| H123 | Register allocation by interference-graph coloring | hard | 40-60 min |  |

#### E128 · Running a DFA on a word

`dfa_run_on_a_word` · easy · 1-2 min

- **Spec:** Frozen: `parity : DFA Bool Bool` with `step s b := xor s b`, `start := false` and `accept := {false}` (it accepts the words with an even number of `true`s). Prove `[true, false, true] ∈ parity.accepts` and `[true] ∉ parity.accepts`.
- **Constructs:** DFA structure (step/start/accept), DFA.accepts, DFA.mem_accepts, DFA.eval, DFA.evalFrom = List.foldl, simp / rfl unfolding
- **Notes:** Trap for the cheatsheet: `decide` fails because `accept` is a `Set` with no Decidable instance (re-probed). Show `simp [DFA.mem_accepts, DFA.eval, DFA.evalFrom, parity]`, which closes both halves, or `rw [DFA.mem_accepts]; rfl` for the ∈ half. The ∉ half rules out a vacuous answer.

#### E129 · A regular expression matches a word

`regex_matches_a_word` · easy · 2-3 min

- **Spec:** For `a b : α`, prove `[a, b, b] ∈ (RegularExpression.char a * (RegularExpression.char b).star).matches'`. This means rewriting the regex meaning into the Language operations `{[a]} * {[b]}∗`, then picking the witnesses for concatenation and star.
- **Constructs:** RegularExpression constructors and `*` (comp), matches'_mul / matches'_star / matches'_char, Language `*` and `∗` (open Computability), Language.append_mem_mul, Language.join_mem_kstar with L := [[b],[b]], singleton-language membership by rfl
- **Notes:** The card must `open Computability`, otherwise `∗` does not parse. Traps (probed): `simp [Language.mem_mul, Language.mem_kstar]` leaves an existential, so the learner picks the witnesses. `simp` does not close `[b] ∈ ({[b]} : Language α)`, but `rfl` does. A full solution path compiles (review6.lean). This one warm-up introduces both `matches'` and the Language algebra.

#### E130 · A two-step context-free derivation

`cfg_two_step_derivation` · easy · 2-3 min

- **Spec:** Frozen: `inductive AB | a | b`, the rule abbrevs `R1 : ContextFreeRule AB Unit := ⟨(), [.terminal .a, .nonterminal (), .terminal .b]⟩` (S → a S b) and `R0 := ⟨(), []⟩` (S → ε), and `abbrev g : ContextFreeGrammar AB := ⟨Unit, (), {R1, R0}⟩`. Prove `[AB.a, AB.b] ∈ g.language`.
- **Constructs:** ContextFreeGrammar, ContextFreeRule, Symbol.terminal/nonterminal, mem_language_iff, Produces, Derives.trans_produces, Produces.single, ContextFreeRule.Rewrites.head / .cons, Finset membership by simp
- **Notes:** This is the same grammar as the hard cfg_anbn_language, so the warm-up leads into it. g and the rules must be `abbrev`s. With `def`, `g.NT` does not reduce and `R1 ∈ g.rules` is not closed by simp (re-probed). The full proof compiles with abbrev (review2.lean). The intermediate sentential form must be given explicitly (`v := …`).

#### M193 · A DFA that computes a binary number mod 3

`dfa_binary_mod_three` · medium · 10-15 min

- **Spec:** Frozen: `val : List Bool → ℕ := List.foldl (fun n b => 2 * n + if b then 1 else 0) 0` (most significant bit first), and `mod3 : DFA Bool (Fin 3)` with `step s b := ⟨(2 * s.val + if b then 1 else 0) % 3, _⟩`, `start := 0` and `accept := {0}`. Prove `mod3.accepts = {w | val w % 3 = 0}`.
- **Constructs:** DFA state invariant `(mod3.eval w).val = val w % 3`, DFA.eval_append_singleton with List.reverseRecOn (or induction generalizing start state and accumulator), List.foldl_append, Nat.add_mod / Nat.mul_mod, Fin.ext, Set.ext
- **Notes:** The lesson is that a DFA state is an invariant over the prefix read so far. simp_all/aesop/grind do not close it (probed). Trap: foldl reads left to right, so either do induction on the reversed list (reverseRecOn with eval_append_singleton) or generalize both the DFA start state and the foldl accumulator.

#### M194 · An NFA guesses the second-from-last symbol

`nfa_second_from_last` · medium · 15-20 min

- **Spec:** Frozen: `inductive Q | q0 | q1 | q2` and `second : NFA Bool Q` with q0 –b→ {q0, q1} if b = true else {q0}, q1 –_→ {q2}, q2 –_→ ∅, start {q0} and accept {q2}. Prove `second.accepts = {w | ∃ u b, w = u ++ [true, b]}`.
- **Constructs:** NFA α σ with Set-valued step, NFA.evalFrom / NFA.eval, NFA.stepSet, NFA.mem_stepSet, NFA.eval_append_singleton, NFA.mem_accepts, List.reverseRecOn, case analysis on the last two symbols
- **Notes:** Key lemma: characterise each state's membership in `second.eval w`. q0 is always there, q1 iff the last symbol is true, q2 iff the second-from-last is true. This is the topic's only problem about NFA set semantics. Mathlib's subset construction (NFA.toDFA_correct) is not needed. Reshaped from third-from-last (4 states), which needed three layers of list case analysis and would overrun 20 min. Spec probed: it elaborates and simp_all/aesop/grind fail.

#### M195 · Union of two ε-NFAs

`enfa_union_gadget` · medium · 15-20 min

- **Spec:** Frozen: `union M₁ M₂ : εNFA α (σ₁ ⊕ σ₂)` with step `inl s ↦ Sum.inl '' M₁.step s a` and `inr s ↦ Sum.inr '' M₂.step s a`, start `Sum.inl '' M₁.start ∪ Sum.inr '' M₂.start` and accept likewise. Prove `(union M₁ M₂).accepts = M₁.accepts + M₂.accepts`.
- **Constructs:** εNFA, εNFA.IsPath (induction on paths), εNFA.mem_accepts_iff_exists_path, List.reduceOption, Set.image / Set.mem_image, Language.mem_add, Sum injectivity
- **Notes:** Key lemma: `(union M₁ M₂).IsPath (.inl s) t x ↔ ∃ t', t = .inl t' ∧ M₁.IsPath s t' x` (and the same for inr), by induction on IsPath. Mathlib's DFA.union / accepts_union is a product DFA and does not help with εNFA paths. This problem introduces the path technique for the two Thompson hards, which reuse this exact `union` def.

#### M196 · Quotienting a DFA by a congruence preserves its language

`dfa_quotient_preserves_language` · medium · 15-20 min

- **Spec:** Frozen: for a `Setoid σ` r compatible with steps (`hstep : ∀ s t a, r s t → r (M.step s a) (M.step t a)`), `quot M r hstep : DFA α (Quotient r)` with `step q a := Quotient.map (M.step · a) _ q`, start ⟦M.start⟧ and accept {q | ∃ s ∈ M.accept, ⟦s⟧ = q}. Prove (1) if also `∀ s t, r s t → (s ∈ M.accept ↔ t ∈ M.accept)`, then `(quot M r hstep).accepts = M.accepts`; and (2) `M.acceptsFrom s = M.acceptsFrom t → M.acceptsFrom (M.step s a) = M.acceptsFrom (M.step t a)`. Part (2) shows that language equivalence of states is such a congruence, so the minimal DFA is a quotient.
- **Constructs:** Setoid, Quotient, Quotient.map, Quotient.mk, Quotient.sound / Quotient.exact, DFA.evalFrom_cons, DFA.mem_acceptsFrom, DFA.acceptsFrom, Set.ext
- **Notes:** Key lemma: `(quot M r hstep).evalFrom ⟦s⟧ w = ⟦M.evalFrom s w⟧`, by induction on w generalizing s. Trap: the accept direction of (1) needs the accept-compatibility hypothesis to move from a representative s to the given state. This problem gives the quotient. The Moore hard computes the relation.

#### M197 · Equal counts is not regular (Myhill–Nerode)

`myhill_nerode_equal_counts` · medium · 15-20 min

- **Spec:** Over `inductive AB | a | b`, with `eqCount : Language AB := {w | w.count .a = w.count .b}`, prove `¬ eqCount.IsRegular`.
- **Constructs:** Language.isRegular_iff_finite_range_leftQuotient, Language.leftQuotient, Language.mem_leftQuotient, injectivity of n ↦ leftQuotient (replicate n .a) with witness replicate n .b, Set.infinite_range_of_injective, Set.Infinite.mono, List.count_append, List.count_replicate
- **Notes:** This contrasts in technique with the pumping hard, which uses a different language (aⁿbⁿ) and bans these names. Define the language as a named `def … : Language AB`. After `rw [isRegular_iff_finite_range_leftQuotient]; simp_all` the goal is `(Set.range eqCount.leftQuotient).Infinite` (probed). Trap: the range of `n ↦ leftQuotient (aⁿ)` is a subset of `Set.range leftQuotient`, so the learner needs `Set.Infinite.mono` (or `Set.range_comp_subset_range`).

#### M198 · Reversing a regular expression

`regex_reversal` · medium · 5-10 min

- **Spec:** Frozen: `rrev : RegularExpression α → RegularExpression α`, which swaps the two factors of every `.comp` and recurses everywhere else. Prove `(rrev P).matches' = P.matches'.reverse` for every P.
- **Constructs:** structural induction on Mathlib RegularExpression (zero/epsilon/char/plus/comp/star), matches'_* lemmas, Language.reverse_mul (anti-homomorphism) / reverse_add / reverse_kstar / reverse_one / reverse_zero, Language.ext with mem_reverse for the char case
- **Notes:** Re-probed: `induction P <;> simp_all [rrev, RegularExpression.matches']` closes four cases and leaves char (`{[a]} = {[a]}.reverse`, by ext and mem_reverse) and plus (simp turns + into ⊔, so rewrite with reverse_add before simp, or use rfl). This is the low end of medium. Define rrev with dot constructors (`.star P`), because a bare `star` pattern is ambiguous under `open RegularExpression` (probed).

#### M199 · Deciding whether a regular expression matches nothing

`regex_emptiness_check` · medium · 10-15 min

- **Spec:** Frozen: `isEmpty : RegularExpression α → Bool` (zero ↦ true; epsilon, char, star ↦ false; plus ↦ &&; comp ↦ ||). Prove `isEmpty P = true ↔ P.matches' = 0`.
- **Constructs:** induction on RegularExpression, Language.mem_mul, Language.notMem_zero, Language.nil_mem_kstar, Language.ext, Bool.and_eq_true / Bool.or_eq_true, a hand-proved lemma `l * m = 0 ↔ l = 0 ∨ m = 0`
- **Notes:** Mathlib has no `NoZeroDivisors (Language α)` instance (`exact?` fails, re-probed), so `mul_eq_zero` is unavailable and the product lemma is the real work. After `induction P <;> simp_all [isEmpty]` five goals remain (¬1=0, ¬{[a]}=0, the ⊔ case, the product case, ¬l∗=0). This is a different lesson from Mathlib's matchEpsilon (nullability) and from regex_reversal (a decision procedure rather than a transformation).

#### M200 · Chomsky-normal-form derivations are Mathlib derivations

`cnf_derivation_sound` · medium · 15-20 min

- **Spec:** Frozen: `structure CNF (N T)` with `bin : List (N × N × N)` (A → B C), `term : List (N × T)` (A → a) and `start : N`; an inductive `Gen g : N → List T → Prop` (term rule: Gen A [a]; bin rule: Gen B u → Gen C v → Gen A (u ++ v)); and `toCFG g : ContextFreeGrammar T` whose rules are the `toFinset` of both lists mapped to ContextFreeRule. Prove `Gen g A w → (toCFG g).Derives [Symbol.nonterminal A] (w.map Symbol.terminal)`.
- **Constructs:** induction on an inductive predicate, ContextFreeGrammar.Produces / Derives, Rewrites.head, Produces.single, Derives.trans, Derives.append_left / append_right, List.mem_toFinset, List.mem_map, List.map_append
- **Notes:** Only soundness is asked. Completeness (a Mathlib derivation yields Gen) needs a lemma that splits derivations of concatenations, and is out of scope (open question). toCFG needs [DecidableEq N] [DecidableEq T] (probed). Trap: in the bin case, derive [B, C] first, then rewrite B with append_right and C with append_left.

#### M201 · A recursive-descent parser for prefix notation

`prefix_parser_roundtrip` · medium · 15-20 min

- **Spec:** Frozen: `Expr` (num n / plus / times), tokens `Tok` (num n / plus / times), `print : Expr → List Tok` in prefix (Polish) order, a fuel-driven parser `parseF : Nat → List Tok → Option (Expr × List Tok)` that returns the tree and the remaining tokens, and `parse ts := match parseF ts.length ts with | some (e, []) => some e | _ => none`. Prove `parse (print e) = some e` (completeness) and `parse ts = some e → ts = print e` (soundness, which makes parsing unambiguous).
- **Constructs:** Option bind in do-notation, fuel argument, induction on Expr generalizing fuel and suffix, induction on fuel for soundness, List.append_assoc, length bounds `(print e).length ≤ fuel`
- **Notes:** Key generalisations: `∀ f r, (print e).length ≤ f → parseF f (print e ++ r) = some (e, r)`, and `parseF f ts = some (e, r) → ts = print e ++ r`. This is at the top of the medium band because there are two inductions. It differs from H019 (a postfix compiler into a stack machine) and from M044/M050 (fuel interpreters): this one is about a parser with leftover input.

#### M202 · Constant propagation through straight-line code

`constant_propagation_straight_line` · medium · 15-20 min

- **Spec:** Frozen: AExp/aeval/update/exec over `State := Nat → Int` and `Prog := List (Nat × AExp)`; `AEnv := Nat → Option Int`; `simpA env a` (replace known variables by constants, fold num+num and num*num); `constOf`; and `cp env ((x,a)::p) := (x, simpA env a) :: cp (setEnv env x (constOf (simpA env a))) p`. Prove `exec (cp (fun _ => none) p) s = exec p s` for every p and s (equality of whole states).
- **Constructs:** generalising to an environment invariant `Agree env s := ∀ x n, env x = some n → s x = n`, an evaluation lemma for simpA under Agree, `split` on match results, funext, induction on the program generalizing env and s
- **Notes:** Unlike M038, which folds within one expression, the lesson here is the forward dataflow invariant carried across assignments. The learner must find the Agree generalisation, because the frozen theorem starts from the empty env. Trap: after `x := a`, the env entry for x must be overwritten (setEnv to none when not constant), or a stale constant breaks Agree. This is the warm-up for the IMP hard.

#### M203 · Dead-code elimination, and why one pass is not enough

`dead_code_elimination` · medium · 15-20 min

- **Spec:** Frozen: the straight-line IR, `fv`, backward `live p L` (exactly M047's, which adds `fv a` even when x is dead) and `dce ((x,a)::p) L := if x ∈ live p L then (x,a) :: dce p L else dce p L`. Prove (1) `∀ y ∈ L, exec (dce p L) s y = exec p s y`, and (2) `∃ p L, dce (dce p L) L ≠ dce p L`: liveness computed on the original program keeps assignments that only feed dead ones.
- **Constructs:** agreement-on-live-variables generalisation (two states agreeing on live p L, one running dce p L and the other p), update lemmas, if-splitting on list membership, a concrete witness by decide
- **Notes:** It shares `live` with M047, but the theorem is about a transformation that drops instructions. Generalisation needed: `(∀ z ∈ live p L, s1 z = s2 z) → ∀ y ∈ L, exec (dce p L) s1 y = exec p s2 y` (re-probed: naive induction plus simp_all does not close it). Part (2) is the classic cascade of dead code under standard liveness. The probed witness `[(1, .num 0), (2, .var 1)]` with L = [0] closes by `decide`, and finding the witness is the point.

#### M204 · Peephole optimisation of stack code is a refinement

`peephole_stack_code` · medium · 15-20 min

- **Spec:** Frozen: `Instr` (push n / load x / add / mul), `run : List Instr → State → List Int → Option (List Int)` (none on underflow) and a structurally recursive `peep`, which rewrites `push a :: push b :: add :: c` to `push (a+b) :: peep c`, drops `push 0; add` and `push 1; mul`, and otherwise keeps the instruction and recurses. Prove (1) `run c s st = some r → run (peep c) s st = some r`, and (2) `∃ c s st, run (peep c) s st ≠ run c s st`: dropping `push 0; add` can turn an underflow into success, so only refinement holds.
- **Constructs:** fun_induction on peep, case analysis on the stack shape, Option reasoning, Int.add_zero / Int.mul_one, a decide witness ([.push 0, .add] on an empty stack)
- **Notes:** Teaches the refinement form of compiler correctness and why the equality spec would be false. It differs from H019 (compiler correctness) and M012. The theorem needs generalisation over st. peep must stay structurally recursive (`push (a+b) :: peep c`, no re-scan): with a well-founded cascading version, the decide witness fails (probed). `grind [run, peep]` does not close (1) (probed). Trap: the pattern order puts `push a :: push b :: add` before `push 0 :: add`.

#### M411 · UTF-8: the decoder accepts only shortest forms

`utf8_decode_canonical` · medium · 15-20 min

- **Spec:** Frozen, all over `Nat` code points and `List UInt8`: `IsScalar cp := cp ≤ 0x10FFFF ∧ ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF)`. `encode cp` is the shortest form: 1 byte below 0x80, 2 below 0x800, 3 below 0x10000, else 4, with bytes `.ofNat (0xC0 + cp / 64)`, `.ofNat (0x80 + cp % 64)` and so on. `Cont x := 0x80 ≤ x.toNat ∧ x.toNat ≤ 0xBF`. `SecondOk lead x := Cont x ∧ (lead.toNat = 0xE0 → 0xA0 ≤ x.toNat) ∧ (lead.toNat = 0xED → x.toNat ≤ 0x9F) ∧ (lead.toNat = 0xF0 → 0x90 ≤ x.toNat) ∧ (lead.toNat = 0xF4 → x.toNat ≤ 0x8F)`. `decode : List UInt8 → Option (Nat × Nat)` is the byte table of RFC 3629: lead byte ≤ 7F, C2–DF, E0–EF or F0–F4, then `SecondOk` and `Cont` tests on the following bytes; it returns the code point and the number of bytes read, or `none`. Prove (1) `decode_sound : decode bs = some (cp, n) → IsScalar cp ∧ n ≤ bs.length ∧ bs.take n = encode cp`, and (2) `decode_encode : IsScalar cp → ∀ rest, decode (encode cp ++ rest) = some (cp, (encode cp).length)`. Holes: the two proofs.
- **Constructs:** `repeat' split at h` on nested `if`/`match`, `all_goals`, `Option.some.injEq` / `Prod.mk.injEq`, `if_pos`/`if_neg` with `by omega` side goals, `UInt8.toNat_inj` and `UInt8.toNat_ofNat'` (bytes to `Nat`), `omega` with `/` and `%` by literals
- **Notes:** Core Lean only, no import. Shared with Dafny M086 and Verus H067 (same RFC subset, same table as M086). `n ≤ bs.length` is stated because `List.take` past the end does not fail, so `bs.take n = encode cp` alone would not say that n bytes were there. Probed: both full proofs compile, about 16 and 14 lines, axioms propext, Classical.choice, Quot.sound. `simp`, `simp_all`, `grind` (the last two also given the definitions), `decide`, `omega`, `exact?` and `try?` all fail on both theorems, and so does `grind` after the case split. `decide` checks on the frozen defs work: `encode 0x20AC = [0xE2, 0x82, 0xAC]`, and `[0xC0, 0x80]`, `[0xED, 0xA0, 0x80]` and `[0xE2, 0x82]` decode to `none`. `Cont` and `SecondOk` are frozen as `abbrev`s: with plain `def`s the `if`s in `decode` find no `Decidable` instance and the spec does not compile. Traps: in (2), unfold `Cont` and `SecondOk` before or together with rewriting by `UInt8.toNat_ofNat'`; otherwise the `toNat` inside them stays hidden and `omega` sees an opaque `(UInt8.ofNat _).toNat`; `rw` with a `toNat` fact fails with 'motive is not type correct' (the `if` carries a `Decidable` instance), and `simp only` does not; after `split at h`, `cases h` on `some (…) = some (cp, n)` with these large literals hits maxRecDepth, so use `simp only [Option.some.injEq, Prod.mk.injEq] at h` and `obtain ⟨rfl, rfl⟩ := h`. It differs from M201 (a recursive parser proved by two inductions): nothing here is recursive, and the lesson is exhaustive case splitting plus byte arithmetic.

#### H116 · Moore's partition refinement computes state equivalence

`moore_partition_refinement` · hard · 1-1.5 h

- **Spec:** Frozen: for `M : DFA α σ`, `E M : ℕ → σ → σ → Prop` with `E 0 s t := (s ∈ M.accept ↔ t ∈ M.accept)` and `E (k+1) s t := E k s t ∧ ∀ a, E k (M.step s a) (M.step t a)`. Prove (1) `E M k s t ↔ ∀ w, w.length ≤ k → (M.evalFrom s w ∈ M.accept ↔ M.evalFrom t w ∈ M.accept)`; (2) if `∀ s t, E M (k+1) s t ↔ E M k s t`, then `E M k s t ↔ M.acceptsFrom s = M.acceptsFrom t`; (3) `[Finite σ] → ∃ k, ∀ s t, E M (k+1) s t ↔ E M k s t`; (4) `[Finite σ] → ∃ k, ∀ s t, E M k s t ↔ M.acceptsFrom s = M.acceptsFrom t`.
- **Constructs:** recursive Prop-valued relation definitions, induction on k generalizing s t, DFA.evalFrom_cons, DFA.mem_acceptsFrom, Set.ext, funext/propext on relations, the Pi.finite instance (Finite (σ → σ → Prop)), Finite.exists_ne_map_eq_of_infinite
- **Milestones:**
  1. E_succ_le : E M (k+1) s t → E M k s t (the relations are antitone, so the partitions get finer)
  2. E_congr : if E M (k+1) = E M k pointwise, then E M k s t → E M k (M.step s a) (M.step t a)
  3. E_eq_of_lt : if i < j and E M i = E M j, then E M (i+1) = E M i (squeezed between them by antitonicity)
  4. pigeonhole : [Finite σ] → ∃ i j, i ≠ j ∧ E M i = E M j, via Finite.exists_ne_map_eq_of_infinite on k ↦ E M k
- **Notes:** Solution path: prove (1) by induction on k with the cases w = [] and a :: w; for (2), E_congr plus induction on w gives equal acceptsFrom, and the converse uses (1); for (3), use pigeonhole on the finite type σ → σ → Prop plus antitonicity; (4) combines (2) and (3). The spec must `import Mathlib.Data.Finite.Prod` (Pi.finite). The draft's Mathlib.Data.Fintype.Pi does not give `Finite (σ → σ → Prop)` for generic `[Finite σ]` (re-probed). The sharper bound k ≤ card σ is left out (open question).

#### H117 · Thompson's construction: regex to ε-NFA

`thompson_regex_to_enfa` · hard · 1-2 h

- **Spec:** Frozen: `St : RegularExpression α → Type` (zero, epsilon ↦ Unit; char ↦ Bool; plus, comp ↦ St P ⊕ St Q; star ↦ Option (St P)); the εNFA gadgets `charA c` (false –c→ true), `union` (as in the union medium), `concat` (an ε-edge from each M₁-accepting inl state to each inr start of M₂, start `Sum.inl '' M₁.start`, accept `Sum.inr '' M₂.accept`) and `star` (as in the star-gadget hard); and `thompson : (r : RegularExpression α) → εNFA α (St r)` with `[DecidableEq α]`, using `(0 : εNFA α Unit)` and `(1 : εNFA α Unit)` for zero and epsilon. Prove `Finite (St r)`, and, under the hypothesis `hstar : ∀ (σ : Type) (M : εNFA α σ), (star M).accepts = M.accepts∗` (the theorem of the star-gadget hard), `(thompson r).accepts = r.matches'` for every r.
- **Constructs:** dependent types computed by recursion on syntax, haveI for Finite instances from IHs, εNFA.IsPath induction and εNFA.isPath_append, εNFA.mem_accepts_iff_exists_path, List.reduceOption_append / _cons_of_some / _cons_of_none, Language.mem_mul, Sum image reasoning, structural induction on RegularExpression
- **Milestones:**
  1. zero_one : (0 : εNFA α Unit).accepts = 0 and (1 : εNFA α Unit).accepts = 1 (not closed by simp or rfl; probed)
  2. charA_accepts : (charA c).accepts = {[c]}
  3. union_accepts : (union M₁ M₂).accepts = M₁.accepts + M₂.accepts (re-prove the union medium's lemma)
  4. concat_accepts : (concat M₁ M₂).accepts = M₁.accepts * M₂.accepts, via a lemma that splits a path from inl to inr at its unique ε-crossing and a lemma that inl-only paths are M₁ paths
  5. assemble by induction on r, rewriting matches'_add/_mul/_star and using hstar for the star case
- **Notes:** Solution path: prove each gadget's language once, as a lemma over arbitrary εNFAs, then do structural induction on r. The full Thompson in one problem (star included) would run about 2.5-3.5 h for the target learner, so the star gadget is split out and enters as the hypothesis hstar. hstar is a true statement about a frozen def (proved in the companion hard), so it is not a vacuous assumption. It cannot trivialise the other cases. Mathlib has no regex-to-automaton construction, and simp_all/aesop/grind fail (probed). Trap: `St_finite` by `induction r <;> infer_instance` fails because IHs are not instances, so use haveI (probed).

#### H118 · The Kleene-star gadget for ε-NFAs

`enfa_star_gadget` · hard · 1-1.5 h

- **Spec:** Frozen: for `M : εNFA α σ`, `star M : εNFA α (Option σ)` with a hub state `none` that is the only start and the only accept state; `step none none := some '' M.start`; `step none (some _) := ∅`; `step (some s) (some c) := some '' M.step s (some c)`; and `step (some s) none := some '' M.step s none ∪ {t | s ∈ M.accept ∧ t = none}`. Prove `(star M).accepts = M.accepts∗`.
- **Constructs:** εNFA.IsPath induction from an arbitrary start state, εNFA.isPath_append, εNFA.mem_accepts_iff_exists_path, List.reduceOption lemmas, Language.mem_kstar / join_mem_kstar / nil_mem_kstar, List.flatten, Option case analysis, induction on the list of words in a star
- **Milestones:**
  1. lift_path : M.IsPath s t x' → (star M).IsPath (some s) (some t) x'
  2. loop_of_accepts : w ∈ M.accepts → ∃ x', x'.reduceOption = w ∧ (star M).IsPath none none x' (one round trip through the hub)
  3. star_sup : M.accepts∗ ≤ (star M).accepts, by induction on the list L from mem_kstar, concatenating round trips with isPath_append
  4. path_inv : (star M).IsPath u none x' → (u = none → x'.reduceOption ∈ M.accepts∗) ∧ (∀ s, u = some s → ∃ t ∈ M.accept, ∃ y' z', x' = y' ++ none :: z' ∧ M.IsPath s t y' ∧ z'.reduceOption ∈ M.accepts∗), by induction on the path
  5. assemble: (⊆) from path_inv at u = none, (⊇) from star_sup
- **Notes:** Solution path: (⊇) by lifting M's accepting runs into round trips and joining them; (⊆) by the two-part path invariant path_inv, proved by induction on IsPath, which says that every walk back to the hub ends with an M-accepting run. The hub design is correct (it avoids the classic bug where ε goes back to M's start), and the spec freezes it. Its theorem is the hypothesis hstar of thompson_regex_to_enfa. simp_all/aesop/grind fail (probed).

#### H119 · aⁿbⁿ is not regular (pumping lemma)

`anbn_not_regular_pumping` · hard · 45-75 min

- **Spec:** Over `inductive AB | a | b deriving DecidableEq`, with `anbn : Language AB := {w | ∃ n, w = List.replicate n .a ++ List.replicate n .b}`, prove `¬ anbn.IsRegular` using Mathlib's `DFA.pumping_lemma`. BANNED: isRegular_iff_finite_range_leftQuotient, finite_range_leftQuotient, of_finite_range_leftQuotient, leftQuotient_accepts.
- **Constructs:** unfolding Language.IsRegular to a DFA with Fintype states, DFA.pumping_lemma, Language.mem_mul and Language.mem_kstar (membership of the pumped word), List.append_inj, List.take / List.IsPrefix of replicate, List.eq_replicate_iff, List.count_append, List.count_replicate, omega
- **Milestones:**
  1. pump_twice : {a} * {b}∗ * {c} ≤ L → a ++ b ++ b ++ c ∈ L
  2. prefix_all_a : a ++ b ++ c = replicate p .a ++ replicate p .b → (a ++ b).length ≤ p → b = replicate b.length .a
  3. counts : in a ++ b ++ b ++ c, count .a = p + b.length and count .b = p
  4. anbn_counts_eq : w ∈ anbn → w.count .a = w.count .b
- **Notes:** Solution path: obtain ⟨σ, _, M, rfl⟩, set p := Fintype.card σ and x := aᵖbᵖ, apply DFA.pumping_lemma (signature re-verified), pump b twice, and the counts contradict each other (b ≠ [] gives b.length ≥ 1). The ban forces pumping, because with Myhill–Nerode this would be a medium (see myhill_nerode_equal_counts, a different language). Together with cfg_anbn_language it shows that aⁿbⁿ is context-free but not regular. simp_all/aesop/grind fail (probed).

#### H120 · The grammar S → aSb | ε generates exactly aⁿbⁿ

`cfg_anbn_language` · hard · 1-1.5 h

- **Spec:** Frozen: the abbrevs `R1`, `R0` and `g` from cfg_two_step_derivation (S → a S b | ε over AB) and `anbn` as in the pumping problem. Prove `g.language = anbn` and the corollary `anbn.IsContextFree`.
- **Constructs:** Derives as Relation.ReflTransGen (tail induction, Derives.eq_or_tail), ContextFreeRule.rewrites_iff, Produces, Derives.append_left / append_right, List.append_eq_append_iff, List.map_append / List.map_replicate, List.map_injective_iff (Symbol.terminal is injective), counting nonterminals in a sentential form
- **Milestones:**
  1. derives_step : ∀ n, g.Derives [S] (A^n ++ [S] ++ B^n), where A^n := replicate n (terminal .a) and B^n := replicate n (terminal .b); together with the ε rule this gives ⊇
  2. invariant : g.Derives [S] u → ∃ n, u = A^n ++ [S] ++ B^n ∨ u = A^n ++ B^n
  3. produces_inv : g.Produces (A^n ++ [S] ++ B^n) v → v = A^(n+1) ++ [S] ++ B^(n+1) ∨ v = A^n ++ B^n, and a terminal-only form produces nothing
  4. map_terminal_eq : w.map terminal = (replicate n .a ++ replicate n .b).map terminal → w = replicate n .a ++ replicate n .b
- **Notes:** Solution path: tail-induct on Derives while keeping the invariant. The crux is produces_inv. rewrites_iff gives p ++ [S] ++ q = A^n ++ [S] ++ B^n, and because S occurs once, p = A^n and q = B^n (compare List.count of the nonterminal, or use append_eq_append_iff with terminal-only lists). g must be an abbrev (re-probed). IsContextFree follows by exhibiting g. simp_all/aesop/grind fail on g.language = anbn (probed).

#### H121 · The CYK table is correct

`cyk_correct` · hard · 1-2 h

- **Spec:** Frozen: the CNF structure and `Gen` from cnf_derivation_sound, and the bottom-up table `table g w : ℕ → ℕ → ℕ → N → Bool` by structural recursion on a row bound n. In `table g w (n+1) len i A`: if len ≤ n, recurse; if len = 1, check the term rules against `w[i]?`; otherwise check every split 0 < k < len with every bin rule A → B C against `table g w n k i B` and `table g w n (len−k) (i+k) C`. Also `accepts g w := table g w w.length w.length 0 g.start`. Prove `1 ≤ len → len ≤ n → i + len ≤ w.length → (table g w n len i A = true ↔ Gen g A ((w.drop i).take len))` and `accepts g w = true ↔ Gen g g.start w`.
- **Constructs:** dynamic programming specified by structural recursion on the row bound, induction on n, List.any_eq_true and List.mem_range, Bool/beq reasoning, List.take/drop arithmetic (List.take_append_drop, List.drop_drop, List.take_take), Gen inversion, omega for index bounds
- **Milestones:**
  1. gen_ne_nil : Gen g A w → w ≠ [] (so 1 ≤ length; this settles the empty word in accepts_correct)
  2. segment_split : 0 < k → k < len → i + len ≤ w.length → (w.drop i).take len = (w.drop i).take k ++ (w.drop (i + k)).take (len - k)
  3. segment_one : i < w.length → ((w.drop i).take 1 = [a] ↔ w[i]? = some a)
  4. split_of_gen : Gen g B u → Gen g C v → u ++ v = (w.drop i).take len → the split point k = u.length satisfies 0 < k < len and both segments match
- **Notes:** Solution path: induction on n. When len ≤ n, delegate to the IH. When len = n+1 = 1, use segment_one. When len = n+1 ≥ 2, the (→) direction rebuilds Gen.bin from a found split via segment_split, and the (←) direction inverts Gen.bin and uses split_of_gen to produce the witness k. The table def compiles structurally (re-probed), and simp_all/aesop/grind fail on accepts_correct. Time widened to 1-2 h because of the take/drop index arithmetic. It differs from the CNF medium, which links Gen to Mathlib's CFG.

#### H122 · Constant propagation for IMP with loops

`constant_propagation_imp` · hard · 1-1.5 h

- **Spec:** Frozen: IMP (`BExp`, and `Com` with skip/assign/seq/ite/while), inductive big-step semantics `BigStep c s t`, `simpA`/`simpB` under `AEnv := Nat → Option Int`, `assigned c`, `kill xs env`, `join e1 e2` (keep the entries on which both agree), and `cpc : AEnv → Com → Com × AEnv`. cpc threads the env through seq and joins the two branch envs at ite. For `while b c` it uses `e0 := kill (assigned c) env` for the guard, for the body and as the output env. With `Agree env s := ∀ x n, env x = some n → s x = n`, prove `BigStep c s t → Agree env s → BigStep (cpc env c).1 s t ∧ Agree (cpc env c).2 t`.
- **Constructs:** induction on a big-step derivation generalizing the env, frame lemma for unassigned variables, idempotence of kill (funext), join soundness, evaluation lemmas for simpA/simpB under Agree, update lemmas
- **Milestones:**
  1. simp_sound : Agree env s → aeval s (simpA env a) = aeval s a ∧ beval s (simpB env b) = beval s b
  2. frame : BigStep c s t → ∀ x ∉ assigned c, t x = s x
  3. kill_idem_agree : kill xs (kill xs env) = kill xs env, and Agree env s → Agree (kill xs env) s
  4. join_agree : Agree e1 s → Agree (join e1 e2) s and Agree e2 s → Agree (join e1 e2) s
- **Notes:** Solution path: induction on BigStep with env generalized. In the whileT case, use the body IH at e0 := kill (assigned c) env. Agree e0 holds after the body because the frame lemma leaves every non-killed variable unchanged. The loop IH at e0 is about literally the same command, by kill idempotence. It differs from H025 (sign analysis via Kleene iteration): there is no fixpoint here, it is a transformation, and loops are handled by kill sets. The straight-line medium is its warm-up and supplies the simp_sound technique.

#### H123 · Register allocation by interference-graph coloring

`register_allocation_coloring` · hard · 40-60 min

- **Spec:** Frozen: the straight-line IR with `live` (M047's), `renameA reg`, `rename reg p` (apply reg to every defined and used variable), and Chaitin interference `interf ((x,_)::p) L := ((live p L).filter (· ≠ x)).map (x, ·) ++ interf p L`. Assume `reg : Nat → Fin k` gives different registers to the two endpoints of every edge in `interf p L`, and `s' (reg z).val = s z` for all z ∈ live p L. Prove `∀ y ∈ L, exec (rename (fun x => (reg x).val) p) s' (reg y).val = exec p s y`. Also prove a frozen concrete instance: a 3-instruction program over 5 virtual variables, allocated into `Fin 3` registers, is correct, using the general theorem plus a `decide`d coloring check.
- **Constructs:** simulation invariant across a variable renaming, agreement on live variables, list filter/map membership (List.mem_filter, List.mem_map), update lemmas, induction on the program generalizing both states, decide for the concrete coloring
- **Milestones:**
  1. renameA_agree : (∀ z ∈ fv a, s' (reg z).val = s z) → aeval s' (renameA (fun x => (reg x).val) a) = aeval s a
  2. step_preserves : the invariant on live ((x,a)::p) L before the instruction, together with the edges (x, z) for z ∈ live p L, gives the invariant on live p L after it
  3. the general theorem by induction on p generalizing s s', then the concrete instance
- **Notes:** Solution path: in the step case, take z ∈ live p L. If z ≠ x, the edge (x, z) gives reg z ≠ reg x, so writing register reg x leaves s'(reg z) alone. If z = x, both sides hold the same value by renameA_agree, since fv a ⊆ live ((x,a)::p) L. Base case: live [] L = L. The concrete check is probed: interf ex [4] = [(2,0),(3,2)], and the coloring is closed by decide. This is the low end of hard (40-60 min). The new content relative to M047/DCE is the renaming simulation. Spilling and coalescing are out of scope.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| DFA.pumping_lemma signature (re-verified) | yes | #check @DFA.pumping_lemma : ∀ (M : DFA α σ) [Fintype σ] {x}, x ∈ M.accepts → Fintype.card σ ≤ x.length → ∃ a b c, x = a ++ b ++ c ∧ a.length + b.length ≤ Fintype.card σ ∧ b ≠ [] ∧ {a} * {b}∗ * {c} ≤ M.accepts (review1.lean) |
| Mathlib DFA API | yes | DFA.mem_accepts, evalFrom, evalFrom_cons, evalFrom_append_singleton, acceptsFrom, mem_acceptsFrom, accepts_inter, accepts_union : (M1.union M2).accepts = M1.accepts + M2.accepts (re-checked); IsRegular.add/inf/compl also exist, so εNFA union is the lesson rather than DFA union |
| Language.IsRegular definition | yes | #print Language.IsRegular: ∃ σ x M, M.accepts = L (x : Fintype σ); Language.isRegular_iff exists |
| concrete DFA membership by decide (re-verified) | **no** | `example : [true,false,true] ∈ parity.accepts := by decide` → failed to synthesize Decidable ([true, false, true] ∈ parity.accepts). `simp [DFA.mem_accepts, DFA.eval, DFA.evalFrom, parity]` closes both the ∈ and the ∉ goal, and `rw [DFA.mem_accepts]; rfl` closes ∈ (review2.lean) |
| Mathlib NFA API | yes | NFA.evalFrom, stepSet, mem_stepSet, evalFrom_append_singleton, mem_accepts, mem_evalFrom_iff_exists, accepts_iff_exists_path, Path, toDFA_correct, pumping_lemma, NFA.reverse, IsRegular.reverse exist; concrete `second : NFA Bool Q` with match-defined step elaborates, and its spec is not closed by simp_all/aesop/grind (review5.lean) |
| Mathlib εNFA path API (re-verified) | yes | εNFA.mem_accepts_iff_exists_path : x ∈ M.accepts ↔ ∃ s₁ s₂ x', s₁ ∈ M.start ∧ s₂ ∈ M.accept ∧ x'.reduceOption = x ∧ M.IsPath s₁ s₂ x'; IsPath : εNFA α σ → σ → σ → List (Option α) → Prop; isPath_nil, isPath_singleton, isPath_append, mem_evalFrom_iff_exists_path; step_zero/start_one/accept_one for the 0 and 1 instances |
| εNFA 0/1 languages are not automatic | yes | `example : (1 : εNFA α Unit).accepts = 1 := by first \| simp \| rfl \| sorry` falls through to sorry (review2.lean), so the zero/one milestones of the Thompson hard are real |
| Thompson state types and gadgets (re-verified, own defs) | yes | review2.lean: def St : RegularExpression α → Type (Unit/Unit/Bool/⊕/⊕/Option), charA [DecidableEq α], union, concat (ε from accepting inl s to inr t' with t' ∈ M₂.start), star (hub none), and def thompson : (r : RegularExpression α) → εNFA α (St r) using (0 : εNFA α Unit) and (1 : εNFA α Unit) all compile. `star_accepts : (star M).accepts = M.accepts∗` and thompson correctness are not closed by simp_all/aesop/grind |
| St finiteness needs explicit instances | yes | `induction r <;> (simp only [St]; infer_instance)` fails: failed to synthesize Finite (St a ⊕ St b), because the IHs are not instances. The learner must use `haveI`. This is a trap for the cheatsheet |
| List.reduceOption lemmas | yes | List.reduceOption_append, List.reduceOption_cons_of_some, List.reduceOption_cons_of_none compile (draft probe) |
| Language algebra API | yes | Language.mem_mul, mem_add, mem_one, notMem_zero, mem_kstar, mem_kstar_iff_exists_nonempty, join_mem_kstar, nil_mem_kstar, append_mem_mul, mem_pow, kstar_eq_iSup_pow, ext, reverse_mul : (l * m).reverse = m.reverse * l.reverse, reverse_add (rfl), reverse_kstar, reverse_one, reverse_zero, mem_reverse are in Mathlib/Computability/Language.lean |
| singleton-language membership | yes | `simp` leaves `[b] ∈ {[b]}` (Language α) unsolved, and `rfl` closes it. Full easy path: rw [matches'_mul, matches'_star, matches'_char, matches'_char]; Language.join_mem_kstar (l := {[b]}) (L := [[b],[b]]) …; Language.append_mem_mul rfl h compiles (review6.lean) |
| NoZeroDivisors (Language α) | **no** | `example : NoZeroDivisors (Language Bool) := by exact?` → exact? could not close the goal (review1.lean). After `induction P <;> simp_all [isEmpty]`, the goals ¬1=0, ¬{[a]}=0, `⊔ = 0`, `l * m = 0 ↔ …` and ¬l∗=0 remain |
| Kleene star notation scope | **no** | Without `open Computability`, `{[b]}∗ : Language Bool` gives `expected token` (draft probe). With it, it parses (all review files open it) |
| regex reversal automation level | yes | `induction P <;> simp_all [rrev, RegularExpression.matches']` leaves exactly two goals: char `{[a]} = {[a]}.reverse` and plus `P.matches'.reverse ⊔ Q.matches'.reverse = (P.matches' ⊔ Q.matches').reverse` (simp turns + into ⊔, so reverse_add no longer fires). The comp/star/zero/epsilon cases close (review1.lean). Low end of medium, confirmed |
| RegularExpression pattern ambiguity | **no** | `open RegularExpression in def rrev … \| star P => star (rrev P)` → error: ambiguous pattern, possible interpretations [@RegularExpression.star, @Star.star]. Dot constructors `.star P` work (review1.lean) |
| Myhill–Nerode API | yes | Language.isRegular_iff_finite_range_leftQuotient : L.IsRegular ↔ (Set.range L.leftQuotient).Finite; Language.mem_leftQuotient : y ∈ L.leftQuotient x ↔ x ++ y ∈ L; Set.infinite_range_of_injective [Infinite α] : Injective f → (Set.range f).Infinite (review1.lean). After rw + simp_all the goal `(Set.range eqCount.leftQuotient).Infinite` remains (review5.lean) |
| Mathlib ContextFreeGrammar API | yes | mem_language_iff : w ∈ g.language ↔ g.Derives [Symbol.nonterminal g.initial] (List.map Symbol.terminal w); ContextFreeRule.rewrites_iff : r.Rewrites u v ↔ ∃ p q, u = p ++ [Symbol.nonterminal r.input] ++ q ∧ v = p ++ r.output ++ q; Derives.refl/trans/trans_produces/eq_or_tail/eq_or_head, Produces.single, Derives.append_left/right, Produces.exists_nonterminal_input_mem, Language.IsContextFree. Field order ContextFreeGrammar ⟨NT, initial, rules⟩ and ContextFreeRule ⟨input, output⟩ |
| concrete CFG with abbrev vs def (re-verified on AB) | yes | review2.lean: with `abbrev R1/R0` and `abbrev g : ContextFreeGrammar AB := ⟨Unit, (), {R1, R0}⟩`, `[AB.a, AB.b] ∈ g.language` closes via mem_language_iff, Derives.trans_produces (v := [.terminal .a, .nonterminal (), .terminal .b]), Produces.single ⟨R1, by simp, …Rewrites.head⟩ and ⟨R0, by simp, Rewrites.cons _ (Rewrites.head _)⟩. With `def gd`, `R1 ∈ gd.rules` by `simp [gd]` is left as unsolved `R1 ∈ {R1, R0}`. `g.language = anbn` is not closed by simp_all/aesop/grind |
| CNF toCFG via List.toFinset | yes | def toCFG (g : CNF N T) : ContextFreeGrammar T with rules := (bin.map … ++ term.map …).toFinset compiles under [DecidableEq N] [DecidableEq T]; List.mem_toFinset exists (draft probe) |
| CYK table definition (re-verified) | yes | review3.lean: def table (g : CNF N T) (w : List T) : ℕ → ℕ → ℕ → N → Bool \| 0,_,_,_ => false \| n+1, len, i, A => if len ≤ n then table g w n len i A else if len = 1 then g.term.any (…w[i]? == some r.2) else (List.range len).any fun k => decide (0 < k) && g.bin.any … compiles structurally; accepts_correct is not closed by simp_all/aesop/grind |
| Quotient DFA via Quotient.map | yes | def quot (M : DFA α σ) (r : Setoid σ) (hstep …) : DFA α (Quotient r) with step q a := Quotient.map (fun s => M.step s a) … q compiles; Quotient.sound, Quotient.exact, Quotient.ind exist (draft probe) |
| pigeonhole on relation-valued sequence (CORRECTED) | yes | Draft claimed Mathlib.Data.Fintype.Pi suffices and that `Pi.finite` does not exist. With only that import and generic `[Finite σ]`, `inferInstance : Finite (σ → σ → Prop)` FAILS (review2.lean). `Pi.finite` does exist: Mathlib/Data/Finite/Prod.lean:47 `instance Pi.finite [Finite α] [∀ a, Finite (β a)]`, and Prop.instFinite is in Data/Finite/Defs. With `import Mathlib.Data.Finite.Prod`, both `Finite (σ → σ → Prop)` and `Finite.exists_ne_map_eq_of_infinite (f : ℕ → σ → σ → Prop)` compile (review3.lean) |
| Moore relation E as structural Prop recursion | yes | def E (M : DFA α σ) : ℕ → σ → σ → Prop \| 0,s,t => (s ∈ M.accept ↔ t ∈ M.accept) \| k+1,s,t => E k s t ∧ ∀ a, E k (M.step s a) (M.step t a) compiles; E_spec and the stabilisation theorem are not closed by simp_all/aesop/grind (review3.lean) |
| list lemmas for pumping and CFG splitting | yes | List.count_append, List.count_replicate, List.append_inj, List.append_eq_append_iff, List.map_injective_iff, List.replicate_succ', List.take_append_drop, List.reverseRecOn, List.eq_replicate_iff, Relation.ReflTransGen.head_induction_on compile (draft probe) |
| core-Lean compiler IRs and decidable witnesses (re-verified) | yes | review4.lean (no imports): AExp deriving DecidableEq, aeval/update/exec/fv/live (as in M047), dce; `⟨[(1, .num 0), (2, .var 1)], [0], by decide⟩ : ∃ p L, dce (dce p L) L ≠ dce p L` checks. dce_correct is not closed by `induction p generalizing s <;> simp_all [dce, exec]` or grind |
| peephole witness depends on structural recursion (NEW) | yes | With `peep (.push a :: .push b :: .add :: c) := peep (.push (a+b) :: c)` + termination_by, `⟨[.push 0, .add], fun _ => 0, [], by decide⟩` fails (Decidable instance stuck on `run (peep …)`). With the structural rule `… => .push (a + b) :: peep c` it checks; peep_sound is not closed by `grind [run, peep]` (review4.lean) |
| concrete 3-register allocation by decide | yes | ex := [(2, x0+x1), (3, x2*x0), (4, x3+x2)], exReg : Nat → Fin 3; `example : ∀ e ∈ interf ex [4], exReg e.1 ≠ exReg e.2 := by decide` checks; #eval interf ex [4] = [(2, 0), (3, 2)] (draft probe) |
| tier honesty probe (partial) | yes | simp/simp_all/aesop/grind fail on every medium/hard main spec probed, by the draft and this review: mod3_correct, second_correct, eqCount_nreg, rrev (needs induction plus 2 manual cases), isEmpty, E_spec, E_stab, g_lang, nreg (anbn), thompson, star_accepts, accepts_correct (CYK), dce_correct, peep_sound, cp_correct, regalloc_correct, parse_print, cpc_sound. The full §11 list (decide, omega, norm_num, exact?, try? …) still has to be run on each stub at authoring time |

**Open questions for the topic pilot:**

- IDs: append as E128–E130, M193–M204 and H116–H123 (topic 11 after topic 10, 12 mediums and 8 hards), and add row 11 `11_formal_languages_and_compilers` (Mathlib Computability + core) to the DESIGN §11 table? Should SYLLABUS.md list E128–E130 as domain warm-ups of topic 11, the way E095–E127 are listed?
- The brief names the topic 'Formal languages and compilers' and lists the compiler passes, so this catalog keeps both halves in one topic. Confirm that, or split the six core-only compiler problems into their own topic (e.g. 12_compiler_optimisations).
- Thompson is now split: the star gadget is its own hard, and thompson_regex_to_enfa takes the star theorem as hypothesis `hstar`. Is a cross-problem hypothesis acceptable to the checker and the house style? The alternative is restricting thompson to star-free syntax (a `NoStar r` predicate), at the cost of never stating the full theorem.
- Moore refinement proves that stabilisation exists, but not the textbook bound k ≤ card σ − 1. Should the bound be added as a separate hard problem? It needs counting the classes of a Prop-valued equivalence on a Fintype.
- CNF completeness (Mathlib Derives ⇒ Gen) is left out: it needs a lemma that splits a derivation of a concatenation, which Mathlib lacks, and it is probably over 2 h. Add it later as a hard problem?
- regex_reversal and regex_emptiness_check both rest on structural induction over RegularExpression. They are kept because they teach different library pieces (the reverse anti-homomorphism versus hand-proved zero-divisor reasoning). Drop reversal if a stricter no-overlap reading is wanted.
- Tier honesty is only partly probed (simp/simp_all/aesop/grind fail on every medium and hard main spec). The full §11 list (decide, omega, norm_num, exact?, try? …) must still be run on each stub at authoring time.

<details><summary>Reviewer's changes to the draft</summary>

- Hard thompson_regex_to_enfa was split, because star (⊆) plus concat plus assembly is realistically 2.5-3.5 h for the target learner. The new hard enfa_star_gadget proves `(star M).accepts = M.accepts∗` and has milestones. thompson_regex_to_enfa keeps char/zero/one/union/concat and the assembly, and takes the star theorem as hypothesis `hstar`. Its time was revised to 1-2 h. The star gadget is now frozen explicitly (hub design; gadgets re-probed to compile).
- Medium nfa_third_from_last was reshaped to nfa_second_from_last (3 states, language `∃ u b, w = u ++ [true, b]`). The 4-state version needed three layers of list case analysis and overran the 20-min medium band, while the lesson (NFA set semantics, nondeterministic guess) is the same. The new spec was probed: it elaborates and simp_all/aesop/grind fail.
- Easy language_concat_and_star was replaced by regex_matches_a_word, `[a,b,b] ∈ (char a * (char b).star).matches'`. It introduces RegularExpression.matches' (a core API of the topic that had no warm-up) together with the Language `*`/`∗` algebra. A full solution path was probed, plus a new trap: simp does not close `[b] ∈ ({[b]} : Language α)`, but rfl does.
- Easy cfg_two_step_derivation was moved from a Bool grammar to the AB grammar S → aSb | ε, the same `abbrev g` that the hard cfg_anbn_language uses, so the warm-up leads into the hard. The abbrev proof was re-probed on AB, and the def failure was reconfirmed.
- features_checked correction: the draft said Mathlib.Data.Fintype.Pi gives `Finite (σ → σ → Prop)` and that `Pi.finite` does not exist. With generic `[Finite σ]` that import fails to synthesize the instance (it only worked for Fin 3). `Pi.finite` does exist, in Mathlib.Data.Finite.Prod, and with that import the instance and Finite.exists_ne_map_eq_of_infinite compile. Fixed in libraries, in the features list and in the Moore notes.
- New probe finding: the peephole `decide` witness fails if `peep` is a cascading well-founded def (termination_by), and works with the structural rule `push a :: push b :: add :: c ↦ push (a+b) :: peep c`. The peephole spec now freezes the structural version, and a modeling rule requires structural recursion for every transformation that has a decide witness.
- New probe finding: `open RegularExpression` makes the bare pattern `star` ambiguous with `Star.star`. A modeling rule now requires dot constructors in frozen regex defs, and the regex_reversal notes say so.
- Re-probed the tier of regex_reversal: `induction P <;> simp_all [rrev, matches']` leaves only the char and plus cases. It stays at the low end of medium, and the notes now state exactly what remains.
- Re-verified DFA.pumping_lemma, εNFA.mem_accepts_iff_exists_path / IsPath, mem_language_iff / rewrites_iff, isRegular_iff_finite_range_leftQuotient, mem_leftQuotient, Set.infinite_range_of_injective, the NoZeroDivisors absence (exact? fails), the decide failure on DFA membership, the CYK table def, the Moore E def, and the DCE witness. Recorded that (1 : εNFA α Unit).accepts = 1 is not closed by simp or rfl, and that St finiteness needs haveI.
- Recorded that Mathlib already has DFA.union/accepts_union and IsRegular.add (product DFAs). The εNFA union medium is unaffected, because its lesson is path induction, and its notes now say so.
- Small fixes: the quotient medium notes the accept-compatibility trap; the Myhill–Nerode notes add Set.Infinite.mono; the CYK time is widened to 1-2 h; register allocation is retimed to 40-60 min (low end of hard); the DCE notes give the needed two-state generalisation and explain that the non-idempotence is the classic cascade under standard liveness; the parser is flagged as the top of the medium band.
- Resolved the draft's topic-split open question in favour of the brief (one topic, 'Formal languages and compilers') and left it as a confirm-only question. Removed the open question about splitting the star gadget (done) and added the questions on the hstar hypothesis and on regex induction overlap. The ID proposal is now E128–E130, M193–M204, H116–H123.
- Checked duplicates against lean/INDEX.md: M038, M047, M044/M050, M012, H019, H022 and H025 are distinct as stated in the scope. Within the topic, the only near-overlaps are reversal vs emptiness and the straight-line vs IMP constant propagation (warm-up vs extension), both kept and flagged. No existing problems are absorbed.

</details>
