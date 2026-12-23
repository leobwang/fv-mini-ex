# H120 · The grammar S → aSb or ε generates exactly aⁿbⁿ: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `induction`, `obtain` and `∃`/`∨` goals. E130
(one two-step derivation in the same grammar) is the best preparation, but nothing is imported from it.
**New here:** proofs about *every* derivation of a grammar, by induction on the derivation; cutting a list at
an element that occurs once; equality of two `Language`s; `Language.IsContextFree`.

**The plan of the proof.** aⁿ is `n` letters `a` in a row, as a string of symbols: `aPow n`. Likewise bⁿ is `bPow n`.

| Milestone | It says | Used by |
|---|---|---|
| `wrap_eq` | aⁿ (a S b) bⁿ and aⁿ⁺¹ S bⁿ⁺¹ are the same string | `wrap_derives`, `produces_inv` |
| `wrap_derives` | `S` derives aⁿ S bⁿ, for every `n` | the theorem, ← (every aⁿbⁿ is generated) |
| `split_unique` | aⁿ S bⁿ can be cut at an `S` in one way only | `produces_inv` |
| `produces_inv` | one step from aⁿ S bⁿ leads to aⁿ⁺¹ S bⁿ⁺¹ or to aⁿ bⁿ | `invariant` |
| `invariant` | every string that `S` derives is an aⁿ S bⁿ or an aⁿ bⁿ | the theorem, → (nothing else is generated) |

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`. `Q : Prop` is a goal that the
  entry leaves alone.
- "no goals" means the tactic closed the goal.
- `{T N : Type}` are any types: `T` holds the terminals and `N` the nonterminals. For a grammar `G`, its type
  of nonterminals is `G.NT`. `[DecidableEq T]` means that a program can decide equality on `T`; a finite set
  `{r₁, r₂}` needs it, and `Bool`, `Unit` and the exercise's `AB` have it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Symbol T N` | one symbol: `Symbol.terminal t` with `t : T`, or `Symbol.nonterminal n` with `n : N` |
| `S`, `Symbol.nonterminal ()` | the nonterminal S. `S` is only a short name for the other |
| `Symbol.nonterminal r.input` | the left side of the rule `r`. In the exercise this is `S` too, because `Unit` has one value |
| `List.replicate n x` | `n` copies of `x` |
| `aPow n`, `bPow n` | `n` copies of the symbol `a`, of the symbol `b` |
| `r.input`, `r.output` | the left and the right side of the rule `r`; `ruleWrap.output` is `[a, S, b]`, `ruleEps.output` is `[]` |
| `r.Rewrites u v` | replacing one occurrence of `r`'s left side in `u` by its right side gives `v` |
| `g.Produces u v` | `u ⇒ v` in one step: some rule `r ∈ g.rules` has `r.Rewrites u v` |
| `g.Derives u v` | `u ⇒ … ⇒ v` in zero or more steps |
| `Relation.ReflTransGen g.Produces u v` | the same as `g.Derives u v`, with the definition showing |
| `List.map Symbol.terminal w` | the word `w` (a list of letters) written as a string of symbols |
| `b✝`, `c✝` | names Lean made up; you cannot type them, but `rfl` patterns can remove them (R16) |
| `x ∉ l` | `x` does not occur in the list `l` |

---

## Part 1 · `wrap_eq` (milestone 1)

Statement: `aPow n ++ ruleWrap.output ++ bPow n = aPow (n + 1) ++ [S] ++ bPow (n + 1)`. Applying the rule
S → a S b inside aⁿ S bⁿ gives aⁿ⁺¹ S bⁿ⁺¹.

**R1 · `unfold f`** changes the **goal**: every `f` is replaced by its body. `rw` finds a lemma's pattern only if
it is written out in the goal, so a `replicate` behind a name is invisible to it. Several names at once:
`unfold f₁ f₂`. Placeholders: `(n : ℕ)`, and `sevens n`, defined as `List.replicate n 7`.

| Before | After |
|---|---|
| `⊢ P (sevens (n + 1))` | `⊢ P (List.replicate (n + 1) 7)` |

**R2 · `rw [List.replicate_succ']`** changes the **goal**: the **last** copy is split off. The `'` belongs to the
name. Placeholders: `{α : Type} (x : α) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.replicate (n + 1) x)` | `⊢ P (List.replicate n x ++ [x])` |

**R3 · `rw [List.replicate_succ]`** changes the **goal**: the **first** copy is split off. Placeholders as in R2.
With two different blocks in the goal, one `rw` changes only one of them, the first that it finds.

| Before | After |
|---|---|
| `⊢ P (List.replicate (n + 1) x)` | `⊢ P (x :: List.replicate n x)` |

**R4 · `simp`** **closes** an equation whose two sides are the same pieces, grouped differently with `++`, `::`
and `[…]`. It does not know that `n` copies plus one at the front are the same as `n` copies plus one at the
end. Placeholders: `{α : Type} (x y : α) (s t : List α)`.

| Before | After |
|---|---|
| `⊢ s ++ [x, y] ++ t = s ++ [x] ++ y :: t` | no goals |

---

## Part 2 · `wrap_derives` (milestone 2)

Statement: `g.Derives [S] (aPow n ++ [S] ++ bPow n)`. Wrapping `n` times derives aⁿ S bⁿ from S.

**R5 · `induction n with`** changes the **goal list**: one goal for `0`, one for `n + 1` with the claim for `n` as
`ih`. Write `induction n with`, then a line `| zero => …` and a line `| succ n ih => …`. Placeholders:
`(Q : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ Q n` | `⊢ Q 0`, `ih : Q n ⊢ Q (n + 1)` |

**R6 · `exact ContextFreeGrammar.Derives.refl _`** **closes** the goal: a string derives itself in zero steps. The
two strings need not look alike. It is enough that Lean can compute that they are the same, as with `[S]` and
`aPow 0 ++ [S] ++ bPow 0`. Placeholders: `{T : Type} (G : ContextFreeGrammar T) (u : List (Symbol T G.NT))`.

| Before | After |
|---|---|
| `⊢ G.Derives u u` | no goals |

**R7 · `refine ContextFreeGrammar.Derives.trans_produces h ?_`** changes the **goal**: `h` derives everything up to
`v`, and one step from `v` is left. Placeholders: `{T : Type} (G : ContextFreeGrammar T)
(u v w : List (Symbol T G.NT))`.

| Before | After |
|---|---|
| `h : G.Derives u v ⊢ G.Derives u w` | `⊢ G.Produces v w` |

**R8 · `refine ⟨r, ?_, ?_⟩`** changes the **goal list**: you name the rule and prove two things about it. This works
because `G.Produces u v` is defined as `∃ r ∈ G.rules, r.Rewrites u v`. Placeholders:
`{T : Type} (G : ContextFreeGrammar T) (r : ContextFreeRule T G.NT) (u v : List (Symbol T G.NT))`.

| Before | After |
|---|---|
| `⊢ G.Produces u v` | `⊢ r ∈ G.rules`, `⊢ r.Rewrites u v` |

**R9 · `simp`** **closes** the goal when the rule is one of those listed. It also closes `r ∈ g.rules` for the
exercise's `g`, because `simp` sees through an `abbrev`. So `refine ⟨r, by simp, ?_⟩` does R8 and R9 together.
Placeholders: `{T N : Type} [DecidableEq T] [DecidableEq N] (r₁ r₂ : ContextFreeRule T N)`.

| Before | After |
|---|---|
| `⊢ r₂ ∈ {r₁, r₂}` | no goals |

**R10 · `rw [ContextFreeRule.rewrites_iff]`** changes the **goal**: a rewriting becomes the question *where*. `p` is
what stands before the replaced symbol and `q` what stands after it. Answer with `refine ⟨p, q, ?_, ?_⟩`; an
equation that holds by computation is `rfl` (W1). Placeholders:
`{T N : Type} (r : ContextFreeRule T N) (u v : List (Symbol T N))`.

| Before | After |
|---|---|
| `⊢ r.Rewrites u v` | `⊢ ∃ p q, u = p ++ [Symbol.nonterminal r.input] ++ q ∧ v = p ++ r.output ++ q` |

**W1: one step somewhere inside a long string.** `k` is the grammar S → true S | false over `Bool`, with the rules
`ruleLoop` and `ruleStop`. The string has anything (`s`) before the `S` and anything (`t`) after it. R8 with R9,
then R10, then `refine ⟨s, t, rfl, ?_⟩`; R4 closes the last goal:

```lean-goal
⊢ k.Produces (s ++ [Symbol.nonterminal ()] ++ t) (s ++ Symbol.terminal false :: t)
⊢ ruleStop.Rewrites (s ++ [Symbol.nonterminal ()] ++ t) (s ++ Symbol.terminal false :: t)
⊢ s ++ Symbol.terminal false :: t = s ++ ruleStop.output ++ t
```

---

## Part 3 · `split_unique` (milestone 3)

Statement: from `h : p ++ [S] ++ q = aPow n ++ [S] ++ bPow n` conclude `p = aPow n ∧ q = bPow n`. From two equal
strings alone you cannot conclude that their parts are equal: `[S] ++ [S] ++ []` and `[] ++ [S] ++ [S]` are the
same string. Here it works because the right side has only one `S`.

**R11 · `simp`** proves or refutes a membership `x ∈ …`. It looks into `List.replicate`, `++` and `List.map`, and
it knows that a nonterminal is never a terminal. As a goal, it **closes** "a nonterminal is not in this block of
terminals". As `simp at h` on an impossible `h`, it **closes** the goal, whatever the goal is. Placeholders:
`{T N : Type} (t : T) (m : N) (n : ℕ) (w : List T)`.

| Before | After |
|---|---|
| `⊢ Symbol.nonterminal m ∉ List.replicate n (Symbol.terminal t)` | no goals |
| `h : Symbol.nonterminal m ∈ List.map Symbol.terminal w ⊢ Q` | no goals |

**R12 · `simp only [List.append_assoc, List.singleton_append] at h`** changes the **context**. The first lemma moves
brackets to the right, `(s ++ t) ++ u = s ++ (t ++ u)`. The second is `[x] ++ l = x :: l`. `simp only` uses the
listed lemmas and nothing else, wherever they fit, so it treats both sides of an equation. Placeholders:
`{α : Type} (x : α) (p q s : List α)`.

| Before | After |
|---|---|
| `h : p ++ [x] ++ q = s ⊢ Q` | `h : p ++ x :: q = s ⊢ Q` |

**R13 · `obtain ⟨hs, hx, ht⟩ := (List.append_cons_inj_of_notMem h₁ h₂).mp h`** changes the **context**: one
equation between two lists gives three. The lemma is
`y ∉ s₁ → y ∉ t₁ → (s₁ ++ x :: t₁ = s₂ ++ y :: t₂ ↔ s₁ = s₂ ∧ x = y ∧ t₁ = t₂)`, and `.mp` uses the `↔` from
left to right. Both conditions are about the **left** side of `h`. If you know them for the right side, give
the lemma `h.symm`. Write `_` for a part that you do not need. Placeholders:
`{α : Type} (x y : α) (s₁ s₂ t₁ t₂ : List α) (h₁ : y ∉ s₁) (h₂ : y ∉ t₁)`.

| Before | After |
|---|---|
| `h : s₁ ++ x :: t₁ = s₂ ++ y :: t₂ ⊢ Q` | `hs : s₁ = s₂, hx : x = y, ht : t₁ = t₂ ⊢ Q` |

---

## Part 4 · `produces_inv` (milestone 4)

Statement: from `h : g.Produces (aPow n ++ [S] ++ bPow n) v` conclude that `v` is aⁿ⁺¹ S bⁿ⁺¹ or aⁿ bⁿ. In Part 2
you built a step; here you are given one and take it apart. Compare R14 with R8 and R15 with R10.

**R14 · `obtain ⟨r, hr, hrw⟩ := h`** changes the **context**: `h : G.Produces u v` becomes the rule and its two
properties. Placeholders: `{T : Type} (G : ContextFreeGrammar T) (u v : List (Symbol T G.NT))`.

| Before | After |
|---|---|
| `h : G.Produces u v ⊢ Q` | `r : ContextFreeRule T G.NT, hr : r ∈ G.rules, hrw : r.Rewrites u v ⊢ Q` |

**R15 · `obtain ⟨p, q, hu, rfl⟩ := hrw.exists_parts`** changes the **context and the goal**. The lemma
`ContextFreeRule.Rewrites.exists_parts` gives `p`, `q`, an equation for `u` and one for `v`. The `rfl` uses the
second equation at once: `v` disappears everywhere, and `p ++ r.output ++ q` stands in its place. This needs `v`
to be a variable. `u` is not one in the exercise, so its equation gets a name. Placeholders:
`{T N : Type} (r : ContextFreeRule T N) (u v : List (Symbol T N))`.

| Before | After |
|---|---|
| `hrw : r.Rewrites u v ⊢ P v` | `hu : u = p ++ [Symbol.nonterminal r.input] ++ q ⊢ P (p ++ r.output ++ q)` |

**R16 · `obtain ⟨n, rfl | rfl⟩ := h`** changes the **goal list and the context**: `∃` gives a value, `|` makes one
goal per side of the `∨`, and each `rfl` replaces the variable by the other side of its equation. With a name
instead, `⟨n, h | h⟩`, you keep the equation. For an `∧` of two equations write `⟨rfl, rfl⟩`. Placeholders:
`{α : Type} (f f' : ℕ → α) (x : α)`.

| Before | After |
|---|---|
| `h : ∃ n, x = f n ∨ x = f' n ⊢ P x` | `n : ℕ ⊢ P (f n)`, `n : ℕ ⊢ P (f' n)` |

**R17 · `simp at hr`, then `rcases hr with rfl | rfl`** changes the **context**, then the **goal list**: membership in
a list of rules becomes an `∨` of equations, then there is one goal per rule. `rcases h with …` is `obtain … := h`.
Placeholders: `{T N : Type} [DecidableEq T] [DecidableEq N] (r₁ r₂ r : ContextFreeRule T N)`.

| Before | After `simp at hr` |
|---|---|
| `hr : r ∈ {r₁, r₂} ⊢ P r` | `hr : r = r₁ ∨ r = r₂ ⊢ P r` |

After `rcases` the first goal is about `r₁` and the second about `r₂`. (In the guide these are variables, and
Lean keeps the name `r` for both. In the exercise you see `ruleWrap` and `ruleEps`.)

---

## Part 5 · `invariant` (milestone 5)

Statement: from `h : g.Derives [S] u` conclude `∃ n, u = aPow n ++ [S] ++ bPow n ∨ u = aPow n ++ bPow n`. It speaks
of every string on the way, not only of finished words. That is what makes the induction work: the string
before the last step is never a finished word.

**R18 · `induction h with`** for `h : G.Derives u v` changes the **goal list**. In the case `refl` there was no step,
so the string is `u`. In the case `tail` there is one more step: `hstep` is that last step, `ih` is the claim
before it, and the goal is the claim after it. Write a line `| refl => …` and a line `| tail _ hstep ih => …`. The
`_` is the derivation without its last step. The start `u` stays the same; the end `v` must be a variable.
Placeholders: `{T : Type} (G : ContextFreeGrammar T) (u v : List (Symbol T G.NT)) (P : List (Symbol T G.NT) → Prop)`.

| Before | After |
|---|---|
| `h : G.Derives u v ⊢ P v` | `⊢ P u`, `hstep : G.Produces b✝ c✝, ih : P b✝ ⊢ P c✝` |

**R19 · `obtain ⟨r, hr, hmem⟩ := h.exists_nonterminal_input_mem`** changes the **context**: a step from `u` needs a
nonterminal in `u`. The lemma is `ContextFreeGrammar.Produces.exists_nonterminal_input_mem`. If `u` has only
terminals, `simp at hmem` finishes (R11). Placeholders as in R14.

| Before | After |
|---|---|
| `h : G.Produces u v ⊢ Q` | `hr : r ∈ G.rules, hmem : Symbol.nonterminal r.input ∈ u ⊢ Q` |

**W2: a fact about every string that `S` derives in `k`: it is not empty.** R18 gives two cases. In `tail`, take
the last step apart with R14, R15 and R17. One goal per rule is left, and `simp` closes both:

```lean-goal
⊢ [Symbol.nonterminal ()] ≠ []
⊢ c✝ ≠ []
⊢ p ++ r.output ++ q ≠ []
⊢ p ++ ruleLoop.output ++ q ≠ []
⊢ p ++ ruleStop.output ++ q ≠ []
```

This claim is so weak that `ih` is not needed. In the exercise it is: the new shape depends on the old one.

---

## Part 6 · `language_eq_anbn`

Statement: `g.language = anbn`. The left side is defined by derivations, the right side by `∃ n`. Each
direction of "same words" is one half of the title: → says that nothing but aⁿbⁿ is generated, ← that every aⁿbⁿ is.

**R20 · `ext w`** changes the **goal and the context**: two languages are equal when they have the same words. A
`Language T` is a set of lists. Then `constructor` splits the `↔`. Placeholders:
`{T : Type} (L M : Language T)`.

| Before | After |
|---|---|
| `⊢ L = M` | `w : List T ⊢ w ∈ L ↔ w ∈ M` |

**R21 · `rw [ContextFreeGrammar.mem_language_iff]`** changes the **goal**, and with `at h` the hypothesis `h`:
membership in the language becomes a derivation from the start symbol. The two are equal by definition, so a
lemma about derivations also accepts the membership itself; the `rw` only makes the state readable. Placeholders:
`{T : Type} (G : ContextFreeGrammar T) (w : List T)`.

| Before | After |
|---|---|
| `⊢ w ∈ G.language` | `⊢ G.Derives [Symbol.nonterminal G.initial] (List.map Symbol.terminal w)` |

**R22 · membership in a language defined by `∃`.** In the **goal**, `refine ⟨v, ?_⟩` gives the witness. In the
**context**, `obtain ⟨v, rfl⟩ := h` takes it apart and replaces `w`. You need not unfold the definition. If the
membership is still the left side of `→`, `rintro ⟨v, rfl⟩` does `intro h` and the `obtain` in one step.
Placeholders: `(w v : List Bool)`, and `doubled : Language Bool`, defined as `{w | ∃ v, w = v ++ v}`.

| Before | After |
|---|---|
| `⊢ w ∈ doubled` | `⊢ w = v ++ v` |
| `h : w ∈ doubled ⊢ P w` | `v : List Bool ⊢ P (v ++ v)` |

**R23 · `rw [List.map_append]`, `rw [List.map_replicate]`** change the **goal**: `List.map f` moves into the two halves
of `++`, and into the element of `List.replicate`. For two `replicate` blocks use the second lemma twice.
Placeholders: `{α β : Type} (f : α → β) (x : α) (n : ℕ) (s : List α)`.

| Before | After `rw [List.map_append]` | After `rw [List.map_replicate]` |
|---|---|---|
| `⊢ P (List.map f (List.replicate n x ++ s))` | `⊢ P (List.map f (List.replicate n x) ++ List.map f s)` | `⊢ P (List.replicate n (f x) ++ List.map f s)` |

**R24 · `apply List.map_injective_iff.mpr hinj`** changes the **goal**: to show that two lists are equal, show that
their images under `f` are. This needs `hinj : Function.Injective f`, which means `∀ x y, f x = f y → x = y`: `f`
sends different elements to different values. Every constructor of a data type does (not those of a `Prop`,
where all proofs are equal), and Lean provides the proof under the name `<constructor>.inj`. For `Option.some` it is `Option.some.inj : some x = some y → x = y`, and
`fun _ _ hxy => Option.some.inj hxy` proves the second row. In the exercise `f` is the constructor
`Symbol.terminal`. Placeholders: `{α β : Type} (f : α → β) (s t : List α)`.

| Before | After |
|---|---|
| `hinj : Function.Injective f ⊢ s = t` | `⊢ List.map f s = List.map f t` |
| `⊢ Function.Injective some` | no goals |

**W3: two languages are equal.** `allTrue` holds the words in which every letter is `true`; `trues` holds the
words `List.replicate n true`. R20 and `constructor` give two goals. For the first, `intro h` and the witness
`w.length`; for the second, `rintro ⟨n, rfl⟩` (R22), and `simp` looks into the `replicate` (R11):

```lean-goal
⊢ allTrue = trues
⊢ w ∈ allTrue ↔ w ∈ trues
⊢ w ∈ allTrue → w ∈ trues
⊢ w ∈ trues → w ∈ allTrue
```

---

## Part 7 · `anbn_isContextFree`

Statement: `anbn.IsContextFree`, in words: some context-free grammar has `anbn` as its language.

**R25 · `refine ⟨G, ?_⟩`** changes the **goal**: `L.IsContextFree` is defined as
`∃ G : ContextFreeGrammar T, G.language = L`, so you give the grammar. If you already have the equation, write
the pair `⟨G, h⟩`. Placeholders: `{T : Type} (L : Language T) (G : ContextFreeGrammar T)`.

| Before | After |
|---|---|
| `⊢ L.IsContextFree` | `⊢ G.language = L` |

---

## Traps

- **Induction on finished words only.** `induction h` for `h : g.Derives [S] (List.map Symbol.terminal w)` fails with
  "Invalid target: Index in target's type is not a variable". This is not only syntax: a claim about finished
  words says nothing about the string before the last step. State the claim for every string `u` (Part 5).
- **`rw [List.replicate_succ']` before `unfold`** gives "Did not find an occurrence of the pattern". `rw` does not
  look behind the names `aPow` and `bPow` (R1).
- **Splitting the new letter off at the wrong end.** With `List.replicate_succ` for the `a`s too, the final `simp`
  stops at an equation with an `a` in front on one side only. That is a dead end; go back and use R2 there.
- **R13 with the wrong side first.** `(List.append_cons_inj_of_notMem ha hb).mp h` gives "Application type
  mismatch" when `ha` and `hb` are about the right side of `h`. Give it `h.symm`. Without R12 the same message
  appears, because `p ++ [S] ++ q` does not have the form `… ++ x :: …`. Turning `hu` around matters for milestone 3 too.
- **`rfl` for both equations in R15** gives "Tactic `subst` failed: invalid equality proof, it is not of the form
  (x = t) or (t = x)": in the exercise neither side of the first equation is a variable. Name it `hu`.
- **`rcases hr with rfl | rfl` without `simp at hr`** fails with "Tactic `rcases` failed", because membership in a
  finite set is not yet an `∨` (R17).
- **`simp at h` in step 2a of the theorem does not see the contradiction.** It only regroups the equation
  `List.map Symbol.terminal w = aPow n ++ [S] ++ bPow n`. Ask about membership of `S` instead (`hS`).
- **`rw [Set.mem_setOf_eq] at h` for `h : w ∈ anbn`** gives "Did not find an occurrence of the pattern", since the type
  is `Language AB`, not `Set (List AB)`. `simp [anbn] at h` stops at `w ∈ {w | …}`. Take `h` apart directly (R22).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| see through a name | `unfold aPow bPow` | R1 |
| last copy / first copy of a block | `rw [List.replicate_succ']` / `rw [List.replicate_succ]` | R2, R3 |
| same pieces, other brackets | `simp` | R4 |
| induction on a number | `induction n with` `\| zero => …` `\| succ n ih => …` | R5 |
| zero steps | `exact ContextFreeGrammar.Derives.refl _` | R6 |
| all but the last step | `refine ContextFreeGrammar.Derives.trans_produces h ?_` | R7 |
| one step with rule `r` | `refine ⟨r, by simp, ?_⟩` | R8, R9 |
| say where the rule is applied | `rw [ContextFreeRule.rewrites_iff]`, `refine ⟨p, q, ?_, ?_⟩` | R10 |
| a nonterminal is not among terminals | `simp`, `simp at h` | R11 |
| `p ++ [x] ++ q → p ++ x :: q` | `simp only [List.append_assoc, List.singleton_append] at h` | R12 |
| cut two equal lists at a unique element | `(List.append_cons_inj_of_notMem h₁ h₂).mp h` | R13 |
| take a step apart | `obtain ⟨r, hr, hrw⟩ := h`, `obtain ⟨p, q, hu, rfl⟩ := hrw.exists_parts` | R14, R15 |
| two cases, replace the variable | `obtain ⟨n, rfl \| rfl⟩ := h` | R16 |
| which rule was it? | `simp at hr`, `rcases hr with rfl \| rfl` | R17 |
| a claim about every derived string | `induction h with` `\| refl => …` `\| tail _ hstep ih => …` | R18 |
| no step from terminals only | `h.exists_nonterminal_input_mem`, then `simp at` | R19, R11 |
| two languages are equal | `ext w`, `constructor` | R20 |
| word in the language → derivation | `rw [ContextFreeGrammar.mem_language_iff]` | R21 |
| `w ∈ {w \| ∃ n, …}` | `refine ⟨n, ?_⟩` / `obtain ⟨n, rfl⟩ := h` | R22 |
| `map` of `++` and `replicate` | `rw [List.map_append, List.map_replicate]` | R23 |
| compare lists after `map f` | `apply List.map_injective_iff.mpr hinj` | R24 |
| a language is context-free | `⟨G, h⟩` | R25 |
| see the state | infoview | |
