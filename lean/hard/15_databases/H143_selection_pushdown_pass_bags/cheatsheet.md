# H143 · A selection-pushdown pass is sound under bag semantics: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): inductive types, recursive functions, `cases`, `induction`. M239
is the best preparation: an optimizer for the same query operators, but with conditions as Lean functions and
sets instead of bags. E144 shows bags. Nothing is imported from them.
**New here:** conditions as syntax trees that the optimizer can inspect, functions that may fail
(`Option` and `do`), bags (`Multiset`) with `filter`, `map` and `bind`, and rows glued together with `Fin.append`.

**What the pass does.** Take the condition "column 0 equals 7" on a product `q₁ × q₂`, where `q₁` has 2
columns. The condition mentions only a column of `q₁`, so filtering `q₁` first gives the same rows, and the
product is smaller. In the exercise:

- `p.left?` tries to read the condition `p` on the left columns alone. It returns `some p'`, or `none` if `p`
  mentions a column of `q₂`.
- `pushSel p q` puts one selection on `q` and moves it down. `push q` does this for every selection of `q`,
  bottom-up.

**The plan of the proof.**

| Milestone | It says | Used by |
|---|---|---|
| `leftIdx_sound` | a left column has the same value in the long row and in the left row | 2 |
| `left?_sound` | `p` on the long row and `p'` on the left row give the same answer | 4 |
| `filter_prod_left` | a filter that looks only at the left row can run before the product | 4 |
| `pushSel_sound` | pushing one selection down does not change the bag, for any query | the theorem |

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G : Prop` is a goal that the entry leaves alone.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[DecidablePred q]` means that Lean can
  test the condition `q`, and `[DecidableEq α]` that it can test equality in `α`. Conditions of the form
  `p.eval t = true`, and rows `Tuple n`, qualify.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The entries on datatypes use toy objects, defined at the top of the guide:

| Toy object | It is | In the exercise |
|---|---|---|
| `pick? k` | `k` as a number below 5 (`Fin 5`), or `none` | `leftIdx? i` |
| `Src`, `den e` | set expressions (`base A`, `drop p e`, `both e₁ e₂`) and the set they stand for | `Pred n`, `p.eval` |
| `noDrop? e` | the same expression, or `none` if it contains a `drop` | `p.left?` |
| `Sig n`, `val x s` | signals with `n` channels (`inp n`, `gain c s`, `s.join t`) and their channel values | `RAp n`, `evalBag D q` |
| `pushGain c s` | amplify by `c`, as close to the inputs as possible | `pushSel p q` |

## Reading the goals

| You see | It means |
|---|---|
| `Tuple n` | a row: a function `Fin n → ℕ`, where `Fin n` is `{0, …, n - 1}`. `t i` is column `i` |
| `↑i` | the number behind the column `i : Fin (n + m)`; you write `i.val` |
| `⟨↑i, hlt⟩` | the same number as a column of a shorter row; `hlt : ↑i < n` proves that it fits |
| `Fin.append u v` | the row `u` followed by the row `v` |
| `Pred.eqCol i j`, `p.and q`, `p.not` | how the infoview prints `.eqCol i j`, `.and p q`, `.not p` |
| `RAp.sel p q`, `q₁.prod q₂` | how it prints `.sel p q`, `.prod q₁ q₂` |
| `p.eval t` | the answer (`true` or `false`) of the condition `p` on the row `t`; `==` is the equality test |
| `evalBag D q` | the bag of rows that query `q` returns on database `D` |
| `Multiset.filter (fun t => p.eval t = true) S` | the copies in `S` that satisfy `p` |
| `S.bind fun u => T u` | the bags `T u` put together, one for each copy `u` in `S` (an outer loop) |
| `Multiset.map f S` | `f` applied to each copy in `S` |
| `S + T`, `S - T` | UNION ALL and EXCEPT ALL: copies are added, or subtracted down to 0 |
| `a ::ₘ S`, `0` | the bag `S` with one more copy of `a`; the empty bag |
| `do let a ← x; …` | stop with `none` if `x` is `none`; otherwise call its value `a` and go on. `return c` prints as `pure c` and means `some c` |
| `h✝`, `n✝` | a hypothesis or variable that a tactic introduced and you did not name |

---

## Part 1 · `leftIdx_sound` (milestone 1)

Statement: if `leftIdx? i = some i'`, then column `i` of `Fin.append u v` is column `i'` of `u`.

**R1 · `unfold f at h`** changes the **context**: the name `f` in `h` becomes its body. Placeholders:
`(k : ℕ) (a : Fin 5)`.

| Before | After |
|---|---|
| `h : pick? k = some a ⊢ G` | `h : (if h : k < 5 then some ⟨k, h⟩ else none) = some a ⊢ G` |

The `h` inside `if h : k < 5` is a different name: it is the proof that the `then` branch may use.

**R2 · `split at h`** changes the **goal list and the context**: one goal per branch of the `if` in `h`. The
condition enters the context without a name. `rename_i hc` gives it one. Placeholders:
`{α : Type} (c : Prop) [Decidable c] (f : c → α) (a : α)`.

| Before | After |
|---|---|
| `h : (if hc : c then some (f hc) else none) = some a ⊢ G` | `h✝ : c, h : some (f h✝) = some a ⊢ G`, `h✝ : ¬c, h : none = some a ⊢ G` |

**R3 · `cases h`** for an equation between `Option`s. If `h : some a = some b`, it changes the **context and the
goal**: `b` is replaced by `a` everywhere, and `h` disappears. If `h : none = some b`, it **closes** the goal,
because `none` is never `some b`. Placeholders: `{α : Type} (a b : α) (P : α → Prop)`.

| Before | After |
|---|---|
| `h : some a = some b ⊢ P b` | `⊢ P a` |
| `h : none = some b ⊢ G` | closed |

**R4 · `exact Fin.append_left u v j`** **closes** a goal. The lemma is
`Fin.append u v (Fin.castAdd m j) = u j`. `Fin.castAdd m j` is the column `j : Fin n` seen as a column of the
longer row: the same number, with type `Fin (n + m)`. In the other direction, a column `i : Fin (n + m)` with
`hlt : i.val < n` is `Fin.castAdd m ⟨i.val, hlt⟩`, and Lean checks this by computation. So `exact` accepts the
lemma for `j := ⟨i.val, hlt⟩` although the goal says only `i`. Placeholders:
`{α : Type} {n m : ℕ} (u : Fin n → α) (v : Fin m → α) (j : Fin n)`; `(i : Fin (n + m)) (hlt : i.val < n)`.

| Closes | With |
|---|---|
| `⊢ Fin.append u v (Fin.castAdd m j) = u j` | `exact Fin.append_left u v j` |
| `hlt : ↑i < n ⊢ Fin.castAdd m ⟨↑i, hlt⟩ = i` | `rfl` |

---

## Part 2 · `left?_sound` (milestone 2)

Statement: if `p.left? = some p'`, then `p` on the row `Fin.append u v` and `p'` on the row `u` give the same
answer. Also uses R3.

**R5 · `induction e generalizing e' with | … `** changes the **goal list and the context**: one goal per
constructor. `generalizing e'` makes each induction hypothesis hold for every `e'`. The hypothesis `h` mentions
`e`, so it becomes a premise of the IH by itself. Placeholders: `(Q : Src → Src → Prop) {e e' : Src}`.

| Goal | State |
|---|---|
| (before) | `h : noDrop? e = some e' ⊢ Q e e'` |
| `base` | `h : noDrop? (Src.base A) = some e' ⊢ Q (Src.base A) e'` |
| `drop` | `ih : ∀ {e' : Src}, noDrop? e = some e' → Q e e', h : noDrop? (Src.drop p e) = some e' ⊢ Q (Src.drop p e) e'` |
| `both` | `ih₁ : ∀ {e' : Src}, noDrop? e₁ = some e' → Q e₁ e', ih₂ : ∀ {e' : Src}, noDrop? e₂ = some e' → Q e₂ e', h : noDrop? (e₁.both e₂) = some e' ⊢ Q (e₁.both e₂) e'` |

**R6 · `simp only [f]`, `simp only [f] at h`** changes the **goal**, or the **context** with `at h`: a recursive
function applied to a constructor becomes the right side of its arm. Placeholders: `(e₁ e₂ : Src)`;
`(x c d : ℤ) {n : ℕ} (s : Sig n)`.

| Before | After |
|---|---|
| `⊢ P (noDrop? (e₁.both e₂))` | `⊢ P do let a ← noDrop? e₁ let b ← noDrop? e₂ pure (a.both b)` by `simp only [noDrop?]` |
| `⊢ P (val x (pushGain c (Sig.gain d s)))` | `⊢ P (val x (Sig.gain d (pushGain c s)))` by `simp only [pushGain]` |
| `⊢ P (val x (Sig.gain d (pushGain c s)))` | `⊢ P (List.map (fun y => d * y) (val x (pushGain c s)))` by `simp only [val]` |

The infoview prints the `do` block with one `←` per line.

**R7 · `simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h`**
changes the **context** (without `at h`: the **goal**). A `do` block returned `some c`, so every step returned
something: the equation becomes one `∃` per `←`. The lemma that does the work is `Option.bind_eq_some_iff : x.bind f = some c ↔ ∃ a, x = some a ∧ f a = some c`.
The first two turn `pure` and `←` into `some` and `Option.bind`, and the last one turns `some c' = some c` into
`c' = c`. Placeholders: `{α β γ : Type} (x : Option α) (y : Option β) (f : α → β → γ) (c : γ)`.

| Before | After |
|---|---|
| `⊢ P ((do let a ← x let b ← y pure (f a b)) = some c)` | `⊢ P (∃ a, x = some a ∧ ∃ a_1, y = some a_1 ∧ f a a_1 = c)` |

In the exercise the `do` block is in a hypothesis, and `at h` does the same there. W1 shows it.

**R8 · `obtain ⟨a, ha, b, hb, rfl⟩ := h`** changes the **context**: it takes `h` apart into witnesses and facts.
`rfl` in the place of the equation `f a b = c` replaces `c` by `f a b` everywhere. With one `←`, the pattern is
`⟨a, ha, rfl⟩`. Placeholders: as in R7, and `(P : γ → Prop)`.

| Before | After |
|---|---|
| `h : ∃ a, x = some a ∧ ∃ b, y = some b ∧ f a b = c ⊢ P c` | `a : α, ha : x = some a, b : β, hb : y = some b ⊢ P (f a b)` |

**R9 · `simp only [L ha]`, `simp only [ih]`** changes the **goal**: it rewrites with a fact. If the fact has a
hypothesis, as a milestone or an IH from R5 does, give it the proof: `L ha`. If the fact holds for all `c`, Lean
finds the right `c`. Placeholders: `(e a : Src)`,
`(L : ∀ {s s' : Src}, noDrop? s = some s' → den s = den s')`; `(f g : ℤ → α) (d : ℤ)`.

| Before | After |
|---|---|
| `ha : noDrop? e = some a ⊢ P (den e)` | `⊢ P (den a)` by `simp only [L ha]` |
| `ih : ∀ (c : ℤ), f c = g c ⊢ P (f d)` | `⊢ P (g d)` by `simp only [ih]` |

---

## Part 3 · `filter_prod_left` (milestone 3)

Statement: suppose `p` on `Fin.append u v` always equals `p'` on `u`. Then filtering the product of the bags `A`
and `B` with `p` gives the same bag as the product of the filtered `A` with `B`.

**R10 · `induction S using Multiset.induction_on with | empty => … | cons a S ih => …`** changes the **goal
list and the context**: the empty bag `0`, and a bag with one more copy, `a ::ₘ S`. A bag has no order, so there
is no `cases S`; this induction principle takes its place. Placeholders:
`{α : Type} (P : Multiset α → Prop) (S : Multiset α)`.

| Before | After |
|---|---|
| `S : Multiset α ⊢ P S` | `⊢ P 0`, `a : α, S : Multiset α, ih : P S ⊢ P (a ::ₘ S)` |

**R11 · `rw [Multiset.cons_bind]`** changes the **goal**: `(a ::ₘ S).bind f = f a + S.bind f`, the first round
of the loop and the rest. Placeholders: `{α β : Type} (a : α) (S : Multiset α) (f : α → Multiset β)`.

| Before | After |
|---|---|
| `⊢ P ((a ::ₘ S).bind f)` | `⊢ P (f a + S.bind f)` |

**R12 · `rw [Multiset.filter_add]`** changes the **goal**: a filter on a sum is the sum of the filters.
Placeholders: `{α : Type} (q : α → Prop) [DecidablePred q] (S T : Multiset α)`.

| Before | After |
|---|---|
| `⊢ P (Multiset.filter q (S + T))` | `⊢ P (Multiset.filter q S + Multiset.filter q T)` |

**R13 · `rw [Multiset.filter_map]`** changes the **goal**: instead of testing `q` after `f`, test `q ∘ f` before.
Placeholders: `{α β : Type} (q : β → Prop) [DecidablePred q] (f : α → β) (S : Multiset α)`.

| Before | After |
|---|---|
| `⊢ P (Multiset.filter q (Multiset.map f S))` | `⊢ P (Multiset.map f (Multiset.filter (q ∘ f) S))` |

**R14 · `simp only [Function.comp_def, hp]`** changes the **goal**: it carries out `∘`, then rewrites with `hp`
under the `fun`. Placeholders: `{α β : Type} (q : α × β → Bool) (r : α → Bool)`,
`(hp : ∀ a b, q (a, b) = r a)` (the test `q` ignores the second part of a pair), `(a : α) (T : Multiset β)`.

| Before | After |
|---|---|
| `⊢ P (Multiset.filter ((fun z => q z = true) ∘ fun b => (a, b)) T)` | `⊢ P (Multiset.filter (fun x => q (a, x) = true) T)` by `Function.comp_def` |
| `⊢ P (Multiset.filter (fun x => q (a, x) = true) T)` | `⊢ P (Multiset.filter (fun x => r a = true) T)` by `hp` |

**R15 · `by_cases h : A`** changes the **goal list and the context**: two goals, one with `h : A` and one with
`h : ¬A`. Placeholders: `(A G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : A ⊢ G`, `h : ¬A ⊢ G` |

**R16 · `simp [h]`** changes the **goal**: `h` decides the condition of a filter. A condition that does not
mention the element keeps the whole bag or leaves `0`. In a bag `a ::ₘ S`, the element `a` stays or goes. `simp`
then also removes `0` from sums, and it closes the goal when both sides are equal. Placeholders:
`{α : Type} (b : Bool) (S : Multiset α)`; `(r : α → Bool) (a : α)`.

| Before | After |
|---|---|
| `h : b = true ⊢ P (Multiset.filter (fun x => b = true) S)` | `⊢ P S` |
| `h : ¬b = true ⊢ P (Multiset.filter (fun x => b = true) S)` | `⊢ P 0` |
| `h : r a = true ⊢ P (Multiset.filter (fun x => r x = true) (a ::ₘ S))` | `⊢ P (a ::ₘ Multiset.filter (fun x => r x = true) S)` |
| `h : ¬r a = true ⊢ P (Multiset.filter (fun x => r x = true) (a ::ₘ S))` | `⊢ P (Multiset.filter (fun x => r x = true) S)` |

---

## Part 4 · `pushSel_sound` (milestone 4)

Statement: for every condition `p` and every query `q`, `pushSel p q` returns the same bag as `.sel p q`. Also
uses R6, R9 and R12.

**R17 · `induction s with | inp n => … | gain c s ih => … | join s t ihs iht => …`** changes the **goal list and
the context**: one goal per constructor, one IH per recursive argument, at that argument's own index. If another
variable has a type that mentions the index, like `w : Fin n → ℤ` in the second table, Lean generalizes it by
itself: each IH then holds for **every** `w`. In the exercise that variable is `p : Pred n`. Placeholders:
`(P : {n : ℕ} → Sig n → Prop) {n : ℕ} (s : Sig n)`; then
`(P : {n : ℕ} → (Fin n → ℤ) → Sig n → Prop) (w : Fin n → ℤ)`.

| Goal | State |
|---|---|
| (before) | `s : Sig n ⊢ P s` |
| `inp` | `⊢ P (Sig.inp n)` |
| `gain` | `c : ℤ, s : Sig n✝, ih : P s ⊢ P (Sig.gain c s)` |
| `join` | `s : Sig n✝, t : Sig m✝, ihs : P s, iht : P t ⊢ P (s.join t)` |

| Goal | State when `w` depends on the index |
|---|---|
| (before) | `w : Fin n → ℤ, s : Sig n ⊢ P w s` |
| `inp` | `w : Fin n → ℤ ⊢ P w (Sig.inp n)` |
| `gain` | `ih : ∀ (w : Fin n✝ → ℤ), P w s, w : Fin n✝ → ℤ ⊢ P w (Sig.gain c s)` |
| `join` | `ihs : ∀ (w : Fin n✝ → ℤ), P w s, iht : ∀ (w : Fin m✝ → ℤ), P w t, w : Fin (n✝ + m✝) → ℤ ⊢ P w (s.join t)` |

**R18 · `split`** changes the **goal list and the context**: one goal per arm of the `match` in the goal, and an
equation that says why this arm was chosen. The new names are inaccessible, so start each goal with
`next a h =>` (or `next h =>` when the arm has no variable). Placeholders:
`{β : Type} (k : ℕ) (f : Fin 5 → β) (b : β) (P : β → Prop)`.

| Before | After |
|---|---|
| `⊢ P (match pick? k with \| some a => f a \| none => b)` | `heq✝ : pick? k = some a✝ ⊢ P (f a✝)`, `heq✝ : pick? k = none ⊢ P b` |

**R19 · `rw [Multiset.filter_comm]`** changes the **goal**: it swaps two filters. When the two sides differ only
in this order, `rw` then **closes** the goal, because it tries `rfl`. Placeholders:
`{α : Type} (q r : α → Prop) [DecidablePred q] [DecidablePred r] (S : Multiset α)`.

| Closes |
|---|
| `⊢ Multiset.filter q (Multiset.filter r S) = Multiset.filter r (Multiset.filter q S)` |

**R20 · `rw [Multiset.filter_sub]`** changes the **goal**: a filter on a difference of bags is the difference of
the filters. Placeholders: `{α : Type} [DecidableEq α] (q : α → Prop) [DecidablePred q] (S T : Multiset α)`.

| Before | After |
|---|---|
| `⊢ P (Multiset.filter q (S - T))` | `⊢ P (Multiset.filter q S - Multiset.filter q T)` |

---

## Part 5 · `push_sound`

Statement: for every database `D` and every query `q`, `push q` returns the same bag as `q`. This is one more
induction on `q` (R17, first table). Each case computes with R6 and uses the IHs with R9; the sel case also uses
milestone 4. No new entries.

### Worked combinations (W1–W4, on objects that are not the exercise's)

**W1: what a partial function returns, and two calls of it.** `pick_val : pick? k = some a → k = a.val` by R1,
R2 and R3. Then, for a `do` block with two calls, R7, R8, and R9 with `pick_val ha` and `pick_val hb`. The
hypothesis after R7 and the state after R8:

| After | State |
|---|---|
| R7 | `h : ∃ a, pick? x = some a ∧ ∃ a_1, pick? y = some a_1 ∧ ↑a + ↑a_1 = s ⊢ x + y = s` |
| R8 | `ha : pick? x = some a, hb : pick? y = some b ⊢ x + y = ↑a + ↑b` |

**W2: counting the rounds of a nested loop.** Induction on the outer bag (R10), then R11 in the `cons` case, the
IH, and the library facts about `card`, the number of elements:

```lean-goal
⊢ (S.bind fun x => Multiset.map (fun y => x + y) T).card = S.card * T.card
```

**W3: a test on the outer element.** One round of a loop, with the outer element `a` fixed. R13 and R14 make the
condition constant, R15 decides it, and R16 finishes:

```lean-goal
⊢ (Multiset.filter (fun z => z.1 < 5) (Multiset.map (fun y => (a, y)) T)).card = if a < 5 then T.card else 0
⊢ (Multiset.map (fun y => (a, y)) (Multiset.filter ((fun z => z.1 < 5) ∘ fun y => (a, y)) T)).card = if a < 5 then T.card else 0
⊢ (Multiset.map (fun y => (a, y)) (Multiset.filter (fun x => a < 5) T)).card = if a < 5 then T.card else 0
```

**W4: pushing an amplifier down.** `val x (pushGain c s) = val x (.gain c s)` for every `s`: R17, `rfl` on
`inp`, and R6 with R9 on `gain` and `join`. The `gain` case ends with the fact that two multiplications can be
swapped.

---

## Traps

- **`rw [Fin.append_left]` fails** in milestone 1: "Did not find an occurrence of the pattern
  `Fin.append ?u ?v (Fin.castAdd ?m ?i)`". The goal says `i`, not `Fin.castAdd m …`. The two are equal by
  computation, which `exact` checks and `rw` does not (R4).
- **Without `generalizing p'`** in milestone 2, the IH of the `and` case reads
  `ih₁ : p₁.left? = some (a.and b) → …`. It speaks about the result for the whole condition, but you have
  `ha : p₁.left? = some a`, and `ih₁ ha` is an "Application type mismatch".
- **Leave out `Option.some.injEq`** (R7) and the last fact in `h` is `some … = some p'`. Then `rfl` in the
  `obtain` pattern fails: "invalid equality proof, it is not of the form (x = t) or (t = x)".
- **`simp only [leftIdx_sound]` without `ha` does nothing.** The lemma has a hypothesis and an `i'` that do not
  appear in the goal. Give it the proof: `leftIdx_sound ha` (R9).
- **`rw [hp]` fails under a `fun`** in milestone 3 ("Did not find an occurrence of the pattern"): the row `v` is
  bound there. Use `simp only` (R14). And `simp only [hp]` without `Function.comp_def` makes no progress, because
  `∘` hides `Fin.append a v`.
- **State facts for an arbitrary query.** In the sel case of `push_sound` the goal is about
  `pushSel p (push q)`. Without milestone 4, `simp only [push, evalBag, ih]` stops at
  `evalBag D (pushSel p (push q))`: `pushSel` cannot choose an arm. Do not write `cases push q` there either:
  it leaves `ih` unchanged.
- **`simp only [pushSel, evalBag, ih₁]` alone does not finish the prod case.** It stops in front of the `match`
  on `p.left?`. Use `split` (R18); the equation `h : p.left? = some p'` it gives you is what milestone 2 needs.
- Automation does not find the proof by itself:
  `induction q <;> grind [push, pushSel, evalBag, Pred.eval, Pred.left?, leftIdx?]` fails on `push_sound`.
  Single steps inside a milestone are fair game for `simp`, `simp_all` or `grind`.
- With truncated `-`, a filter still goes through EXCEPT ALL, because it removes all copies of a row or none.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition in a hypothesis | `unfold f at h` | R1 |
| one goal per branch of an `if` in `h` | `split at h`, `rename_i hc` | R2 |
| use `some a = some b`; refute `none = some b` | `cases h` | R3 |
| left column of `Fin.append u v` | `exact Fin.append_left u v ⟨i.val, hlt⟩` | R4 |
| induction where the result changes too | `induction p generalizing p' with …` | R5 |
| compute a recursive function | `simp only [f]`, `simp only [f] at h` | R6 |
| `do` block `= some c` → `∃` | `simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h` | R7 |
| take the `∃` apart, substitute the result | `obtain ⟨a, ha, b, hb, rfl⟩ := h` | R8 |
| rewrite with a fact that has a hypothesis | `simp only [L ha]` | R9 |
| induction on a bag | `induction A using Multiset.induction_on with \| empty => … \| cons a A ih => …` | R10 |
| first round of a `bind` | `rw [Multiset.cons_bind]` | R11 |
| filter through `+` / `map` / `-` | `rw [Multiset.filter_add]` / `rw [Multiset.filter_map]` / `rw [Multiset.filter_sub]` | R12, R13, R20 |
| swap two filters | `rw [Multiset.filter_comm]` | R19 |
| carry out `∘`, rewrite under `fun` | `simp only [Function.comp_def, hp]` | R14 |
| decide a constant filter | `by_cases h : c`, then `simp [h]` | R15, R16 |
| induction on a query | `induction q with \| c a ih => …` | R17 |
| one goal per arm of a `match` | `split`, then `next p' h => …` | R18 |
| see the state | infoview | |
