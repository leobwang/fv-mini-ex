# H213 · Preemptible revocation removes exactly the derived capabilities: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M362 (the same tree of caps, growing instead of shrinking) is a good
warm-up, but nothing here depends on it. **New here:** Mathlib's `Relation.ReflTransGen` (runs) and
`Relation.TransGen` (chains); strong induction on a size; *well-founded* relations; an invariant that compares the
current state with the start.

A *capability* (cap) is a kernel record that lets a program use one kernel object. A cap can be derived from another
cap, its *parent*. *Revoking* `c` deletes everything derived from `c`, one cap per step. A *preemption point* is any
state between two steps: the kernel may be interrupted there and go on later. A state is *stuck* if no step is possible.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` and `G` are "the rest of your goal". A step changes only the part shown.
- Placeholders are written as Lean binders. `{α : Type}` is any type, `(r : α → α → Prop)` any relation. A bracket is a
  requirement: `[DecidableEq α]` means that equality on `α` can be decided, `[Finite α]` that `α` has finitely many
  elements. The type `C` of the exercise has both where it needs them.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's example is a plate of fruit: `fruit` is the set of the numbered pieces on the plate, `price x` the price of
piece `x`. `Eat p q` says that one bite takes the plate from state `p` to state `q`: a piece `x` that costs less than 5
is gone. Its only constructor is `bite`.

## Reading the goals

| You see | It means |
|---|---|
| `s.live` | the set of slots in use in state `s`, a `Finset` (finite set) |
| `s.live.card` | the number of its elements |
| `s.live.erase x` | the set without `x` |
| `s.parent x = some p`, `= none` | `x` was derived from `p`; `x` has no parent |
| `Desc s x c` | `x` is derived from `c`, directly or through other caps |
| `Relation.TransGen r a b` | a chain: one or more `r`-links lead from `a` to `b` |
| `Relation.ReflTransGen (RevStep c) s t` | a run: zero or more steps of revoking `c` lead from `s` to `t` |
| `{ live := b✝.live.erase x, parent := b✝.parent }` | the state after `x` was deleted |
| `{ live := …, parent := b✝.parent }.parent y` | the same as `b✝.parent y`; Lean treats the two as equal |
| `b✝`, `c✝` | names Lean made up. `c✝` is a state and has nothing to do with your `c` |
| `a ∈ {x \| Q x}` | the same as `Q a` |

---

## Part 1 · `card_step`

Statement: a step makes the number of live caps smaller.

**R1 · `cases hs with | bite x hx hc => …`** changes the **context** and the **goal**: a step `hs : Eat p q` becomes the
arguments of its constructor, under the names you give, and `q` becomes the state that the constructor builds.
Placeholders: `(p q : Plate) (P : Plate → Prop)`.

| Before | After |
|---|---|
| `hs : Eat p q ⊢ P q` | `x : ℕ, hx : x ∈ p.fruit, hc : p.price x < 5 ⊢ P { fruit := p.fruit.erase x, price := p.price }` |

**R2 · `exact Finset.card_erase_lt_of_mem hx`** **closes** the goal. The lemma: `a ∈ A → (A.erase a).card < A.card`.
Placeholders: `{α : Type} [DecidableEq α] (A : Finset α) (a : α)`. It closes this goal:

| Before |
|---|
| `hx : a ∈ A ⊢ (A.erase a).card < A.card` |

---

## Part 2 · `revoke_finishes`

Statement: from every state `s`, some run ends in a stuck state. `s` can be any preemption point, so the kernel can
always finish later.

**R3 · `induction hn : f a using Nat.strong_induction_on generalizing a with | _ n ih => …`** changes the **context**:
to prove `P a`, you may use `P` for every `a` whose size `f a` is smaller. `n` is the size, `hn` says so, and `ih` is
the claim for the smaller sizes `m`. `generalizing a` is needed because `ih` must speak about other `a`. Placeholders:
`{α : Type} (f : α → ℕ) (P : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ P a` | `ih : ∀ m < n, ∀ (a : α), f a = m → P a, hn : f a = n ⊢ P a` |

To use `ih` for some `b` with `hb : f b < f a`, give it the size, the proof that it is smaller, `b`, and `rfl` for
`f b = f b`: `have h := ih (f b) (by rw [← hn]; exact hb) b rfl`.

| Before | After |
|---|---|
| `hn : f a = n, hb : f b < f a ⊢ P b` | `h : P b ⊢ P b` |

**R4 · `by_cases h : A`** changes the **goal list**: the same goal twice, once with `h : A`, once with `h : ¬A`.
Placeholders: `(A G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : A ⊢ G`, `h : ¬A ⊢ G` |

**R5 · `obtain ⟨x, hx, hy⟩ := h`** changes the **context**: `h : ∃ x, Q x ∧ R x` becomes `x` and two facts. The same
pattern takes a plain `∧` apart. `rintro ⟨x, hx⟩` is `intro` and `obtain` in one; `¬A` means `A → False`, so it also
works on a goal `¬∃ x, Q x`. Placeholders: `{α : Type} (Q R : α → Prop) (G : Prop)`.

| Tactic | Before | After |
|---|---|---|
| `obtain ⟨x, hx, hy⟩ := h` | `h : ∃ x, Q x ∧ R x ⊢ G` | `x : α, hx : Q x, hy : R x ⊢ G` |
| `rintro ⟨x, hx⟩` | `⊢ ¬∃ x, Q x` | `x : α, hx : Q x ⊢ False` |

**R6 · `.refl`, `.head hr h`** **close** a goal about runs: the run without steps, and one step `hr` followed by a run
`h`. Inside `⟨…⟩` you can write them without `exact`. Placeholders: `{α : Type} (r : α → α → Prop) (a b c : α)`. They
close these goals:

| Tactic | Before |
|---|---|
| `exact .refl` | `⊢ Relation.ReflTransGen r a a` |
| `exact .head hr h` | `hr : r a b, h : Relation.ReflTransGen r b c ⊢ Relation.ReflTransGen r a c` |

**R7 · `intro x hx`, then `exact h ⟨x, hx⟩`** turns "there is no such `x`" into "not this `x`". As a term:
`fun x hx => h ⟨x, hx⟩`. Placeholders: `{α : Type} (Q : α → Prop)`.

| Before | After `intro x hx` |
|---|---|
| `h : ¬∃ x, Q x ⊢ ∀ (x : α), ¬Q x` | `h : ¬∃ x, Q x, x : α, hx : Q x ⊢ False` |

**W1: strong induction to build a run.** The relation is "subtract 3", and the claim is that some run from `n` ends below
3. If `3 ≤ k` (R4), use `ih` for `k - 3`, take the run apart (R5) and put one step in front of it (R6). If not, the run
without steps is enough. See `guide.lean`.

---

## Part 3 · `revoke_no_infinite_run`

Statement: there is no infinite sequence of states in which each is one step after the previous one. Part 2 alone does not
say this: it gives one run that ends, and a different choice of caps might go on forever.

**R8 · `induction n with | zero => … | succ n ih => …`** changes the **goal list**: the claim for `0`, and the claim for
`n + 1` with `ih` for `n`. Placeholders: `(P : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P n` | `⊢ P 0`, `n : ℕ, ih : P n ⊢ P (n + 1)` |

**R9 · `omega`** **closes** a goal that follows from facts with `+`, `<`, `≤`, `=` on `ℕ` in the context. Any other term,
such as `f 0`, counts as an unknown number. Placeholders: `(f : ℕ → ℕ) (a b : ℕ)`. It closes this goal:

| Before |
|---|
| `h : f a + 3 ≤ f 0, h' : f b < f a ⊢ f b + 4 ≤ f 0` |

---

## Part 4 · `revoke_keeps_closed`

Statement: if every live cap's parent is live in `s`, the same holds at every preemption point `t`.

**R10 · `induction h with | refl => … | tail _ hs ih => …`** changes the **goal list**. `refl` is the run without steps, so
`b` is `a`. `tail` is a run from `a` to some `b✝` and then one step `r b✝ c✝`; `ih` is the goal for `b✝`, and the `_` skips
the run to `b✝`. Placeholders: `{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After, `refl` | After, `tail` |
|---|---|---|
| `h : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` | `hs : r b✝ c✝, ih : P b✝ ⊢ P c✝` |

**R11 · `rw [Finset.mem_erase] at h ⊢`** changes the **context and the goal** (`⊢` stands for the goal). The lemma:
`y ∈ A.erase x ↔ y ≠ x ∧ y ∈ A`. If you need only the right half, `Finset.mem_of_mem_erase h` is it. Placeholders:
`{α : Type} [DecidableEq α] (A B : Finset α) (x y : α)`.

| Before | After |
|---|---|
| `h : y ∈ A.erase x ⊢ y ∈ B.erase x` | `h : y ≠ x ∧ y ∈ A ⊢ y ≠ x ∧ y ∈ B` |
| `h : y ∈ A.erase x ⊢ y ∈ A` | no goals, after `exact Finset.mem_of_mem_erase h` |

**R12 · `rintro rfl`** changes the **goal and the context**: `a ≠ b` means `a = b → False`. It assumes `a = b` and at once
replaces one of the two names by the other everywhere, so one name is gone. Placeholders: `{α : Type} (Q : α → Prop)
(a b : α)`.

| Before | After |
|---|---|
| `ha : Q a, hb : ¬Q b ⊢ a ≠ b` | `ha : Q a, hb : ¬Q a ⊢ False` |

---

## Part 5 · `exists_leaf`

Statement: on an acyclic tree, if some live cap is derived from `c`, then some live cap is derived from `c` and has no live
child. So a step is possible.

**R13 · `have : Std.Irrefl r := ⟨h⟩`, `have : IsTrans α r := ⟨h'⟩`** change the **context**. `Std.Irrefl r` says that
nothing is related to itself, `IsTrans α r` that `r` is transitive. Lemmas that ask for them in `[…]` find them there, so
they need no name. Placeholders: `{α : Type} (r : α → α → Prop) (G : Prop)`.

| Tactic | Before | After |
|---|---|---|
| `have : Std.Irrefl r := ⟨h⟩` | `h : ∀ (a : α), ¬r a a ⊢ G` | `this : Std.Irrefl r ⊢ G` |
| `have : IsTrans α r := ⟨h'⟩` | `h' : ∀ (a b c : α), r a b → r b c → r a c ⊢ G` | `this : IsTrans α r ⊢ G` |

**R14 · `.single hr`, `.head hr h`, `Relation.TransGen.trans h h'`** **close** a goal about chains: one link; one link in
front of a chain; two chains joined. Placeholders: `{α : Type} (r : α → α → Prop) (a b c : α)`. They close these goals:

| Tactic | Before |
|---|---|
| `exact .single hr` | `hr : r a b ⊢ Relation.TransGen r a b` |
| `exact .head hr h` | `hr : r a b, h : Relation.TransGen r b c ⊢ Relation.TransGen r a c` |
| `exact Relation.TransGen.trans h h'` | `h : Relation.TransGen r a b, h' : Relation.TransGen r b c ⊢ Relation.TransGen r a c` |

**R15 · `have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r`** changes the **context**. `WellFounded r`
says that you cannot go "down" along `r` forever. On a finite type, transitive and irreflexive is enough for that.
Placeholders: `{α : Type} [Finite α] (r : α → α → Prop) [IsTrans α r] [Std.Irrefl r]`; R13 supplies the last two.

| Before | After |
|---|---|
| `⊢ G` | `hwf : WellFounded r ⊢ G` |

**R16 · `obtain ⟨a, ha, hmin⟩ := hwf.has_min {x | Q x} ⟨x₀, h₀⟩`** changes the **context**: a nonempty set has an element
`a` with nothing of the set below it. You choose the set by its property `Q`; `⟨x₀, h₀⟩` with `h₀ : Q x₀` shows that it is
not empty. A proof of `Q a` is accepted for `a ∈ {x | Q x}`, and the other way round. If `Q` is an `∧`, take `ha` apart in
the same pattern. Placeholders: `{α : Type} (r : α → α → Prop) (Q : α → Prop) (x₀ : α)`.

| Before | After |
|---|---|
| `hwf : WellFounded r, h₀ : Q x₀ ⊢ G` | `a : α, ha : a ∈ {x \| Q x}, hmin : ∀ x ∈ {x \| Q x}, ¬r x a ⊢ G` |

**W3: a minimal element on a finite type.** `x` is below `y` if `f x < f y`, and the set is "size at least 3" (R13, R15,
R16). After `intro x hx`:

```lean-goal
⊢ f x < 3
```

If `x` were in the set (R4), `hmin x h` would contradict `hx : f x < f a`.

---

## Part 6 · `desc_congr`

Statement: if `t` and `s` have the same parent entries, `Desc t x c ↔ Desc s x c`.

**R17 · `unfold D`, then `rw [h]`** changes the **goal**: `D` becomes its body, then `h : f = g` is used inside it, also
under `fun`. `rw` closes the goal by itself when both sides have become the same. Placeholders:
`{α : Type} (f g : α → α) (a b : α)`; `Links f a b` is defined as `Relation.TransGen (fun x y => f x = y) a b`.

| Before | After `unfold Links` | After `rw [h]` |
|---|---|---|
| `h : f = g ⊢ Links f a b ↔ Links g a b` | `⊢ Relation.TransGen (fun x y => f x = y) a b ↔ Relation.TransGen (fun x y => g x = y) a b` | no goals |

---

## Part 7 · `Kept` and `kept_run`

You write `Kept s c t`: what holds between the start `s` and every state `t` of a run. Test a candidate against (a) to (d)
in its SKELETON.

**R18 · `h x hx`, `hAB hx`, `rfl`** **close** small goals: use a `∀` fact for one element, use `hAB : A ⊆ B` for one
element, prove that something equals itself. In the other direction, `fun x hx => …` proves a `∀` or a `⊆`, and `⟨…, …⟩`
proves an `∧`. Placeholders: `{α : Type} (A B : Finset α) (Q : α → Prop) (x : α) (a : α)`. They close these goals:

| Tactic | Before |
|---|---|
| `exact h x hx` | `h : ∀ y ∈ A, Q y, hx : x ∈ A ⊢ Q x` |
| `exact hAB hx` | `hAB : A ⊆ B, hx : x ∈ A ⊢ x ∈ B` |
| `exact ⟨rfl, fun x hx => hx⟩` | `⊢ a = a ∧ A ⊆ A` |

**R19 · `have h' := (h x).1 hx`** changes the **context**: it uses `h x : Q x ↔ R x` from left to right. `(h x).2` goes from
right to left. Placeholders: `{α : Type} (Q R : α → Prop) (x : α) (G : Prop)`.

| Before | After |
|---|---|
| `h : ∀ (x : α), Q x ↔ R x, hx : Q x ⊢ G` | `h' : R x ⊢ G` |

**W2: an invariant that compares with the start.** Each step adds 2. The relation `SameParity a b` says that the current
number `b` has the parity of the start `a` and is not smaller. R10 leaves these two goals:

```lean-goal
⊢ SameParity a a
⊢ SameParity a c✝
```

The first compares `a` with itself (R18). The second follows from the two parts of `ih` (R5) and the step.
The start `a` never changes in the induction; only the second argument does.

---

## Part 8 · `revoke_exact`

Statement: let `s` be acyclic, with `c` live in it. In a stuck state `t` reached from `s`, `c` is still live, and `x` is
live exactly if it was live in `s` and is not derived from `c`.

**R20 · `exact h _ (.bite x hx hc)`** **closes** `False` when `h` says that no step is possible and you can build one. The
constructor takes the same arguments that R1 gives back. The `_` is the state after the step. Placeholders:
`(p : Plate) (x : ℕ)`. It closes this goal:

| Before |
|---|
| `h : ∀ (q : Plate), ¬Eat p q, hx : x ∈ p.fruit, hc : p.price x < 5 ⊢ False` |

**R21 · `refine ⟨?_, fun x => ?_⟩`** changes the **goal list**: the two parts of `A ∧ ∀ x, Q x`, the second for a new `x`.
Placeholders: `{α : Type} (A : Prop) (Q : α → Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ ∀ (x : α), Q x` | `⊢ A`, `x : α ⊢ Q x` |

**R22 · `constructor`** changes the **goal list**: `↔` becomes its two directions. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

---

## Traps

- Without `generalizing s`, R3 gives an `ih` that still speaks about the same `s`:
  `∀ m < n, s.live.card = m → …`. You cannot use it for the state after a step.
- `rw [hp]` on a goal with `Desc` reports "Did not find an occurrence of the pattern `t.parent`". It is hidden inside
  `Desc`: unfold first (R17), or use `desc_congr`.
- In `kept_run`, the last step gives a `Desc` about the state before it, and `Kept` speaks about `s`. Mixing them gives
  "Application type mismatch: … has type `Desc b✝ y c` but is expected to have type `Desc s y c`". If your `Kept` does not
  say why the two agree, it is too weak: requirement (a).
- Prove `kept_run` as a theorem of its own. If you run `induction h` inside `revoke_exact`, the hypothesis `hstuck` about
  `t` is carried along, and `ih` becomes `(∀ (u : St C), ¬RevStep c b✝ u) → Kept s c b✝`. You cannot use that, because a
  step from `b✝` was possible.
- "failed to synthesize instance of type class `IsTrans C (Desc s)`" means that R15 did not find a fact of R13.
- `Desc s z y` puts the child first. "Below" in R16 is the first argument of the relation, so the minimal element is a
  leaf, not a cap near `c`.
- `Acyclic` is needed. Two live caps, each the parent of the other, form a stuck state for either of them, because each has
  a live child, and yet each is derived from the other.
- `revoke_exact` does not assume `Closed`. A deleted cap keeps its parent entry, so `Desc` still sees a chain through it.
  `revoke_keeps_closed` is there for the other programs: whenever the kernel is preempted, they find a tree without dead
  parents. If a step could delete a cap that has a live child and change nothing else, it would be false. seL4 does
  delete such caps, but it also makes their children count as derived from the deleted cap's parent. This model has no
  such step.
- What the theorems do not say: how long the kernel takes, or what happens if other programs derive new caps while it is
  preempted. If they could derive from `c` again and again, revocation might never finish.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take a step apart | `cases hs with \| bite x hx hc => …` | R1 |
| `(A.erase a).card < A.card` | `exact Finset.card_erase_lt_of_mem hx` | R2 |
| induction on a size | `induction hn : f a using Nat.strong_induction_on generalizing a with \| _ n ih => …` | R3 |
| use that `ih` for a smaller `b` | `ih (f b) (by rw [← hn]; exact hb) b rfl` | R3 |
| is `A` true or not? | `by_cases h : A` | R4 |
| take `∃` or `∧` apart | `obtain ⟨x, hx, hy⟩ := h`, `rintro ⟨x, hx⟩` | R5 |
| build a run | `.refl`, `.head hr h` | R6 |
| `¬∃` to `∀ … ¬` | `fun x hx => h ⟨x, hx⟩` | R7 |
| induction on a number | `induction n with \| zero => … \| succ n ih => …` | R8 |
| finish `+`, `<`, `≤` on `ℕ` | `omega` | R9 |
| induction on a run | `induction h with \| refl => … \| tail _ hs ih => …` | R10 |
| membership in `erase` | `rw [Finset.mem_erase] at h`, `Finset.mem_of_mem_erase h` | R11 |
| prove `a ≠ b` | `rintro rfl` | R12 |
| give Lean irreflexivity, transitivity | `have : Std.Irrefl r := ⟨h⟩`, `have : IsTrans α r := ⟨h'⟩` | R13 |
| build a chain | `.single hr`, `.head hr h`, `Relation.TransGen.trans h h'` | R14 |
| a well-founded relation | `Finite.wellFounded_of_trans_of_irrefl r` | R15 |
| a minimal element of a set | `hwf.has_min {x \| Q x} ⟨x₀, h₀⟩` | R16 |
| rewrite inside a definition | `unfold D`, `rw [h]` | R17 |
| use `∀`, use `⊆` | `h x hx`, `hAB hx` | R18 |
| use an `↔` | `(h x).1 hx`, `(h x).2 hx` | R19 |
| contradict "no step is possible" | `exact h _ (.bite x hx hc)` | R20 |
| split `A ∧ ∀ x, Q x` | `refine ⟨?_, fun x => ?_⟩` | R21 |
| split `A ↔ B` | `constructor` | R22 |
