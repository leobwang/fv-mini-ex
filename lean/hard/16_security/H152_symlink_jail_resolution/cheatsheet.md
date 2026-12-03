# H152 · Symlink jail resolution: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and M257 (jailed path resolution without symlinks):
`Comp`, `stepJ` and `jailResolve` are copied from it unchanged. **New here:** a function defined by
well-founded recursion (`termination_by` with a pair, so it does not compute by itself), induction
along such a function (`fun_induction`), unfolding it with its equations (`simp only [f]`, `rw [f]`),
suffix facts about lists (`<:+`), and proving two statements at once when each step of one lands on
the other (`∧`, `constructor`, `h.1`/`h.2`).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  (`Γ` here means the hypotheses, not a labelling as in the information-flow problems.)
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`.
  `Q` is a goal the step does not touch.
- The guide works on toy objects, not the exercise's. They play these roles:

  | Guide object | Plays the role of |
  |---|---|
  | `Op` (`push n`, `nop`, `pop`) | `Comp` (`name s`, `dot`, `dotdot`): an inductive type to split |
  | `clip n := if n > 10 then 10 else n` | `stepJ … .dotdot`: a definition with an `if` to unfold and split |
  | `expand g fuel acc l` | `resolve links root fuel st comps`: well-founded recursion on `(fuel, l.length)` |
  | `g : Nat → Option (List Nat)` | the link table `links` |
  | `acc` | the stack `st` |
  | a macro item `x` (`g x = some ys`) | a symlink (`links (s :: st).reverse = some (abs, tgt)`) |
  | `g 7 = some [7]` | a link to itself (the `a = b` case of `cycle_eloop`) |

- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `l₁ <:+ l₂` | `l₁` is a suffix of `l₂`: `l₂` ends with `l₁` (`List.IsSuffix`) |
| `l₁ <+: l₂` | `l₁` is a prefix of `l₂`: `l₂` starts with `l₁` (`List.IsPrefix`) |
| `root.reverse <:+ st` | on the reversed stack `st` (innermost name first), the root sits at the bottom |
| `Comp.name s` | one already-parsed path component: never `""`, `"."` or `".."`, and no `/` inside (`.` and `..` are `Comp.dot` and `Comp.dotdot`). `root <+: r` reads as "stays in the jail" only under this rule: `name ".."` would be an escape the model cannot see |
| `some r`, `none` | `Option`: a result, or failure (here: ELOOP) |
| `fun x => none` | the empty link table; Lean prints `fun _ => none` this way |
| `case case1` … `case case6` | after `fun_induction resolve …`: the six branches of `resolve`, in the order of its definition |
| `x✝`, `fuel✝`, `ih1✝` | names Lean made up; name them with `with \| case1 fuel st => …` (R17) |
| `h✝ : c` | an unnamed hypothesis from `split`; name it with `next hc => …` (R10) |
| `match g x with \| none => … \| some ys => …` | what `rw [f]` leaves: one call of a definition, unfolded (R19) |
| `fuel.succ` | `fuel + 1`, inside a printed `match` |

---

## Part 1 · `step_inv` (milestone)

Statement: one `stepJ` step keeps `root.reverse` at the bottom of the stack:
`root.reverse <:+ st → root.reverse <:+ stepJ root.length st c`.

### Case splits

**R8 · `cases o with`** changes the **goal list**: one goal per constructor. It works on any inductive
type: `Op` (`Comp` in the exercise), `Bool` and `List` too. Placeholders: `(Q : Op → Prop) (o : Op)`,
`(b : Bool)`, `(l : List Nat)`.

| Before | After |
|---|---|
| `⊢ Q o` | `⊢ Q (Op.push n)`, `⊢ Q Op.nop`, `⊢ Q Op.pop` |
| `⊢ Q b` | `⊢ Q false`, `⊢ Q true` |
| `⊢ Q l` | `⊢ Q []`, `⊢ Q (x :: xs)` |

**R9 · `simp only [clip]`** changes the **goal**: a defined name is replaced by its body. Placeholders:
`(n : Nat)`, with `clip n := if n > 10 then 10 else n`.

| Before | After |
|---|---|
| `⊢ P (clip n)` | `⊢ P (if n > 10 then 10 else n)` |

**R10 · `split`** changes the **goal list**: an `if c then a else b` in the goal gives two goals, one
with `c` and one with `¬c` as a new hypothesis. The hypothesis is unnamed (`h✝`); write
`next hc => …` for each goal to name it. Placeholders: `(c : Prop) [Decidable c] (a b : Nat)`
(`[Decidable c]`: Lean can compute whether `c` holds, as for `<`, `>` and `=` on numbers).

| Before | After |
|---|---|
| `⊢ P (if c then a else b)` | `h✝ : c ⊢ P a`, `h✝ : ¬c ⊢ P b` |

### Suffixes

**R2 · `exact h.trans (List.suffix_cons a l₂)`** **closes** the goal. `List.suffix_cons a l : l <:+ a :: l`
(a list is a suffix of itself with one more element in front), and `IsSuffix.trans` chains two suffix
facts. Placeholders: `(a : Nat) (l₁ l₂ : List Nat)`.

| Before | After |
|---|---|
| `h : l₁ <:+ l₂ ⊢ l₁ <:+ a :: l₂` | closed |

**R3 · `rw [List.suffix_cons_iff] at h`** changes the **context**. The lemma is
`l₁ <:+ a :: l₂ ↔ l₁ = a :: l₂ ∨ l₁ <:+ l₂`: a suffix of `a :: l₂` is all of it, or a suffix of `l₂`.
Placeholders: `(a : Nat) (l₁ l₂ : List Nat)`.

| Before | After |
|---|---|
| `h : l₁ <:+ a :: l₂ ⊢ Q` | `h : l₁ = a :: l₂ ∨ l₁ <:+ l₂ ⊢ Q` |

**R4 · `rcases h with h | h`** changes the **goal list and the context**: one goal per side of an `∨`,
each with its side as `h`. Placeholders: `(A B Q : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ Q` | `h : A ⊢ Q`, `h : B ⊢ Q` |

### Lengths

**R11 · `have := congrArg List.length h`** changes the **context**: from an equation of lists it adds
the equation of their lengths, as `this`. Placeholders: `(l₁ l₂ : List Nat)`.

| Before | After |
|---|---|
| `h : l₁ = l₂ ⊢ Q` | `this : l₁.length = l₂.length ⊢ Q` |

**R12 · `simp at h₁ h₂`** changes the **context**: `length` of `reverse`, `::` and `++` becomes a sum of
lengths, and `>` is flipped to `<`. Placeholders: `(a : Nat) (l t : List Nat)`.

| Before | After |
|---|---|
| `h₁ : l.reverse.length = (a :: t).length, h₂ : (a :: t).length > l.length ⊢ Q` | `h₁ : l.length = t.length + 1, h₂ : l.length < t.length + 1 ⊢ Q` |

**R13 · `omega`** **closes** any goal when the linear facts in the context contradict each other
(lengths count as unknowns). Placeholders: `(m n : Nat)`.

| Before | After |
|---|---|
| `h₁ : m = n + 1, h₂ : n + 1 > m ⊢ Q` | closed |

---

## Part 2 · `restart_inv` (milestone)

Statement: `root.reverse <:+ st → root.reverse <:+ restart root st abs`. Split `abs` (R8). Each case
is a fact you already have once `restart` computes (R20), or R1.

**R1 · `exact List.suffix_refl l`** **closes** `l <:+ l`. Placeholders: `(l : List Nat)`.

| Before | After |
|---|---|
| `⊢ l <:+ l` | closed |

---

## Part 3 · `in_root_gen` (milestone)

Statement: for any stack `st` that ends with the root, a successful `resolve … st comps` returns a
path starting with `root`.

**R17 · `fun_induction expand g fuel acc l with`** changes the **goal list and the context**: one goal
per branch of the definition, in order. In each goal:
- the branch's arguments are in the context (name them after `| caseN`);
- every hypothesis that mentions the call (here `h`) shows what that branch returns instead;
- each recursive call of the branch gives an IH, which takes those hypotheses as premises at the
  recursive call's arguments.

The arguments of the call must be variables (see Traps). Placeholders:
`(g : Nat → Option (List Nat)) (fuel : Nat) (acc l r : List Nat)`. `expand` has four branches: end of
list, a plain item (pushed), a macro with no fuel, a macro expanded. `resolve` has six.

| Before | After |
|---|---|
| `h : expand g fuel acc l = some r ⊢ Q r` | `h : some acc = some r ⊢ Q r` |
| | `hx : g x = none, ih : expand g fuel (x :: acc) xs = some r → Q r, h : expand g fuel (x :: acc) xs = some r ⊢ Q r` |
| | `hx : g x = some ys, h : none = some r ⊢ Q r` |
| | `hx : g x = some ys, ih : expand g fuel acc (ys ++ xs) = some r → Q r, h : expand g fuel acc (ys ++ xs) = some r ⊢ Q r` |

**R14 · `cases h`** on an `Option` equation. On `h : some a = some r` it changes the **goal and the
context**: `r` is replaced by `a` everywhere. On `h : none = some r` it **closes** the goal, since
`none` and `some` never coincide. Placeholders: `(a r : List Nat)`.

| Before | After |
|---|---|
| `h : some a = some r ⊢ P r` | `⊢ P a` |
| `h : none = some r ⊢ Q` | closed |

**R5 · `rw [← List.reverse_suffix]`** changes the **goal**. The lemma is
`List.reverse_suffix : l₁.reverse <:+ l₂.reverse ↔ l₁ <+: l₂`; `←` uses it right to left, turning a
prefix goal into a suffix goal. Placeholders: `(l₁ l₂ : List Nat)`.

| Before | After |
|---|---|
| `⊢ l₁ <+: l₂` | `⊢ l₁.reverse <:+ l₂.reverse` |

**R6 · `rw [List.reverse_reverse]`** changes the **goal**: `l.reverse.reverse` becomes `l`.
Placeholders: `(l : List Nat)`.

| Before | After |
|---|---|
| `⊢ P l.reverse.reverse` | `⊢ P l` |

**W1: an invariant along R17.** "`expand` never shortens `acc`": after R17 there are four goals. The
end of the list is R14 then `Nat.le_refl`; the macro with no fuel is R14; the expansion is `ih h`.
In the plain-item branch the IH is about `x :: acc`, so take it and compute (R12, then R13):

| Before | After `simp at this` |
|---|---|
| `this : (x :: acc).length ≤ r.length ⊢ acc.length ≤ r.length` | `this : acc.length + 1 ≤ r.length ⊢ acc.length ≤ r.length` |

---

## Part 4 · `in_root`

Statement: `resolve links root fuel root.reverse comps = some r → root <+: r`. It is `in_root_gen` at
the start stack `root.reverse`; the invariant there is R1.

---

## Part 5 · `no_links_gen` (milestone)

Statement: with the empty table, `resolve` from ANY stack `st` returns the fold of `stepJ` from `st`,
reversed.

**R15 · `induction l generalizing b with`** changes the **goal list**: `nil` and `cons`, and the IH
holds for EVERY `b`, not only the one in the context. Placeholders: `{α β : Type}
(P : List α → β → Prop) (l : List α) (b : β)`.

| Before | After |
|---|---|
| `⊢ P l b` | `b : β ⊢ P [] b`, `ih : ∀ (b : β), P xs b, b : β ⊢ P (x :: xs) b` |

**R18 · `simp only [expand]`** changes the **goal**: one step of a recursive definition, by its
equations. It applies only where the list's first constructor is known (`[]` or `x :: xs`). A `match`
on something that computes, such as the empty table's `(fun _ => none) x`, is reduced in the same
step. Add `List.foldl` to also step the fold on `[]`. Placeholders: `(fuel x : Nat) (acc xs : List Nat)`.

| Before | After |
|---|---|
| `⊢ P (expand (fun x => none) fuel acc (x :: xs))` | `⊢ P (expand (fun x => none) fuel (x :: acc) xs)` |

---

## Part 6 · `no_links_agrees`

Statement: `resolve (fun _ => none) root fuel root.reverse p = some (jailResolve root p)`. It is
`no_links_gen` at `root.reverse`. `exact` unfolds `jailResolve` by itself (R20).

---

## Part 7 · `cycle_both` (milestone)

Statement: if the table maps `root ++ [a]` to the relative link `[.name b]` and `root ++ [b]` to
`[.name a]`, resolving `[.name a]` and resolving `[.name b]` from the root both fail at every fuel. One
hop from `a` lands on `b` at one less fuel, so the IH must be about both names.

**R16 · `induction n with`** changes the **goal list**: `zero` and `succ`, with the IH at `n`.
Placeholders: `(P : Nat → Prop) (n : Nat)`.

| Before | After |
|---|---|
| `⊢ P n` | `⊢ P 0`, `ih : P n ⊢ P (n + 1)` |

**R19 · `rw [expand]`** changes the **goal**: the one call is replaced by its definition's branch for
that list shape, so the lookup's `match` becomes visible. `rw` rewrites once, unlike `simp only`,
which would also reduce what it can. Placeholders: `(g : Nat → Option (List Nat)) (fuel x : Nat)
(acc : List Nat)`.

| Before | After |
|---|---|
| `⊢ P (expand g fuel acc [x])` | `⊢ P (match g x with \| none => expand g fuel (x :: acc) [] \| some ys => match fuel with \| 0 => none \| fuel.succ => expand g fuel acc (ys ++ []))` |

**R7 · `rw [List.reverse_cons]`** changes the **goal**: `(a :: l).reverse` becomes
`l.reverse ++ [a]`. Placeholders: `(a : Nat) (l : List Nat)`.

| Before | After |
|---|---|
| `⊢ P (a :: l).reverse` | `⊢ P (l.reverse ++ [a])` |

**R20 · `exact ih`** **closes** a goal that becomes `ih`'s statement once its `match`es compute:
`match some v with …` and `match n + 1 with …` pick their branch by computation, and `exact` checks up
to computation (definitions such as `restart` and `jailResolve` unfold too). Placeholders:
`(n : Nat) (acc : List Nat)`.

| Before | After |
|---|---|
| `ih : P (expand g n acc [5]) ⊢ P (match some [5] with \| none => expand g (n + 1) (5 :: acc) [] \| some ys => match n + 1 with \| 0 => none \| fuel.succ => expand g fuel acc (ys ++ []))` | closed |

**W2: a macro that expands to itself runs out of fuel** (`hg : g 7 = some [7]`). After R16, in both
goals R19 then `rw [hg]`. In `zero` the `match`es then compute to `none = none`, and `rw` closes that
by itself. In `succ` the goal after `rw [hg]` is the IH up to computation (R20):

| Before | After |
|---|---|
| `⊢ expand g 0 acc [7] = none` | `⊢ (match g 7 with \| none => expand g 0 (7 :: acc) [] \| some ys => match 0 with \| 0 => none \| fuel.succ => expand g fuel acc (ys ++ [])) = none` |
| `ih : expand g n acc [7] = none ⊢ (match g 7 with \| none => expand g (n + 1) (7 :: acc) [] \| some ys => match n + 1 with \| 0 => none \| fuel.succ => expand g fuel acc (ys ++ [])) = none` | `ih : expand g n acc [7] = none ⊢ (match some [7] with \| none => expand g (n + 1) (7 :: acc) [] \| some ys => match n + 1 with \| 0 => none \| fuel.succ => expand g fuel acc (ys ++ [])) = none` |

In the exercise the lookup key is `(a :: root.reverse).reverse`, not `root ++ [a]` as in `ha`: bring
it to that form with R7 and R6 before rewriting. And the hop lands on the other name, so the IH you need
is not W2's one statement but a pair (R21, R22).

**R21 · `constructor`** changes the **goal list**: a goal `A ∧ B` becomes two goals, `A` then `B`
(also in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md)). Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ∧ B` | `⊢ A`, `⊢ B` |

**R22 · `h.1`, `h.2`** are the two halves of `h : A ∧ B`; `exact h.2` **closes** `B`. With R20,
`exact ih.2` also closes a goal that is the second half once its `match`es compute. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ B` | closed (`exact h.2`) |
| `h : A ∧ B ⊢ A` | closed (`exact h.1`) |

---

## Part 8 · `cycle_eloop`

Statement: the `a` half of `cycle_both` (R22).

---

## Traps

- `resolve` is defined by well-founded recursion, so it does not compute, even on a concrete path:
  `by rfl` fails with "The left-hand side … is not definitionally equal to the right-hand side" (the
  term `:= rfl` with "Type mismatch"), and `decide` with "did not reduce to `isTrue` or `isFalse`".
  Unfold it with R18 or R19.
- R18/R19 need the path's first constructor. On a variable path, `rw [resolve] at h` fails with
  "Failed to rewrite using equation theorems for `resolve`".
- `fun_induction resolve links root fuel root.reverse comps` (in `in_root` directly) does run, but
  `h` is not unfolded (it still calls `resolve … root.reverse …`), and every IH is about the stack
  `root.reverse` while each branch has a fresh stack `st✝`, so nothing connects them. Prove
  `in_root_gen` for a variable `st`, with the invariant as a hypothesis.
- Without `generalizing st` in `no_links_gen`, the IH is about the original `st`, and `exact ih`
  after a step fails with "Type mismatch".
- `split` does not look inside `stepJ`: on `stepJ root.length st Comp.dotdot` it fails with
  "Could not split an `if` or `match` expression in the goal". Unfold it first (R9).
- R14 on `h : some a = some r` where both sides are variables may replace `a` by `r` instead (W1's
  first goal becomes `r.length ≤ r.length`). In the exercise the left side is `st.reverse`, so `r` goes.
- `induction fuel` on `cycle_eloop` itself: in `succ`, after the rewrites the goal is the call on
  `[.name b]` at fuel `n`, but `ih` is about `[.name a]`, so `exact ih` fails with "Type mismatch".
  Prove `cycle_both` instead.
- `grind` and `try?` are banned: once the statement is the pair, `induction fuel` followed by `grind`
  with the two definitions closes `cycle_both`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `l <:+ l` | `List.suffix_refl _` | R1 |
| `l₁ <:+ a :: l₂` from `l₁ <:+ l₂` | `h.trans (List.suffix_cons …)` | R2 |
| take apart `l₁ <:+ a :: l₂` | `rw [List.suffix_cons_iff] at h`, then `rcases` | R3, R4 |
| prefix goal → suffix goal | `rw [← List.reverse_suffix]` | R5 |
| `l.reverse.reverse`, `(a :: l).reverse` | `List.reverse_reverse`, `List.reverse_cons` | R6, R7 |
| one goal per constructor | `cases x with` | R8 |
| unfold a plain definition, split its `if` | `simp only [d]`, `split` + `next h =>` | R9, R10 |
| a length contradiction | `congrArg List.length`, `simp at …`, `omega` | R11–R13 |
| use `some a = some r` / `none = some r` | `cases h` | R14 |
| induction for every start value | `induction l generalizing b with` | R15 |
| induction on fuel | `induction n with` | R16 |
| induction along a recursive function | `fun_induction f … with \| case1 … => …` | R17 |
| one step of a well-founded definition | `simp only [f]` / `rw [f]` | R18, R19 |
| goal is a hypothesis up to computation | `exact …` | R20 |
| an `∧` goal; one half of an `∧` fact | `constructor`; `h.1`, `h.2` | R21, R22 |
| each step of `A n` lands on `B` (and back) | induct on `A n ∧ B n` | R16, R21 |
| see the state | infoview | |
