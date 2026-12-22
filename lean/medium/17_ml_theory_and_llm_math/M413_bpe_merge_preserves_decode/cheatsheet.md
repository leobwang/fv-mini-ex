# M413 · A BPE merge pass preserves the decoded text: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `def` by pattern matching, `List`, `induction`, `rw`,
`simp`, `have`, `·`. **New here:** functional induction (`fun_induction`), `List.flatMap`, "contiguous
sublist" (`<:+:`) and prefix (`<+:`), splitting an `if` inside a hypothesis, and folds
(`List.foldl`) proved for every start value. Everything is core Lean: no Mathlib.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`, or `P : Prop → Prop` when the changed part is itself a
  proposition). The step changes only the part inside `P (…)`, wherever it sits in a larger goal.
- `G` is an arbitrary goal that the step leaves alone (used when only the context changes).
- `{α β : Type}` are any types: `Nat` and `UInt8` in this exercise.
- The guide works on its own function `up`, which replaces each 0 in a list by 9:
  `up [] = []`, `up (x :: t) = if x = 0 then 9 :: up t else x :: up t`. It plays the role of `applyMerge`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `UInt8` | a byte, 0 to 255; `c.toNat` is its value as a `Nat` |
| `vocab t` | the byte string (`List UInt8`) of token id `t` |
| `applyMerge a b m ids` | `ids` with each pair `a, b` replaced by `m`, left to right: `applyMerge 1 2 9 [1, 2, 3, 1, 2]` is `[9, 3, 9]`, and `applyMerge 1 1 9 [1, 1, 1]` is `[9, 1]` |
| `r.a`, `r.b`, `r.m` | the fields of the rule `r : Rule` |
| `List.flatMap f l`, `l.flatMap f` | the lists `f x` for each `x` of `l`, joined in order: `[1, 3].flatMap (fun n => [n, n])` is `[1, 1, 3, 3]` |
| `List.foldl f s l`, `l.foldl f s` | start with `s`, then replace it by `f s x` for each `x` of `l`, left to right |
| `s <+: l` | `s` is a prefix of `l`: `l = s ++ t` for some `t` |
| `s <:+: l` | `s` is an infix (a contiguous sublist) of `l`: `l = u ++ s ++ v` for some `u`, `v` |
| `r ++ s ++ t` | `(r ++ s) ++ t` |
| `¬(A ∧ B ∨ C)` | `¬((A ∧ B) ∨ C)`: `∧` binds tighter than `∨` |
| `m ≠ a` | `m = a → False` |
| `x✝`, `ih1✝` | inaccessible names made by a tactic; you cannot type them until you name them (R2) |
| `case case2.inl.cons` | which case you are in: branch 2 of the function, left of the `∨`, `t` is a `::` |

---

## Part 1 · `merge_preserves_decode`

Statement: if `vocab m = vocab a ++ vocab b`, then decoding `applyMerge a b m ids` gives the same bytes as
decoding `ids`.

**R1 · `unfold d`** changes the **goal**: the defined name `d` is replaced by its body, everywhere in the
goal. Placeholders: the guide's `def incr (l : List Nat) : List Nat := l.map (· + 1)`; here `d` is `decode`
(Part 1) and `encode` (Part 3).

| Before | After |
|---|---|
| `⊢ P (incr l)` | `⊢ P (List.map (fun x => x + 1) l)` |

**R2 · `fun_induction f l`** changes the **goal list**: induction that follows the branches of `f`. You get one
goal per branch, with `f` already unfolded there, the branch's `if` test as a hypothesis, and one induction
hypothesis (IH) per recursive call. Placeholders: `(l : List Nat) (Q : List Nat → List Nat → Prop)`, and the
guide's `up`.

| Before | After `fun_induction up l` |
|---|---|
| `⊢ Q l (up l)` | `⊢ Q [] []`, `ih1✝ : Q t✝ (up t✝) ⊢ Q (0 :: t✝) (9 :: up t✝)`, `h✝ : ¬x✝ = 0, ih1✝ : Q t✝ (up t✝) ⊢ Q (x✝ :: t✝) (x✝ :: up t✝)` |

Name the new variables with `fun_induction up l with | case1 => … | case2 t ih => …`, in the order in which
the context lists them. For `applyMerge a b m ids` there are four cases, in the order of the definition:
`case1 x y t h ih` (merge), `case2 x y t h ih` (keep `x`), `case3 x` (one id), `case4` (no id). In `up` Lean
has already put 0 for `x` in the merge-like case; the `x = a ∧ y = b` of `applyMerge` stays as `h`, for you
to use with R3.

**R3 · `obtain ⟨rfl, rfl⟩ := h`** changes the **context and the goal**: it takes `h : x = a ∧ y = b` apart and
uses each equation to replace a variable everywhere. `h`, `a` and `b` are gone; `x` and `y` stay.
Placeholders: `(a b x y : Nat) (P : Nat → Nat → Prop)`.

| Before | After |
|---|---|
| `h : x = a ∧ y = b ⊢ P a b` | `⊢ P x y` |

**R4 · `simp only [List.flatMap_cons]`** changes the **goal**. The lemma is
`List.flatMap_cons : (a :: l).flatMap f = f a ++ l.flatMap f`. `simp only` applies it to every `::` in the
goal; `rw` would change only the first match. Placeholders:
`{α β : Type} (f : α → List β) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.flatMap f (a :: l))` | `⊢ P (f a ++ List.flatMap f l)` |

`simp only [List.flatMap_cons, ih]` also rewrites with the IH, and closes the goal if both sides become the
same.

**R5 · `rw [List.append_assoc]`** changes the **goal**. The lemma is
`List.append_assoc : (r ++ s) ++ t = r ++ (s ++ t)`. If the two sides are then the same, `rw` closes the goal.
Placeholders: `{α : Type} (r s t : List α)`.

| Before | After |
|---|---|
| `⊢ P (r ++ s ++ t)` | `⊢ P (r ++ (s ++ t))` |

**W1: `up` does not change a `flatMap`, if `f 9 = f 0`.** `fun_induction up l` (R2), then in each `::` case R4
and the IH.

```lean-goal
⊢ List.flatMap f (up l) = List.flatMap f l
```

---

## Part 2 · `no_pair_left`

Statement: if `m ≠ a` and `m ≠ b`, the pair `a, b` does not occur in `applyMerge a b m ids`. Both hypotheses
are needed: `applyMerge 1 2 1 [1, 2, 2]` (`m = a`) and `applyMerge 1 2 2 [1, 1, 2]` (`m = b`) are both `[1, 2]`.
Start with R2.

**R6 · `rw [List.infix_cons_iff]`** changes the **goal**. The lemma is
`List.infix_cons_iff : s <:+: a :: l ↔ s <+: a :: l ∨ s <:+: l`: an infix of `a :: l` starts at `a`, or it lies
inside `l`. Placeholders: `{α : Type} (a : α) (s l : List α)`.

| Before | After |
|---|---|
| `⊢ P (s <:+: a :: l)` | `⊢ P (s <+: a :: l ∨ s <:+: l)` |

**R7 · `rw [List.cons_prefix_cons]`** changes the **goal**, or with `at h` the **context**. The lemma is
`List.cons_prefix_cons : c :: s <+: a :: l ↔ c = a ∧ s <+: l`. It also applies to `[b] <+: a :: l`, since `[b]`
is `b :: []`. Placeholders: `{α : Type} (a c : α) (s l : List α)`.

| Before | After |
|---|---|
| `⊢ P (c :: s <+: a :: l)` | `⊢ P (c = a ∧ s <+: l)` |

**R8 · `rintro (⟨h1, h2⟩ | h3)`** changes the **goal list and the context**: to prove `¬X`, assume `X` and
prove `False`. The pattern takes `X` apart as it comes in: `|` splits an `∨` into two goals, `⟨ , ⟩` splits
an `∧`. Write `_` for a part you do not need. Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬(A ∧ B ∨ C)` | `h1 : A, h2 : B ⊢ False`, `h3 : C ⊢ False` |

**R9 · `exact h e`** **closes** the goal `False` when `h : ¬A` and `e : A`. `m ≠ a` is `¬(m = a)`, so it works
the same way, and `h1.symm` turns `h1 : a = m` into `m = a`. For `h : ¬(A ∧ B)`, give `h ⟨e1, e2⟩`.
Placeholders: `(a m : Nat)`.

| Before | After |
|---|---|
| `h : m ≠ a, h1 : a = m ⊢ False` | no goals |

**R10 · `cases t with | nil => … | cons z u => …`** changes the **goal list**: the list `t` is `[]`, or it is
`z :: u`. There is no IH. Placeholders: `(t : List Nat) (P : List Nat → Prop)`; the last cell is after naming
`z` and `u`.

| Before | After | Second goal, named |
|---|---|---|
| `⊢ P t` | `⊢ P []`, `⊢ P (head✝ :: tail✝)` | `z : Nat, u : List Nat ⊢ P (z :: u)` |

**R11 · `rw [f] at h`** changes the **context**: `f` applied to a list is replaced by the right side of its
equation. The list must have the shape of one of `f`'s patterns. Placeholders:
`(x : Nat) (t s : List Nat) (G : Prop)`, and the guide's `up`.

| Before | After |
|---|---|
| `h : s <+: up (x :: t) ⊢ G` | `h : s <+: if x = 0 then 9 :: up t else x :: up t ⊢ G` |

**R12 · `split at h`** changes the **goal list and the context**: an `if c then l else r` inside `h` gives one
goal with `c` and `l`, and one with `¬c` and `r`. Placeholders:
`(c : Prop) [Decidable c]` (a decidable test, as `=` on `Nat` is) `(l r : List Nat) (P : List Nat → Prop)`.

| Before | After |
|---|---|
| `h : P (if c then l else r) ⊢ G` | `h✝ : c, h : P l ⊢ G`, `h✝ : ¬c, h : P r ⊢ G` |

**R13 · `simp [List.infix_cons_iff]`** **closes** a goal that says a list is not an infix of a shorter, explicit
list. For an infix of `[]`, plain `simp` is enough. Placeholders: `(a b c : Nat)`.

| Before | After |
|---|---|
| `⊢ ¬[a, a, b] <:+: [b, c]` | no goals |

**W2: `up l` never starts with 0.** After `intro h`, split `l` (R10), open `up` (R11), split the `if` (R12), and
compare the heads (R7, R9). In the exercise, the question "what does the rest of the output start with?" is
answered in the same way.

```lean-goal
⊢ ¬[0] <+: up l
⊢ False
```

**W3: `up l` has no two zeros in a row.** R2, then in each `::` case R6, R7, R8, R9.

```lean-goal
⊢ ¬[0, 0] <:+: up l
```

---

## Part 3 · `encode_round_trip`

Statement: if every byte `c` has the id `c.toNat` with `vocab c.toNat = [c]`, and every rule `r` satisfies
`vocab r.m = vocab r.a ++ vocab r.b`, then `decode vocab (encode rules text) = text`. For example, with the rules
(97, 98, 256) and (256, 99, 257), the text `[97, 98, 99, 97, 98]` ("abcab") is encoded as `[257, 256]`. Use
`merge_preserves_decode` for one pass and the given `decode_bytes` for the raw bytes.

**R14 · `induction l with | nil => … | cons x l ih => …` on a goal `∀ s, …`** changes the **goal list**. Because
`s` is still under the `∀`, the IH holds for **every** start value `s`. A hypothesis `h` about all elements of
`l` turns into a condition in front of the IH. Placeholders:
`{α β : Type} (f : β → α → β) (l : List α) (A : α → Prop) (R : β → β → Prop)`; the last cell is after naming.

| Before | First goal | Second goal, named |
|---|---|---|
| `h : ∀ (x : α), x ∈ l → A x ⊢ ∀ (s : β), R (List.foldl f s l) s` | `⊢ ∀ (s : β), R (List.foldl f s []) s` | `ih : (∀ (x : α), x ∈ l → A x) → ∀ (s : β), R (List.foldl f s l) s ⊢ ∀ (s : β), R (List.foldl f s (x :: l)) s` |

**R15 · `rw [List.foldl_cons]`** changes the **goal**: the first step of the fold is done, and its result is the
new start value. The lemma is `List.foldl_cons : (a :: l).foldl f s = l.foldl f (f s a)`. Placeholders:
`{α β : Type} (f : β → α → β) (s : β) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f s (a :: l))` | `⊢ P (List.foldl f (f s a) l)` |

**R16 · `List.mem_cons_self`, `List.mem_cons_of_mem`** are used here to change the **context**. The lemmas are
`List.mem_cons_self : a ∈ a :: l` and `List.mem_cons_of_mem (c) : x ∈ l → x ∈ c :: l`. With
`h : ∀ x ∈ a :: l, A x`, the term `h a List.mem_cons_self` proves `A a`, and
`fun x hx => h x (List.mem_cons_of_mem _ hx)` proves `∀ x ∈ l, A x`. The second one is the condition that the IH
of R14 asks for: `rw [ih (fun x hx => …)]`. Placeholders: `{α : Type} (a : α) (l : List α) (A : α → Prop)`.

| Before | After the first `have` | After the second `have` |
|---|---|---|
| `h : ∀ (x : α), x ∈ a :: l → A x ⊢ G` | `hhead : A a ⊢ G` | `hhead : A a, htail : ∀ (x : α), x ∈ l → A x ⊢ G` |

**W4: adding even numbers keeps the parity, `cons` case.** R15, then the IH with R16, then the one-step fact
`parity_step` with R16:

```lean-goal
⊢ List.foldl (fun n d => n + d) s (d :: l) % 2 = s % 2
⊢ List.foldl (fun n d => n + d) (s + d) l % 2 = s % 2
⊢ (s + d) % 2 = s % 2
```

---

## Traps

- `induction ids` gives an IH about the tail `y :: t`. In the merge case `applyMerge` skips two ids and calls
  itself on `t`, so that IH does not fit. `fun_induction` gives the right one.
- `rw [applyMerge] at h2` fails on `applyMerge a b m (y :: t)`: Lean cannot tell whether `t` is empty, so no
  equation of `applyMerge` matches ("Failed to rewrite using equation theorems"). Do `cases t` first (R10).
- In the keep case the next id in the output need not be `y`: if `y, z` is the pair, it is `m`. This is the only
  place where `m ≠ b` is needed.
- Mind the direction of equations: R7 gives `a = m`, while `ha : m ≠ a` wants `m = a`. Add `.symm`.
- An induction on `rules` directly for `encode_round_trip` gives an IH about the start list `text.map UInt8.toNat`
  only. After one pass the start list is a different one. State the fact with `∀ ids` (R14).
- `rw [ih]` without the argument leaves the condition of the IH as an extra goal. `rw [ih (fun r' h => …)]` proves
  it at once.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition | `unfold decode` | R1 |
| induction along `applyMerge` | `fun_induction applyMerge a b m ids with \| case1 x y t h ih => …` | R2 |
| use `h : x = a ∧ y = b` to replace `a`, `b` | `obtain ⟨rfl, rfl⟩ := h` | R3 |
| `(a :: l).flatMap f → f a ++ …` | `simp only [List.flatMap_cons]` | R4 |
| regroup `++` | `rw [List.append_assoc]` | R5 |
| infix of a `::` → starts here, or inside the rest | `rw [List.infix_cons_iff]` | R6 |
| prefix of a `::` → equal heads, and the rest | `rw [List.cons_prefix_cons]` (`at h`) | R7 |
| prove `¬(A ∧ B ∨ C)` | `rintro (⟨h1, h2⟩ \| h3)` | R8 |
| close `False` | `exact h e`, `exact ha h1.symm` | R9 |
| `t` empty or not | `cases t with \| nil => … \| cons z u => …` | R10 |
| open a function in a hypothesis | `rw [applyMerge] at h2` | R11 |
| `if` in a hypothesis | `split at h2` | R12 |
| two ids do not fit in `[x]` | `simp [List.infix_cons_iff]` | R13 |
| a fact about a fold | `have key : ∀ ids, …`, then `induction rules with …` | R14 |
| run the first fold step | `rw [List.foldl_cons]` | R15 |
| "every rule in `r :: rs`" → `r`, or those in `rs` | `hrules r List.mem_cons_self`, `fun r' h => hrules r' (List.mem_cons_of_mem _ h)` | R16 |
| see the state | infoview | |
