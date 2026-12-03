# M255 · Landlock layers only restrict: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): inductive types, structures, `def`, `exact`, `simp`, `have`,
`rfl`. **New here:** a sandbox policy as a Boolean function, and its security laws as theorems. Landlock is
the Linux mechanism an unprivileged process uses to restrict its own filesystem access; each
`landlock_restrict_self` call stacks one more *layer* on the process, and an access must pass every layer.
Technically: turning `Bool` facts (`&&`, `||`, `List.all`, `List.any`, `isPrefixOf`, `contains`) into logic
(`∧`, `∨`, `∀`, `∃`, `<+:`, `∈`), list prefixes and permutations, and proving an `↔` with `rcases`/`rintro`
patterns. Core Lean only, no Mathlib.

The objects, all frozen in the spec (a named subset of the Landlock ABI v1 filesystem rules: four of its
thirteen filesystem rights; the other nine, such as `execute`, `remove_file` and `make_dir`, are left out):

- `Access`: the four rights modelled, `read_file`, `write_file`, `read_dir`, `make_reg` (create a regular file).
- `Name` (fields `str : String` and a proof `plain` that `str` is not `""`, `"."` or `".."`): one path
  component. A path that cannot contain `.` or `..` is *resolved*: the kernel resolves `.`, `..` and
  symlinks before Landlock looks at the path, so the checks only ever see resolved paths.
- `Path := List Name`: a resolved path as its components, the names `usr`, `bin` for `/usr/bin`. Because
  no component is `..`, a prefix of `p` really is an ancestor of `p`, and `p ++ q` really is below `p`.
- `Rule` (fields `beneath : Path`, `rights : List Access`): a *path-beneath* rule.
  `r.grants p a` is `true` when `r.beneath` is a prefix of `p` (so `p` is `r.beneath` or below it) and
  `a ∈ r.rights`.
- `Layer` (fields `handled : List Access`, `rules : List Rule`): one restriction call. `L.allows p a` is
  `true` when `a` is not handled by `L` (the layer has no opinion on it), or some rule of `L` grants it.
- `allowed ls p a`: the stack `ls` allows `(p, a)` when every layer does (`ls.all …`).
- `L.addRule r`: the layer `L` with rule `r` added in front of its rules.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed.
- `P`, `Q` and `G` are "the rest of your goal". The step changes only the part shown.
- Entries use the guide's toy objects, **not** the exercise's: operations `Op` (`get`, `put`) play
  `Access`; the check list `passAll fs n := fs.all (fun f => f n)` plays `allowed` (a `List.all` hidden
  behind a name); badges `Badge` (fields `ops`, `zones`) with `Badge.addZone` (one more zone in front) and
  `Badge.near` (an `any` over the zones) play `Layer`, `Layer.addRule` and `Layer.allows`. Plain
  propositions `A B S : Prop` stand for the pieces of the exercise's goals.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `allowed ls p a = true` | a `Bool` fact: the stack allows the access. Every fact here has the form `b = true` |
| `ls.all fun L => L.allows p a` | `List.all ls (fun L => Layer.allows L p a)`: `allowed ls p a` unfolded |
| `(!L.handled.contains a) = true` | "`L` does not handle `a`"; `!` is Boolean not |
| `L.rules.any fun r => r.grants p a` | "some rule of `L` grants `(p, a)`" |
| `List.isPrefixOf r.beneath p` | the Bool prefix test, printed this way inside a `fun` |
| `r.beneath <+: p` | the prefix relation: `p = r.beneath ++ t` for some `t` (R10) |
| `ls.Perm ls'` | `ls'` is a reordering of `ls` (`List.Perm`) |
| `{ handled := L.handled, rules := r :: L.rules }` | `L.addRule r` unfolded: `L` with a new `rules` field (R14) |
| `∃ x_1, x_1 ∈ x.rules ∧ …` | an `any` turned into `∃` (R6); `x_1` is a fresh name Lean picked |
| `case mp`, `case mpr` | the two directions of an `↔` after `constructor` (R15) |
| `case inl`, `case inr` | the left and right side of an `∨` after `rcases`/`rintro` (R8, R16) |

---

## Part 1 · `restrict_only`

Statement: if the stack `L :: ls` (layer `L` pushed on top of `ls`) allows `(p, a)`, then `ls` already did.
Pushing a layer can only take access away.

**R1 · `simp only [d] at h`** changes the **context**: the defined name `d` inside `h` is replaced by its
body. Without `at h` the same call works on the goal; `at h ⊢` does both. You can list lemmas in the same
call, and they are applied after the unfolding. Placeholders: `(fs : List (Nat → Bool)) (n : Nat)`,
`d := passAll`.

| Before | After |
|---|---|
| `h : passAll fs n = true ⊢ Q` | `h : (fs.all fun f => f n) = true ⊢ Q` |

**R2 · `List.all_cons`, then `Bool.and_eq_true`** change the **context**. `List.all_cons :
(x :: l).all f = (f x && l.all f)` splits off the first element; `Bool.and_eq_true :
((a && b) = true) = (a = true ∧ b = true)` turns the Boolean `&&` into the logical `∧`. Placeholders:
`{α : Type} (f : α → Bool) (x : α) (l : List α)`.

| Before | After `simp only [List.all_cons] at h` | After `simp only [Bool.and_eq_true] at h` |
|---|---|---|
| `h : (x :: l).all f = true ⊢ Q` | `h : (f x && l.all f) = true ⊢ Q` | `h : f x = true ∧ l.all f = true ⊢ Q` |

**R3 · `exact h.2`** **closes** the goal with the right half of `h : A ∧ B` (`h.1` is the left half).
`exact` unfolds definitions when it compares, so a goal `passAll fs n = true` accepts a proof of
`(fs.all fun f => f n) = true`. In the exercise: `allowed ls p a = true` accepts
`(ls.all fun L => L.allows p a) = true`. Placeholders: `(fs : List (Nat → Bool)) (n : Nat) (A : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ (fs.all fun f => f n) = true ⊢ passAll fs n = true` | ∅ |

---

## Part 2 · `layer_perm`

Statement: if `ls'` is a reordering of `ls`, both stacks make the same decision on every `(p, a)`. The order
in which the layers were added does not matter.

**R4 · `List.Perm.all_eq`** **closes** the goal. The lemma is `l₁.Perm l₂ → l₁.all f = l₂.all f`; with
`h : l₁.Perm l₂` write `h.all_eq`. Combine it with R3's point: `exact` looks through the name `allowed`.
Placeholders: `{α : Type} (f : α → Bool) (l₁ l₂ : List α)`.

| Before | After |
|---|---|
| `h : l₁.Perm l₂ ⊢ l₁.all f = l₂.all f` | ∅ |

---

## Part 3 · `descend`

Statement: if `ls` allows `a` on `p`, it allows `a` on every `p ++ q`, the paths below `p` (below, because
`q` has no `..` component: `Path` is resolved). A path-beneath rule covers a whole subtree.

**R5 · `List.all_eq_true`** changes the **goal** and the **context** (with `at h ⊢`). The lemma is
`l.all f = true ↔ ∀ x, x ∈ l → f x = true`. Placeholders: `{α : Type} (f g : α → Bool) (l : List α)`.

| Before | After R5 in `h` and the goal |
|---|---|
| `h : l.all f = true ⊢ l.all g = true` | `h : ∀ (x : α), x ∈ l → f x = true ⊢ ∀ (x : α), x ∈ l → g x = true` |

**R6 · `Bool.or_eq_true`, then `List.any_eq_true`** change the **context**. `Bool.or_eq_true :
((a || b) = true) = (a = true ∨ b = true)`; `List.any_eq_true : l.any f = true ↔ ∃ x, x ∈ l ∧ f x = true`.
Placeholders: `{α : Type} (b : Bool) (f : α → Bool) (l : List α)`.

| Before | After `Bool.or_eq_true` | After `List.any_eq_true` |
|---|---|---|
| `h : (b \|\| l.any f) = true ⊢ Q` | `h : b = true ∨ l.any f = true ⊢ Q` | `h : b = true ∨ ∃ x, x ∈ l ∧ f x = true ⊢ Q` |

In the exercise, one `simp only` with R1's names (`allowed`, `Layer.allows`), R5 and R6, `at h ⊢`, leaves
`h : ∀ (x : Layer), x ∈ ls → (!x.handled.contains a) = true ∨ ∃ x_1, x_1 ∈ x.rules ∧ x_1.grants p a = true`
and the same goal with `p ++ q` in place of `p`.

**R7 · `intro x hx`** changes the **goal and the context**: the `∀ x` and the premise `x ∈ l` move into the
context. Placeholders: `{α : Type} (l : List α) (A : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (x : α), x ∈ l → A x` | `x : α, hx : x ∈ l ⊢ A x` |

**R8 · `rcases h with h₁ | ⟨y, hy, hb⟩`** changes the **goal list and the context**: one goal per side of
the `∨`; on the right, the `∃ y, y ∈ m x ∧ B y` is opened into its witness and two facts. Write
`rcases h x hx with …` to feed a `∀` hypothesis its arguments first. Placeholders:
`{α β : Type} (A : α → Prop) (m : α → List β) (B : β → Prop) (x : α)`.

| Before | After |
|---|---|
| `h : A x ∨ ∃ y, y ∈ m x ∧ B y ⊢ G` | `h₁ : A x ⊢ G` |
| | `y : β, hy : y ∈ m x, hb : B y ⊢ G` |

**R9 · `exact Or.inr ⟨y, hy, hb⟩`** **closes** an `∨` goal by proving its right side; `Or.inl` proves the left
side. The anonymous constructor `⟨…⟩` builds `∃` (witness first) and `∧`, and nests: `⟨y, hy, hb⟩` is
`⟨y, ⟨hy, hb⟩⟩`. Placeholders: `{β : Type} (A : Prop) (m : List β) (B : β → Prop) (y : β)`.

| Before | After |
|---|---|
| `hy : y ∈ m, hb : B y ⊢ A ∨ ∃ z, z ∈ m ∧ B z` | ∅ |

**R10 · `List.isPrefixOf_iff_prefix`** changes the **context** (or the goal): the Bool test
`l₁.isPrefixOf l₂ = true` becomes the relation `l₁ <+: l₂`. It needs a lawful `==` on the elements:
`Nat`, `String` and every `deriving DecidableEq` type qualify (the exercise's `Name` is one). Placeholders: `(l₁ l₂ : List Nat)`.

| Before | After |
|---|---|
| `h : l₁.isPrefixOf l₂ = true ⊢ Q` | `h : l₁ <+: l₂ ⊢ Q` |

**R11 · `h.trans (List.prefix_append l₂ l₃)`** **closes** `l₁ <+: l₂ ++ l₃` from `h : l₁ <+: l₂`.
`List.prefix_append l₂ l₃ : l₂ <+: l₂ ++ l₃` takes both lists explicitly; `List.IsPrefix.trans` chains
`l₁ <+: l₂` and `l₂ <+: l₂ ++ l₃`. Placeholders: `(l₁ l₂ l₃ : List Nat)`.

| Before | After |
|---|---|
| `h : l₁ <+: l₂ ⊢ l₁ <+: l₂ ++ l₃` | ∅ |

The one-rule fact `hg` of the SKELETON is a `have` (TACTIC_STATES, "Adding facts"). After R7 and one
`simp only` with `Rule.grants`, R2 and R10 `at hr ⊢`, it reads
`hr : r.beneath <+: p ∧ r.rights.contains a = true` with goal
`r.beneath <+: p ++ q ∧ r.rights.contains a = true`: R11 and R3's `.1`/`.2`, packed with R9's `⟨…, …⟩`.

**W2** in the guide runs R7 → R8 → R9 on a `∀ … ∨ ∃ …` fact where one part is weakened, which is the shape
of steps 3–5:

```lean-goal
⊢ ∀ (x : α), x ∈ l → A x ∨ ∃ y, y ∈ m x ∧ C y
⊢ A x ∨ ∃ y, y ∈ m x ∧ C y
```

---

## Part 4 · `add_rule`

Statement: after adding rule `r` to the top layer `L`, the stack `L.addRule r :: ls` allows `(p, a)` exactly
when the old stack `L :: ls` did, or `r` covers `p` (`r.beneath <+: p`), has the right (`a ∈ r.rights`), and
the layers below allow it. It holds for every `a`: when `L` does not handle `a`, neither the new rule nor the
old ones matter, and both sides reduce to `allowed ls p a`. Read right to left, it also says that adding a
rule never revokes access.

**R12 · `have hc : … := fun _ _ => rfl`, then `simp only [hc]`** change the **context**, then the **goal**.
An equation that holds by computation is proved by `rfl`; as a `simp` lemma it computes `d` on a cons only,
so `d gs n` stays folded. `simp only [d]` would unfold every `d`, including the one on the tail.
Placeholders: `(n : Nat) (g : Nat → Bool) (gs : List (Nat → Bool))`, `d := passAll`.

| Before | After `have hc` | After `simp only [hc]` |
|---|---|---|
| `⊢ P (passAll (g :: gs) n)` | `hc : ∀ (f : Nat → Bool) (fs : List (Nat → Bool)), passAll (f :: fs) n = (f n && passAll fs n) ⊢ P (passAll (g :: gs) n)` | `⊢ P (g n && passAll gs n)` |

**R13 · `List.contains_iff_mem`** changes the **context** (or the goal): `l.contains x = true` becomes
`x ∈ l`. Like R10 it needs a lawful `==`. Placeholders: `(ops : List Op) (o : Op)`.

| Before | After |
|---|---|
| `h : ops.contains o = true ⊢ Q` | `h : o ∈ ops ⊢ Q` |

**R14 · `simp only [f]` on a structure update, then `List.any_cons`** change the **goal**. Unfolding
`Badge.addZone` shows the updated structure `{ ops := b.ops, zones := z :: b.zones }`; `simp` reads a field of
it off directly. `List.any_cons : (x :: l).any f = (f x || l.any f)`. Placeholders:
`(b : Badge) (z n : Nat)`.

| Before | After `Badge.addZone` | After `Badge.near` | After `List.any_cons` |
|---|---|---|---|
| `⊢ P ((b.addZone z).near n)` | `⊢ P ({ ops := b.ops, zones := z :: b.zones }.near n)` | `⊢ P ((z :: b.zones).any fun z => z == n)` | `⊢ P (z == n \|\| b.zones.any fun z => z == n)` |

After SKELETON step 3, the exercise's goal is (`X` short for `(!L.handled.contains a) = true`, `O` for
`(L.rules.any fun r => r.grants p a) = true`, `S` for `allowed ls p a = true`):
`(X ∨ r.beneath <+: p ∧ a ∈ r.rights ∨ O) ∧ S ↔ (X ∨ O) ∧ S ∨ r.beneath <+: p ∧ a ∈ r.rights ∧ S`.

**R15 · `constructor` on `↔`** changes the **goal list**: `A ↔ B` becomes the two implications, named
`mp` and `mpr`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R16 · `rintro ⟨ha | hb, hs⟩`** changes the **goal list and the context**: it is `intro` followed by
`rcases` with that pattern. On `(A ∨ B) ∧ S` it gives one goal per side of the `∨`, each with `hs : S`. When
the hypothesis is itself an `∨`, put the alternatives in parentheses: `rintro (⟨ha, hs⟩ | hb)`. `∨` nests to
the right, so `A ∨ B ∨ C` takes the flat pattern `ha | hb | hc`. Placeholders: `(A B S : Prop)`.

| Before | After |
|---|---|
| `⊢ (A ∨ B) ∧ S → G` | `hs : S, ha : A ⊢ G` |
| | `hs : S, hb : B ⊢ G` |

**W3** in the guide distributes `∧` over `∨` with R15, R16 (both pattern shapes) and R9:

```lean-goal
⊢ (A ∨ B) ∧ S ↔ A ∧ S ∨ B ∧ S
⊢ (A ∨ B) ∧ S → A ∧ S ∨ B ∧ S
⊢ A ∧ S ∨ B ∧ S → (A ∨ B) ∧ S
```

---

## Traps

- **`rw` cannot see through `allowed`.** In `layer_perm`, `rw [h.all_eq]` fails with "Did not find an
  occurrence of the pattern": the goal says `allowed ls p a`, not `ls.all …`. `exact h.all_eq` works (R3).
- **Compute `h` before projecting.** `exact h.2` on the raw `h : allowed (L :: ls) p a = true` fails with
  "Invalid projection … has no fields": `h` is not an `∧` until R1, R2.
- **Unfold before `intro`.** `intro L hL` on `allowed ls (p ++ q) a = true` fails with "There are no
  additional binders or `let` bindings in the goal to introduce". The `∀` appears only after R5.
- **Turn `||` and `any` into logic before `rcases`.** With only `allowed` and R5 unfolded, `rcases h L hL with
  hx | ⟨r, hr, hp⟩` fails with "Dependent elimination failed": `h L hL : L.allows p a = true` is a Bool
  equation, not an `∨`. Add `Layer.allows`, `Bool.or_eq_true` and `List.any_eq_true` (R6).
- **`List.prefix_append` takes both lists.** `hr.trans List.prefix_append` fails with "Application type
  mismatch"; write `List.prefix_append p q`.
- **Convert the new rule's test.** In `add_rule`, a `simp only` without `hg` leaves `r.grants p a = true`
  where you expect `r.beneath <+: p ∧ a ∈ r.rights`, and `hr.1` fails with "Invalid projection".
- **Keep the tail folded.** Swapping `hc` for `allowed` alone in `add_rule`'s `simp only` breaks the proof:
  `allowed` unfolds to `(L.addRule r :: ls).all …`, `List.any_cons`, `Bool.and_eq_true`, `Bool.or_eq_true`
  and `hg` are reported as unused, and the `rintro` fails with "Dependent elimination failed". Swapping it
  for `allowed, List.all_cons` works, but `Layer.allows` then unfolds inside `ls.all …` too, and the goal
  grows to three copies of `ls.all fun L => !L.handled.contains a || L.rules.any fun r => r.grants p a`.
- `decide` fails with "Expected type must not contain free variables": `ls`, `p` and `a` are arbitrary.
- **Banned:** `grind`, `try?`, `simp_all`, `aesop`, `exact?` and `Mathlib`.
  `grind [allowed, Layer.allows, Rule.grants, Layer.addRule]` closes `descend` and `add_rule`,
  `grind [allowed]` closes `restrict_only` and `layer_perm`, `simp_all [allowed]` closes `restrict_only`,
  and `try?` finds such a call for all four. With `import Mathlib`, `aesop` closes `add_rule` once the four
  definitions are unfolded (`unfold allowed Layer.allows Rule.grants Layer.addRule; aesop`) and closes
  `restrict_only` after `simp only [allowed] at *`, and `exact?` closes `restrict_only` with Mathlib's
  `Bool.and_elim_right h`. They do the Bool-to-logic translation and the case analysis that this problem
  teaches. The problem is core Lean, so `import Mathlib` is banned as well.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a definition in `h` / the goal / both | `simp only [d] at h` / `simp only [d]` / end with at h ⊢ | R1 |
| `all` over a cons, `&&` → `∧` | `simp only [List.all_cons, Bool.and_eq_true]` | R2 |
| one half of an `∧` | `h.1`, `h.2` | R3 |
| reordered lists, same `all` | `exact h.all_eq` | R4 |
| `all` → `∀`, `\|\|` → `∨`, `any` → `∃` | `simp only [List.all_eq_true, Bool.or_eq_true, List.any_eq_true]` | R5, R6 |
| open `∀ x, x ∈ l → …` | `intro x hx` | R7 |
| split `∨`, open `∃ … ∧ …` | `rcases … with h₁ \| ⟨y, hy, hb⟩` | R8 |
| prove an `∨`, `∃` or `∧` | `Or.inl …`, `Or.inr ⟨…, …⟩`, `⟨…, …⟩` | R9 |
| `isPrefixOf` → `<+:` | `List.isPrefixOf_iff_prefix` | R10 |
| lengthen a prefix | `h.trans (List.prefix_append _ _)` with both lists | R11 |
| compute on a cons, keep the tail folded | `have hc : ∀ …, d (x :: l) … = … := fun _ _ => rfl` | R12 |
| `contains` → `∈` | `List.contains_iff_mem` | R13 |
| a structure update, `any` over a cons | `simp only [f, List.any_cons]` | R14 |
| split an `↔` | `constructor` | R15 |
| intro and take apart at once | `rintro ⟨… \| …, …⟩`, `rintro (… \| …)` | R16 |
| see the state | infoview | |
