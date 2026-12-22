# E141 · NetKAT: a write followed by its own test: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's `Set`, unions indexed by the members
of a set (`⋃ x ∈ s, …`), and `Function.update`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp only`. It says what changes (**goal** or
**context**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (for example `P : Set β → Prop`). The step changes only the part inside
  `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α β : Type}` are any types. `[DecidableEq α]` means that equality
  on `α` can be decided by a program; `ℕ` has it, and the exercise assumes it for the field names `F`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `pk f` | the value of header field `f` in packet `pk` (a packet is a function `F → ℕ`) |
| `Set α` | a set of elements of `α` |
| `∅`, `{a}`, `s ∪ t` | the empty set, the set whose only member is `a`, the union of two sets |
| `⋃ x ∈ s, t x` | the union of the sets `t x`, one for each member `x` of `s` |
| `Function.update g a b` | the function `g` with its value at `a` replaced by `b`; here, packet `g` after writing `b` into field `a` |
| `Function.update pk f v f` | that new packet read at field `f`: `(Function.update pk f v) f` |
| `if c then s else t` | `s` when `c` holds, `t` otherwise |
| `(Pol.mod f v).seq (Pol.test f v)` | the infoview's way to print `.seq (.mod f v) (.test f v)` |

---

## Part 1 · `mod_test`

Statement: `sem (.seq (.mod f v) (.test f v)) = sem (.mod f v)`. In words: writing `v` into field `f` and then
testing that `f` holds `v` outputs exactly what the write alone outputs, for every packet.

**R1 · `funext x`** changes the **goal and the context**. Two functions are equal when they agree on every
input, so it adds an arbitrary input `x`. Placeholders: `{α β : Type} (g k : α → β)`. Here the functions take a
packet, so name it: `funext pk`.

| Before | After |
|---|---|
| `⊢ g = k` | `x : α ⊢ g x = k x` |

**R2 · `simp only [D]`** changes the **goal**. `D` is a function defined by cases; wherever it is applied to a
known constructor, it is replaced by the body of that case, and this repeats inside the result. Placeholders:
`(k n : ℕ)`, and `D` is the guide's `ends : Prog → ℕ → Set ℕ`, the possible final values of a counter program:
`stay` ends at `{n}`, `add k` at `{n + k}`, and `both p q` at `ends p n ∪ ends q n`.

| Before | After |
|---|---|
| `⊢ P (ends ((Prog.add k).both Prog.stay) n)` | `⊢ P ({n + k} ∪ {n})` |

**R3 · `rw [Set.biUnion_singleton]`** changes the **goal**. The lemma is `⋃ x ∈ {a}, s x = s a`: a union over one
element is that element's set, with `a` put in for `x` everywhere. Placeholders:
`{α β : Type} (a : α) (s : α → Set β)`.

| Before | After |
|---|---|
| `⊢ P (⋃ x ∈ {a}, s x)` | `⊢ P (s a)` |

**R4 · `rw [Function.update_self]`** changes the **goal**. The lemma is `Function.update g a b a = b`: reading the
place just written gives the value written. Placeholders:
`{α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β)`.

| Before | After |
|---|---|
| `⊢ P (Function.update g a b a)` | `⊢ P b` |

**R5 · `rw [if_pos hc]`** changes the **goal**: an `if` whose condition holds becomes its `then` branch.
Placeholders: `{α : Type} (c : Prop) [Decidable c] (hc : c) (s t : α)`. `[Decidable c]` means a program can
decide `c`; equality of numbers qualifies. When the condition is `b = b`, its proof is `rfl`, so write
`rw [if_pos rfl]`.

| Before | After |
|---|---|
| `⊢ P (if c then s else t)` | `⊢ P s` |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: two set-valued functions are equal.** R1 (which adds `n : ℕ`), then R2 with `ends`, then the set fact
`Set.union_self : s ∪ s = s`:

```lean-goal
⊢ ends (p.both p) = ends p
⊢ ends (p.both p) n = ends p n
⊢ ends p n ∪ ends p n = ends p n
```

`ends p` stays as it is: `p` is a variable, not a known constructor.

**W2: a one-element union around an `if`.** R3, then R5 with `rfl`. After the last `rw` both sides are the same,
and `rw` closes such a goal by itself:

```lean-goal
⊢ (⋃ x ∈ {3}, if x = 3 then {x + 1} else ∅) = {3 + 1}
⊢ (if 3 = 3 then {3 + 1} else ∅) = {3 + 1}
```

---

## Traps

- **R4 before R3** fails with "Did not find an occurrence of the pattern". Inside the union the test reads
  `x f`, where `x` is the union's own variable. Only R3 turns `x` into the updated packet.
- **`rw [if_pos rfl]` before R4** fails with the same message: the condition is still
  `Function.update pk f v f = v`, and `rfl` only fits a condition with the same thing on both sides.
- **`rfl` does not prove `Function.update pk f v f = v`.** `Function.update` first compares field names, and for an
  unknown type `F` Lean cannot run that comparison. That is why the lemma of R4 exists.
- **R2 without R1** leaves `fun x => …` on both sides. Then R3 cannot be used with `rw`, which does not rewrite
  under `fun x =>`. Do R1 first.
- **`rw [sem]` instead of `simp only [sem]`** does not finish the unfolding: `rw` unfolds one policy, not all of them.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| functions equal → values equal | `funext pk` | R1 |
| evaluate a function defined by cases | `simp only [sem]` | R2 |
| `⋃ x ∈ {a}, s x → s a` | `rw [Set.biUnion_singleton]` | R3 |
| read the field just written | `rw [Function.update_self]` | R4 |
| `if b = b then s else t → s` | `rw [if_pos rfl]` | R5 |
| see the state | infoview | |
