# E171 · Ring addressing with ZMod n: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `rw`, `exact` and `refine`; E072 showed concrete
`ZMod 4`-style literals. **New here:** `ZMod n` for a *variable* `n`, the `[NeZero n]` assumption, the
address `ZMod.val`, the cast fact `(n : ZMod n) = 0`, and proving a function bijective from a two-sided
inverse. Every ring problem of the interconnects topic numbers its nodes this way.

**The model.** A ring of `n` nodes (GPUs on an NVLink or NCCL ring) is the type `ZMod n`: the integers
mod `n`, where `+` and `-` wrap around. On 4 nodes, `3 + 1 = 0` and `0 - 1 = 3`. Node `i` sends to its
downstream neighbour `next i = i + 1` and receives from its upstream neighbour `prev i = i - 1`. A hop
moves a message one node downstream, so `k` hops from `i` reach `i + k`.

- `[NeZero n]` says `n ≠ 0`. Lean defines `ZMod 0` as `ℤ` (an infinite "ring"), so facts that need a
  finite set of nodes `0 … n-1` (addresses below `n`, sums over all nodes) need `[NeZero n]`. In this
  topic every statement about a ring of `n` nodes carries it. Here only `address` uses it.
- `i.val : ℕ` is node `i`'s **address**: its number in `0 … n-1`, as a natural number (to index an
  array, or to compare with `≤`).
- Why not `Fin n`? At the pinned Mathlib, `Fin n` has no `CommRing` instance for a variable `n`, so
  `ring` fails on `i + 1 - 1 = i` there, and casts `ℕ → Fin n` need `open Fin.NatCast`. `ZMod n` is a
  commutative ring for every `n`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw` or `exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : ZMod n → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- "closes" means the tactic leaves no goal.
- `{α β : Type}` are any types and `f : α → β` any function.
- The guide's `fwd2 i = i + 2`, `back2 i = i - 2` and `mirror i = -i` play the role of `next` and `prev`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ZMod n` | the integers mod `n`: the `n` nodes of the ring, with wrap-around `+`, `-`, `*` |
| `inst✝ : NeZero n` | the assumption `n ≠ 0`, written `[NeZero n]` in the statement |
| `i.val` | node `i`'s address, a natural number in `0 … n-1` (`ZMod.val i`) |
| `↑i.val` | that address cast back into `ZMod n` |
| `↑n` | the natural number `n` cast into `ZMod n` (it equals `0` there) |
| `next i`, `prev i` | the downstream node `i + 1` and the upstream node `i - 1` |
| `Function.Bijective f` | `f` is injective and surjective |
| `Function.LeftInverse g f` | `∀ x, g (f x) = x`: `g` undoes `f` |
| `Function.RightInverse g f` | `∀ y, f (g y) = y`: `f` undoes `g` |
| `case refine_1` | the first goal that `refine ⟨?_, ?_⟩` produced |

---

## Part 1 · `address`

Statement: for `[NeZero n]` and `i : ZMod n`, `i.val < n ∧ (i.val : ZMod n) = i`. The address is in range,
and casting it back gives the node. Split the `∧` with `refine ⟨?_, ?_⟩` (TACTIC_STATES, "Structure"), then
one library lemma per goal. Both lemmas carry `[NeZero n]`: for `n = 0` both statements are false.

**R1 · `exact ZMod.val_lt a`** **closes** the goal. The lemma is
`ZMod.val_lt : ∀ {n : ℕ} [NeZero n] (a : ZMod n), a.val < n`. Placeholders: `{n : ℕ} [NeZero n] (a : ZMod n)`.

| Before | After |
|---|---|
| `⊢ a.val < n` | closes |

**R2 · `rw [ZMod.natCast_zmod_val]`** changes the **goal**: the address cast back into `ZMod n` becomes the
node. The lemma is `ZMod.natCast_zmod_val : ∀ {n : ℕ} [NeZero n] (a : ZMod n), (a.val : ZMod n) = a`;
`exact ZMod.natCast_zmod_val a` closes `↑a.val = a` directly. Placeholders: `{n : ℕ} [NeZero n] (a : ZMod n)`.

| Before | After |
|---|---|
| `⊢ P ↑a.val` | `⊢ P a` |

**W4 · an address on a concrete ring** (guide W4). On 4 nodes, node 3's downstream neighbour has address 0.
With concrete numbers, `decide` evaluates the whole statement.

| Before | After `decide` |
|---|---|
| `⊢ (3 + 1).val = 0` | closes |

---

## Part 2 · `next_prev`

Statement: `next (prev i) = i`: one hop upstream, then one downstream, is no move. `ring` cannot see inside
`next` and `prev`, so unfold them first, then it is the ring identity `i - 1 + 1 = i`.

**R3 · `rw [D]`** changes the **goal**: the defined name, applied to its argument, is replaced by its body.
With nested names, `rw` unfolds the one you name, wherever it sits; `rw [D₁, D₂]` does both in one step.
Placeholders: `{n : ℕ} (i : ZMod n)`, with the guide's `fwd2 i = i + 2` and `back2 i = i - 2`.

| Before | After `rw [fwd2]` | After `rw [back2]` |
|---|---|---|
| `⊢ P (fwd2 (back2 i))` | `⊢ P (back2 i + 2)` | `⊢ P (i - 2 + 2)` |

**R4 · `ring`** **closes** an equation that holds in every commutative ring. `ZMod n` is a commutative ring
for every `n`, so wrap-around never gets in the way. Placeholders: `{n : ℕ} (a b : ZMod n)`.

| Before | After |
|---|---|
| `⊢ a + b - b = a` | closes |

**W1 · two hops back, then two forward** (guide W1): R3, then R4.

| Before | After `rw [fwd2, back2]` |
|---|---|
| `⊢ fwd2 (back2 i) = i` | `⊢ i - 2 + 2 = i` |

---

## Part 3 · `prev_next`

Statement: `prev (next i) = i`, the other order. The same two entries: unfold with R3 (now `prev` is
outermost), then R4 on `i + 1 - 1 = i`.

---

## Part 4 · `hops_home`

Statement: `i + (n : ZMod n) = i`. After `n` hops a message is back at the node it started from. The key fact
is that `n` itself is `0` in `ZMod n`.

**R5 · `rw [ZMod.natCast_self]`** changes the **goal**. The lemma is
`ZMod.natCast_self : ∀ (n : ℕ), (n : ZMod n) = 0`; it needs no `[NeZero n]`. Placeholders: `{n : ℕ}`.

| Before | After |
|---|---|
| `⊢ P ↑n` | `⊢ P 0` |

**R6 · `rw [add_zero]`** changes the **goal**. The lemma is `add_zero : a + 0 = a`. Placeholders:
`{n : ℕ} (a : ZMod n)`; it holds in any type with `+` and `0`.

| Before | After |
|---|---|
| `⊢ P (a + 0)` | `⊢ P a` |

**W2 · twice `n` hops** (guide W2): R5 rewrites the `↑n` inside a product; then `ring` finishes `i + 2 * 0 = i`.

| Before | After `rw [ZMod.natCast_self]` |
|---|---|
| `⊢ i + 2 * ↑n = i` | `⊢ i + 2 * 0 = i` |

---

## Part 5 · `next_bijective`

Statement: `Function.Bijective (next : ZMod n → ZMod n)`. Every node is the downstream neighbour of exactly
one node. Instead of proving injective and surjective separately, give the inverse `prev` and its two laws,
which Parts 2 and 3 already proved.

**R7 · `rw [Function.bijective_iff_has_inverse]`** changes the **goal**. The lemma is
`Function.bijective_iff_has_inverse : Bijective f ↔ ∃ g, LeftInverse g f ∧ RightInverse g f`.
Placeholders: `{α β : Type} (f : α → β)`.

| Before | After |
|---|---|
| `⊢ Function.Bijective f` | `⊢ ∃ g, Function.LeftInverse g f ∧ Function.RightInverse g f` |

**R8 · `refine ⟨g, ?_, ?_⟩`** changes the **goal list**: it supplies the witness `g` and splits the `∧`, so
two goals remain. `exact ⟨g, hl, hr⟩` does the same and closes both at once. Placeholders:
`{α β : Type} (f : α → β) (g : β → α)`.

| Before | After |
|---|---|
| `⊢ ∃ g, Function.LeftInverse g f ∧ Function.RightInverse g f` | `⊢ Function.LeftInverse g f`, `⊢ Function.RightInverse g f` |

**R9 · `intro x` on an inverse law** changes the **goal and the context**: `LeftInverse g f` is defined as
`∀ x, g (f x) = x`, and `RightInverse g f` as `∀ y, f (g y) = y`, so `intro` sees the `∀`. It follows that a
theorem of exactly that `∀` shape proves the law as it stands, with no `intro`: `prev_next` is a proof of
`LeftInverse prev next`, and `next_prev` of `RightInverse prev next`. Placeholders:
`{α β : Type} (f : α → β) (g : β → α)`.

| Before | After |
|---|---|
| `⊢ Function.LeftInverse g f` | `x : α ⊢ g (f x) = x` |
| `⊢ Function.RightInverse g f` | `y : β ⊢ f (g y) = y` |

**W3 · the mirror `i ↦ -i` is its own inverse** (guide W3). First `mirror_mirror` by R3 and R4, then R7 and
`exact ⟨mirror, mirror_mirror, mirror_mirror⟩` (R8, R9).

| Before | After `rw [mirror, mirror]` |
|---|---|
| `⊢ mirror (mirror i) = i` | `⊢ - -i = i` |

| Before | After `rw [Function.bijective_iff_has_inverse]` |
|---|---|
| `⊢ Function.Bijective mirror` | `⊢ ∃ g, Function.LeftInverse g mirror ∧ Function.RightInverse g mirror` |

---

## Traps

- `ring` before unfolding fails with "`ring_nf` made no progress": it treats `next (prev i)` as an unknown.
  `rw [next, prev]` first (R3).
- On `Fin n` the same `ring` step fails too, with the same message, even with `[NeZero n]` (no
  commutative-ring structure there at the pin). Node sets of
  ring problems are `ZMod n`, not `Fin n`.
- `ZMod.val_lt` and `ZMod.natCast_zmod_val` need `[NeZero n]` in the context. Without it Lean reports
  "failed to synthesize instance of type class NeZero n"; for `n = 0`, `ZMod 0 = ℤ` and both facts are false.
- The order of the two laws in `⟨prev, _, _⟩` matters: first `LeftInverse prev next` (that is
  `prev (next i) = i`, theorem `prev_next`), then `RightInverse prev next` (`next (prev i) = i`,
  `next_prev`). Swapped, `exact` reports "Application type mismatch".
- A library shortcut exists: `next` is addition of 1, and `(Equiv.addRight 1).bijective` proves
  `next_bijective` too (`Equiv.addRight c` is the bijection `x ↦ x + c`). The inverse route works for any
  function you can invert, so it is the one to learn.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the address is below `n` | `exact ZMod.val_lt i` | R1 |
| the address names the node | `exact ZMod.natCast_zmod_val i` | R2 |
| unfold `next` / `prev` | `rw [next, prev]` | R3 |
| a ring identity in `ZMod n` | `ring` | R4 |
| `(n : ZMod n)` → `0` | `rw [ZMod.natCast_self]` | R5 |
| `a + 0` → `a` | `rw [add_zero]` | R6 |
| bijective → an inverse and its laws | `rw [Function.bijective_iff_has_inverse]` | R7 |
| give the inverse and both laws | `exact ⟨g, hl, hr⟩` | R8 |
| what an inverse law says | `LeftInverse g f = ∀ x, g (f x) = x` | R9 |
| concrete ring facts | `decide` | W4 |
| the ring vocabulary | `next i = i + 1`, `prev i = i - 1` on `ZMod n` with `[NeZero n]` | GOAL |
| see the state | infoview | |
