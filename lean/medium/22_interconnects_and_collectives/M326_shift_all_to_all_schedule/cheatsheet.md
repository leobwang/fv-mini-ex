# M326 · The shift all-to-all schedule delivers every block exactly once: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). `ZMod n` with `[NeZero n]`, the address `a.val`, unfolding
with `rw [D]` and `ring` on `ZMod n`, all from the topic warm-up E171. **New here:** `∃!` ("exactly
one"), the round trip from ℕ into `ZMod n` and back, `Finset.Ico`, and the shift all-to-all itself:

In a mixture-of-experts layer with expert parallelism, the experts are spread over n nodes, and every
node routes some of its tokens to the experts on every other node. So node `i` holds one block for each
node `j`, and an **all-to-all** must move every block `(i, j)` from `i` to `j`. The shift schedule does
it in n − 1 synchronous steps: at step `s`, every node `i` sends its block for `i + s` (mod n). On 4
nodes:

| step `s` | node 0 → | node 1 → | node 2 → | node 3 → |
|---|---|---|---|---|
| 1 | 1 | 2 | 3 | 0 |
| 2 | 2 | 3 | 0 | 1 |
| 3 | 3 | 0 | 1 | 2 |

Each row is a permutation of the nodes, so every node receives exactly one block per step (no
*incast*, where several senders hit one receiver at once). No entry equals its own column's node (no
self-send). And each off-diagonal pair `(i, j)` appears in exactly one row. Those are the three
theorems, for every n.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`), or the goal itself when it is `P : Prop`. The step
  changes only the part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[NeZero n]`
  is a requirement (a *type class*); `[NeZero n]` says `n ≠ 0`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ZMod n` | the integers mod n, here the n nodes. `+` and `-` wrap around: on 4 nodes, `3 + 2 = 1` |
| `dest s i` | the node that receives node `i`'s block at step `s`, namely `i + s` |
| `↑s` | the step number `s : ℕ` cast into `ZMod n`, that is `s mod n` |
| `a.val`, `ZMod.val a` | the address of node `a`: the natural number in 0 … n − 1 that names it |
| `(↑a).val` | the address of the cast of `a : ℕ`, that is `a % n`; it is `a` when `a < n` (R5) |
| `Finset.Ico 1 n` | the step numbers `1, 2, …, n − 1` (`a ≤ x < b` for `Ico a b`) |
| `∃! x, P x` | there is exactly one `x` with `P x` |
| `(fun x => f x = b) w` | the property `f x = b` applied to the point `w`, not yet substituted (R9) |
| `a ≠ b` | `a = b → False` (R2) |
| `case refine_1` | the first goal that `refine` left |

---

## Part 1 · `no_self_send`

Statement: for every node `i` and every step `s` with `1 ≤ s < n`, `dest s i ≠ i`. A step never sends a
block back to its own node. Unfolded, `i + ↑s = i` says `↑s = 0`, which in `ZMod n` only means that n
divides s. Taking the address of both sides turns it into a statement about natural numbers.

**R1 · `rw [Finset.mem_Ico] at h`, `rw [Finset.mem_Ico]`** changes the **context** (with `at h`) or
the **goal** (without). The lemma is `Finset.mem_Ico : x ∈ Finset.Ico a b ↔ a ≤ x ∧ x < b`. In the
context form, `h.1 : a ≤ x` and `h.2 : x < b` are then the two halves; in the goal form, the membership
to prove becomes the two bounds. Placeholders: `(a b x : ℕ) (h : x ∈ Finset.Ico a b)`.

| Before | After |
|---|---|
| `h : x ∈ Finset.Ico a b ⊢ P` | `h : a ≤ x ∧ x < b ⊢ P` |
| `⊢ x ∈ Finset.Ico a b` | `⊢ a ≤ x ∧ x < b` |

**R2 · `intro h` on `a ≠ b`** changes the **goal and the context**. `a ≠ b` means `a = b → False`, so
`intro` takes the equation as a hypothesis and leaves `False` to prove. Placeholders:
`{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `⊢ a ≠ b` | `h : a = b ⊢ False` |

**R3 · `rw [D]`, `rw [D] at h`** changes the **goal** (or `h`): a defined name, applied to its arguments,
becomes its body. In the guide `D` is `mirrorAt c i := c - i`; in the exercise it is `dest`.
Placeholders: `{n : ℕ} (c i : ZMod n)`.

| Before | After |
|---|---|
| `h : P (c - i) ⊢ P (mirrorAt c i)` | `h : P (c - i) ⊢ P (c - i)` |

**R4 · `rw [add_eq_left] at h`** changes the **context**. The lemma is `add_eq_left : a + b = a ↔ b = 0`: it
cancels the `a`. Placeholders: `{n : ℕ} (a b : ZMod n)`; any type with a cancellative `+` qualifies.

| Before | After |
|---|---|
| `h : a + b = a ⊢ P` | `h : b = 0 ⊢ P` |

**R5 · `have hv := ZMod.val_natCast_of_lt h`, `rw [ZMod.val_natCast_of_lt h]`** changes the
**context** (as a fact, with `have`) or the **goal** (as a rewrite). The lemma is
`ZMod.val_natCast_of_lt : a < n → (↑a : ZMod n).val = a`: a number below n comes back unchanged from the
trip into `ZMod n`. The rewrite replaces `(↑a).val` by `a`; if that leaves `a = a`, `rw` closes the goal.
Placeholders: `{n : ℕ} (a : ℕ) (h : a < n)`. With `h : 1 ≤ s ∧ s < n` from R1, pass `h.2`.

| Before | After |
|---|---|
| `h : a < n ⊢ P` | `h : a < n, hv : (↑a).val = a ⊢ P` |
| `⊢ P (↑a).val` | `⊢ P a` |

**R6 · `rw [ZMod.val_zero]`** changes the **goal** (or a hypothesis with `at`): the address of node `0` is
`0`. The lemma is `ZMod.val_zero : ZMod.val 0 = 0`. Placeholders: `{n : ℕ}`.

| Before | After |
|---|---|
| `h : P 0 ⊢ P (ZMod.val 0)` | `h : P 0 ⊢ P 0` |

**R7 · `omega`** **closes** a goal of linear arithmetic over `ℕ` or `ℤ`, using the hypotheses. It reads
`∧`, `≠`, `≤` and `<`, and it treats any other term, such as `(j - i).val`, as an unknown number. A goal
`False` is closed when the hypotheses contradict each other. Placeholders: `(a n : ℕ)`.

| Before | After |
|---|---|
| `h : 1 ≤ a ∧ a < n, h0 : 0 = a ⊢ False` | `∅` |

---

## Part 2 · `no_incast`

Statement: for every step `s` and node `j`, `∃! i, dest s i = j`. Exactly one node sends to `j` at step
`s`. The candidate is `j - s`: show that it sends to `j`, and that every node that sends to `j` is it.

**R8 · `refine ⟨w, ?_, ?_⟩` on `∃!`** changes the **goal list**. `∃! x, P x` is
`∃ x, P x ∧ ∀ y, P y → y = x`, so the anonymous constructor takes the witness `w` and leaves two goals:
`w` has the property, and anything with the property is `w`. Lean prints the property as a function
applied to a point. Placeholders: `{α β : Type} (f : α → β) (b : β) (w : α)`.

| Before | After |
|---|---|
| `⊢ ∃! x, f x = b` | `⊢ (fun x => f x = b) w`, `⊢ ∀ (y : α), (fun x => f x = b) y → y = w` |

When the property is an `∧`, write `⟨w, ⟨?_, ?_⟩, ?_⟩` to split it at once. The two halves then come out
substituted, and the last goal is unreduced as before. Placeholders: `{α : Type} (P Q : α → Prop) (w : α)`.

| Before | After `refine ⟨w, ⟨?_, ?_⟩, ?_⟩` |
|---|---|
| `⊢ ∃! x, P x ∧ Q x` | `⊢ P w`, `⊢ Q w`, `⊢ ∀ (y : α), (fun x => P x ∧ Q x) y → y = w` |

**R9 · `beta_reduce`** changes the **goal**: it substitutes the point into the function. `rw` cannot look
inside `(fun x => …) w`, so `rw [D]` there fails with "Failed to rewrite using equation theorems for
`D`". Run `beta_reduce` first. (`exact` does not mind the unreduced form.) Placeholders: as R8.

| Before | After |
|---|---|
| `⊢ (fun x => f x = b) w` | `⊢ f w = b` |

**R10 · `intro y h`** changes the **goal and the context**. On the uniqueness goal it introduces the
other point and its property, and it substitutes the point for you, so `h` comes out reduced.
Placeholders: as R8.

| Before | After |
|---|---|
| `⊢ ∀ (y : α), (fun x => f x = b) y → y = w` | `h : f y = b ⊢ y = w` |

Then `rw [← h]` (TACTIC_STATES, "Rewriting") replaces `b` in the goal by `f y`, and R3 with `ring` closes
it.

**W1: exactly one block count fills a 10-slot buffer.** `fill m := 3 * m + 1` counts one header slot
plus `m` blocks of 3 slots, and the only `m` with `fill m = 10` is `3`. R8, then R9 and R3 in the first
goal (`rw` closes `3 * 3 + 1 = 10` itself, since it tries `rfl`); R10, R3 at `h` and R7 in the second:

```lean-goal
⊢ (fun m => fill m = 10) 3
⊢ fill 3 = 10
```

```lean-goal
⊢ ∀ (y : ℕ), (fun m => fill m = 10) y → y = 3
⊢ m = 3
```

From the second line of the second block on, the context has `h : fill m = 10` (R10), and after
`rw [fill] at h` it is `h : 3 * m + 1 = 10`, which `omega` uses. In `ZMod n` there is no `omega`: the
exercise's uniqueness goal needs the `rw [← h]` route above instead.

---

## Part 3 · `delivers_once`

Statement: for nodes `i ≠ j`, `∃! s, s ∈ Finset.Ico 1 n ∧ dest s i = j`. Exactly one step carries `i`'s
block for `j`. The step is the distance `j - i`, a node of `ZMod n`, turned into a natural number by its
address `(j - i).val`. Three things to show: the address is in `1 … n − 1` (it is not 0 because
`i ≠ j`), step `(j - i).val` lands on `j`, and any step `t < n` that lands on `j` is that address (R5,
as in Part 1).

**R11 · `rintro y ⟨h1, h2⟩`** changes the **goal and the context**. It is `intro` with a pattern:
`⟨h1, h2⟩` takes the `∧` apart while it introduces it, after substituting the point. Placeholders:
`{α : Type} (P Q G : α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (y : α), (fun x => P x ∧ Q x) y → G y` | `h1 : P y, h2 : Q y ⊢ G y` |

**R12 · `have h := ZMod.val_lt a`** changes the **context**. The lemma is
`ZMod.val_lt : ∀ [NeZero n] (a : ZMod n), a.val < n`: every address is below `n`. Placeholders:
`{n : ℕ} [NeZero n] (a : ZMod n)`.

| Before | After |
|---|---|
| `⊢ P` | `h : a.val < n ⊢ P` |

**R13 · `rw [ZMod.natCast_zmod_val]`** changes the **goal**: a node's address cast back into `ZMod n` is
the node. The lemma is `ZMod.natCast_zmod_val : ∀ [NeZero n] (a : ZMod n), ↑a.val = a`. Placeholders:
`{n : ℕ} [NeZero n] (a : ZMod n)`.

| Before | After |
|---|---|
| `h : P a ⊢ P ↑a.val` | `h : P a ⊢ P a` |

**R14 · `rw [ne_eq]`, then `rw [ZMod.val_eq_zero]`** changes the **goal**. `ne_eq` writes `a ≠ b` as
`¬a = b`, which `rw` can see into. `ZMod.val_eq_zero : a.val = 0 ↔ a = 0`: only node `0` has address `0`.
Placeholders: `{n : ℕ} (a : ZMod n)`.

| Before | After `rw [ne_eq]` | After `rw [ZMod.val_eq_zero]` |
|---|---|---|
| `⊢ a.val ≠ 0` | `⊢ ¬a.val = 0` | `⊢ ¬a = 0` |

**R15 · `rw [sub_eq_zero]`** changes the **goal**. The lemma is `sub_eq_zero : a - b = 0 ↔ a = b`.
Placeholders: `{n : ℕ} (a b : ZMod n)`; any additive group qualifies.

| Before | After |
|---|---|
| `h : P (a = b) ⊢ P (a - b = 0)` | `h : P (a = b) ⊢ P (a = b)` |

**R16 · `h.symm`** (`Ne.symm`) turns `h : a ≠ b` into a proof of `b ≠ a`, which is also `¬b = a`. Use it
with `exact` when the goal has the two sides the other way round. Placeholders: `{α : Type} (a b : α)`.

| Before | After `exact h.symm` |
|---|---|
| `h : a ≠ b ⊢ ¬b = a` | `∅` |

**R17 · `rw [add_sub_cancel_left]`** changes the **goal**. The lemma is
`add_sub_cancel_left : a + b - a = b`. Placeholders: `{n : ℕ} (a b : ZMod n)`; any commutative additive
group qualifies.

| Before | After |
|---|---|
| `h : P b ⊢ P (a + b - a)` | `h : P b ⊢ P b` |

**W2: two hop counts below `n` with the same cast are equal.** From `ha : a < n`, `hb : b < n` and
`h : ↑a = ↑b`: R5 backwards (`rw [← ZMod.val_natCast_of_lt ha]`) turns `a` into `(↑a).val`, the same for
`b`, and then `rw [h]` makes both sides equal:

```lean-goal
⊢ a = b
⊢ (↑a).val = b
⊢ (↑a).val = (↑b).val
```

---

## Traps

- The hole is the `sorry` after `-- END SPEC`, and `:=` is already written. Replace `sorry` with `by` and
  indented tactics. Without `by`, `intro h` gives "Unknown identifier `intro`".
- After `refine ⟨w, ?_, ?_⟩` on `∃!`, the first goal is `(fun x => …) w`, and `rw [dest]` fails on it
  with "Failed to rewrite using equation theorems". Run `beta_reduce` first (R9). With the `⟨w, ⟨?_, ?_⟩, ?_⟩`
  form the halves come out reduced.
- `↑s = 0` in `ZMod n` does not mean `s = 0`: it means n divides s (`↑4 = 0` in `ZMod 4`). You need
  `s < n` and R5 to get `s = 0`. The same goes for two steps with equal casts.
- `ZMod.val_lt` and `ZMod.natCast_zmod_val` need `[NeZero n]`. For `n = 0`, `ZMod 0` is `ℤ` and an address
  is not below `n`.
- `rw` does not see through `≠`: `rw [ZMod.val_eq_zero]` on `a.val ≠ 0` works only after `rw [ne_eq]`
  (R14).
- `i ≠ j` and `j ≠ i` are different statements. The distance `j - i = 0` gives `j = i`, so use `hij.symm`
  (R16).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `s ∈ Finset.Ico 1 n` → `1 ≤ s ∧ s < n` | `rw [Finset.mem_Ico] at hs`; in the goal `rw [Finset.mem_Ico]` | R1 |
| prove `a ≠ b` | `intro h` (goal `False`) | R2 |
| unfold `dest` | `rw [dest]`, `rw [dest] at h` | R3 |
| `a + b = a` → `b = 0` | `rw [add_eq_left] at h` | R4 |
| a number below n survives the cast | `have hv := ZMod.val_natCast_of_lt h`; in the goal `rw [ZMod.val_natCast_of_lt h]` | R5 |
| address of `0` | `rw [ZMod.val_zero]` | R6 |
| finish with ℕ arithmetic | `omega` | R7 |
| prove `∃! x, P x` | `refine ⟨w, ?_, ?_⟩` (`⟨w, ⟨?_, ?_⟩, ?_⟩` for `P = A ∧ B`) | R8 |
| `(fun x => …) w` → substituted | `beta_reduce` | R9 |
| the uniqueness goal | `intro y h`, or `rintro y ⟨h1, h2⟩` for an `∧` | R10, R11 |
| an address is below n | `ZMod.val_lt a` | R12 |
| `↑a.val` → `a` | `rw [ZMod.natCast_zmod_val]` | R13 |
| `a.val ≠ 0` → `¬a = 0` | `rw [ne_eq, ZMod.val_eq_zero]` | R14 |
| `a - b = 0` → `a = b` | `rw [sub_eq_zero]` | R15 |
| flip `a ≠ b` | `h.symm` | R16 |
| `a + b - a` → `b` | `rw [add_sub_cancel_left]` | R17 |
| identities in `ZMod n` | `ring` | TACTIC_STATES |
| see the state | infoview | |
