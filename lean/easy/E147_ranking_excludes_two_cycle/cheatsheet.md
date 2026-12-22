# E147 · A serialization order rules out 2-cycles: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `exact`, `have`, structures and `∧`/`∨`/`∃`.
**New here:** the schedule model that the databases topic uses for transactions:

- **A transaction** is a group of reads and writes that should behave as if it ran alone. `T` is the
  type of transactions and `X` the type of data items.
- **A schedule** is the list of operations in the order they ran, with operations of different
  transactions interleaved. The head of the list runs first.
- **A conflict** is a pair of operations whose order matters: different transactions, same item, at
  least one write. Two reads never conflict.
- **The precedence graph** has the transactions as nodes. An edge `Ti → Tj` records that some operation
  of `Ti` ran before a conflicting operation of `Tj`, so `Ti` must come before `Tj` in any equivalent
  serial schedule (one that runs whole transactions, one after another).
- **A serialization order** is a `rank : T → ℕ` that increases along every edge. A schedule is
  *conflict-serializable* when an injective one exists (no two transactions share a rank). For finitely
  many transactions this is equivalent to the textbook definition "conflict-equivalent to a serial
  schedule"; the serial schedule runs the transactions by increasing rank.

Example with a 2-cycle: `T1` reads `x`, `T2` writes `x`, `T2` writes `y`, `T1` reads `y`. The conflict on `x`
gives `T1 → T2`, and the one on `y` gives `T2 → T1`. The second theorem says that no `rank` works for this
schedule.

## How to read an entry

Each entry is one tactic, or one lemma used with `exact`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `G` alone is any goal (`G : Prop`), used when a step changes only the context.
- The guide's `InOrder a b c d` is a defined name for `a ≤ b ∧ b ≤ c ∧ c ≤ d`. It plays the role of
  a definition whose body is a three-part `∧`, such as `Conflict`.
- The guide's `Shrinks size R` is a defined name for `∀ x y, R x y → size y < size x`. It plays the role
  of a definition whose body is a `∀`, such as `SerializableBy`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Op T X` | one read or write by a transaction in `T` on an item in `X` |
| `a.txn`, `a.item`, `a.isWrite` | the transaction, the item, and `true` for a write or `false` for a read |
| `a.isWrite = true ∨ b.isWrite = true` | at least one is a write; Lean prints the Boolean `a.isWrite`, used as a proposition, this way |
| `Conflict a b` | different transactions, same item, at least one write |
| `Edge s Ti Tj` | the precedence graph of schedule `s` has an edge `Ti → Tj` |
| `SerializableBy rank s` | `∀ Ti Tj, Edge s Ti Tj → rank Ti < rank Tj` |
| `x ≠ y` | `x = y → False` |
| `¬∃ Ti Tj, A ∧ B` | no `Ti` and `Tj` satisfy both `A` and `B` |

---

## Part 1 · `conflict_symm`

Statement: if `Conflict a b`, then `Conflict b a`. Each of the three parts of a conflict stays true when `a`
and `b` trade places.

### Opening and splitting a definition

**R1 · `obtain ⟨h₁, h₂, h₃⟩ := h`** changes the **context**: `h` is replaced by its three parts. `h` is
stated with a defined name, and `obtain` looks through the name to the `∧` in its body. Placeholders:
`(a b c d : ℕ) (G : Prop) (h : InOrder a b c d)`.

| Before | After |
|---|---|
| `h : InOrder a b c d ⊢ G` | `h₁ : a ≤ b, h₂ : b ≤ c, h₃ : c ≤ d ⊢ G` |

**R2 · `refine ⟨?_, ?_, ?_⟩`** changes the **goal list**: one goal becomes three, one per part. It looks
through the defined name in the goal too. Placeholders: `(a b c d : ℕ)`.

| Before | After |
|---|---|
| `⊢ InOrder a b c d` | `⊢ a ≤ b`, `⊢ b ≤ c`, `⊢ c ≤ d` |

### Turning a fact around

`h.symm` is short for a lemma chosen by the shape of `h`: `Ne.symm h`, `Eq.symm h` or `Or.symm h`.

**R3 · `exact h.symm`, with `h : x ≠ y`** **closes** the goal. The lemma is `Ne.symm : x ≠ y → y ≠ x`.
Placeholders: `{α : Type} (x y : α)`.

| Goal | Closed by |
|---|---|
| `h : x ≠ y ⊢ y ≠ x` | `exact h.symm` |

**R4 · `exact h.symm`, with `h : x = y`** **closes** the goal. The lemma is `Eq.symm : x = y → y = x`.
Placeholders: `{α : Type} (x y : α)`.

| Goal | Closed by |
|---|---|
| `h : x = y ⊢ y = x` | `exact h.symm` |

**R5 · `exact h.symm`, with `h : p ∨ q`** **closes** the goal. The lemma is `Or.symm : p ∨ q → q ∨ p`.
Placeholders: `(p q : Prop)`.

| Goal | Closed by |
|---|---|
| `h : p ∨ q ⊢ q ∨ p` | `exact h.symm` |

---

## Part 2 · `no_two_cycle`

Statement: if `SerializableBy rank s`, then no transactions `Ti`, `Tj` have both `Edge s Ti Tj` and
`Edge s Tj Ti`. The two edges would force `rank Ti < rank Tj` and `rank Tj < rank Ti`.

**R6 · `rintro ⟨x, y, hp, hq⟩`** changes the **goal and the context**. `¬ A` means `A → False`, so the step
assumes `A` and leaves the goal `False`. The pattern takes the `∃` and the `∧` apart at once: first the
two witnesses, then the two facts. Placeholders: `{α : Type} (P Q : α → α → Prop)`.

| Before | After |
|---|---|
| `⊢ ¬∃ x y, P x y ∧ Q x y` | `x y : α, hp : P x y, hq : Q x y ⊢ False` |

**R7 · `have h₁ := h x y hxy`** changes the **context**: it adds the conclusion of `h` for the given
arguments. The body of `Shrinks` is a `∀`, so `h` is used like a function: first `x` and `y`, then the proof
`hxy`. Placeholders: `{α : Type} (size : α → ℕ) (R : α → α → Prop) (x y : α) (G : Prop)`.

| Before | After |
|---|---|
| `h : Shrinks size R, hxy : R x y ⊢ G` | `h : Shrinks size R, hxy : R x y, h₁ : size y < size x ⊢ G` |

**R8 · `omega`** **closes** the goal `False` when linear facts over `ℕ` or `ℤ` in the context contradict each
other. Anything that is not linear arithmetic, such as `f x`, is one unknown number to it. Placeholders:
`{α : Type} (f : α → ℕ) (x y : α)`.

| Goal | Closed by |
|---|---|
| `h₁ : f x + 2 ≤ f y, h₂ : f y ≤ f x + 1 ⊢ False` | `omega` |

**W1 · when every step shrinks the size, no step starts at size 0** (guide W1): R6, then R7. R8 closes the
last state.

| Before | After R6 | After R7 |
|---|---|---|
| `⊢ ¬∃ x y, R x y ∧ size x = 0` | `x y : α, hxy : R x y, h0 : size x = 0 ⊢ False` | `h0 : size x = 0, h₁ : size y < size x ⊢ False` |

---

## Traps

- `exact h` does not prove `Conflict b a`: "Type mismatch". `Conflict a b` and `Conflict b a` are different
  propositions until you prove `conflict_symm`.
- `h.symm` on the whole conflict fails too. Lean sees an `∧` and uses `And.symm`, which swaps the two sides
  of the `∧`, not `a` and `b`. Open `h` first (R1).
- `have h₁ := h hij` fails with "Application type mismatch": `SerializableBy` takes the two transactions as
  explicit arguments. Write `h Ti Tj hij`, or `h _ _ hij` to let Lean fill them in.
- The arguments follow the direction of the edge. `h Ti Tj hji` is a type mismatch, because
  `hji : Edge s Tj Ti`.
- `omega` does not use `h` or the edges by itself. Right after R6 it reports "No usable constraints
  found": the rank inequalities must be in the context first (R7).
- Do not split the schedule `s` into cases. The proof needs only the edges, not how `Edge` is computed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| hypothesis with a three-part body → its parts | `obtain ⟨h₁, h₂, h₃⟩ := h` | R1 |
| goal with a three-part body → three goals | `refine ⟨?_, ?_, ?_⟩` | R2 |
| turn `x ≠ y`, `x = y` or `p ∨ q` around | `h.symm` | R3, R4, R5 |
| refute `∃ x y, P x y ∧ Q x y` | `rintro ⟨x, y, hp, hq⟩` | R6 |
| use a `∀ x y, _ → _` on given arguments | `have h₁ := h x y hxy` | R7 |
| contradictory inequalities over `ℕ` | `omega` | R8 |
| see the state | infoview | |
