# M233 · Multi-hop forwarding with NetKAT star: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and E141 for the NetKAT policies without `star`.
**New here:** a union over all numbers (`⋃ n, …`), applying a function `n` times (`f^[n]`), and proving that a
network never leaves a set of good packets.

**The model.** `star p` is defined by repetition. Start from the set `{pk}`; one *run* of `p` replaces a set
`S` by everything `p` outputs on its members, `⋃ x ∈ S, sem p x`. After `n` runs the set is
`(fun S => ⋃ x ∈ S, sem p x)^[n] {pk}`, and `star p` outputs the union of these sets over `n = 0, 1, 2, …`.
Run 0 changes nothing, so `pk` itself is always in the output. Packets are never lost by accident here: a
packet disappears only when no policy branch accepts it.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (for example `P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α β : Type}` are any types. `[DecidableEq α]` means that a program
  can decide equality on `α`; `ℕ` and `Fin 2` have it, and the exercise assumes it for the field names `F`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `pk f` | the value of header field `f` in packet `pk` (a packet is a function `F → ℕ`) |
| `sw`, `vlan` | the two field names, `0` and `1` in `Fin 2 = {0, 1}` |
| `s ⊆ t` | every member of `s` is in `t`; by definition `∀ y, y ∈ s → y ∈ t` |
| `⋃ i, s i` | the union of the sets `s 0`, `s 1`, `s 2`, … |
| `⋃ x ∈ s, u x` | the union of the sets `u x`, one for each member `x` of `s` |
| `f^[n] a` | `f` applied `n` times to `a` |
| `(fun S => ⋃ x ∈ S, sem p x)^[n] {pk}` | the packets that `n` runs of `p` can output from `pk`. The `S` after `fun` is that function's own variable |
| `{x \| A x}` | the set of all `x` with property `A` |
| `Function.update g a b` | the function `g` with its value at `a` replaced by `b`; here, packet `g` after writing `b` into field `a` |
| `Function.update g a b c` | that new packet read at field `c` |

---

## Part 1 · `star_induct`

Statement: if `pk ∈ S`, and `p` run on any packet of `S` only outputs packets of `S`, then
`sem (.star p) pk ⊆ S`. In words: what one run cannot leave, any number of runs cannot leave.

**R1 · `simp only [D]`** changes the **goal**. `D` is a function defined by cases; applied to a known
constructor, it is replaced by the body of that case. Placeholders: `(p : Prog) (k n : ℕ)`, and `D` is the
guide's `ends : Prog → ℕ → Set ℕ`, the possible final values of a counter program: `add k` ends at `{n + k}`,
and `both p q` at `ends p n ∪ ends q n`. `ends p` stays, because `p` is a variable; so does `sem p` in the
exercise.

| Before | After |
|---|---|
| `⊢ P (ends ((Prog.add k).both p) n)` | `⊢ P ({n + k} ∪ ends p n)` |

**R2 · `apply Set.iUnion_subset`** changes the **goal**. The lemma is `(∀ i, s i ⊆ t) → ⋃ i, s i ⊆ t`: a union is
inside `t` when each of its sets is. Then `intro n` picks one of them. Placeholders:
`{α : Type} (s : ℕ → Set α) (t : Set α)`.

| Before | After |
|---|---|
| `⊢ ⋃ i, s i ⊆ t` | `⊢ ∀ (i : ℕ), s i ⊆ t` |

**R3 · `induction n with`** changes the **goal list and the context**: one goal for `0`, and one for `n + 1` with
the induction hypothesis `ih` for `n`. Write one line `| zero => …` and one `| succ n ih => …`, with the proofs
indented below. Placeholders: `(P : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ P n` | `⊢ P 0`, `n : ℕ, ih : P n ⊢ P (n + 1)` |

**R4 · `rw [Function.iterate_zero_apply]`** changes the **goal**: applying `f` zero times does nothing.
Placeholders: `{α : Type} (f : α → α) (a : α)`. In the exercise `f` works on sets, so `α` is `Set (Packet F)`
and `a` is `{pk}`.

| Before | After |
|---|---|
| `⊢ P (f^[0] a)` | `⊢ P a` |

**R5 · `rw [Set.singleton_subset_iff]`** changes the **goal**: a one-element set is inside `t` when its element is
in `t`. Placeholders: `{α : Type} (a : α) (t : Set α)`.

| Before | After |
|---|---|
| `⊢ {a} ⊆ t` | `⊢ a ∈ t` |

**R6 · `rw [Function.iterate_succ_apply']`** changes the **goal**: of `n + 1` applications, the **last** one is
written outside the other `n`. Placeholders: `{α : Type} (f : α → α) (n : ℕ) (a : α)`. When `f` is a `fun`, as in
the exercise, `rw` also puts the argument in, so you see the body of the `fun` and not `f (…)`.

| Before | After |
|---|---|
| `⊢ P (f^[n + 1] a)` | `⊢ P (f (f^[n] a))` |

**R7 · `apply Set.iUnion₂_subset`** changes the **goal**. It is R2 for a union over the **members** of a set. Type
the subscript as `\2`. Then `intro x hx` names one member and the proof that it is one. Placeholders:
`{α β : Type} (s : Set α) (u : α → Set β) (t : Set β)`.

| Before | After |
|---|---|
| `⊢ ⋃ x ∈ s, u x ⊆ t` | `⊢ ∀ i ∈ s, u i ⊆ t` |

**R8 · `hst hx`** proves a membership; below, `have` adds it to the **context**. A proof `hst : s ⊆ t` can be
applied like a function to `hx : a ∈ s`. The result can go straight into another call: `h a (hst hx)`.
Placeholders: `{α : Type} (s t : Set α) (a : α)`, and any goal `Q a`.

| Before | After `have ht : a ∈ t := hst hx` |
|---|---|
| `hst : s ⊆ t, hx : a ∈ s ⊢ Q a` | `hst : s ⊆ t, hx : a ∈ s, ht : a ∈ t ⊢ Q a` |

### Worked combination

**W1: `n` applications never leave `S`** (`walk_mem`, for a function `f` on points instead of a policy). With
`hS : ∀ x ∈ S, f x ∈ S`, R3 and then R4 leave `a ∈ S`
in the first goal, and R3 and then R6 leave `f (f^[n] a) ∈ S` in the second. The second is closed by `hS (f^[n] a) ih`: `ih` says that the point before the last step is in `S`. For a policy
the state before the last run is a whole set, so you need R7 to pick a packet from it first.

---

## Part 2 · `reach`

Statement: if `pk sw = 0`, then `pk` with `sw` set to `2` is in `sem (.star hop) pk`. One number of runs is enough,
and you choose it. Start with `sem` and R9 in one call, `simp only [sem, Set.mem_iUnion]`.

**R9 · `simp only [Set.mem_iUnion]`** changes the **goal**: being in a union means being in one of its sets.
Placeholders: `{α : Type} (s : ℕ → Set α) (a : α)`.

| Before | After |
|---|---|
| `⊢ a ∈ ⋃ i, s i` | `⊢ ∃ i, a ∈ s i` |

**R10 · `refine ⟨3, ?_⟩`** changes the **goal**: you give the number, and what must hold for it is left.
Placeholders: `(Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ i, Q i` | `⊢ Q 3` |

**R11 · `simp [D] at hy`** changes the **context**. For a set built from `if`, `∪` and `{…}`, `simp` turns
membership into `=`, `∧` and `∨`. Placeholders: `(n y : ℕ)`, any goal `G`, and `D` is the guide's
`move n`, the values one move leads to: from 4 to 7, from 7 to 9, from nowhere else. In a goal, write
`simp [D, h]` and add the fact `h` that decides the `if`s (W2).

| Before | After |
|---|---|
| `hy : y ∈ move n ⊢ G` | `hy : n = 4 ∧ y = n + 3 ∨ n = 7 ∧ y = n + 2 ⊢ G` |

### Worked combination

**W2: two moves from 4.** With `h : m = 4`, R9 and then R10 with `2`:

```lean-goal
⊢ m + 5 ∈ ⋃ n, (fun T => ⋃ x ∈ T, move x)^[n] {m}
⊢ ∃ i, m + 5 ∈ (fun T => ⋃ x ∈ T, move x)^[i] {m}
⊢ m + 5 ∈ (fun T => ⋃ x ∈ T, move x)^[2] {m}
```

`simp [move, h]` closes the last one. It carries out both moves: 4 → 7 → 9.

---

## Part 3 · `isolation`

Statement: if `pk sw ≤ 2`, every packet `x` in `sem (.star hop) pk` has `x vlan = pk vlan` and `x sw ≤ 2`. No
induction on `n` here: `star_induct` did it. Its `S` is the set of all packets that satisfy the claim, and what
is left is to look at one hop.

**R12 · `have hsub : T ⊆ {x | A x} := …`** changes the **context**. `T ⊆ {x | A x}` and `∀ x ∈ T, A x` are the same
statement by definition, so `exact hsub` closes the second. Placeholders:
`{α : Type} (T : Set α) (A : α → Prop)`. In the exercise write `:= by` and prove it with `star_induct`.

| Before | After |
|---|---|
| `⊢ ∀ x ∈ T, A x` | `hsub : T ⊆ {x \| A x} ⊢ ∀ x ∈ T, A x` |

**R13 · `refine ⟨?_, ?_⟩`** changes the **goal list**: membership in `{x | A x ∧ B x}` is a pair of proofs.
`constructor` does the same. With both proofs at hand write `exact ⟨ha, hb⟩`; a part such as `f a = f a` is
proved by `rfl`. Placeholders: `{α : Type} (A B : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ a ∈ {x \| A x ∧ B x}` | `⊢ A a`, `⊢ B a` |

**R14 · `rintro x ⟨hA, hB⟩ y hy`** changes the **goal and the context**. It takes an `x` and splits the proof that
it is in the set into its two parts. The `⊆` that remains is itself a `∀`, so `y hy` takes one element of the left
side. Placeholders: `{α : Type} (A B : α → Prop) (u : α → Set α) (t : Set α)`.

| Before | After |
|---|---|
| `⊢ ∀ x ∈ {x \| A x ∧ B x}, u x ⊆ t` | `x : α, hA : A x, hB : B x, y : α, hy : y ∈ u x ⊢ y ∈ t` |

**R15 · `rcases hy with ⟨hc, rfl⟩ | ⟨hd, rfl⟩`** changes the **goal list and the context**: one goal per side of
the `∨`. Writing `rfl` where the equation stands replaces one variable by the other side everywhere.
Placeholders: `{α : Type} (C D : Prop) (a b y : α)`. In the guide `a` and `b` are variables too, so Lean keeps
the name `y`. In the exercise the right side is `Function.update …`, so `y` disappears and that packet takes
its place, as in W4.

| Before | After |
|---|---|
| `hy : C ∧ y = a ∨ D ∧ y = b ⊢ P y` | `hc : C ⊢ P y`, `hd : D ⊢ P y` |

**R16 · `rw [Function.update_of_ne hc]`** changes the **goal**: reading a place that was **not** written gives the
old value. `hc : c ≠ a` has the place read first and the place written second. For concrete places write
`rw [Function.update_of_ne (by decide)]`. Placeholders:
`{α β : Type} [DecidableEq α] (g : α → β) (a c : α) (b : β)`.

| Before | After |
|---|---|
| `⊢ P (Function.update g a b c)` | `⊢ P (g c)` |

**R17 · `rw [Function.update_self]`** changes the **goal**: reading the place just written gives the value
written. Placeholders: `{α β : Type} [DecidableEq α] (g : α → β) (a : α) (b : β)`.

| Before | After |
|---|---|
| `⊢ P (Function.update g a b a)` | `⊢ P b` |

### Worked combinations

**W3: use a "never leaves `S`" lemma.** Adding 2 again and again, starting from 4, gives only even numbers that
are at least 4. The goal already has the form `… ∈ S`, so `apply walk_mem` (W1) reads `S` off it and leaves

```lean-goal
⊢ 4 ∈ {k | 4 ≤ k ∧ k % 2 = 0}
⊢ ∀ x ∈ {k | 4 ≤ k ∧ k % 2 = 0}, x + 2 ∈ {k | 4 ≤ k ∧ k % 2 = 0}
```

The first is `⟨le_rfl, rfl⟩` (R13). The second starts with `rintro k ⟨h4, h2⟩` (R14).

**W4: one place overwritten.** After R15 and `all_goals constructor`, each case has one goal for place 1 and one for
place 0. The first case wrote place 0. Reading place 1 gives back the old value (R16 with `(by decide)`):

```lean-goal
⊢ Function.update g 0 6 1 = 8
⊢ g 1 = 8
```

Reading place 0 gives the value written (R17). `rw` then closes `6 ≤ 6` by itself:

```lean-goal
⊢ Function.update g 0 6 0 ≤ 6
```

The second case wrote place 1, so the two entries change roles. There R16 leaves `g 0 ≤ 6`, which `omega` proves
from `h5 : g 0 = 5`.

---

## Traps

- **`Function.iterate_succ_apply` without the prime** splits off the first run. The goal becomes
  `(fun S => …)^[n] (⋃ x ∈ {pk}, sem p x) ⊆ S`. Now `ih`, which is about `{pk}`, no longer fits, and
  `apply Set.iUnion₂_subset` fails with "could not unify the conclusion".
- **`Set.iUnion_subset` in place of `Set.iUnion₂_subset`** (R7) gives no error, but `intro x hx` then names a
  *packet* `hx`, not a proof. If the context shows `x hx : Packet F`, add the `₂`.
- **`hS x hx`** fails with "Application type mismatch": `hx` says that `x` is an output of `n` runs, and `hS` wants
  `x ∈ S`. `ih hx` is that proof (R8).
- **`refine ⟨2, ?_⟩` before R9** fails with "failed to synthesize instance … `OfNat (Set (Packet (Fin 2))) 2`". The
  goal must show `∃` first.
- **A wrong number of hops** is not reported as such. With `1`, `simp` stops at
  `Function.update pk sw 2 = Function.update pk sw 1`. With `3` it stops at `False`: switch 2 drops the packet.
- **`simp [sem, hop]` without `h`** does not finish `reach`: it cannot decide the test `pk sw = 0`.
- **`apply star_induct` directly on `isolation`**, without `hsub`, is accepted, but Lean then writes the set as
  `fun a => …` and not as `{x | …}`. A later `simp` on such a goal fails with "`simp` made no progress". State
  `hsub` first (R12).
- **`simp only [sem, hop] at hy`** leaves unions and `if`s in `hy`, and `rcases` then fails with "Tactic `subst`
  failed". Use the full `simp` (R11).
- **`omega` before R17** fails: it treats `Function.update x sw 1 sw` as an unknown number.
- **R17 on the `vlan` goal** fails with "Did not find an occurrence of the pattern": the field read is not the
  field written. That is R16's case.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| evaluate a function defined by cases | `simp only [sem]` | R1 |
| `⋃ i, s i ⊆ t` → each `s i ⊆ t` | `apply Set.iUnion_subset; intro n` | R2 |
| all numbers of runs | `induction n with` | R3 |
| `f^[0] a → a` | `rw [Function.iterate_zero_apply]` | R4 |
| `{a} ⊆ t → a ∈ t` | `rw [Set.singleton_subset_iff]` | R5 |
| split off the last run | `rw [Function.iterate_succ_apply']` | R6 |
| `⋃ x ∈ s, u x ⊆ t` → one member | `apply Set.iUnion₂_subset; intro x hx` | R7 |
| `s ⊆ t` and `a ∈ s` give `a ∈ t` | `hst hx` | R8 |
| in a union → `∃ i` | `simp only [Set.mem_iUnion]` | R9 |
| choose the number of runs | `refine ⟨3, ?_⟩` | R10 |
| evaluate membership in `if`, `∪`, `{…}` | `simp [D, h]`, `simp [D] at hy` | R11 |
| `∀ x ∈ T, A x` as a subset | `have hsub : T ⊆ {x \| A x} := by …` | R12 |
| prove `a ∈ {x \| A x ∧ B x}` | `exact ⟨ha, hb⟩`, `constructor` | R13 |
| start `∀ x ∈ {…}, u x ⊆ t` | `rintro x ⟨hA, hB⟩ y hy` | R14 |
| cases, with `y` replaced | `rcases hy with ⟨hc, rfl⟩ \| ⟨hd, rfl⟩` | R15 |
| read another field | `rw [Function.update_of_ne (by decide)]` | R16 |
| read the field just written | `rw [Function.update_self]` | R17 |
| see the state | infoview | |
