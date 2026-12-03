# M254 · A stack-height verifier for straight-line bytecode: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): inductive types, pattern-matching definitions, `List`,
`induction`, `exact`, `rw`, `simp`, `rfl`. **New here:** *bytecode verification*, the security idea behind
the JVM and WebAssembly verifiers: a static check, run once before the program, guarantees that the program
never fails at run time (here: never pops from an empty stack). Technically: `Option` and `Option.bind` for
computations that can fail, induction that generalizes a variable, case analysis on an instruction and on the
shape of a list at once, and splitting an `if` inside a hypothesis. Core Lean only, no Mathlib.

The objects, all frozen in the spec:

- `Instr`: `push n` (put the integer `n` on top), `pop` (drop the top), `add` (replace the top two entries by
  their sum), `dup` (copy the top), `swap` (exchange the top two). A stack is a `List Int` with its top at the
  head; a program is a `List Instr`, run from left to right.
- `i.need : Nat`: how many entries `i` reads (`push` 0, `pop` 1, `add` 2, `dup` 1, `swap` 2). `i.out : Nat`:
  how many it puts back in their place (1, 0, 1, 2, 2). So a height `n ≥ i.need` becomes `n - i.need + i.out`.
- `i.step s : Option (List Int)`: run one instruction; `none` when `s` has fewer than `i.need` entries.
- `exec p s`: run the whole program; `none` as soon as one instruction underflows.
- `verify p n : Option Nat`: the verifier. It sees only the height `n`, never the values, and returns the final
  height, or `none` if some instruction would lack operands.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed.
- `P`, `Q` and `G` are "the rest of your goal". The step changes only the part shown.
- Entries use the guide's toy objects, **not** the exercise's: operations `Op` (`put k`, `drop`, `sum2`) on a
  stack `List Nat`, with `o.run xs : Option (List Nat)` and `o.arity : Nat`; and `budget l n`, which spends the
  costs in `l` from `n` and returns `none` as soon as one does not fit. They play the roles of `Instr`,
  `Instr.step`, `Instr.need` and `verify`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Instr.add.step (a :: b :: s)` | `Instr.step Instr.add (a :: b :: s)`: Lean prints `Instr.f x …` as `x.f …` (*dot notation*) |
| `(Instr.push n✝).need` | the `need` of `push n✝` |
| `n✝`, `k✝`, `h✝` | *inaccessible* names: Lean made them up and you cannot type them. `next hn =>` (R10) names one |
| `[a]` | the one-element list `a :: []` |
| `[].length`, `(a :: b :: s).length` | lengths that `simp` computes to `0` and `s.length + 2` |
| `(i.step s).bind (exec p)` | what `exec (i :: p) s` unfolds to: if `i.step s` is `some s₁`, continue with `exec p s₁`; if it is `none`, the result is `none` |
| `s.length - i.need + i.out` | the height after `i`. `-` on `Nat` stops at `0`, but `verify` only takes this branch when `i.need ≤ s.length` |
| `case push.cons.nil` | after R1 and R2: the goal for `push` on a one-element stack |
| `case cons.isTrue`, `case cons.isFalse` | after `split at hv` (R10): the `then` branch and the `else` branch |
| `ih : ∀ (s : List Int), verify p s.length = some n → …` | the IH after `generalizing s` (R6): it holds for every stack |

---

## Part 1 · `step_some` (MILESTONE)

Statement: if `hn : i.need ≤ s.length`, then `i.step s` succeeds with some `s'` of length
`s.length - i.need + i.out`. One instruction with enough operands never underflows, and the verifier
predicts its height. You write this one; `verify_sound` uses it.

**R1 · `cases o`** changes the **goal list**: one goal per constructor. An argument the constructor carries
gets an inaccessible name (`k✝`, in the exercise `n✝`). Placeholders: `(P : Op → Prop) (o : Op)`.

| Before | After |
|---|---|
| `o : Op ⊢ P o` | `k✝ : Nat ⊢ P (Op.put k✝)` |
| | `⊢ P Op.drop` |
| | `⊢ P Op.sum2` |

**R2 · `rcases xs with _ | ⟨a, _ | ⟨b, xs⟩⟩`** changes the **goal list**: the list is empty, has one element,
or has at least two. `_ | ⟨a, rest⟩` splits off one element, and the inner `_ | ⟨b, xs⟩` splits `rest` again.
Two levels are enough because no instruction reads more than two entries. Placeholders:
`(P : List Nat → Prop) (xs : List Nat)`.

| Before | After |
|---|---|
| `xs : List Nat ⊢ P xs` | `⊢ P []` |
| | `a : Nat ⊢ P [a]` |
| | `a b : Nat, xs : List Nat ⊢ P (a :: b :: xs)` |

Chained with `<;>` (TACTIC_STATES), `cases i <;> rcases s with …` gives 5 × 3 = 15 goals.

**R3 · `simp [f, g] at h ⊢`** changes the **context and the goal** in one call: it simplifies `h` and the goal
with the same definitions. If `h` becomes `False`, the goal closes (an impossible case). If the goal is an
`∃ y` whose `f … = some y` unfolds to `some t = some y`, `simp` takes `t` as the witness by itself: W2 shows
it on `∃ ys, o.run xs = some ys`, and in `step_some` the same happens with an extra `∧ …`. It fails only if it changes
nothing anywhere. Placeholders: `(a : Nat) (G : Prop)`, `f := Op.arity`.

| Before | After |
|---|---|
| `h : Op.sum2.arity ≤ [a].length ⊢ G` | ∅ |

`Op.sum2.arity` computes to `2` and `[a].length` to `1`, so `h` says `2 ≤ 1`.

---

## Part 2 · `step_length` (MILESTONE)

Statement: if `h : i.step s = some s'`, then `i.need ≤ s.length` and `s'.length = s.length - i.need + i.out`.
A successful instruction had enough operands, and its result has the predicted height. `verify_complete` uses it.
Split with R1, R2 as in Part 1, then:

**R4 · `simp [f] at h`** with `h : f … = some ys` changes the **context**. Where the arm of `f` is
`some t`, `h` becomes `t = ys` (simp uses `Option.some.injEq`, R8). Where the arm is `none`, `h` becomes
`False` and the goal closes. Placeholders: `(a b : Nat) (xs ys : List Nat) (P : List Nat → Prop)`,
`f := Op.run`.

| Before | After |
|---|---|
| `h : Op.sum2.run (a :: b :: xs) = some ys ⊢ P ys` | `h : (a + b) :: xs = ys ⊢ P ys` |

**R5 · `subst h`** changes the **context and the goal**: for `h : t = ys` with `ys` a local variable, every
`ys` becomes `t` and `h` disappears. Placeholders: `(t ys : List Nat) (P : List Nat → Prop)`.

| Before | After |
|---|---|
| `h : t = ys ⊢ P ys` | `⊢ P t` |

Then `simp [Instr.need, Instr.out]` on the goal computes both sides (TACTIC_STATES: `simp [d₁, l₁]`).
W1 in the guide runs R1, R2, R4, R5 and `simp` on a toy fact.

---

## Part 3 · `verify_sound`

Statement: if `hv : verify p s.length = some n`, there is an `s'` with `exec p s = some s'` and
`s'.length = n`. A program the verifier accepts never underflows, and ends at the height the verifier predicted.

### Induction that generalizes the stack

**R6 · `induction l generalizing n with`** changes the **goal list**: one goal per constructor of the list,
and the IH holds for **every** `n`, not just the one in the context. A hypothesis that mentions `n` (here `h`)
moves into the IH as a premise. Apply the IH to any value: `ih m hm`. In the exercise the program is `p` and
the stack `s`; after the first instruction the stack is a new `s₁`, so the IH is needed at `s₁`.
Placeholders: `(Q : List Nat → Nat → Prop) (R : Nat → Prop) (l : List Nat) (n : Nat)`.

| Before | After |
|---|---|
| `h : R n ⊢ Q l n` | `h : R n ⊢ Q [] n` |
| | `ih : ∀ (n : Nat), R n → Q l n, h : R n ⊢ Q (x :: l) n` |

### Unfolding `hv`

**R7 · `simp only [f] at h`** changes the **context**: `f` on a constructor inside `h` is replaced by that arm
of `f`. The goal is untouched. Placeholders: `(x n m : Nat) (l : List Nat)`, `f := budget`.

| Before | After |
|---|---|
| `h : budget (x :: l) n = some m ⊢ Q` | `h : (if x ≤ n then budget l (n - x) else none) = some m ⊢ Q` |

**R8 · `simp only [Option.some.injEq] at h`** changes the **context**: `some a = some b` becomes `a = b`.
The lemma is `Option.some.injEq : (some a = some b) = (a = b)`. Put it in the same list as R7:
`simp only [f, Option.some.injEq] at h`. Placeholders: `(a b : Nat)`.

| Before | After |
|---|---|
| `h : some a = some b ⊢ Q` | `h : a = b ⊢ Q` |

**R9 · `exact ⟨w, rfl, h⟩`** closes `∃ k, A k ∧ B k` with the witness `w`. `rfl` proves `A w` when it holds
by computation (`budget [] n` *is* `some n`, `exec [] s` *is* `some s`); `h` proves `B w`.
Placeholders: `(n m : Nat)`.

| Before | After |
|---|---|
| `h : n = m ⊢ ∃ k, budget [] k = some k ∧ k = m` | ∅ |

**R10 · `split at h`** changes the **goal list**: `h : (if c then a else b) = …` gives one goal per branch,
each with the branch condition as an inaccessible hypothesis `h✝`. Write `next hc => …` to work on the next
goal with that hypothesis named `hc`. Placeholders: `(c : Prop) [Decidable c] (a b : Option Nat) (m : Nat)`.
`[Decidable c]` says `c` can be tested; `x ≤ n` on `Nat` qualifies.

| Before | After |
|---|---|
| `h : (if c then a else b) = some m ⊢ Q` | `h✝ : c, h : a = some m ⊢ Q` |
| | `h✝ : ¬c, h : b = some m ⊢ Q` |

W3 in the guide chains R7, R10 and R14 on `budget`.

### The `then` branch: one step, then the IH

**R11 · `obtain ⟨x, h1, h2⟩ := e n hn`** changes the **context**: `e n hn : ∃ x, A x ∧ B x` (a lemma or an IH
applied to its arguments) is replaced by the witness `x` and the two facts. For a plain `A ∧ B` the pattern is
`⟨h1, h2⟩`. Placeholders: `(A B R : Nat → Prop) (n : Nat) (hn : R n)`.

| Before | After |
|---|---|
| `e : ∀ (n : Nat), R n → ∃ x, A x ∧ B x, hn : R n ⊢ Q` | `x : Nat, h1 : A x, h2 : B x ⊢ Q` |

**R12 · `rw [← e] at h`** changes the **context**: with `e : xs.length = t`, every `t` in `h` becomes
`xs.length` (the lemma read right to left). Placeholders: `(l xs : List Nat) (t m : Nat)`.

| Before | After |
|---|---|
| `e : xs.length = t, h : budget l t = some m ⊢ Q` | `h : budget l xs.length = some m ⊢ Q` |

Now `hv` says `verify p s₁.length = some n`, which is what the IH at `s₁` wants.

**R13 · `Option.bind_some`** changes the **goal**: `(some a).bind f = f a`. You meet it after unfolding
`exec (i :: p) s` and rewriting with `h1 : i.step s = some s₁`. Put it in the goal-side `simp only` list
with the definition and the hypotheses (R16 shows that form). Placeholders:
`(a : Nat) (f : Nat → Option Nat) (P : Option Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P ((some a).bind f)` | `⊢ P (f a)` |

The witness itself goes in with `refine ⟨s', ?_, h3⟩` (TACTIC_STATES), leaving only the `exec` goal.

### The `else` branch

**R14 · `contradiction`** closes the **goal** when a hypothesis is impossible, such as `none = some m`
(different constructors are never equal). Placeholders: `(m : Nat) (Q : Prop)`.

| Before | After |
|---|---|
| `h : none = some m ⊢ Q` | ∅ |

---

## Part 4 · `verify_complete`

Statement: if `hx : exec p s = some s'`, then `verify p s.length = some s'.length`. Every program that runs
without underflow is accepted, with its real final height: the verifier rejects nothing it should not.
Induct as in Part 3 (R6); the `nil` case is R7, R8, then `rw [hx]` and `rfl` (TACTIC_STATES).

**R15 · `rw [Option.bind_eq_some_iff] at h`** changes the **context**. The lemma is
`Option.bind_eq_some_iff : x.bind f = some b ↔ ∃ a, x = some a ∧ f a = some b`: a `bind` succeeded exactly
when the first part gave some `a` and the rest succeeded from `a`. Take the `∃` apart with R11.
Placeholders: `(x : Option Nat) (f : Nat → Option Nat) (b : Nat)`.

| Before | After |
|---|---|
| `h : x.bind f = some b ⊢ Q` | `h : ∃ a, x = some a ∧ f a = some b ⊢ Q` |

**R16 · `simp only [f, if_pos hc]`** changes the **goal**: unfold `f` on a constructor, then pick the `then`
branch. `if_pos hc` (`hc : c`) rewrites `if c then t else e` to `t`. Without `at`, `simp only [...]` works on
the goal; the list may also hold hypotheses and lemmas such as R13 to rewrite with. Placeholders:
`(x n : Nat) (l : List Nat) (hx : x ≤ n)`, `f := budget`.

| Before | After |
|---|---|
| `hx : x ≤ n ⊢ P (budget (x :: l) n)` | `⊢ P (budget l (n - x))` |

Then `rw [← hl]` (TACTIC_STATES) turns `s.length - i.need + i.out` in the goal back into `s₁.length`, and the
IH at `s₁` closes it. W4 in the guide chains R15 and R11.

---

## Traps

- **Generalize the stack.** With plain `induction p`, the IH is about the original `s` only, so `ih s₁ hv`
  fails with "Application type mismatch: The argument s₁ has type List Int … but is expected to have type
  verify p s.length = some n". Use `induction p generalizing s` (R6).
- **Rewrite `hv` before feeding the IH.** `ih s₁ hv` straight after `step_some` fails with "Application type
  mismatch": `hv` has type `verify p (s.length - i.need + i.out) = some n`, the IH wants
  `verify p s₁.length = some n`. The two heights are equal (`hl`), but Lean wants the same text: R12 first.
- **Name the `split` condition.** After `split at hv` the condition is `h✝`, and writing `hn` gives
  "Unknown identifier `hn`". Use `next hn => …` (R10).
- **Unfold `exec` before R15.** `rw [Option.bind_eq_some_iff] at hx` on `hx : exec (i :: p) s = some s'`
  fails with "Did not find an occurrence of the pattern": `hx` is not a `bind` until `simp only [exec] at hx`.
- **Split the stack twice.** With only `rcases s with _ | ⟨a, s⟩`, `add` and `swap` on `a :: s` stay
  stuck on a `match Instr.add, a :: s with …` ("unsolved goals"): they need a second element.
- **`subst` before `simp` in `step_length`.** Without R5, `simp [Instr.step, Instr.need, Instr.out] at h ⊢`
  leaves goals such as `s'.length = 1` next to `h : [n✝] = s'`: `simp` does not rewrite `s'` with an
  equation that has `s'` on the right.
- **`if_pos` in the goal.** `simp only [verify]` alone leaves the `if` in the goal, and `exact ih s₁ h2`
  then fails with "Type mismatch … (if i.need ≤ s.length then verify p s₁.length else none) = …" (R16).
- Neither `decide` ("Expected type must not contain free variables") nor plain `simp`, `simp_all`, `omega`,
  `grind` or `try?` proves the theorems: the proof needs the induction generalizing the stack.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one goal per instruction | `cases …` | R1 |
| one goal per stack shape `[]`, `[a]`, `a :: b :: s` | `rcases … with _ \| ⟨a, _ \| ⟨b, …⟩⟩` | R2 |
| simplify a hypothesis and the goal together | simp [f, g] at h ⊢ | R3 |
| `f … = some ys` → `t = ys` | `simp [f] at h` | R4 |
| replace a variable by what it equals | `subst h` | R5 |
| an IH for every stack | `induction … generalizing … with` | R6 |
| unfold a definition in a hypothesis | `simp only [f] at h` | R7 |
| `some a = some b` → `a = b` | `simp only [Option.some.injEq] at h` | R8 |
| prove `∃ k, A k ∧ B k` | `exact ⟨w, rfl, h⟩` / `refine ⟨w, ?_, h⟩` | R9 |
| split an `if` in a hypothesis | `split at h`, then `next hc => …` | R10 |
| take an `∃ … ∧ …` apart | `obtain ⟨x, h1, h2⟩ := e …` | R11 |
| replace a formula by a name in `h` | `rw [← e] at h` | R12 |
| `(some a).bind f` → `f a` | `Option.bind_some` | R13 |
| `none = some _` in the context | `contradiction` | R14 |
| a `bind` that succeeded | `rw [Option.bind_eq_some_iff] at h` | R15 |
| unfold in the goal and take the `then` branch | `simp only [f, if_pos hc]` | R16 |
| see the state | infoview | |
