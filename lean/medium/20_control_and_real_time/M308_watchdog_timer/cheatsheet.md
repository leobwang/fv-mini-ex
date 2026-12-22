# M308 · A watchdog timer fires exactly after W missed kicks: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `Bool`, recursive functions, induction on `ℕ`, `∀` and `∧`.
**New here:** an input *trace* `ℕ → Bool` that the proof knows nothing about; relating a counter
(an implementation) to a window of past slots (a specification); subtraction on `ℕ`, which stops at 0.

`grind` and `try?` are banned: they would close the second theorem and the kick case of the
first one for you.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ X` is a proof state: hypotheses `Γ`, goal `X`. A cell shows only the hypotheses that change.
- `G` is "the rest of your goal" (`G : ℕ → Prop`). The step changes only the part inside `G (…)`, wherever it
  sits in a larger goal.
- `A B D E : Prop` are statements that the step does not look into. `Q : ℕ → Prop` is any property of a number.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `kick : ℕ → Bool` | the trace: `kick s` is `true` when a kick arrives in slot `s` |
| `cnt kick t` | the timer's register at the start of slot `t`. Slots `0 … t - 1` are over, slot `t` is not |
| `alarm W kick t` | a name for `W ≤ cnt kick t` (R1) |
| `if kick t = true then a else b` | Lean's display of `if kick t then a else b` |
| `t - W` | subtraction on `ℕ`: it is 0 when `W` is larger than `t` |
| `∀ s, t - W ≤ s → s < t → …` | for every slot `s` of the window `[t - W, t)`: left end included, right end not |
| `¬kick t = true` | `¬(kick t = true)`: no kick in slot `t` (R5) |
| `¬alarm W kick t` | the alarm is off; the same as `alarm W kick t → False` |
| `case pos`, `case neg` | after a split: the condition holds, the condition fails |
| `case mp`, `case mpr` | the directions `→` and `←` of an `↔` |

---

## Part 1 · `alarm_iff_window`

Statement: `alarm W kick t ↔ W ≤ t ∧ ∀ s, t - W ≤ s → s < t → kick s = false`. The register has reached `W`
exactly when `W` slots have passed and none of the last `W` of them had a kick.

### Opening definitions and starting the induction

**R1 · `unfold D`** changes the **goal**: the defined name `D` and its arguments become its body. `rw` and
`omega` do not look inside `D` by themselves. Placeholders: `(m x : ℕ) (A : Prop)`, and `enough` defined by
`def enough (m x : ℕ) : Prop := m ≤ x + 2`.

| Before | After |
|---|---|
| `⊢ enough m x ↔ A` | `⊢ m ≤ x + 2 ↔ A` |

**R2 · `induction n generalizing m with | zero => … | succ n ih => …`** changes the **goal list and the
context**: one goal for `0`, one for `n + 1` with the induction hypothesis `ih`. With `generalizing m`, `ih` holds
for **every** `m`, so you may use it at another value, such as `ih 7`. Without it, `ih` is about your `m` only.
Placeholders: `(Q : ℕ → ℕ → Prop) (m n : ℕ)`.

| Before | After: `zero` | After: `succ` |
|---|---|---|
| `⊢ Q m n` | `⊢ Q m 0` | `ih : ∀ (m : ℕ), Q m n ⊢ Q m (n + 1)` |

**R3 · `rw [f]`** for a recursive function `f` changes the **goal**: `f … (n + 1)` becomes the right side of the
equation for `n + 1`, one step only. Placeholders: `(won : ℕ → Bool) (n : ℕ)`. Here `wins won n` counts
the games won among games `0 … n - 1`: `wins won 0 = 0`, and
`wins won (n + 1) = if won n then wins won n + 1 else wins won n`.

| Before | After |
|---|---|
| `⊢ G (wins won (n + 1))` | `⊢ G (if won n = true then wins won n + 1 else wins won n)` |

### Splitting the goal

**R4 · `split_ifs with hb`** changes the **goal list and the context**: one goal per branch of the `if`, with the
condition, or its negation, as `hb`. `split_ifs at h with hb` does the same for an `if` inside the hypothesis `h`
(W1). Placeholders: `(b : Bool) (x y : ℕ)`.

| Before | After: `pos` | After: `neg` |
|---|---|---|
| `⊢ G (if b = true then x else y)` | `hb : b = true ⊢ G x` | `hb : ¬b = true ⊢ G y` |

**R5 · `rw [Bool.not_eq_true] at hb`** changes the **context**. The lemma says `(¬b = true) = (b = false)`.
Placeholders: `(b : Bool) (A : Prop)`.

| Before | After |
|---|---|
| `hb : ¬b = true ⊢ A` | `hb : b = false ⊢ A` |

**R6 · `constructor`** on an `↔` changes the **goal list**: one goal per direction. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R7 · `refine ⟨by omega, ?_⟩`** on an `∧` changes the **goal**: `omega` (R13) proves the first part on the spot, and
the second part, marked `?_`, is the goal that is left. `constructor` on an `∧` gives both parts as goals instead.
Placeholders: `(a b : ℕ) (B : Prop)`.

| Before | After |
|---|---|
| `hab : a < b ⊢ a ≤ b ∧ B` | `hab : a < b ⊢ B` |

**R8 · `by_cases hx : x = y`** changes the **goal list and the context**: the same goal twice, once with `x = y`
and once with its negation. Placeholders: `(x y : ℕ) (A : Prop)`.

| Before | After: `pos` | After: `neg` |
|---|---|---|
| `⊢ A` | `hx : x = y ⊢ A` | `hx : ¬x = y ⊢ A` |

**R9 · `subst hx`** with `hx : x = y` changes the **goal and the context**: the variable `y` disappears, and `x`
stands in its place everywhere. Placeholders: `(x y : ℕ) (Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `hy : Q y, hx : x = y ⊢ Q x` | `hy : Q x ⊢ Q x` |

### Moving things into the context

**R10 · `intro i hi`, `rintro ⟨h1, h2⟩`** change the **goal and the context**: what stands before the arrow (or
after `∀`) moves into the context. `rintro ⟨h1, h2⟩` also splits an `∧` on the way. `¬A` is `A → False`, so
`intro ha` works on it. Placeholders: `(Q : ℕ → Prop) (a : ℕ) (A B D : Prop)`.

| Tactic | Before | After |
|---|---|---|
| `intro i hi` | `⊢ ∀ (i : ℕ), a ≤ i → Q i` | `i : ℕ, hi : a ≤ i ⊢ Q i` |
| `rintro ⟨h1, h2⟩` | `⊢ A ∧ B → D` | `h1 : A, h2 : B ⊢ D` |
| `intro ha` | `⊢ ¬A` | `ha : A ⊢ False` |

**R11 · `(e m).mp` and `(e m).mpr`** use an equivalence `e : ∀ m, A m ↔ B m ∧ D m` at the value `m`. `.mp ha` goes
from left to right, and `obtain ⟨h1, h2⟩ :=` splits the result. `.mpr ⟨hb, hd⟩` goes from right to left. Both change
the **context**. If you need `A m` for an `m` given by arithmetic, write `(by omega)` in place of `ha`.
Placeholders: `(A B D : ℕ → Prop) (m : ℕ) (E : Prop)`.

| Tactic | Before | After |
|---|---|---|
| `obtain ⟨h1, h2⟩ := (e m).mp ha` | `ha : A m ⊢ E` | `h1 : B m, h2 : D m ⊢ E` |
| `have h3 := (e m).mpr ⟨hb, hd⟩` | `hb : B m, hd : D m ⊢ E` | `h3 : A m ⊢ E` |

**R12 · `have h3 := hall j (by omega) (by omega)`** changes the **context**: it uses a `∀` statement at one index
`j`. Each `(by omega)` proves one of the bounds that `hall` asks for. Placeholders:
`(Q : ℕ → Prop) (a j : ℕ) (A : Prop)`.

| Before | After |
|---|---|
| `hall : ∀ (i : ℕ), a - 3 ≤ i → i < a + 1 → Q i ⊢ A` | `h3 : Q j ⊢ A` |

### Closing a goal

**R13 · `omega`** **closes** a goal that follows from linear equations and inequalities over `ℕ` or `ℤ` in the
context. It knows that `a - b` stops at 0. It also closes *any* goal when those number facts contradict each other,
for example `s < t` and `t ≤ s`. It treats a term such as `wins won n` as an unknown number, and it ignores `∀`
hypotheses: use them first (R12). Placeholders: `(a b i : ℕ) (Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `h1 : a + 1 - b ≤ i, h2 : i < a ⊢ a - (b - 1) ≤ i` | no goal is left |
| `h1 : a - 0 ≤ i, h2 : i < a ⊢ Q i` | no goal is left |

**R14 · `simp [hb] at h3`** changes the **context**: it rewrites `h3` with `hb`. Here `h3` becomes `true = false`,
which is `False`, and that **closes** the goal. Placeholders: `(b : Bool) (A : Prop)`.

| Before | After |
|---|---|
| `hb : b = true, h3 : b = false ⊢ A` | no goal is left |

### Worked combinations (on objects that are not the exercise's)

**W1: using `ih` at another value.** You cannot win more games than you play: `m ≤ wins won n → m ≤ n`. After
R2, R3 and R4 the case of a won game is the first row. `ih` cannot be used at `m`, because `h` only bounds `m` by
`wins won n + 1`. But `h` gives `m - 1 ≤ wins won n`, so `ih (m - 1) (by omega)` works, and `omega` finishes.

| Step | State |
|---|---|
| after the split | `hb : won n = true, h : m ≤ wins won n + 1 ⊢ m ≤ n + 1` |
| after `have h1 := ih (m - 1) (by omega)` | `h1 : m - 1 ≤ n ⊢ m ≤ n + 1` |

**W2: a range with one more element.** Every lamp in `[a, n)` is on, and so is lamp `n`. To show that every lamp in
`[a, n + 1)` is on, take a lamp `i` and ask whether it is the last one (R10, R8):

| Case | State | Finish |
|---|---|---|
| last | `hn : lamp n = true, hi : i = n ⊢ lamp i = true` | `subst hi`, `exact hn` (R9) |
| earlier | `h2 : i < n + 1, hi : ¬i = n ⊢ lamp i = true` | `exact h i h1 (by omega)` (R12) |

---

## Part 2 · `alarm_after_W_misses`

Statement: `alarm W kick (k + 1 + W) ∧ ∀ t, k < t → t < k + 1 + W → ¬ alarm W kick t`, given a kick in slot `k` and
none in slots `k + 1 … k + W`. The alarm comes on exactly `W` slots after the kick's slot ends, not earlier.
Part 1 turns each alarm into a window, so only R7, R10–R14 and one new entry are needed.

**R15 · `rw [e]`, `rw [e] at ha`** with a proved equivalence `e : ∀ m, A m ↔ B m` changes the **goal** or the
**context**: `A m` is replaced by `B m`. Lean finds `m` by itself. A theorem you have stated above, proved or not,
can be used as `e`. Placeholders: `(A B : ℕ → Prop) (m : ℕ) (D : Prop)`.

| Tactic | Before | After |
|---|---|---|
| `rw [e]` | `⊢ A m` | `⊢ B m` |
| `rw [e] at ha` | `ha : A m ⊢ D` | `ha : B m ⊢ D` |

**W3: one index refutes a statement about a range.** Lamp 5 is off, so not every lamp in `[2, 9)` is on. Assume the
opposite (R10), look at lamp 5 (R12), and close with R14:

| Step | State |
|---|---|
| start | `h5 : lamp 5 = false ⊢ ¬∀ (i : ℕ), 2 ≤ i → i < 9 → lamp i = true` |
| after `intro h` | `h : ∀ (i : ℕ), 2 ≤ i → i < 9 → lamp i = true ⊢ False` |
| after `have h1 := h 5 (by omega) (by omega)` | `h5 : lamp 5 = false, h1 : lamp 5 = true ⊢ False` |

---

## Traps

- **Why the specification says `W ≤ t`.** On `ℕ`, `t - W` is 0 when `W > t`. With `W = 5`, `t = 2` and no kick at
  all, every slot of `[2 - 5, 2) = [0, 2)` is quiet, but the register is only 2 and the alarm is off.
- `induction t` without `generalizing W` gives an `ih` for one width. Using it at another width then fails with
  "Function expected at `ih`" (R2).
- `rw [cnt]` before `unfold alarm` fails with "Failed to rewrite using equation theorems for `cnt`": the counter is
  still hidden inside `alarm` (R1).
- `W = 0` is allowed, and its window is empty: no slot `s` has `t ≤ s` and `s < t`. In the case with a kick, you
  cannot look at slot `t` before you know that `W` is not 0. `omega` then fails to prove `t + 1 - W ≤ t`.
- `ih` at a smaller width needs no such case split, because `0 - 1 = 0` on `ℕ` and `omega` knows it.
- `omega` does not use `ih` or a window hypothesis. Put the instance you need into the context first (R11, R12).
- `subst` with `hx : x = y` removes `y`, not `x`. Later lines must use the name that is left (R9).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| see inside a definition | `unfold D` | R1 |
| induction with an `ih` for every `m` | `induction n generalizing m with …` | R2 |
| one step of a recursive function | `rw [f]` | R3 |
| split an `if` in the goal / in `h` | `split_ifs with hb` / `split_ifs at h with hb` | R4 |
| `¬b = true` → `b = false` | `rw [Bool.not_eq_true] at hb` | R5 |
| prove an `↔` | `constructor` | R6 |
| prove `A ∧ B` when `A` is arithmetic | `refine ⟨by omega, ?_⟩` | R7 |
| two cases on an equation | `by_cases hx : x = y` | R8 |
| replace a variable by its equal | `subst hx` | R9 |
| assume the left side of an arrow | `intro h`, `rintro ⟨h1, h2⟩` | R10 |
| use an `↔` at one value | `(e m).mp ha`, `(e m).mpr hb` | R11 |
| use a `∀` at one index | `have h3 := hall j (by omega) (by omega)` | R12 |
| arithmetic with `+`, `-`, `≤`, `<` on `ℕ` | `omega` | R13 |
| `b = true` against `b = false` | `simp [hb] at h3` | R14 |
| rewrite with a proved `↔` | `rw [e]`, `rw [e] at h` | R15 |
| see the state | infoview | |
