# M411 · UTF-8: the decoder accepts only shortest forms: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). Core Lean only, no Mathlib. **New here:** the byte type `UInt8`
and its conversion to `Nat`, and proofs that split every branch of a program and leave the rest to `omega`.

**The format.** A character is a number `cp` (its *code point*). The bits of `cp` are cut into groups of 6 from the
right. Each later byte is 0x80 plus one group (a *continuation byte*, 0x80 to 0xBF); the first byte, the *lead
byte*, carries what is left, and its range tells how many bytes follow. The same number could be padded with zero
groups into a longer form. Such an *overlong* form is malformed, and so are the surrogates 0xD800–0xDFFF
(reserved for UTF-16) and numbers above 0x10FFFF. `decode` never tests for these three; the byte ranges in its table
rule them out. For example, `encode 0x20AC` is `[0xE2, 0x82, 0xAC]` (the euro sign), and `decode` answers `none` on
`[0xC0, 0x80]` (overlong 0), `[0xED, 0xA0, 0x80]` (surrogate 0xD800) and `[0xE2, 0x82]` (cut off).

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal.
- "no goals" means the step closed the goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's own objects: `pick` reads one or two numbers from the front of a list and returns
`some (result, how many were read)` or `none`. `Mid n` means `5 ≤ n ∧ n ≤ 9` and is an `abbrev`; `Small n` means
`n ≤ 20` and is a `def`.

## Reading the goals

| You see | It means |
|---|---|
| `UInt8` | a byte: a number from 0 to 255 |
| `b.toNat` | the byte `b` as a natural number |
| `UInt8.ofNat n` (`.ofNat n` in the source) | the byte with value `n % 256` |
| `192`, `55296`, `1114111` | the infoview prints 0xC0, 0xD800 and 0x10FFFF in decimal |
| `some (cp, n)`, `none` | `decode` succeeded with code point `cp` after reading `n` bytes; it failed |
| `x / 64`, `x % 64` | quotient and remainder on `Nat`: `x` without its last 6 bits, and those 6 bits |
| `x - 192` | subtraction on `Nat`: `0` when `x < 192` |
| `List.take n bs` | the first `n` elements of `bs`, or all of `bs` if it is shorter |
| `h✝`, `a✝`, `tail✝` | a name that Lean invented. You cannot type it, but `omega` and `simp` can use it |

---

## Part 1 · `decode_sound`

Statement: if `decode bs = some (cp, n)`, then `cp` is a scalar value, `bs` has at least `n` bytes, and the first `n`
bytes of `bs` are exactly `encode cp`. The middle part is needed because `take` does not fail on a list that is too
short.

### Case splits

**R1 · `unfold f at h`, `unfold f`** changes the **context** or the **goal**: the name `f` is replaced by its body.
Placeholders: `(n : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `h : Small n ⊢ G` | `h : n ≤ 20 ⊢ G`, with `unfold Small at h` |
| `⊢ Small n` | `⊢ n ≤ 20`, with `unfold Small` |

**R2 · `split at h`, `split`** changes the **goal list and the context**: one goal per branch of the first `if` or
`match` in `h` (or in the goal). Each goal records the condition of its branch. For a `match`, the list is
replaced by its shape `b✝ :: tail✝`. Placeholders: `(c : Prop) [Decidable c]` (Lean can test `c`), `(x y : Nat)`; in
the last two rows `{α : Type} (x y : α)`, `(t : List Nat) (f : Nat → α)`.

| Before | After |
|---|---|
| `h : (if c then some x else none) = some y ⊢ G` | `h✝ : c, h : some x = some y ⊢ G`, `h✝ : ¬c, h : none = some y ⊢ G` |
| `⊢ P (if c then x else y)` | `h✝ : c ⊢ P x`, `h✝ : ¬c ⊢ P y` |
| `⊢ P (match t with \| b :: tail => f b \| x => y)` | `b✝ : Nat, tail✝ : List Nat ⊢ P (f b✝)`, `⊢ P y` |

**R3 · `repeat' split at h`, `repeat' split`** changes the **goal list and the context**: it splits again in every
new goal, until no `if` or `match` is left. The conditions of all earlier branches stay in the context.
Placeholders: `(c d : Prop) [Decidable c] [Decidable d] {α : Type} (x y z : α)`.

| Before | After |
|---|---|
| `⊢ P (if c then x else if d then y else z)` | `h✝ : c ⊢ P x` |
| | `h✝¹ : ¬c, h✝ : d ⊢ P y` |
| | `h✝¹ : ¬c, h✝ : ¬d ⊢ P z` |

### Reading an equation between results

**R4 · `simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h`** changes the **context**. The first two
lemmas say that `some u = some v` means `u = v`, and that `(a, b) = (c, d)` means `a = c ∧ b = d`. `reduceCtorEq` turns
`none = some _` into `False`; at a hypothesis, that **closes** the goal. Placeholders: `(a b x n : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `h : some (a + b, 2) = some (x, n) ⊢ G` | `h : a + b = x ∧ 2 = n ⊢ G` |
| `h : none = some (x, n) ⊢ G` | no goals |

**On the goal** (Part 2), leave out `at h` and add `and_true`:
`simp only [Option.some.injEq, Prod.mk.injEq, and_true, reduceCtorEq]` changes the **goal**. Two things differ. An
equation of numerals that holds, such as `2 = 0 + 1 + 1`, is computed to `True`, and `and_true` (`(p ∧ True) = p`)
removes it. And `none = some _` becomes the goal `False`, which **stays open**: only contradictory hypotheses
can close it (R14). Placeholders: `(a b x m n : Nat)`.

| Before | After |
|---|---|
| `⊢ some (a + b, 2) = some (x, 0 + 1 + 1)` | `⊢ a + b = x` |
| `h₁ : m < 5, h₂ : 9 < m ⊢ none = some (x, n)` | `h₁ : m < 5, h₂ : 9 < m ⊢ False` |

**R5 · `obtain ⟨rfl, rfl⟩ := h`** changes the **context and the goal**: each equation of the `∧` is used up, and its
variable is replaced everywhere. Placeholders: `(a b x n : Nat) (P : Nat → Nat → Prop)`.

| Before | After |
|---|---|
| `h : a + b = x ∧ 2 = n ⊢ P x n` | `⊢ P (a + b) 2` |

**R6 · `refine ⟨by tac₁, by tac₂, ?_⟩`** changes the **goal**: the easy conjuncts are proved on the spot and only the
last one stays. In the example `tac₁` is `unfold Small; omega` and `tac₂` is `simp`, which computes the length and
compares. Placeholders: `(n : Nat) (l : List Nat) (C : Prop)`.

| Before | After |
|---|---|
| `h : n ≤ 9 ⊢ Small n ∧ 1 ≤ (n :: l).length ∧ C` | `h : n ≤ 9 ⊢ C` |

### Lists of known length

**R7 · `simp only [List.take_succ_cons, List.take_zero]`** changes the **goal**: `take` with a numeral runs on the
elements that are visible. Placeholders: `{α : Type} (a b : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.take 2 (a :: b :: l))` | `⊢ P [a, b]` |

**R8 · `simp only [List.cons.injEq, and_true]`** changes the **goal**: two lists are equal when their elements are.
The end `[] = []` becomes `True`, and `and_true` removes it. If the lengths differ, an equation such as
`[] = [c]` is left over; that is fine in an impossible branch (R14). Placeholders: `{α : Type} (a b c d : α)`.

| Before | After |
|---|---|
| `⊢ [a, b] = [c, d]` | `⊢ a = c ∧ b = d` |

### From bytes to numbers

`omega` knows nothing about `UInt8`. These two lemmas turn a statement about bytes into one about `Nat`.

**R12 · `simp only [← UInt8.toNat_inj]`** changes the **goal**. The lemma is `a.toNat = b.toNat ↔ a = b`, and `←` uses
it right to left: an equation of bytes becomes an equation of numbers. Placeholders: `(a b : UInt8)`.

| Before | After |
|---|---|
| `⊢ a = b` | `⊢ a.toNat = b.toNat` |

**R13 · `simp only [UInt8.toNat_ofNat']`** changes the **goal**. The lemma is `(UInt8.ofNat n).toNat = n % 2 ^ 8`: a
byte keeps only the last 8 bits. The `'` belongs to the name. Placeholders: `(n : Nat) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P (UInt8.ofNat n).toNat` | `⊢ P (n % 2 ^ 8)` |

**R14 · `omega`** **closes** a goal built from linear equations and inequalities over `Nat`, with `∧`, `∨`, `→`, `¬`,
and with `/` and `%` by a numeral. It uses every hypothesis of that kind and looks inside an `abbrev`. If the
hypotheses contradict each other, it closes any goal, whatever it says. Placeholders: `(x y n : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `h : y < 8 ⊢ (x * 8 + y) / 8 = x ∧ (x * 8 + y) % 8 = y` | no goals |
| `h₁ : Mid n, h₂ : n < 3 ⊢ G` | no goals |

### Worked combinations

**W1: from "the call succeeded" to one goal per successful branch** (R1, R3, R4, R5). From `pick l = some (x, n)`,
splitting gives four goals. R4 closes the two where `h` says `none = some _`. After R5 the numbers are in place:

```lean-goal
⊢ 1 ≤ 1 ∧ 1 ≤ (a✝ :: t✝).length
⊢ 1 ≤ 2 ∧ 2 ≤ (a✝ :: b✝ :: tail✝).length
```

**W4: splitting creates impossible branches** (R3, R14). With `h : Mid n`, `repeat' split` on
`(if n < 5 then [n] else if n < 10 then [n, 0] else []) = [n, 0]` gives three goals. The first and the last cannot
be proved as equations, but their conditions contradict `h`, so `omega` closes them:

```lean-goal
⊢ [n] = [n, 0]
⊢ [n, 0] = [n, 0]
⊢ [] = [n, 0]
```

---

## Part 2 · `decode_encode`

Statement: for a scalar value `cp` and any bytes `rest`, `decode (encode cp ++ rest)` is `cp` together with the length
of `encode cp`. The decoder finds the end of the character without looking at what follows.

There is no hypothesis about `decode` to split here. The goal contains two functions, and the order in which you
open them matters. Uses R1, R3, R4, R13 and R14 again.

**R9 · `simp only [List.cons_append, List.nil_append]`** changes the **goal**: the elements of the first list come to
the front. Placeholders: `{α : Type} (a b : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P ([a, b] ++ l)` | `⊢ P (a :: b :: l)` |

**R10 · `simp only [List.length_cons, List.length_nil]`** changes the **goal**: the length of an explicit list becomes
a number. Placeholders: `{α : Type} (a b : α) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P [a, b].length` | `⊢ P (0 + 1 + 1)` |

**R11 · `simp only [f]`** changes the **goal**: a call of `f` on a list that shows its first elements runs through every
`match` on that list. An `if` stays until you split it. Placeholders: `(a b : Nat) (l : List Nat)`.

| Before | After |
|---|---|
| `⊢ P (pick (a :: b :: l))` | `⊢ P (if a ≤ 9 then some (a, 1) else some (a + b, 2))` |

### Worked combinations

**W2: a number written as two bytes and read back** (R13, R14). With `h : n < 65536`:

```lean-goal
⊢ (UInt8.ofNat (n / 256)).toNat * 256 + (UInt8.ofNat (n % 256)).toNat = n
⊢ n / 256 % 2 ^ 8 * 256 + n % 256 % 2 ^ 8 = n
```

`omega` closes the second line. Without the bound `h` the statement is false, so look for the bound first when
`omega` fails.

**W3: a `toNat` behind a name** (R11, R13, R14). `Low x` abbreviates `x.toNat ≤ 15`. R13 finds no `toNat` in
`Low (UInt8.ofNat (n / 16))`, because it is hidden in the name. `simp only [Low, UInt8.toNat_ofNat']` opens the name
and rewrites in one step:

```lean-goal
⊢ Low (UInt8.ofNat (n / 16))
⊢ n / 16 % 2 ^ 8 ≤ 15
```

---

## Traps

- **Read `omega`'s counterexample.** After "omega could not prove the goal" comes a list `where a := …`. If it
  contains `↑(UInt8.ofNat …).toNat`, a byte was never turned into a number: R13 is missing, or it could not reach
  that place.
- **Part 2, step 4 without `Cont` and `SecondOk` in the list.** `simp only [decode, UInt8.toNat_ofNat']` runs, but the
  `toNat` inside those two names stays hidden. The error comes only at the last `omega`, in the 2-, 3- and 4-byte
  cases, with an atom `d := ↑(UInt8.ofNat (128 + …)).toNat` in its list. Opening the names in a later step helps only
  if that step also has `UInt8.toNat_ofNat'`.
- **Part 2, step 6 without `and_true`.** The goals of the four possible branches end in `∧ True`, for example
  `⊢ cp % 2 ^ 8 = cp ∧ True`. `omega` does not accept `True` as a part of the goal: it fails with "omega could not
  prove the goal", and its list shows only `cp` and quotients, so the message does not name the cause. Look at the goal
  in the infoview, and add `and_true` to R4.
- **`rw [UInt8.toNat_ofNat']` in Part 2** fails with "motive is not type correct": the number also occurs in the proof
  that the `if` condition can be tested. `simp only` handles that.
- **`cases h` on `some (…, 1) = some (cp, n)`**, or `obtain ⟨rfl, rfl⟩ := h` before R4, fails with "maximum recursion
  depth has been reached". Lean tries to compute with the large numerals. Use R4 first.
- **`split at h` once** opens only the outer `match`. R4 then answers "`simp` made no progress", because `h` still
  has `if`s. Use `repeat'` (R3).
- **`repeat' split` without `at h`** in Part 1 step 1 changes nothing and gives no error, because the goal has no `if`
  or `match`. Plain `split` tells you: "Could not split an `if` or `match` expression in the goal".
- **`omega` does not open a `def`.** `IsScalar` is one. In Part 1 `omega` fails on the goal `IsScalar _`; in Part 2 it
  ignores the hypothesis `h : IsScalar cp`. Unfold it (R1). `Cont` and `SecondOk` are `abbrev`s, so as hypotheses
  they need nothing.
- **Opening `decode` first in Part 2** gives goals about unknown bytes `a✝`, `b✝`, tied to `cp` only by a hypothesis
  `heq✝ : encode cp ++ rest = a✝ :: b✝ :: tail✝`. Open `encode` first, and the bytes are visible.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open a definition | `unfold f at h` / `unfold f` | R1 |
| follow one / every branch | `split at h` / `repeat' split at h` (no `at h` for the goal) | R2, R3 |
| the same step in every goal | `all_goals tac` | TACTIC_STATES |
| `some (a, b) = some (c, d)` → `a = c ∧ b = d`; `none = some _` → `False` | `simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h` | R4 |
| the same on the goal; also drops `∧ True` | `simp only [Option.some.injEq, Prod.mk.injEq, and_true, reduceCtorEq]` | R4 |
| use up equations | `obtain ⟨rfl, rfl⟩ := h` | R5 |
| prove easy conjuncts on the spot | `refine ⟨by unfold D; omega, by simp, ?_⟩` | R6 |
| `take 2 (a :: b :: l)` → `[a, b]` | `simp only [List.take_succ_cons, List.take_zero]` | R7 |
| `[a, b] = [c, d]` → `a = c ∧ b = d` | `simp only [List.cons.injEq, and_true]` | R8 |
| `[a, b] ++ l` → `a :: b :: l` | `simp only [List.cons_append, List.nil_append]` | R9 |
| `[a, b].length` → a number | `simp only [List.length_cons, List.length_nil]` | R10 |
| run a function on visible elements | `simp only [f]` | R11 |
| equation of bytes → of numbers | `simp only [← UInt8.toNat_inj]` | R12 |
| `(UInt8.ofNat n).toNat` → `n % 2 ^ 8` | `simp only [UInt8.toNat_ofNat']` | R13 |
| linear arithmetic with `/`, `%`; impossible branch | `omega` | R14 |
