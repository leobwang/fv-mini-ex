# E149 · One-time pad decrypts: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), `rw` and `simp`, and core Lean's `BitVec w` with its
bitwise XOR `^^^` and literals `n#w` (E083). **New here:** the one-time pad as a pair of functions
`enc`/`dec`, unfolding your own definitions with `unfold`, and chaining three XOR identities with one
`rw [...]`. No Mathlib.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : BitVec w → Prop`). The step changes only the part inside
  `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{w : Nat}` is any width; `(x y z : BitVec w)` are any
  w-bit words.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `BitVec n` | n-bit words: the naturals `0 … 2 ^ n - 1` |
| `x ^^^ y` | bitwise XOR: bit `i` of the result is 1 exactly when bits `i` of `x` and `y` differ |
| `m ^^^ k ^^^ k` | `(m ^^^ k) ^^^ k`: `^^^` groups to the **left** |
| `0#n` | the all-zero word of width `n` |
| `enc k m`, `dec k c` | the problem's cipher: encrypt message `m`, decrypt ciphertext `c`, both under key `k` |

---

## Part 1 · `otp_correct`

Statement: for every width `n`, key `k` and message `m` (both `BitVec n`), `dec k (enc k m) = m`:
decrypting the ciphertext with the same key gives the message back. Unfold the two names (R1), then
rewrite with three XOR identities (R2, R3, R4).

### Unfolding your own definitions

**R1 · `unfold D`** changes the **goal**: every application of the name `D` is replaced by `D`'s body,
with the arguments put in. `unfold D₁ D₂` unfolds both. Placeholders: `twice` defined by
`def twice {w : Nat} (x : BitVec w) : BitVec w := x + x`, and `(x : BitVec w)`.

| Before | After |
|---|---|
| `⊢ P (twice x)` | `⊢ P (x + x)` |

### Three XOR identities

**R2 · `rw [BitVec.xor_assoc]`** changes the **goal**. The lemma is
`BitVec.xor_assoc (x y z : BitVec w) : x ^^^ y ^^^ z = x ^^^ (y ^^^ z)`: the brackets move to the right,
so the last two words become neighbours. `rw` rewrites the first match it finds, the outermost `^^^`
first. To aim it at an inner one, give the arguments: `rw [BitVec.xor_assoc (x ^^^ a) b b]` (W1).
Right to left, `rw [← BitVec.xor_assoc]`, moves the brackets to the left (W2). Placeholders:
`{w : Nat} (x y z : BitVec w)`.

| Before | After |
|---|---|
| `⊢ P (x ^^^ y ^^^ z)` | `⊢ P (x ^^^ (y ^^^ z))` |

**R3 · `rw [BitVec.xor_self]`** changes the **goal**. The lemma is `BitVec.xor_self : x ^^^ x = 0#w`
(`x` is implicit: `rw` finds it). It matches only two **literally equal** words side by side inside one
`^^^`. Placeholders: `{w : Nat} (x : BitVec w)`.

| Before | After |
|---|---|
| `⊢ P (x ^^^ x)` | `⊢ P 0#w` |

**R4 · `rw [BitVec.xor_zero]`** changes the **goal**. The lemma is `BitVec.xor_zero : x ^^^ 0#w = x`, with
the zero on the **right**. Placeholders: `{w : Nat} (x : BitVec w)`.

| Before | After |
|---|---|
| `⊢ P (x ^^^ 0#w)` | `⊢ P x` |

**R5 · `rw [BitVec.zero_xor]`** changes the **goal**. The lemma is `BitVec.zero_xor : 0#w ^^^ x = x`, with
the zero on the **left**. R4 does not match this shape. Placeholders: `{w : Nat} (x : BitVec w)`.

| Before | After |
|---|---|
| `⊢ P (0#w ^^^ x)` | `⊢ P x` |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: two pads in a row.** `enc2 a b x = x ^^^ a ^^^ b` and `dec2 a b c = c ^^^ b ^^^ a`. `simp [enc2, dec2]`
unfolds the names and stops: it never moves brackets, so the two copies of `b` stay apart. `rw` with
R2 given its arguments regroups the inner pair; R3, R4 cancel it; then R2, R3, R4 once more:

```lean-goal
⊢ dec2 a b (enc2 a b x) = x
⊢ x ^^^ a ^^^ b ^^^ b ^^^ a = x
⊢ x ^^^ a ^^^ (b ^^^ b) ^^^ a = x
⊢ x ^^^ a ^^^ a = x
```

**W2: a mask with the key on the left.** `mask s x = s ^^^ x`. After R1 the brackets sit on the right,
so move them left with `← R2`, cancel with R3, and the zero ends up on the left, so finish with R5:

```lean-goal
⊢ mask s (mask s x) = x
⊢ s ^^^ (s ^^^ x) = x
⊢ s ^^^ s ^^^ x = x
⊢ 0#w ^^^ x = x
```

---

## Traps

- `m ^^^ k ^^^ k` is `(m ^^^ k) ^^^ k`. The two `k`s are not inside one `^^^`, so `rw [BitVec.xor_self]`
  fails with "Did not find an occurrence of the pattern" until R2 has regrouped them.
- `simp [enc, dec]` unfolds and then stops at `m ^^^ k ^^^ k = m`: it does not reassociate. Add the
  missing lemma (`simp [enc, dec, BitVec.xor_assoc]`) or switch to `rw`.
- `rw` fails on `dec k (enc k m)` before R1: it matches the text of the goal, and `^^^` does not appear
  there until `enc` and `dec` are unfolded.
- R4 (`x ^^^ 0#w`) and R5 (`0#w ^^^ x`) are different lemmas. Which one you need depends on where the
  zero landed.
- `grind` and `try?` are banned: either one closes the theorem in one step and skips the lesson.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| replace `enc`/`dec` by their bodies | `unfold enc dec` | R1 |
| `x ^^^ y ^^^ z → x ^^^ (y ^^^ z)` | `rw [BitVec.xor_assoc]` | R2 |
| regroup an inner triple only | `rw [BitVec.xor_assoc a b c]` | R2 |
| `x ^^^ (y ^^^ z) → x ^^^ y ^^^ z` | `rw [← BitVec.xor_assoc]` | R2 |
| `x ^^^ x → 0#w` | `rw [BitVec.xor_self]` | R3 |
| `x ^^^ 0#w → x` | `rw [BitVec.xor_zero]` | R4 |
| `0#w ^^^ x → x` | `rw [BitVec.zero_xor]` | R5 |
| several rewrites in a row | `rw [l₁, l₂, l₃]` | R2–R4 |
| see the state | infoview | |
