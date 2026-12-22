# M410 · LEB128 varint codec: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics (`rw`, `simp`, `have`, `·`) are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), including `omega`, `Option` and list induction. Core Lean only,
no Mathlib. **New here:** machine bytes (`UInt8`) next to `Nat`, induction that follows a program
(`fun_induction`), and unfolding a function whose recursion is not on a constructor.

**The format.** 300 = 2 · 128 + 44. Its base-128 digits, lowest first, are 44 and 2. The first byte is not the
last, so it carries +128: 172 = `0xAC`. The last byte is the digit itself: `0x02`. So `encode 300 = [0xAC, 0x02]`.
A reader knows that a number ends at the first byte below 128. *Padding* is an extra highest digit 0:
`[0x80, 0x00]` would be a second way to write 0, and `decode` rejects it. That makes it a strict (*canonical*)
decoder: each number has one accepted form. Real decoders of these formats often accept some padding.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`, wherever it sits in a larger
  goal. `G` is any goal.
- "no goals" means the step closed the goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's own functions, not the exercise's:

- `coins x` writes `x` as 50s and one last number below 50: `coins 120 = [50, 50, 20]`. Its body is
  `if x < 50 then [x] else 50 :: coins (x - 50)`.
- `skip l` counts the bytes before the first one below 16, or returns `none` if there is no such byte:
  `skip [20, 99, 3, 40] = some 2`.

## Reading the goals

| You see | It means |
|---|---|
| `UInt8` | a byte, a number from 0 to 255. Arithmetic on it wraps around at 256 |
| `b.toNat` | the byte `b` as a `Nat` |
| `UInt8.ofNat n` | the byte with value `n % 256` |
| `b < 128` with `b : UInt8` | a comparison of two bytes; `omega` does not understand it (R3) |
| `UInt8.toNat 128` | the byte `128` as a `Nat`: the number 128, not yet evaluated (R4) |
| `0xAC` | 172, written in hexadecimal |
| `x / 128`, `x % 128` | on `Nat`: quotient (rounded down) and remainder |
| `b.toNat - 128` | subtraction on `Nat`: it stops at 0 when `b.toNat` is smaller than 128 |
| `xs ++ ys`, `b :: s` | `xs` followed by `ys`; the list with first element `b` and rest `s` |
| `List.take n s` | the first `n` elements of `s`, or all of `s` if it is shorter (`s.take n` in the source) |
| `some (x, n)`, `none` | the two forms of an `Option (Nat × Nat)`: a pair, or no result |
| `case case2` | the goal for the second branch of the function, counted from top to bottom |

---

## Part 1 · `decode_encode`

Statement: `decode (encode x ++ rest) = some (x, (encode x).length)`. Reading an encoded number gives the number
back and counts exactly its bytes. The bytes in `rest` that follow it do not matter.

### Induction along the writer

**R1 · `fun_induction coins x with | case1 x h => … | case2 x h ih => …`** changes the **goal list and the
context**. There is one goal per branch of `coins`. In each, `coins x` is already replaced by what that branch
returns, and the `if` condition is a hypothesis. The recursive call `coins (x - 50)` gives an induction hypothesis
about `x - 50`. Plain `induction x` would give one about `x - 1`, which is no use here. Placeholders:
`(P : Nat → List Nat → Prop) (x : Nat)`.

| Before | After |
|---|---|
| `⊢ P x (coins x)` | `h : x < 50 ⊢ P x [x]` |
| | `h : ¬x < 50, ih : P (x - 50) (coins (x - 50)) ⊢ P x (50 :: coins (x - 50))` |

### Bytes and numbers

**R2 · `rw [UInt8.toNat_ofNat']`** changes the **goal**. The lemma is `(UInt8.ofNat n).toNat = n % 2 ^ 8`: making a
byte from `n` keeps only the remainder by 256. Mind the `'` at the end. `omega` then removes `% 2 ^ 8` if it knows
that `n` is small. Placeholders: `(n : Nat) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P (UInt8.ofNat n).toNat` | `⊢ P (n % 2 ^ 8)` |

**R3 · `rw [UInt8.lt_iff_toNat_lt]`** changes the **goal**, or with `at h` the **context**. The lemma is
`a < b ↔ a.toNat < b.toNat`: a comparison of bytes becomes one of numbers. `rw` uses an `↔` like an equation.
Placeholders: `(a b : UInt8) (P : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ P (a < b)` | `⊢ P (a.toNat < b.toNat)` |

**R4 · `simp`, `simp at hb`** changes the **goal** or the **context**: it evaluates `UInt8.toNat 16` to `16`, and
turns `¬ … < …` into `… ≤ …`. It is the step after R3 when one side is a numeral. In the goal it also finishes a
comparison such as `¬x % 10 + 48 < 48`; if the comparison needs a hypothesis `h`, write `simp [h]`. Placeholders: `(b : UInt8) (G : Prop)`.

| Before | After |
|---|---|
| `hb : ¬b.toNat < UInt8.toNat 16 ⊢ G` | `hb : 16 ≤ b.toNat ⊢ G` |

### Running a reader

**R5 · `simp only [List.cons_append]`** changes the **goal**. The lemma is `(a :: l) ++ r = a :: (l ++ r)`. A
function that matches on `b :: s` can only run once the `::` is on the outside. Placeholders:
`{α : Type} (a : α) (l r : List α) (P : List α → Prop)`.

| Before | After |
|---|---|
| `⊢ P (a :: l ++ r)` | `⊢ P (a :: (l ++ r))` |

**R6 · `simp only [skip, if_neg hb, ht]`** changes the **goal**: it runs `skip` on one byte. `skip` unfolds it;
`if_neg hb` takes the `else` branch (`if_pos hb` with `hb : b < 16` takes the `then` branch); `ht`, the result of
the recursive call, chooses the arm of the `match`. The table does it in three steps. Placeholders: `(b : UInt8)
(t : List UInt8) (k : Nat) (hb : ¬b < 16) (ht : skip t = some k)`.

| Before | After `simp only [skip]` |
|---|---|
| `⊢ P (skip (b :: t))` | `⊢ P (if b < 16 then some 0 else match skip t with \| some k => some (k + 1) \| none => none)` |

| Then `simp only [if_neg hb]` | Then `simp only [ht]` |
|---|---|
| `⊢ P (match skip t with \| some k => some (k + 1) \| none => none)` | `⊢ P (some (k + 1))` |

If an `if` or a `match` is still in the goal afterwards, the fact that decides it is missing from the list. In
`decode` there are two `if`s in this branch, one on the byte and one on the number that comes back.

**R7 · `have e : … := by omega`, then `rw [e]`** changes the **context**, then the **goal**. `omega` proves linear
facts about `Nat`, including `/` and `%` by a fixed number. It uses every hypothesis about `Nat` in the context,
and treats something like `b.toNat` as an unknown number. Placeholders: `(x : Nat) (P : Nat → Prop)`.

| Before | After `have e` | After `rw [e]` |
|---|---|---|
| `⊢ P (x % 10 + 10 * (x / 10))` | `e : x % 10 + 10 * (x / 10) = x ⊢ P (x % 10 + 10 * (x / 10))` | `⊢ P x` |

### Worked combinations (W1, W2)

**W1.** `(coins x).sum = x`, by R1. case1 is `simp`. In case2, `rw [List.sum_cons, ih]` uses the hypothesis for
`x - 50` and `omega` finishes, because `h : ¬x < 50` is in the context.

**W2: two facts about a byte made from a number.** The byte is the character code of a decimal digit. First its
value: R2, then `omega`. Then the comparison: R3, rewrite with the value, R4.

| Before | After the first `have` | After the second `have` |
|---|---|---|
| `⊢ G` | `hv : (UInt8.ofNat (x % 10 + 48)).toNat = x % 10 + 48 ⊢ G` | `hb : ¬UInt8.ofNat (x % 10 + 48) < 48 ⊢ G` |

---

## Part 2 · `decode_sound`

Statement: if `decode s = some (x, n)`, then `s.take n = encode x ∧ n = (encode x).length`. The bytes that `decode`
read are exactly the encoding of its answer, so padded and cut-off inputs are rejected. The second half is needed:
`take` stops at the end of `s`, so the first half alone would allow an `n` that is too large.

### Induction along the reader

**R8 · `fun_induction skip l generalizing k with …`** changes the **goal list and the context**: one goal per
branch, as in R1. A hypothesis `h : skip l = some k` is split along with it. `generalizing k` puts `k` under a `∀`
in the induction hypothesis. The recursive call returns a different number than `k`, so without it the hypothesis
is useless. An arm names the pattern variables, the `if` condition, the variables and the equation of the `match`
arm, then the hypothesis. Placeholders: `(P : List UInt8 → Nat → Prop) (l : List UInt8) (k : Nat)`.

| Case | After, from `h : skip l = some k ⊢ P l k` |
|---|---|
| `case1` | `h : none = some k ⊢ P [] k` |
| `case2 b t hb` | `hb : b < 16, h : some 0 = some k ⊢ P (b :: t) k` |
| `case3 b t hb j hj ih` | `hb : ¬b < 16, hj : skip t = some j, ih : ∀ (k : Nat), skip t = some k → P t k, h : some (j + 1) = some k ⊢ P (b :: t) k` |
| `case4 b t hb hn ih` | `hn : skip t = none, h : none = some k ⊢ P (b :: t) k` |

Arms with the same proof can share a line: `| case1 | case4 => …`.

**R9 · `simp at h`**, on an equation in `Option`. `none = some p` is impossible, so it **closes** the goal.
`some (a, b) = some (x, n)` becomes two equations in the **context**. Placeholders: `(p : Nat × Nat)
(a b x n : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `h : none = some p ⊢ G` | no goals |
| `h : some (a, b) = some (x, n) ⊢ G` | `h : a = x ∧ b = n ⊢ G` |

**R10 · `obtain ⟨…, …⟩ := …`, `exact ⟨…, …⟩`.** `obtain` changes the **context**: it takes an `∧` apart. With `rfl` in place of a name it
uses the equation at once and replaces the variable everywhere. The second row applies an induction hypothesis to
chosen values. In the **goal**, `exact ⟨…, …⟩` proves an `∧` from its two halves (third row). You need it after a
`rw` that leaves `a = a ∧ b = b`: `rw` closes `a = a` by itself, but not an `∧`. Placeholders:
`(P : Nat → Nat → Prop)`, `(A B Q : Nat → Prop) (y : Nat)`, `(a b : Nat)`.

| Before | After |
|---|---|
| `h : a = x ∧ b = n ⊢ P x n` | `⊢ P a b`, with `obtain ⟨rfl, rfl⟩ := h` |
| `hd : Q y, ih : ∀ (x : Nat), Q x → A x ∧ B x ⊢ G` | `h1 : A y, h2 : B y ⊢ G`, with `obtain ⟨h1, h2⟩ := ih y hd` |
| `⊢ a = a ∧ b = b` | no goals, with `exact ⟨rfl, rfl⟩` |

### Running the writer backwards

**R11 · `rw [coins]`, then `rw [if_neg h]`** changes the **goal**: the function is unfolded once, then the branch
is chosen. All in one: `rw [coins, if_neg h]`. Prove the condition first. Placeholders: `(x : Nat)
(h : ¬x < 50) (P : List Nat → Prop)`.

| Before | After `rw [coins]` | After `rw [if_neg h]` |
|---|---|---|
| `⊢ P (coins x)` | `⊢ P (if x < 50 then [x] else 50 :: coins (x - 50))` | `⊢ P (50 :: coins (x - 50))` |

**R12 · `rw [UInt8.ofNat_toNat]`** changes the **goal**. The lemma is `UInt8.ofNat b.toNat = b`: a byte turned into
a number and back is the same byte. Plain `simp` knows this lemma too. Placeholders: `(b : UInt8) (P : UInt8 → Prop)`.

| Before | After |
|---|---|
| `⊢ P (UInt8.ofNat b.toNat)` | `⊢ P b` |

**R13 · `have h := b.toNat_lt`** changes the **context**: a byte is below 256. The lemma is `UInt8.toNat_lt`.
`omega` reads `2 ^ 8` as 256, but it does not know this bound unless you add it. Placeholders: `(b : UInt8)`.

| Before | After |
|---|---|
| `⊢ G` | `h : b.toNat < 2 ^ 8 ⊢ G` |

**R14 · `rw [List.take_succ_cons]`, `rw [List.length_cons]`** change the **goal**: they take one element out of
`take` and out of `length`. The lemmas are `(a :: l).take (m + 1) = a :: l.take m` and
`(a :: r).length = r.length + 1`. For a one-element list, `List.length_singleton` says `[a].length = 1`.
Placeholders: `{α : Type} (a : α) (l r : List α) (m : Nat) (P : List α → Nat → Prop)`.

| Before | After `rw [List.take_succ_cons]` | After `rw [List.length_cons]` |
|---|---|---|
| `⊢ P (List.take (m + 1) (a :: l)) (a :: r).length` | `⊢ P (a :: List.take m l) (a :: r).length` | `⊢ P (a :: List.take m l) (r.length + 1)` |

### Worked combinations (W3, W4)

**W3.** `skip l = some k → k < l.length`, by R8 with R9 in every case, and `obtain rfl := h` (R10) for the single equation that is
left. In case3 the call returned `j`, so the hypothesis is used at `j`: `ih j hj`; then R14 and `omega`.

**W4: put a byte together from its digits.** Here they are the two hexadecimal ones. State the arithmetic for
`b.toNat` (R7), rewrite, then R12:

```lean-goal
⊢ UInt8.ofNat (16 * (b.toNat / 16) + b.toNat % 16) = b
⊢ UInt8.ofNat b.toNat = b
```

---

## Traps

- `omega` ignores `hb : b < 128` when `b` is a `UInt8`. It reports no type problem, only "omega could not prove the
  goal". Convert first (R3), and evaluate `UInt8.toNat 128` too (R4), or `omega` treats it as an unknown number.
- Do not give `encode` to `simp` when its argument is not a numeral. The equation of `encode` contains `encode`
  again, so `simp` unfolds it forever: "maximum recursion depth has been reached". Use R11.
- `fun_induction decode s` without `generalizing x n` gives an `ih` about the old `x` and `n` only. Then `ih y`
  fails with "Application type mismatch".
- If `omega` fails on one of the facts of case4, compare your context with what the fact needs: `128 ≤ b.toNat`,
  `b.toNat < 2 ^ 8` (R13) and `¬y = 0`. The last one is the padding test of `decode`. Without it the value could be
  below 128, and `encode` would write a single byte.
- `rw [e]` needs the left side of `e` to appear in the goal exactly as written. In `decode_encode`, `simp only`
  leaves `x % 128 + 128 - 128 + 128 * (x / 128)`, with the `+ 128 - 128` still in it.
- The banned `grind` would finish both cases of `decode_encode` once it has `decode` and the byte lemmas. The
  exercise is to see which facts it needs.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction along a function | `fun_induction f x with \| case1 x h => … \| case2 x h ih => …` | R1 |
| the same, hypothesis for every `k` | `fun_induction f l generalizing k with …` | R8 |
| value of a byte made from `n` | `rw [UInt8.toNat_ofNat']; omega` | R2 |
| byte comparison → `Nat` comparison | `rw [UInt8.lt_iff_toNat_lt]` (`at h`), then `simp` (`at h`) | R3, R4 |
| bound of a byte | `have h := b.toNat_lt` | R13 |
| `UInt8.ofNat b.toNat → b` | `rw [UInt8.ofNat_toNat]` | R12 |
| run a reader on its first byte | `simp only [List.cons_append, f, if_neg hb, ih]` | R5, R6 |
| unfold a function once | `rw [f, if_neg h]` | R11 |
| facts with `/` and `%` | `have e : … := by omega`, then `rw [e]` | R7 |
| `none = some _`, `some _ = some _` | `simp at h` | R9 |
| split `∧`, substitute | `obtain ⟨rfl, rfl⟩ := h` | R10 |
| close `a = a ∧ b = b` | `exact ⟨rfl, rfl⟩` | R10 |
| one element out of `take`, `length` | `rw [List.take_succ_cons, List.length_cons]` | R14 |
