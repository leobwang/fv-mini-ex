# M253 · Constant-time byte comparison: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): lists, pattern-matching definitions, `induction`,
`cases`, `exact`, `rw`, `simp`, `rfl`, `decide`. E149: `BitVec n` (an `n`-bit word) and XOR `^^^`.
**New here:** a *timing side channel*. An attacker who can only measure how long a comparison takes learns
where the first mismatching byte is, and so can guess a secret (a password hash, a MAC tag) byte by byte.
A *constant-time* comparison takes the same time for every input of a given length. Time is modelled as a
cycle counter (a `Nat`) with a fixed cost per step; there is no cache and no speculation. Technically:
induction on a loop whose accumulators change at every step (so the induction must be *generalized*),
`omega` for the cycle arithmetic, two `BitVec` lemmas about zero words, and turning a `Bool` result into a
`Prop`. Core Lean only, no Mathlib.

The objects, all frozen in the spec:

- A byte string is `List (BitVec 8)`. `0#8` is the zero byte; `x ^^^ y` is bitwise XOR (zero exactly when
  `x = y`), `u ||| v` is bitwise OR (zero exactly when both are zero).
- `earlyEq a b : Bool × Nat`: the answer and the cycle count of a `memcmp`-style comparison. It costs 3
  cycles per compared byte and 2 to return, and stops at the first mismatch.
- `ctLoop a b acc cyc`: the constant-time loop. Per byte pair it ORs `x ^^^ y` into the accumulator `acc`
  and adds 3 to the cycle counter `cyc`; it never branches on the bytes.
- `ctEq a b`: runs `ctLoop a b 0#8 0`, then tests the accumulator against `0#8` (`==`) and returns
  (2 more cycles).
- The three theorems: `early_leaks` (the early-exit compare leaks through time), `ct_cycles` (the
  constant-time compare's time depends only on the public length) and `ct_correct` (it still gives the
  right answer, so a constant `false` would not do).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed.
- `P`, `Q` and `G` are "the rest of your goal". The step changes only the part shown.
- Entries use the guide's toy objects, **not** the exercise's: `dot xs ys s t` walks two lists in step,
  adding `x * y` to a sum `s` and 2 to a clock `t` per pair (it plays the role of `ctLoop`, with `s` for
  `acc` and `t` for `cyc`); `ticks l t` is a one-list clock; `zeros l` counts the leading zero words of a
  `List (BitVec 4)` (it plays the role of `earlyEq` for `decide`).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `(ctEq a b).fst`, `(ctEq a b).snd` | `(ctEq a b).1` (the answer) and `(ctEq a b).2` (the cycles): Lean prints `.1` as `.fst` and `.2` as `.snd` |
| `0#8` | the zero byte: the `BitVec 8` with value 0 |
| `(ctLoop a b (0#8) 0).snd + 2` | what `(ctEq a b).2` unfolds to (R6) |
| `acc \|\|\| x ^^^ y` | `acc \|\|\| (x ^^^ y)`: `^^^` binds tighter than `\|\|\|`, so Lean drops the brackets |
| `ih : ∀ (b : List (BitVec 8)) (acc : BitVec 8) (cyc : Nat), xs.length = b.length → …` | the IH after `generalizing b acc cyc` (R2): usable at any `b`, `acc`, `cyc` |
| `case nil`, `case cons` | the goals after `induction a`; after `cases b` inside them, `case cons.nil`, `case cons.cons`, … |
| `h : [].length = b.length` | the length premise in the `nil` case; `[].length` computes to `0` |
| `x == 0#8` | the `Bool` test "is `x` zero?" (`true` or `false`), not the `Prop` `x = 0#8` |
| `decide (a = b)` | the `Bool` that is `true` exactly when `a = b` |
| `((ctLoop a b (0#8) 0).fst == 0#8) = decide (a = b)` | `ct_correct` after unfolding `ctEq`: an equation between two `Bool`s |

---

## Part 1 · `early_leaks`

Statement: there are a secret `a` and two guesses `b`, `b'` of the same length as `a` such that `earlyEq`
gives the same answer for both guesses but takes a different number of cycles. So the time tells the
attacker something the answer does not.

`refine ⟨[…], […], […], ?_⟩` (TACTIC_STATES: `refine ⟨x, ?_⟩`) gives the three lists. Which ones is the
whole problem: `earlyEq` stops at the first mismatch, so choose one guess that differs early and one that
differs late.

**R1 · `decide`** closes the **goal**: with concrete lists, every function application can be run, and
`decide` runs them and checks the `=`, `≠`, `∧`. Numerals in a `List (BitVec 4)` (or `BitVec 8`) are
words. It fails on the `∃` itself (no way to search all lists): give the witnesses first.

| Before | After |
|---|---|
| `⊢ zeros [0, 5] = zeros [0, 9] ∧ zeros [0, 0] ≠ zeros [3, 0]` | ∅ |

---

## Part 2 · `ct_cycles`

Statement: for `a`, `b` of equal length (`h`), `(ctEq a b).2 = 3 * a.length + 2`. The time depends on the
length only, never on the bytes.

`h` is load-bearing in both `ct` theorems. A real constant-time compare assumes the length is public and the
same for both strings. `ctLoop` stops at the shorter list, so without `h` the answer can be wrong:
`ctEq [0#8] []` is `(true, 2)`, which says a one-byte string equals the empty one.

`ctEq` calls `ctLoop` with `acc = 0#8` and `cyc = 0`, and each loop step changes both. An induction on the
theorem as stated would give an IH about `0#8` and `0` only, which the recursive call cannot use. So prove a
**helper** about `ctLoop a b acc cyc` for every `b`, `acc`, `cyc` (the SKELETON gives its statement), then
the theorem is the helper at `0#8` and `0`.

### The induction

**R2 · `induction a generalizing b s t with`** changes the **goal list**: one goal per constructor of `a`.
`generalizing` first puts `b`, `s`, `t` (and `h`, which mentions `b`) back into the goal, so the IH is a
statement for EVERY `b`, `s`, `t`, with `h`'s statement as a premise. Placeholders:
`(Q : List Nat → List Nat → Nat → Nat → Prop) (a b : List Nat) (s t : Nat)`.

| Before | After |
|---|---|
| `h : a.length = b.length ⊢ Q a b s t` | `h : [].length = b.length ⊢ Q [] b s t` |
| | `ih : ∀ (b : List Nat) (s t : Nat), xs.length = b.length → Q xs b s t, h : (x :: xs).length = b.length ⊢ Q (x :: xs) b s t` |

The `nil` case of the cycle helper is closed by unfolding the loop: `simp [ctLoop]` (TACTIC_STATES:
`simp [d₁]`).

**R3 · `cases b with`** changes the **goal list**: the goal for `b = []` and for `b = y :: ys`.
Placeholders: `(Q : List Nat → Prop) (b : List Nat)`.

| Before | After |
|---|---|
| `⊢ Q b` | `⊢ Q []` |
| | `y : Nat, ys : List Nat ⊢ Q (y :: ys)` |

### The length premise

**R4 · `simp at h`** closes the **goal** when `h` is an impossible length equation: `simp` computes both
lengths, `h` becomes `False`, and a `False` hypothesis proves anything. Placeholders:
`(x : Nat) (xs : List Nat) (G : Prop)`.

| Before | After |
|---|---|
| `h : (x :: xs).length = [].length ⊢ G` | ∅ |

**R5 · `simp at h`** changes the **context** when both lists are non-empty: it strips one element from each
side. This is the premise the IH wants. Placeholders: `(x y : Nat) (xs ys : List Nat) (G : Prop)`.

| Before | After |
|---|---|
| `h : (x :: xs).length = (y :: ys).length ⊢ G` | `h : xs.length = ys.length ⊢ G` |

### One loop step and the IH

**R6 · `simp only [f]`** changes the **goal**: `f` applied to constructors is replaced by that arm of `f`.
On `dot (x :: xs) (y :: ys) s t` that is one loop step. On a non-recursive `f` such as `ctEq` it unfolds the
body, and `simp only` also computes `(u, v).2` to `v`. Placeholders:
`(x y : Nat) (xs ys : List Nat) (s t : Nat) (P : Nat × Nat → Prop)`, `f := dot`.

| Before | After |
|---|---|
| `⊢ P (dot (x :: xs) (y :: ys) s t)` | `⊢ P (dot xs ys (s + x * y) (t + 2))` |

**R7 · `rw [ih ys _ _ h]`** changes the **goal**: the generalized IH is applied to `b := ys`, `_` for `s`
and `t`, and the premise `h`. `rw` fills each `_` from the goal: here `s + x * y` and `t + 2`, the NEW
values. A proved lemma is applied the same way (name, then its arguments in order): that is how the helper
is used in the theorem, at `0#8` and `0`. Placeholders: `(P : Nat → Prop)`, the rest as in R6.

| Before | After |
|---|---|
| `ih : ∀ (b : List Nat) (s t : Nat), xs.length = b.length → (dot xs b s t).snd = t + 2 * xs.length, h : xs.length = ys.length ⊢ P (dot xs ys (s + x * y) (t + 2)).snd` | `⊢ P (t + 2 + 2 * xs.length)` |

### The arithmetic

**R8 · `rw [List.length_cons]`** changes the **goal**. The lemma is
`List.length_cons : (a :: as).length = as.length + 1`. Placeholders: `(x : Nat) (xs : List Nat) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P (x :: xs).length` | `⊢ P (xs.length + 1)` |

**R9 · `omega`** closes a **goal** of linear arithmetic over `Nat` or `Int`: `+`, `-`, multiplication by a
numeral, `=`, `≤`, `<`, and hypotheses of the same kind. Every other term (`xs.length`, `f x`) is an
unknown number, so `xs.length` and `(x :: xs).length` are two unrelated unknowns until R8. Placeholders:
`(t n : Nat)`.

| Before | After |
|---|---|
| `⊢ t + 2 + 2 * n = t + 2 * (n + 1)` | ∅ |

W1 in the guide chains R2, R6, R7, R8 and R9 on the one-list clock `ticks`; with two lists, add R3, R4 and
R5 (W2 shows those three).

---

## Part 3 · `ct_correct`

Statement: for `a`, `b` of equal length, `(ctEq a b).1 = decide (a = b)`: the answer is `true` exactly
when the strings are equal.

The same problem as in Part 2: prove a helper about `ctLoop` for every `b`, `acc`, `cyc`, by the same
R2 → R3 → R4/R5 → R6 → R7 chain. Its statement (in the SKELETON) says the final accumulator is zero exactly
when the start value `acc` is zero and the lists are equal. Unlike Part 2, the `nil` case also needs
`cases b`: `[] = b` is not true for every `b`.

### Zero words

**R10 · `rw [BitVec.or_eq_zero_iff]`** changes the **goal**. The lemma is
`BitVec.or_eq_zero_iff : x ||| y = 0#w ↔ x = 0#w ∧ y = 0#w`. Placeholders:
`{w : Nat} (u v : BitVec w) (P : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ P (u \|\|\| v = 0#w)` | `⊢ P (u = 0#w ∧ v = 0#w)` |

**R11 · `rw [BitVec.xor_eq_zero_iff]`** changes the **goal**. The lemma is
`BitVec.xor_eq_zero_iff : x ^^^ y = 0#w ↔ x = y`. Placeholders as in R10.

| Before | After |
|---|---|
| `⊢ P (u ^^^ v = 0#w)` | `⊢ P (u = v)` |

### Lists and `∧`

**R12 · `rw [List.cons_eq_cons]`** changes the **goal**. The lemma is
`List.cons_eq_cons : a :: l = b :: l' ↔ a = b ∧ l = l'`. Placeholders:
`(x y : Nat) (xs ys : List Nat) (P : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ P (x :: xs = y :: ys)` | `⊢ P (x = y ∧ xs = ys)` |

**R13 · `rw [and_assoc]`** changes the **goal**: `and_assoc : (a ∧ b) ∧ c ↔ a ∧ b ∧ c` regroups the first
match. When the goal then reads `X ↔ X`, `rw` closes it by itself (it tries `rfl` after rewriting).
Placeholders: `(A B C : Prop) (P : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ P ((A ∧ B) ∧ C)` | `⊢ P (A ∧ B ∧ C)` |

### From `Bool` to `Prop`

`ctEq` answers with a `Bool` (`==`), and the theorem compares it with the `Bool` `decide (a = b)`. The
helper is about `Prop`s (`=`, `↔`). Two entries move between the two.

**R14 · `rw [Bool.eq_iff_iff]`** changes the **goal**. The lemma is
`Bool.eq_iff_iff : a = b ↔ (a = true ↔ b = true)` for `a b : Bool`. Placeholders: `(p q : Bool)`.

| Before | After |
|---|---|
| `⊢ p = q` | `⊢ p = true ↔ q = true` |

**R15 · `rw [beq_iff_eq, decide_eq_true_iff]`** changes the **goal**. The lemmas are
`beq_iff_eq : (a == b) = true ↔ a = b` (for types with a lawful `==`, which `Nat` and `BitVec 8` have) and
`decide_eq_true_iff : decide p = true ↔ p`. Placeholders: `(n m : Nat) (Q : Prop) [Decidable Q]`; the
`[Decidable Q]` shows up as `inst✝` in the infoview.

| Before | After |
|---|---|
| `⊢ (n == m) = true ↔ decide Q = true` | `⊢ n = m ↔ Q` |

W3 in the guide chains R14 and R15. After them, rewrite with the helper at `0#8` and `0` (as in R7); what
is left has `0#8 = 0#8` in it, which `simp` (TACTIC_STATES) clears.

## Traps

- **Choose the witnesses by the mismatch position.** Two guesses that differ from `a` at the same position
  take the same time: with `[1, 0]` and `[2, 0]` against `[0, 0]`, `decide` reports "Tactic `decide` proved
  that the proposition … is false". `decide` on the `∃` itself gives "failed to synthesize Decidable".
- **Generalize all three of `b`, `acc`, `cyc`.** Without `generalizing`, `rw [ih ys _ _ h]` gives
  "Application type mismatch": the IH is about the original `b` only. Generalizing `b` alone gives
  "Function expected": the IH then has no `acc` and `cyc` arguments to give.
- **Feed the IH its premise.** `rw [ih]` with no arguments rewrites, but leaves `xs.length = ys.length` as a
  new goal (`case cons.cons.h`). Shorten `h` with R5 first, then pass it.
- **Unfold before rewriting.** Without R6, `rw [ih ys _ _ h]` fails with "Did not find an occurrence of the
  pattern": the goal still says `ctLoop (x :: xs) (y :: ys) acc cyc`. In the theorem, `rw` with the helper
  fails the same way until `ctEq` is unfolded.
- **`omega` does not know `List.length`.** Before R8, `omega` reports "omega could not prove the goal":
  `xs.length` and `(x :: xs).length` are unrelated unknowns to it.
- **Write `0#8`, not `0`, in your helper.** `ctEq` uses `0#8`. With `acc = 0` in the helper's statement,
  `rw [BitVec.or_eq_zero_iff]` reports "Did not find an occurrence of the pattern", and so does rewriting
  `ct_correct` with that helper.
- **Do the OR before the XOR.** `x ^^^ y = 0#8` does not occur until R10 has split `acc ||| x ^^^ y = 0#8`,
  so R11 first fails with "Did not find an occurrence of the pattern".
- **`beq_iff_eq` wants `= true`.** On `(… == 0#8) = decide (a = b)`, `rw [beq_iff_eq]` cannot find
  `(?a == ?b) = true` and `simp only [beq_iff_eq]` makes no progress. Apply R14 first.
- **Banned:** `grind`, `try?`, `simp_all` and `aesop`. None of them closes a theorem as stated, but once the
  helpers are written, `try?` and `induction … <;> cases b <;> grind [ctLoop]` close the cycle helper, and
  `induction … <;> cases b <;> simp_all [ctLoop, BitVec.or_eq_zero_iff, and_assoc]` closes the zero helper:
  the generalized induction this problem teaches. `aesop` needs Mathlib, which this problem does not import,
  but with `import Mathlib` added, `aesop (add norm simp [ctLoop, BitVec.or_eq_zero_iff, and_assoc])` in
  place of `simp_all` closes the zero helper too.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| give the secret and both guesses | `refine ⟨…, …, …, ?_⟩`: an early and a late mismatch | TACTIC_STATES |
| check a statement about concrete lists | `decide` | R1 |
| induction with an IH for every `b`, `acc`, `cyc` | `induction a generalizing … with` | R2 |
| split the second list | `cases b with \| nil => … \| cons y ys => …` | R3 |
| an impossible length premise | `simp at h` | R4 |
| shorten a length premise | `simp at h` | R5 |
| one loop step / unfold `ctEq` | `simp only [f]` | R6 |
| use the IH or a helper | `rw [ih ys _ _ h]`, `rw [helper … h]` | R7 |
| `(x :: xs).length` | `rw [List.length_cons]` | R8 |
| finish the cycle arithmetic | `omega` | R9 |
| `u \|\|\| v = 0#8` | `rw [BitVec.or_eq_zero_iff]` | R10 |
| `u ^^^ v = 0#8` | `rw [BitVec.xor_eq_zero_iff]` | R11 |
| `x :: xs = y :: ys` | `rw [List.cons_eq_cons]` | R12 |
| `(A ∧ B) ∧ C` | `rw [and_assoc]` | R13 |
| a `Bool` equation | `rw [Bool.eq_iff_iff]` | R14 |
| `(… == …) = true`, `decide … = true` | `rw [beq_iff_eq, decide_eq_true_iff]` | R15 |
| see the state | infoview | |
