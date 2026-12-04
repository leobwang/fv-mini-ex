# M322 · Write a SECDED(8,4) decoder: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033) and E169 (Hamming(7,4) syndromes): bits `ZMod 2`, words
`Fin n → ZMod 2`, the syndrome `H *ᵥ c`, a flip `+ Pi.single j 1`, and `revert` + `decide` over every
message. **New here:** writing a `def` whose result is an inductive verdict type: `let`, `if` on bit
vectors, the column search `List.finRange` + `List.find?`, `match` on an `Option`; and `revert` carrying a
hypothesis `i ≠ j` into the goal.

**The model (topic 21's ECC).** A memory word stores 4 data bits as 8 bits. Positions are counted from 0
in Lean and from 1 in the Hamming layout: Lean position `j < 7` is Hamming position `j + 1`, and Lean
position 7 is the extra overall-parity bit. Rows 0–2 of `H8` are E169's Hamming(7,4) checks (column
`j < 7` is `j + 1` in binary, least significant bit in row 0) with a `0` at position 7; row 3 is all ones,
so the syndrome's bit `s 3` is the XOR of all eight bits. `enc8 m` is E169's codeword followed by its
parity `m 0 + m 1 + m 2` (the XOR of the first seven bits), so every codeword has syndrome `0`.
SECDED means single error correction, double error detection. The spec writes the equality test on `Res`
by hand (`instDecidableEqRes`, with `decidable_of_iff`), because the derived one gets stuck inside
`decide` (Traps).

## How to read an entry

Each entry is one tactic, one lemma used with `rw`, or one term construct. It says what changes (**goal**,
**context**, or **goal list**; a term construct changes the def you are writing), lists the placeholders
with their types, then shows the proof state, or the value, before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ZMod 2 → Prop`, or `P : Fin 3 → Fin 3 → Prop` in R9). The step
  changes only the part inside `P (…)`, wherever it sits in a larger goal.
- Placeholders are written as Lean binders: `(v : Fin 2 → ZMod 2)` is a 2-bit word, `(i j : Fin 3)` are
  positions, `(o : Option (Fin 4))` is a position or nothing.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `ZMod 2` | the integers mod 2, `{0, 1}`: one bit. `+` is XOR and `1 + 1 = 0` |
| `Fin 8 → ZMod 2` | an 8-bit word; `r j` is the bit at Lean position `j` (Hamming position `j + 1` for `j < 7`) |
| `Fin 4 → ZMod 2` | a 4-bit message `m 0, m 1, m 2, m 3` |
| `Matrix (Fin 4) (Fin 8) (ZMod 2)` | 4×8 bit matrices: 4 check rows, one column per position |
| `!![a, b; c, d]`, `![a, b, c]` | a matrix literal (`;` separates rows) and a vector literal (entry `0` first) |
| `H8 *ᵥ r` | the syndrome: entry `i` is the XOR of the bits that row `i` checks. Needs `open Matrix` |
| `s 3` | entry 3 of the syndrome: the parity of all eight bits |
| `fun i => H8 i j` | column `j` of `H8`, as a vector indexed by the row `i` |
| `Pi.single j 1` | the word with a single `1` at position `j`; `r + Pi.single j 1` is `r` with bit `j` flipped (R6) |
| `List.finRange 8` | the list `[0, 1, …, 7]` of all positions (R3) |
| `l.find? p` | the first element of `l` satisfying `p`: `some x`, or `none` (R4) |
| `Res.ok m`, `Res.corrected m`, `Res.detected` | how the infoview prints `.ok m`, `.corrected m`, `.detected` (R7) |
| `Out.clean b` | the same for the guide's own verdict type `Out` |
| `∀ (m : Fin 4 → ZMod 2) (j : Fin 8), …` | a statement about all 16 messages and 8 positions: 128 cases for `decide` (R10) |
| `i ≠ j → …` | a premise: the cases with `i = j` are true at once |

---

## Part 1 · `decode`

Statement: the body of `def decode (r : Fin 8 → ZMod 2) : Res`. The three theorems pin it down on every
word that is a codeword with at most two flipped bits, which is all 256 words. Designing it is the
exercise: do it on paper first (SKELETON · decode). The facts to work from are a codeword's syndrome,
`0`, and E169's `received_syndrome`: a flip at `j` adds column `j` of `H8`, `fun i => H8 i j`, to the
syndrome. From those, work out the syndrome of each kind of received word and which of its entries
separates one flip from two. The entries below are the pieces of Lean you will need.

### Writing the def

**R1 · `let s := e`** is a **term**: it names a value once, and the rest of the body may use `s` for `e`.
Placeholders: `(v : Fin 2 → ZMod 2)`; the guide's `twice v` is `let w := v + v; w + v`.

| Before | After |
|---|---|
| `twice ![1, 0]` | `![1, 0]` (by `decide`) |

**R2 · `if v = 0 then … else if v k = 0 then … else …`** is a **term**: a branch on a bit vector. `v = 0`
(every entry zero) and `v 1 = 0` (entry 1 is zero) are `Prop`s, and `if` accepts them because equality of
bits and of bit vectors `Fin n → ZMod 2` is decidable. Placeholders: `(v : Fin 2 → ZMod 2)`.

| Before | After |
|---|---|
| `kind ![0, 0]`, `kind ![1, 0]`, `kind ![0, 1]` | `0`, `1`, `2` (by `decide`) |

**R3 · `List.finRange n`** is a **term**: the list of all positions `0, 1, …, n - 1`, each of type `Fin n`.

| Before | After |
|---|---|
| `List.finRange 3` | `[0, 1, 2]` (by `decide`) |

**R4 · `l.find? p`** is a **term**: the first element of `l` satisfying `p`, as an `Option`. `p` returns a
`Bool`; a decidable `Prop`, such as `2 < j.val` or an equation of two vectors `(fun i => M i j) = s`, is
turned into one by itself. Placeholders: `(l : List (Fin 4))`, `(p : Fin 4 → Bool)`.

| Before | After |
|---|---|
| `(List.finRange 4).find? (fun j => 2 < j.val)` | `some 3` (by `decide`) |
| `(List.finRange 4).find? (fun j => 5 < j.val)` | `none` (by `decide`) |

**R5 · `match o with | some x => … | none => …`** is a **term**: one arm per case of an `Option`. Both arms
are required, even when one cannot happen, and each returns the def's result type. After a search, the
`none` arm may be unreachable on the words you care about, but it still needs a value. Placeholders: `(o : Option (Fin 4))`.

| Before | After |
|---|---|
| `orZero (some 2)`, `orZero none` | `3`, `0` (by `decide`) |

**R6 · `r + Pi.single j 1`** is a **term**: `r` with bit `j` flipped. To see why, `rw [Pi.add_apply]` splits
entry `i` of the sum, and `rw [Pi.single_apply]` turns `Pi.single j 1 i` into `if i = j then 1 else 0`:
those change the **goal**. Flipping twice restores `r`, since `1 + 1 = 0`, so adding `Pi.single j 1` to the
received word undoes the error at `j`. Placeholders: `(r : Fin 3 → ZMod 2) (i j : Fin 3)`.

| Before | After `rw [Pi.add_apply]` | After `rw [Pi.single_apply]` |
|---|---|---|
| `⊢ P ((r + Pi.single j 1) i)` | `⊢ P (r i + Pi.single j 1 i)` | `⊢ P (r i + if i = j then 1 else 0)` |

**R7 · `.c x`** is a **term**: constructor `c` of the expected type, written without the type's name. In
a def whose result type is `Res`, `.ok m` means `Res.ok m`. The infoview prints the full name. Placeholders:
the guide's `Grade` with constructors `pass (score : ℕ)` and `fail`.

| Before | After |
|---|---|
| `grade 7`, `grade 2` | `.pass 7`, `Grade.fail` (by `decide`) |

**R8 · `example : f w = v := by decide`** tests a def on one concrete input: `decide` evaluates `f w` and
compares it with `v`. Test `decode` on a codeword, on one flip and on two flips before you start the
proofs; a failing test names the input.

| Before | After |
|---|---|
| `kind ![1, 1]` | `2` (by `decide`) |

**W1: a single-error decoder for the 3-bit repetition code.** `R = !![1, 1, 0; 0, 1, 1]` and
`rep b = ![b, b, b]`. Its columns `(1, 0)`, `(1, 1)`, `(0, 1)` are distinct and nonzero, so the syndrome
locates one flip. `fix` uses R1, R2, R3 + R4 (search the column equal to `s`), R5, R6 (flip it back,
then read bit 0) and R7, with `Out = clean b | fixed b | lost` as its verdict type. W2 tests it on one
word (R8): `fix ![1, 0, 1] = .fixed 1`.

**W4: why SECDED needs a parity row.** `fix` has no way to tell one flip from two:
`rep 0 + Pi.single 0 1 + Pi.single 1 1 = ![1, 1, 0]` is one flip away from `rep 1`, and
`fix` returns `.fixed 1`, a wrong bit, without warning. In `H8` the all-ones row 3 tells the two apart.

---

## Part 2 · `decode_codeword`

Statement: `decode (enc8 m) = .ok m` for every message `m`: a stored word that nothing disturbed is
read back unchanged. Once `decode` is written, this is a check of 16 cases.

**R9 · `revert m`** changes the **context and the goal**: `m` leaves the context, and the goal becomes a
statement about every `m` (E169's R1). The entry's example shows the general form in Part 4.

**R10 · `decide`** **closes** a statement `∀ (v : Fin n → ZMod 2) (j : Fin k), …` by checking every case:
each variable ranges over a finite type, and the body can be computed. It refuses a goal with the
variables still in the context (R9 first). The guide's example closes
`⊢ ∀ (v : Fin 2 → ZMod 2) (i j : Fin 2), i ≠ j → v + Pi.single i 1 + Pi.single j 1 ≠ v`.

**W3: the repetition code's codewords**, R9 then R10:

```lean-goal
⊢ fix (rep b) = Out.clean b
⊢ ∀ (b : ZMod 2), fix (rep b) = Out.clean b
```

---

## Part 3 · `decode_single`

Statement: `decode (enc8 m + Pi.single j 1) = .corrected m` for every message `m` and position `j`: one
flipped bit, data bit or check bit, is corrected. 16 × 8 = 128 cases: `revert m j` (R9), then `decide`
(R10).

**W3, second half: one flip on the repetition code**, the same two steps:

```lean-goal
⊢ fix (rep b + Pi.single j 1) = Out.fixed b
⊢ ∀ (b : ZMod 2) (j : Fin 3), fix (rep b + Pi.single j 1) = Out.fixed b
```

---

## Part 4 · `decode_double`

Statement: `decode (enc8 m + Pi.single i 1 + Pi.single j 1) = .detected` whenever `i ≠ j`: two flipped
bits are reported, never "corrected" into a wrong message (compare W4). The hypothesis `hij : i ≠ j`
mentions `i` and `j`, so it cannot stay in the context once they leave it.

**R9 · `revert i j`** changes the **context and the goal**: `i`, `j` and every hypothesis that mentions
them leave the context, and the goal gains `∀ (i j : Fin 3), i ≠ j → …`. Write `revert m i j` to move all
three variables; `hij` comes along by itself. Placeholders: `(P : Fin 3 → Fin 3 → Prop) (i j : Fin 3)`.

| Before | After |
|---|---|
| `i j : Fin 3, hij : i ≠ j ⊢ P i j` | `⊢ ∀ (i j : Fin 3), i ≠ j → P i j` |

Then **R10 · `decide`** checks the 16 × 8 × 8 = 1024 cases; the 128 with `i = j` pass at once because their
premise `i ≠ j` is false. It takes 5–10 s with a syndrome-driven decoder (Traps).

---

## Traps

- **`deriving DecidableEq` on a type whose constructor holds a function** (`ok (m : Fin 4 → ZMod 2)`)
  builds an instance that `decide` cannot evaluate: `decide` on `∀ m, decode (enc8 m) = Res.ok m` stops with
  "reduction got stuck at the `Decidable` instance `⋯ ▸ isTrue ⋯`". The derived test compares the
  two messages and then rewrites with the proof that they are equal, and two functions that are equal
  entry by entry are not literally the same term. That is why the spec writes `instDecidableEqRes` with
  `decidable_of_iff`. A payload such as `ZMod 2` or `ℕ` (the guide's `Out`, `Grade`) is fine.
- **`decide` is fast enough only for a syndrome-driven decoder.** A correct decoder that searches the 16
  messages for one with `enc8 m = r` (then with `enc8 m = r + Pi.single j 1` for each `j`) passes
  `decode_codeword` and `decode_single`, but `decide` on `decode_double` stops with "(deterministic)
  timeout at `whnf`, maximum number of heartbeats (200000)", and the limit may not be raised. Compute
  the syndrome once and branch on it.
- **`decide` refuses a goal with a variable in the context** ("Expected type must not contain free
  variables"). `revert` first (R9), or write `decide +revert`.
- **Applying a sum of words to a position** needs a type: `(r + Pi.single j 1) 0` alone gives "Function
  expected"; write `(r + Pi.single j 1 : Fin 3 → ZMod 2) 0`. Inside `data (r + Pi.single j 1)` the type
  is known and nothing is needed.
- **Flip back before reading the data.** The flipped bit may be one of positions 2, 4, 5, 6; `data r`
  would deliver it uncorrected.
- **Positions are counted from 0 in Lean** and from 1 in the Hamming layout: Lean's `j < 7` is Hamming
  position `j + 1`, and Lean position 7 is the overall parity bit. `enc8`'s parity bit is `m 0 + m 1 + m 2`:
  the other terms cancel in pairs, `1 + 1 = 0`.
- **A ℕ is not cast to `Fin 8` by itself**: `(n : Fin 8)` with `n : ℕ` is a type mismatch at this Mathlib.
  The column search (R3, R4) needs no arithmetic on positions; if you compute a position, use
  `Fin.ofNat 8 n` (wraps modulo 8).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name a value once | `let s := e` | R1 |
| branch on a bit vector or one of its bits | `if v = 0 then … else if v k = 0 then … else …` | R2 |
| all positions of `Fin n` | `List.finRange n` | R3 |
| the first position whose column of `M` is `s` | `(List.finRange n).find? (fun j => (fun i => M i j) = s)` | R4 |
| use an `Option` | `match o with \| some j => … \| none => …` | R5 |
| flip bit `j` of `r` | `r + Pi.single j 1` | R6 |
| build a value of an inductive type | `.c x` (`.pass 7`, `.fail`) | R7 |
| test a def on one input | `example : f w = v := by decide` | R8 |
| move variables (and the hypotheses on them) into the goal | `revert x y` | R9 |
| check every case | `decide` | R10 |
| see the state | infoview | |
