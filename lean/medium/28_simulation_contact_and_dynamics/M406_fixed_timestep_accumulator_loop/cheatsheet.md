# M406 · Fix your timestep: the accumulator loop is frame-rate independent: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular induction on lists. E193 (a simulation as a fold) is
a good warm-up but not needed. **New here:** a function defined by *well-founded recursion* (it calls itself on a
smaller number that is not the predecessor), strong induction, induction that generalizes a variable, and the
lemmas about `/` and `%` on `ℕ`.

Each `sorry` in `problem.lean` is replaced by `by`, followed by your tactics on indented lines.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`.
- `G` is any goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `h` | the physics time step, in clock ticks (a natural number, not a hypothesis) |
| `acc` | the accumulator: ticks that have passed but are not yet simulated |
| `drain h acc` | the pair (number of physics steps run, ticks left over) |
| `frame h f (s, acc) dt` | the pair (state, accumulator) after one frame that took `dt` ticks |
| `runFrames h f (s, acc) dts` | that pair after one frame for each element of `dts` |
| `f^[n] s` | `f` applied `n` times to `s` |
| `a / h`, `a % h` | quotient (rounded down) and remainder of natural numbers |
| `dts.sum` | the sum of the list: the total time that passed |
| `have r := e; b` | a `let` as `rw [drain]` leaves it: `b`, where `r` stands for `e` |
| `r.1`, `r.2` | first and second component of the pair `r` |
| `∀ m < n, Q m` | short for `∀ m, m < n → Q m` |

**Example.** With `h = 16`, frames of 20, 5 and 30 ticks run 1, 0 and 2 physics steps and leave 4, 9 and 7 ticks.
One frame of 55 ticks runs 3 steps and leaves 7. Both runs apply `f` three times.

**What the model leaves out.** Time is a whole number of ticks, so nothing is rounded; with floating-point frame
times the third theorem can fail. Real loops often limit the number of steps per frame, so that a slow frame
does not cause even more work (the "spiral of death"). Such a limit drops time, and then the result can depend
on the frames. Nor does the model draw a state interpolated between two physics steps.

---

## Part 1 · `drain_eq_div_mod`

Statement: the loop started at `acc` runs `acc / h` steps and leaves `acc % h`. The proof has the shape of the
recursion: assume the claim for smaller accumulators (R1), unfold once (R2), split on the test (R3).

The guide's recursive function is `halvings n`: how often `n` can be halved before it drops to 1 or 0. Its body is
`if 1 < n then halvings (n / 2) + 1 else 0`.

**R1 · `induction n using Nat.strong_induction_on with`** changes the **context**: it adds `ih`, the claim for
*every* smaller number. There is one case, named `_`, and no separate case for 0. Placeholders:
`(Q : ℕ → Prop) (n : ℕ)`. Write it as

```lean
induction n using Nat.strong_induction_on with
| _ n ih =>
  …
```

The guide writes `=> ?_` instead, which postpones the proof to the lines below the block.

| Before | After |
|---|---|
| `n : ℕ ⊢ Q n` | `n : ℕ, ih : ∀ m < n, Q m ⊢ Q n` |

**R2 · `rw [halvings]`** changes the **goal**: one call becomes the body of the function, once. This is the way to
unfold a function defined by well-founded recursion (marked by `termination_by`). Placeholders:
`(n : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (halvings n)` | `⊢ P (if 1 < n then halvings (n / 2) + 1 else 0)` |

**R3 · `split_ifs with hc`** changes the **goal list** and the **context**: one goal where the test holds and one
where it fails, with the test or its negation as `hc`. Placeholders: `(A : Prop) [Decidable A] (x y : ℕ)`; the
bracket says that `A` can be tested, which holds for comparisons of numbers.

| Before | After |
|---|---|
| `⊢ P (if A then x else y)` | `hc : A ⊢ P x`, `hc : ¬A ⊢ P y` |

**R4 · `rw [ih m (by omega)]`** changes the **goal**: it uses a hypothesis that holds only below a bound. You
give the number, and `omega` proves that it is below the bound. `omega` decides linear facts about natural
numbers and reads the whole context, also through `∧` and `¬`; `hc.1` and `hc.2` are the two halves of an `∧`.
Placeholders: `(g u : ℕ → ℕ) (n k : ℕ)`.

| Before | After |
|---|---|
| `ih : ∀ m < n, g m = u m, hc : 0 < k ∧ k ≤ n ⊢ P (g (n - k))` | `⊢ P (u (n - k))` |

**R5 · `rw [Nat.div_eq_sub_div hk hkn]`** changes the **goal**: it takes one `k` out of a quotient. The lemma is
`n / k = (n - k) / k + 1`, for `hk : 0 < k` and `hkn : k ≤ n`. Placeholders: `(n k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (n / k)` | `⊢ P ((n - k) / k + 1)` |

**R6 · `rw [Nat.mod_eq_sub_mod hkn]`** changes the **goal**: the same for the remainder, which does not change.
The lemma is `n % k = (n - k) % k`, for `hkn : k ≤ n`. Placeholders: `(n k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (n % k)` | `⊢ P ((n - k) % k)` |

**R7 · `rw [Nat.div_eq_of_lt hn]`, `rw [Nat.mod_eq_of_lt hn]`** change the **goal**: when `hn : n < k`, the
quotient is 0 and the remainder is `n`. Placeholders: `(n k : ℕ)`.

| Before | After the first | After the second |
|---|---|---|
| `⊢ P (n / k) (n % k)` | `⊢ P 0 (n % k)` | `⊢ P 0 n` |

**W1: R1–R4 on another loop.** For `0 < n`, `2 ^ halvings n ≤ n`. After R1, R2 and R3, the case `1 < n` is

```lean-goal
⊢ 2 ^ (halvings (n / 2) + 1) ≤ n
⊢ 2 ^ halvings (n / 2) * 2 ≤ n
```

(the second line is after `rw [pow_succ]`). `ih` at `n / 2` gives `2 ^ halvings (n / 2) ≤ n / 2`, and `omega`
finishes. Here `ih` has two hypotheses, `m < n` and `0 < m`, so it gets two `(by omega)`.

---

## Part 2 · `runFrames_eq`

Statement: a run that starts with accumulator 0 applies `f` exactly `dts.sum / h` times and leaves `dts.sum % h`
ticks. A direct induction gets stuck, because after the first frame the accumulator is not 0. State a lemma
about any starting pair `(s, acc)` above the theorem, prove it, and use it at `acc = 0`.

### Induction and one frame

**R8 · `induction xs generalizing b with`** changes the **goal list** and the **context**: one goal for `[]`, and
one for `x :: xs` with the claim for `xs` as `ih`. Because of `generalizing b`, `ih` holds for *every* `b`, not
only for the one you started with. Several names are allowed: `generalizing a b`. A hypothesis about `b` becomes
a condition inside `ih`. Placeholders: `(Q : ℕ → List ℕ → Prop) (b : ℕ) (xs : List ℕ)`. Write it as

```lean
induction xs generalizing b with
| nil => …
| cons x xs ih =>
  …
```

| Before | After, `nil` | After, `cons x xs ih` |
|---|---|---|
| `b : ℕ, xs : List ℕ ⊢ Q b xs` | `b : ℕ ⊢ Q b []` | `ih : ∀ (b : ℕ), Q b xs, b : ℕ ⊢ Q b (x :: xs)` |

**R9 · `rw [balance, List.foldl_cons, ← balance]`** changes the **goal**: it does the first element of a fold.
Unfold the name, take out one element, then fold the name back so that `ih` can match. For the empty list use
`List.foldl_nil`. Placeholders: `(b x : ℕ) (xs : List ℕ)`, and `balance` defined by
`balance b xs := xs.foldl (fun a x => a + x) b`.

| Before | After `rw [balance]` | After `rw [List.foldl_cons]` | After `rw [← balance]` |
|---|---|---|---|
| `⊢ P (balance b (x :: xs))` | `⊢ P (List.foldl (fun a x => a + x) b (x :: xs))` | `⊢ P (List.foldl (fun a x => a + x) (b + x) xs)` | `⊢ P (balance (b + x) xs)` |

| Before | After `rw [balance]` | After `rw [List.foldl_nil]` |
|---|---|---|
| `⊢ P (balance b [])` | `⊢ P (List.foldl (fun a x => a + x) b [])` | `⊢ P b` |

**R10 · `simp only [move, hg]`** changes the **goal**: it unfolds `move`, rewrites with the equation `hg` inside the
body, substitutes the `let` and computes `.1` and `.2`. A theorem of yours can stand in place of `hg`, with its
hypotheses given: `simp only [move, my_theorem k hk]`. Placeholders: `(a b d : ℕ)`, `(g : ℕ → ℕ × ℕ)`, and
`move g p d := let r := g (p.2 + d); (p.1 + r.1, r.2)`.

| Before | After |
|---|---|
| `hg : ∀ (n : ℕ), g n = (2 * n, 5) ⊢ P (move g (a, b) d)` | `⊢ P (a + 2 * (b + d), 5)` |

**R11 · `rw [← Function.iterate_add_apply]`** changes the **goal**: `n` applications of `g` followed by `m` more
are `m + n` applications. The lemma is `g^[m + n] x = g^[m] (g^[n] x)`, used right to left. Placeholders:
`{α : Type} (g : α → α) (m n : ℕ) (x : α)`.

| Before | After |
|---|---|
| `⊢ P (g^[m] (g^[n] x))` | `⊢ P (g^[m + n] x)` |

Zero applications change nothing, and `rfl` closes such a goal:

| Before | After `rfl` |
|---|---|
| `⊢ x = g^[0] x` | no goals |

**R12 · `rw [List.sum_cons]`, `rw [List.sum_nil]`** change the **goal**: the sum of a list, one element at a time.
Placeholders: `(x : ℕ) (xs : List ℕ)`.

| Before | After |
|---|---|
| `⊢ P (x :: xs).sum` | `⊢ P (x + xs.sum)` |
| `⊢ P [].sum` | `⊢ P 0` |

**W2: R8, R9 and R12 together.** `balance b xs = b + xs.sum`. In the case `cons`, after R9:

```lean-goal
⊢ balance (b + x) xs = b + (x :: xs).sum
⊢ b + x + xs.sum = b + (x :: xs).sum
⊢ b + x + xs.sum = b + (x + xs.sum)
```

The second line is after `rw [ih]`. It uses `ih` at `b + x`, which is possible only because of `generalizing b`.
`omega` closes the last line.

### Taking a multiple out of `/` and `%`

**R13 · `have e := Nat.mod_add_div n k`** changes the **context**: it adds the equation that ties the quotient and
the remainder to the number. Placeholders: `(n k : ℕ)`.

| Before | After |
|---|---|
| `⊢ G` | `e : n % k + k * (n / k) = n ⊢ G` |

**R14 · `omega`** **closes** linear equations between natural numbers, using the context. When `k` is a variable,
it treats `n % k` and the product `k * (n / k)` as unknown numbers. It knows nothing about them except what your
hypotheses say, so R13 must come first. Placeholders: `(n k x : ℕ)`.

| Before | After |
|---|---|
| `e : n % k + k * (n / k) = n ⊢ x + n = k * (n / k) + (n % k + x)` | no goals |

**R15 · `rw [Nat.add_mul_div_left _ _ hk]`, `rw [Nat.add_mul_mod_self_left]`** change the **goal**: a multiple
of `k` leaves `/` as a summand and disappears from `%`. The lemmas are `(m + k * q) / k = m / k + q`, for
`hk : 0 < k`, and `(m + k * q) % k = m % k`. The multiple must be the last summand, with `k` on the left of `*`.
Placeholders: `(m k q : ℕ)`.

| Before | After the first | After the second |
|---|---|---|
| `⊢ P ((m + k * q) / k) ((m + k * q) % k)` | `⊢ P (m / k + q) ((m + k * q) % k)` | `⊢ P (m / k + q) (m % k)` |

**R16 · `Nat.mod_lt n hk`** **closes** `n % k < k`, for `hk : 0 < k`. Use it as an argument where a hypothesis of
this form is asked for; write `_` for `n` and Lean finds it. Placeholders: `(n k : ℕ)`.

| Before | After |
|---|---|
| `hk : 0 < k ⊢ n % k < k` | no goals |

**R17 · `rw [Nat.zero_add]`, `rw [Nat.add_zero]`** change the **goal**: they remove a 0. R7 needs this first:
it looks for `n / k` and does not find it in `(n + 0) / k`. Placeholders: `(n m : ℕ)`.

| Before | After the first | After the second |
|---|---|---|
| `⊢ P (0 + n) (m + 0)` | `⊢ P n (m + 0)` | `⊢ P n m` |

**W3: from quotient and remainder back to the number.** Given `hq : n / k = q` and `hr : n % k = 3`, prove
`n + 1 = k * q + 4`. R13 adds `e`, `rw [hq, hr] at e` rewrites it, and `omega` closes the goal.

| After R13 | After `rw [hq, hr] at e` |
|---|---|
| `e : n % k + k * (n / k) = n ⊢ n + 1 = k * q + 4` | `e : 3 + k * q = n ⊢ n + 1 = k * q + 4` |

---

## Part 3 · `frame_rate_independent`

Statement: two lists of frame times with the same sum give the same state and the same accumulator. By Part 2,
each run depends only on the sum.

**R18 · `rw [e]` twice** changes the **goal**: `e` is an equation for all `x`. The first `rw [e]` finds one `x` and
rewrites only that one, so a second `x` needs a second `rw [e]`. A theorem of yours can stand in place of `e`, as
in `rw [my_theorem k hk]`; Lean finds the arguments you leave out. Placeholders: `(g u : ℕ → ℕ) (a b : ℕ)`.

| Before | After the first | After the second |
|---|---|---|
| `e : ∀ (x : ℕ), g x = u x ⊢ P (g a) (g b)` | `⊢ P (u a) (g b)` | `⊢ P (u a) (u b)` |

---

## Traps

- `rfl` and `decide` do not compute `drain`, not even `drain 16 40`: Lean does not unfold a well-founded recursion
  by itself. `rw [drain]` unfolds one step, and `simp [drain]` computes `drain 16 40`.
- `simp [drain]` on `drain h acc` with variables fails: it keeps unfolding the inner call. A second `rw [drain]`
  unfolds the inner call too. Unfold once, then use `ih`.
- Plain `induction acc with` gives `ih` about `k` only, but the loop continues at `k + 1 - h`. Then `rw [ih]` fails
  with "Did not find an occurrence of the pattern".
- In the case where the loop stops, `acc < h` follows only together with `0 < h`: the test `0 < h ∧ h ≤ acc` also
  fails for `h = 0`. `omega` finds `hh` in the context.
- Your lemma for Part 2 is false without a condition on `acc`. With no frames, nothing drains the accumulator: for
  `h = 16` and `acc = 20` the run stays at `(s, 20)`.
- Without `generalizing`, `ih` is about the original `s` and `acc`, and `rw [ih]` fails with "Did not find an
  occurrence of the pattern".
- `omega` alone does not prove an equation that contains both `n` and `n % k` for a variable `k`. Add R13 first.
- `rw` needs the text to match: `acc + (dt + dts.sum)` and `acc + dt + dts.sum` are different. State your equation
  in the form that the goal has after `rw [List.sum_cons]`.
- `try?` is banned: once `runFrames_eq` is in the file, it finds Part 3 by itself, and seeing that both runs are
  the same function of the total time is the point of that part.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the claim for every smaller number | `induction n using Nat.strong_induction_on with` | R1 |
| one step of a well-founded recursion | `rw [halvings]` | R2 |
| split an `if` in the goal | `split_ifs with hc` | R3 |
| use `ih` below its bound | `rw [ih m (by omega)]` | R4 |
| take one `k` out of `n / k` / `n % k` | `rw [Nat.div_eq_sub_div hk hkn]` / `rw [Nat.mod_eq_sub_mod hkn]` | R5, R6 |
| `/` and `%` when `n < k` | `rw [Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]` | R7 |
| list induction with a changing start value | `induction xs generalizing b with` | R8 |
| do the first element of a fold | `rw [balance, List.foldl_cons, ← balance]` | R9 |
| unfold and use an equation inside | `simp only [move, hg]` | R10 |
| merge two iterates | `rw [← Function.iterate_add_apply]` | R11 |
| sum of `x :: xs` / `[]` | `rw [List.sum_cons]` / `rw [List.sum_nil]` | R12 |
| `n` from quotient and remainder | `have e := Nat.mod_add_div n k`, then `omega` | R13, R14 |
| `k * q` out of `/` and `%` | `rw [Nat.add_mul_div_left _ _ hk, Nat.add_mul_mod_self_left]` | R15 |
| `n % k < k` | `Nat.mod_lt n hk` | R16 |
| remove a 0 | `rw [Nat.zero_add]` / `rw [Nat.add_zero]` | R17 |
| rewrite two instances | `rw [e]`, then `rw [e]` | R18 |
| see the state | infoview | |
