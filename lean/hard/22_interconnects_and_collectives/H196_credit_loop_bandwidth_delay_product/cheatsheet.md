# H196 · Credit loop: the buffer must cover the round trip for full throughput: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033) and M333 (a link's state as a `structure` of ℕ
counters, `omega`). **New here:** a cycle-level model as a step function iterated by recursion
(`run`), a shift register as a `List Bool`, the list API for it (`headD`, `tail`, `++`, `drop`,
`range`, `map`, `count`), and sums of 0/1 indicators over `Finset.range`.

The model in one paragraph: each cycle the sender spends a credit if it has one and pushes that
bit onto the tail of the `L`-slot `pipe`; the bit at the head of the pipe comes back as a credit.
A credit spent at cycle `t` reaches the head at cycle `t + L` and is usable at `t + L + 1`, so the
round trip is `L + 1` cycles. The **bandwidth-delay product** is the number of credits needed to
keep the link busy over one round trip: one flit per cycle for `L + 1` cycles, so `B ≥ L + 1`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type (`Bool` and `ℕ` here).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `CL` | the state: `credits : ℕ` at the sender and `pipe : List Bool`, the credit wire |
| `{ credits := a, pipe := p }.credits` | the `credits` field of a state written out as a literal: just `a` (R9) |
| `List.replicate L false` | the list of `L` copies of `false`: an empty pipe |
| `b :: l` | the list with head `b` and the rest `l` |
| `l.headD false` | the first element of `l`, or `false` if `l = []` |
| `l.head?.getD false` | the same thing, as `simp` rewrites it (Traps) |
| `l.tail` | `l` without its first element (`[].tail = []`) |
| `l₁ ++ l₂`, `[x]` | the lists one after the other; the one-element list |
| `List.count true l` | how many entries of `l` are `true`: the credits in the pipe |
| `List.drop k l` | `l` without its first `k` elements (`[]` if `k ≥ l.length`) |
| `List.range k` | the list `[0, 1, …, k - 1]` |
| `List.map f l` | `f` applied to every element of `l` |
| `decide p` | the `Bool` that is `true` iff the proposition `p` holds |
| `if b = true then 1 else 0` | the 0/1 indicator of the bit `b` (`if b then …` is printed this way) |
| `∑ u ∈ Finset.range n, f u` | `f 0 + f 1 + … + f (n - 1)` |
| `case succ`, `case pos`, `case mp` | the goal for `t + 1`, for "condition holds", for the `→` half |
| `h✝` | a hypothesis you did not name (from `split_ifs`); it is still usable by `omega` |

---

## Part 1 · `pipe_length` (milestone)

Statement: for `0 < L`, the pipe has `L` slots at every cycle. Each cycle drops the head (`tail`) and
appends one bit, so the length goes `L ↦ L - 1 + 1`, which is `L` only because `L ≥ 1`.

**R1 · `induction n with | zero => … | succ n ih => …`** changes the **goal list**: one goal for `0`, one
for `n + 1` with the induction hypothesis `ih` for `n`. Placeholders: `(P : ℕ → Prop) (n : ℕ)`. In this
problem every induction is on a cycle count (`t` or `k`), never on a list.

| Before | After |
|---|---|
| `n : ℕ ⊢ P n` | `⊢ P 0`, `ih : P n ⊢ P (n + 1)` |

**R2 · `rw [f]` / `simp [f]` on a recursive definition** changes the **goal**: `rw [tally]` uses the
equation that matches the argument, so `tally (n + 1)` becomes `tally n + 2` and `tally 0` becomes `3`.
`simp [f]` does the same and keeps simplifying. With `run`, `rw [run]` needs the argument to be literally
`… + 1` (see R14). Placeholders: `tally : ℕ → ℕ` with `tally 0 = 3`, `tally (n + 1) = tally n + 2`.

| Before | After |
|---|---|
| `⊢ P (tally (n + 1))` | `⊢ P (tally n + 2)` |
| `⊢ P (tally 0)` | `⊢ P 3` |

**R3 · `simp [hl]` on a length** changes the **goal**: `simp` knows the length of `tail`, `++`, `[x]` and
`List.replicate`, and `hl` supplies `l.length`. Placeholders: `{α : Type} (l : List α) (x : α) (n : ℕ)
(hl : l.length = n)`.

| Before | After |
|---|---|
| `⊢ P (l.tail ++ [x]).length` | `⊢ P (n - 1 + 1)` |

**R4 · `omega`** **closes** a goal that follows from the hypotheses by linear arithmetic over ℕ (or ℤ).
It knows that ℕ subtraction is truncated (`0 - 1 = 0`), so `n - 1 + 1 = n` needs `0 < n`. Anything that is
not `+`, `-`, a numeral, or a multiplication by a numeral is an **atom**: an unknown matched by its exact
text. That includes `s.credits`, `if b = true then 1 else 0`, `List.count true l` and a whole sum `∑ …`.

| Before | After |
|---|---|
| `hn : 0 < n ⊢ n - 1 + 1 = n` | closed |
| `h : (c + if b = true then 1 else 0) + S = 7 ⊢ S ≤ 7` | closed |

---

## Part 2 · `count_head_tail` (milestone)

Statement: `l.count true = (if l.headD false then 1 else 0) + l.tail.count true`: the credits in a list
are its head bit plus the credits in its tail. It is true for `[]` too (both sides are 0).

**R5 · `cases l with | nil => … | cons b l => …`** changes the **goal list**: one goal for the empty list,
one for a list with head `b` and tail `l`. Placeholders: `{α : Type} (P : List α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `l : List α ⊢ P l` | `⊢ P []`, `b : α, l : List α ⊢ P (b :: l)` |

**R6 · `cases b`** on `b : Bool` changes the **goal list**: one goal for `false`, one for `true`.
Placeholders: `(P : Bool → Prop) (b : Bool)`.

| Before | After |
|---|---|
| `b : Bool ⊢ P b` | `⊢ P false`, `⊢ P true` |

**R7 · `simp`** on `count`, `headD` and `tail` of `b :: l` changes the **goal**: with `b` a literal, all
three evaluate. A `false` head adds nothing to the count, a `true` head adds 1. Placeholders:
`(l : List Bool) (Q : ℕ → Bool → List Bool → Prop)`. In the problem, `simp` closes the `false` goal and
leaves `List.count true l + 1 = 1 + List.count true l` for `true`: finish with R4.

| Before | After |
|---|---|
| `⊢ Q (List.count true (true :: l)) ((true :: l).headD false) (true :: l).tail` | `⊢ Q (List.count true l + 1) true l` |

---

## Part 3 · `credits_conserved`

Statement: `(run B L t).credits + (run B L t).pipe.count true = B` for every `t`: every credit is either at
the sender or in one pipe slot. Induction on `t` (R1). In the step, rewrite `ih` with milestone 2 first, so
both `ih` and the goal talk about the old pipe's head bit and tail.

**R8 · `List.count_replicate`** changes the **goal**: an empty pipe holds no credit. The lemma is
`count a (replicate n b) = if (b == a) = true then n else 0`; `simp` decides the `if`. Placeholders:
`(n : ℕ)`. Plain `simp [run]` does not use it: name it.

| Before | After |
|---|---|
| `⊢ P (List.count true (List.replicate n false))` | `⊢ P 0` |

**R9 · `dsimp only`** changes the **goal**: a field of a structure literal becomes that field's value.
After `rw [run, step]` the goal holds `{ credits := …, pipe := … }.credits`; this reads it off.
Placeholders: a structure `Jar` with fields `left right : ℕ`, `(a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P { left := a, right := b }.left` | `⊢ P a` |

**R10 · `List.count_append`** changes the **goal**: `count a (l₁ ++ l₂) = count a l₁ + count a l₂`.
Placeholders: `(l₁ l₂ : List Bool)`.

| Before | After |
|---|---|
| `⊢ P (List.count true (l₁ ++ l₂))` | `⊢ P (List.count true l₁ + List.count true l₂)` |

**R11 · `by_cases hc : p`** changes the **goal list**: the same goal twice, once with `hc : p` and once
with `hc : ¬p`. Here `p` is `0 < (run B L t).credits`: did the sender hold a credit? Placeholders:
`(p G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hc : p ⊢ G`, `hc : ¬p ⊢ G` |

**R12 · `simp [hc] at h ⊢`** changes the **context and the goal**: `hc` is used as a rewrite rule in `h`
and in the goal. With `hc : p`, `if p then a else b` becomes `a`, and `decide p` becomes `true`. With a
`∀` hypothesis `hf : ∀ u, f u = true`, every `f _` becomes `true` (W3). Placeholders:
`(p : Prop) [Decidable p] (hc : p) (a b n : ℕ)`.

| Before | After |
|---|---|
| `h : (if p then a else b) = n ⊢ P (if p then a else b)` | `h : a = n ⊢ P a` |

`simp` also rewrites `headD` (second example in the guide), which is why `ih` must be simplified with the goal:

| Before | After `simp` |
|---|---|
| `⊢ P (if l.headD false = true then 1 else 0)` | `⊢ P (if l.head?.getD false = true then 1 else 0)` |

**W1 · a conservation law by induction on the step count.** `jar n t` pours one marble per step from
`left` to `right` while any is left; `left + right = n` at every step. R1; in `succ`, R2 (`rw [jar,
pour]`) and R9 give

```lean-goal
⊢ ((jar n t).left - if 0 < (jar n t).left then 1 else 0) + ((jar n t).right + if 0 < (jar n t).left then 1 else 0) = n
```

then R11 on `0 < (jar n t).left`, and in each goal `simp [hc]` and R4. The problem's step has one more
term, the head bit, which `ih` also mentions: there `simp [hc] at ih ⊢` (R12).

---

## Part 4 · `pipe_shift` (milestone)

Statement: for `k ≤ L`, `(run B L (t + k)).pipe = (run B L t).pipe.drop k ++ (List.range k).map (fun u =>
sent B L (t + u))`: after `k` more cycles the pipe has lost its first `k` old slots and gained the send
bits of cycles `t, …, t + k - 1`, oldest first. This is the general form of the window (Part 5): the
induction runs on `k`, with `t` fixed.

**R13 · `induction k with …` when a hypothesis mentions `k`** changes the **goal list and the context**:
`hk : k ≤ L` is carried into each case, so `ih` gets the premise `k ≤ L →`, and the new `hk` is about
`k + 1`. Placeholders: `(P : ℕ → Prop) (L k : ℕ) (hk : k ≤ L)`.

| Before | After |
|---|---|
| `hk : k ≤ L ⊢ P k` | `hk : 0 ≤ L ⊢ P 0`, `ih : k ≤ L → P k, hk : k + 1 ≤ L ⊢ P (k + 1)` |

**R14 · `rw [← Nat.add_assoc]`** changes the **goal**: `t + (k + 1)` becomes `t + k + 1`, which is
`(t + k) + 1`, the shape `rw [run]` unfolds (R2). The lemma is `n + m + k = n + (m + k)`, used right to
left. Placeholders: `(t k : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (tally (t + (k + 1)))` | `⊢ P (tally (t + k + 1))` |

**R15 · `rw [ih (by omega)]`** changes the **goal**: `ih : a ≤ b → f a = 0` is an equation with a premise;
`(by omega)` proves the premise from the context on the spot, and `rw` then rewrites. Placeholders:
`(a b : ℕ) (f : ℕ → ℕ) (hab : a + 1 ≤ b)`.

| Before | After |
|---|---|
| `⊢ P (f a)` | `⊢ P 0` |

**R16 · `List.tail_append_of_ne_nil`** changes the **goal list**. The lemma is
`xs ≠ [] → (xs ++ ys).tail = xs.tail ++ ys`; `rw` rewrites and adds the premise as a second goal.
Placeholders: `{α : Type} (xs ys : List α)`.

| Before | After |
|---|---|
| `⊢ P (xs ++ ys).tail` | `⊢ P (xs.tail ++ ys)`, `⊢ xs ≠ []` |

**R17 · `List.tail_drop`** changes the **goal**: `(List.drop i l).tail = List.drop (i + 1) l`.
Placeholders: `{α : Type} (l : List α) (i : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.drop i l).tail` | `⊢ P (List.drop (i + 1) l)` |

**R18 · `List.range_succ`** changes the **goal**: `List.range (n + 1) = List.range n ++ [n]`. Placeholders:
`(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.range (n + 1))` | `⊢ P (List.range n ++ [n])` |

**R19 · `List.map_append`** changes the **goal**: `List.map f (l₁ ++ l₂) = List.map f l₁ ++ List.map f l₂`.
Placeholders: `{α β : Type} (f : α → β) (l₁ l₂ : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.map f (l₁ ++ l₂))` | `⊢ P (List.map f l₁ ++ List.map f l₂)` |

**R20 · `List.append_assoc`** changes the **goal**: `as ++ bs ++ cs = as ++ (bs ++ cs)` (`++` groups to
the left). Placeholders: `{α : Type} (as bs cs : List α)`. After R17–R20 the two sides of the problem's
goal differ only in `decide (0 < (run B L (t + k)).credits)` against `sent B L (t + k)`, which is its
definition: `rfl` closes it.

| Before | After |
|---|---|
| `⊢ P (as ++ bs ++ cs)` | `⊢ P (as ++ (bs ++ cs))` |

**R21 · `simp [hl]` on `List.drop k l ≠ []`** changes the **goal**: a drop is nonempty iff `k` is below the
length, and `hl` gives the length. Placeholders: `{α : Type} (l : List α) (k n : ℕ) (hl : l.length = n)`.
In the problem, `hl` is milestone 1, and R4 closes `k < L` from `hk : k + 1 ≤ L`.

| Before | After |
|---|---|
| `hl : l.length = n ⊢ List.drop k l ≠ []` | `⊢ k < n` |

**W2 · one shift of a window.** `(List.drop k l ++ m).tail ++ [x] = List.drop (k + 1) l ++ (m ++ [x])`
when `k + 1 ≤ l.length`. R16 splits it:

```lean-goal
⊢ (List.drop k l).tail ++ m ++ [x] = List.drop (k + 1) l ++ (m ++ [x])
⊢ List.drop k l ≠ []
```

`rw [List.tail_drop, List.append_assoc]` closes the first (R17, R20); `simp` then R4 the second (R21).

---

## Part 5 · `pipe_window` (milestone)

Statement: `(run B L (t + L)).pipe = (List.range L).map (fun u => sent B L (t + u))`: after `L` cycles
the pipe is exactly the last `L` send bits. Milestone 3 at `k = L` leaves `List.drop L (old pipe) ++ …`.

**R22 · `List.drop_of_length_le`, then `List.nil_append`** change the **goal**. The first lemma is
`l.length ≤ i → List.drop i l = []`, the second `[] ++ m = m`. Placeholders:
`{α : Type} (l m : List α) (i : ℕ) (hi : l.length ≤ i)`.

| Before | After `rw [List.drop_of_length_le hi]` | After `rw [List.nil_append]` |
|---|---|---|
| `⊢ P (List.drop i l ++ m)` | `⊢ P ([] ++ m)` | `⊢ P m` |

**R23 · `h.le` and `le_rfl`** are terms, not tactics. From `h : a = b`, `h.le : a ≤ b`; and `le_rfl : a ≤ a`.
Use them as arguments: `pipe_shift B L t L hL le_rfl`, and `(pipe_length B L t hL).le` for the `≤` that
R22 needs.

---

## Part 6 · `count_map_range` (milestone)

Statement: `((List.range k).map f).count true = ∑ u ∈ Finset.range k, if f u then 1 else 0`: counting
`true` among the first `k` bits is summing their 0/1 indicators. Induction on `k` (R1); `k = 0` is `rfl`.
In the step, peel the last index off both sides: R18, R19, R10, `ih`, then R24.

**R24 · `Finset.sum_range_succ`** changes the **goal**:
`∑ x ∈ range (n + 1), f x = ∑ x ∈ range n, f x + f n`. Placeholders: `(f : ℕ → ℕ) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x ∈ Finset.range (n + 1), f x)` | `⊢ P (∑ x ∈ Finset.range n, f x + f n)` |

**R25 · `simp [List.count_singleton]`** changes the **goal**: the count of `true` in the one-element list
`List.map f [k] = [f k]` is the 0/1 indicator of `f k`. Plain `simp` stops at `List.count true [f k]`.
Placeholders: `(f : ℕ → Bool) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ List.count true (List.map f [k]) = n` | `⊢ (if f k = true then 1 else 0) = n` |

---

## Part 7 · `sends_le_in_round_trip`

Statement: `∑ u ∈ Finset.range (L + 1), (if sent B L (t + u) then 1 else 0) ≤ B`: in any `L + 1`
consecutive cycles (one round trip) at most `B` flits are sent, so the throughput is at most
`B / (L + 1)` flits per cycle. The argument: the sends of cycles `t, …, t + L - 1` are the pipe at cycle
`t + L` (milestone 4), conservation there (Part 3) says they number `B - credits`, and the send of cycle
`t + L` needs one of those credits.

**R26 · `rw [l₁, l₂] at h`** changes the **context**: it rewrites the hypothesis `h`, not the goal.
Placeholders: `(l₁ l₂ : List Bool) (c B : ℕ)`.

| Before | After |
|---|---|
| `h : c + List.count true (l₁ ++ l₂) = B ⊢ G` | `h : c + (List.count true l₁ + List.count true l₂) = B ⊢ G` |

**R27 · `simp only [d, decide_eq_true_eq]`** changes the **goal**: it unfolds a definition `d c := decide
p` and turns `decide p = true` into `p`. Use it to turn `sent B L t = true` into `0 < (run B L t).credits`.
Placeholders: `busy c := decide (0 < c)`, `(c a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (if busy c = true then a else b)` | `⊢ P (if 0 < c then a else b)` |

**R28 · `split_ifs with hp`** changes the **goal list**: one goal per branch of the `if`, with its
condition (or its negation) as `hp`. Without `with`, the condition is the unnamed `h✝`. Placeholders:
`(p : Prop) [Decidable p] (a b c : ℕ)`.

| Before | After |
|---|---|
| `⊢ (if p then a else b) ≤ c` | `hp : p ⊢ a ≤ c`, `hp : ¬p ⊢ b ≤ c` |

---

## Part 8 · `full_throughput_iff`

Statement: for `0 < L`, `(∀ t, sent B L t = true) ↔ L + 1 ≤ B`: the sender sends at every cycle iff the
credits cover the round trip. (→) is Part 7 at `t = 0`, where every indicator is 1. (←) is conservation:
`credits = B - count ≥ B - length = B - L ≥ 1`.

**R29 · `constructor`** on `A ↔ B` changes the **goal list**: the two directions. Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R30 · `List.count_le_length`** is `List.count a l ≤ l.length`. With `have` it changes the **context**.
Its arguments are implicit: name them to choose the list, `List.count_le_length (a := true) (l := …)`.
Placeholders: `(l : List Bool)`.

| Before | After |
|---|---|
| `⊢ G` | `hl : List.count true l ≤ l.length ⊢ G` |

**W3 · a `∀` hypothesis turns an indicator sum into a count.** With `hf : ∀ u, f u = true`,
`simp [hf] at hs` (R12) makes every indicator 1 and counts them. The result is printed with `<`:

| Before | After |
|---|---|
| `hs : (∑ u ∈ Finset.range (n + 1), if f u = true then 1 else 0) ≤ B ⊢ n + 1 ≤ B` | `hs : n < B ⊢ n + 1 ≤ B` |

On ℕ, `n < B` is defined as `n + 1 ≤ B`, so `exact hs` closes the goal.

---

## Traps

- The spec theorems end in `:=` and their hole is the `sorry` after `-- END SPEC`: replace it with `by` and
  indented tactics. Without `by`, `induction t with` gives "Unknown identifier `induction`".
- ℕ subtraction is truncated: `L - 1 + 1 = L` is false for `L = 0`. Every statement about the pipe's shape
  carries `hL : 0 < L`. With `L = 0` the pipe starts empty and grows to one slot, and the `↔` fails.
- `simp` rewrites `l.headD false` to `l.head?.getD false`. If `ih` still says `headD`, `omega` sees two
  different atoms and fails with a "possible counterexample". Simplify `ih` and the goal together:
  `simp [hc] at ih ⊢` (R12).
- `try?` and `grind` are banned (`BANNED:` line): `grind` proves milestone 2 at once, and with it in
  scope `try?` finishes `credits_conserved` without the head-bit case split this problem teaches.
- `rw [run]` unfolds only `run B L 0` or `run B L (n + 1)`. `run B L (t + (k + 1))` must first become
  `run B L (t + k + 1)` (R14).
- `pipe_window` (`k = L`) on its own: induction on `t` gets stuck at the base case `t = 0`, which is
  itself an `L`-cycle shift from the empty pipe. Prove the general `pipe_shift` for `k ≤ L`. Its bound
  matters: past `k = L` the pipe has no old slots left and `tail` would eat a send bit, so the side
  goal `List.drop k … ≠ []` (R16, R21) is exactly where `k + 1 ≤ L` is used.
- `induction k` with `hk : k ≤ L` in the context gives `ih : k ≤ L → …`: apply `ih` to a proof,
  `ih (by omega)` (R13, R15).
- `omega` matches atoms by their exact text: in Part 7, state the "a send costs a credit" fact with the
  same `if sent B L (t + L) = true then 1 else 0` as the goal, and unfold `sent` only inside its proof.
- `simp [h] at this` may print `L < B` where you expected `L + 1 ≤ B`; they are the same on ℕ (W3).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on cycles | `induction t with \| zero => … \| succ t ih => …` | R1 |
| unfold `run` at 0 / at `t + 1` | `simp [run]` / `rw [run, step]` | R2 |
| length of `tail ++ [x]` | `simp [run, step, ih]` | R3 |
| linear ℕ arithmetic, truncated `-`, atoms | `omega` | R4 |
| split a list / a bit | `cases l with \| nil => … \| cons b l => …` / `cases b` | R5, R6 |
| evaluate `count`, `headD`, `tail` on `b :: l` | `simp` | R7 |
| count in an empty pipe | `simp [List.count_replicate]` | R8 |
| read a field of a structure literal | `dsimp only` | R9 |
| count of `l₁ ++ l₂` | `rw [List.count_append]` | R10 |
| "did it hold a credit?" | `by_cases hc : 0 < c` | R11 |
| use `hc` in a hypothesis and the goal | simp [hc] at h ⊢ | R12 |
| induction keeping a bound `k ≤ L` | `induction k with …` (ih gets the premise) | R13 |
| expose `… + 1` for `rw [run]` | `rw [← Nat.add_assoc]` | R14 |
| use an ih with a premise | `rw [ih (by omega)]` | R15 |
| `(xs ++ ys).tail` | `rw [List.tail_append_of_ne_nil]` (side goal `xs ≠ []`) | R16 |
| `(drop i l).tail`, `range (n + 1)`, `map` over `++`, regroup `++` | `rw [List.tail_drop, List.range_succ, List.map_append, List.append_assoc]` | R17–R20 |
| `drop k l ≠ []` | `simp [hl]` then `omega` | R21 |
| `drop` past the end | `rw [List.drop_of_length_le h, List.nil_append]` | R22 |
| `a = b` → `a ≤ b`; `a ≤ a` | `h.le`; `le_rfl` | R23 |
| last term of a `range` sum | `rw [Finset.sum_range_succ]` | R24 |
| count of `[f k]` | `simp [List.count_singleton]` | R25 |
| rewrite a hypothesis | `rw [l] at h` | R26 |
| `sent … = true` → `0 < credits` | `simp only [sent, decide_eq_true_eq]` | R27 |
| split an `if` | `split_ifs` | R28 |
| split `↔` | `constructor` | R29 |
| count ≤ length | `have hl := List.count_le_length (a := true) (l := l)` | R30 |
| see the state | infoview | |
