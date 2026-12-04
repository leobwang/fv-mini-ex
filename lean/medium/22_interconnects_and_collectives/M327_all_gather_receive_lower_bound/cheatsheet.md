# M327 · All-gather: every node must receive n−1 blocks: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `def`, `structure`, `if … then … else`, `have`, `rw`,
`simp`, `exact`. The collectives of the topic warm-up E170, all-gather among them. **New here:** a trace
as a `List` folded with `List.foldl`, finite sets and their size (`Finset`, `card`), `Function.update`,
induction on a list with `generalizing`, `split_ifs`, `by_cases`, `omega`, and casts from ℕ into ℚ.
And the bound itself:

All-gather starts with one block of a vector at each of the n nodes and ends with every block at every
node. NCCL's ring all-gather (the second phase of ring all-reduce) does it in n − 1 steps, and each node
receives one block per step: n − 1 blocks, (n − 1) · M/n bytes for an M-byte vector. This problem shows
that no algorithm does better: whatever messages are sent, between whichever nodes, in whatever order,
a node that starts with 1 block and ends with n must have received at least n − 1 messages, because
each message carries one block. So the ring is optimal for this phase.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[DecidableEq α]`
  is a requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n` | the labels `0, 1, …, n − 1`, used both for nodes and for blocks |
| `Finset (Fin n)` | a finite set of labels. `{v}` has one element; `Finset.univ` has all `n` |
| `s.card` | the number of elements of `s` (often written `#s`) |
| `insert b s` | `s` with `b` added; the same set if `b ∈ s` already |
| `k : Fin n → Finset (Fin n)` | a state: `k v` is the set of blocks node `v` holds |
| `Function.update k d s` | the state `k` with the entry of node `d` replaced by `s`; every other node unchanged |
| `m.src`, `m.dst`, `m.blk` | the sender, the receiver and the block of the message `m : Msg n` |
| `List.foldl deliver k tr` | the state after applying the messages of `tr` one by one, left to right, from `k` |
| `x :: l` | the list with first element `x` and rest `l` |
| `List.filter (fun m => decide (m.dst = v)) tr` | the messages of `tr` addressed to `v`, in order. `decide` turns the statement `m.dst = v` into a `Bool` |
| `b ∉ s` | `¬ (b ∈ s)`: `b` is not in `s` |
| `↑n` | the natural number `n` read as a rational number in ℚ |
| `case pos`, `case neg` | the branch where the guard holds, and where it fails (R2, R10) |
| `![{0}, {0, 1}, {2}]` | how `#eval` prints a state on `Fin 3`: the sets of nodes 0, 1, 2, in that order |

You can test the model before proving anything: `#eval run [(⟨0, 1, 0⟩ : Msg 3)]` prints the state after
node 0 sends block 0 to node 1: `![{0}, {0, 1}, {2}]`.

---

## Part 1 · `receive_lower_bound`

Statement: if `Done tr`, every node `v` is the receiver of at least `n − 1` messages of `tr`. Count the
blocks `v` holds: 1 at the start, `n` at the end, and one message adds at most 1. You prove that in two
helper lemmas of your own above the theorem: one message (R1–R6), then a whole trace by induction
(R7–R11). The theorem itself then only counts the start and end sets (R12, R13).

### One message: unfolding and splitting

**R1 · `unfold d`** changes the **goal**: the defined name `d` is replaced by its body. `unfold d at h`
does the same in the hypothesis `h`. Placeholders: `twice` defined by
`def twice (f : ℕ → ℕ) (x : ℕ) : ℕ := f (f x)`.

| Before | After |
|---|---|
| `⊢ P (twice f x)` | `⊢ P (f (f x))` |
| `hy : twice f x = y ⊢ P y` | `hy : f (f x) = y ⊢ P y` (after `unfold twice at hy`) |

**R2 · `split_ifs with hq hr hr`** changes the **goal list and the context**. Each `if` in the goal is
split into its two branches, and the context gains the guard or its negation. Two `if`s give four goals.
The names after `with` go to the new hypotheses in the order they appear, and the second guard appears
once in each branch of the first, so it is named twice. Placeholders:
`(Q R : Prop) [Decidable Q] [Decidable R] (a b c d : ℕ)`; `[Decidable Q]` says Lean can compute whether
`Q` holds, as for `m.blk ∈ k m.src` and `m.dst = v`.

| Before | After |
|---|---|
| `⊢ P (if Q then a else b) (if R then c else d)` | `hq : Q, hr : R ⊢ P a c`, `hq : Q, hr : ¬R ⊢ P a d`, `hq : ¬Q, hr : R ⊢ P b c`, `hq : ¬Q, hr : ¬R ⊢ P b d` |

**R3 · `rw [Function.update_self]`** changes the **goal**. The lemma is
`Function.update f a b a = b`: read at the point that was updated, the new state gives the new value.
Placeholders: `{α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β)`; `Fin n` has `DecidableEq`.
If the goal reads the update at `v` and you know `hd : m.dst = v`, first `rw [← hd]` so the two points
are written the same.

| Before | After |
|---|---|
| `⊢ P (Function.update f a b a)` | `⊢ P b` |

**R4 · `rw [Function.update_of_ne (Ne.symm hd)]`** changes the **goal**. The lemma is
`a ≠ a' → Function.update f a' b a = f a`: read at another point, the update changes nothing. Its
argument is the proof of `a ≠ a'`, the point you read first. `split_ifs` and `by_cases` give the
other order, `hd : ¬a' = a`, and `Ne.symm hd : a ≠ a'` turns it. Placeholders:
`{α β : Type} [DecidableEq α] (f : α → β) (a a' : α) (b : β)`.

| Before | After |
|---|---|
| `hd : ¬a' = a ⊢ P (Function.update f a' b a)` | `⊢ P (f a)` |

**R5 · `exact Finset.card_insert_le a s`** **closes** the goal. The lemma is
`(insert a s).card ≤ s.card + 1`: adding one element adds at most one (none if it was there already).
Placeholders: `{α : Type} [DecidableEq α] (a : α) (s : Finset α)`. With `exact Finset.card_insert_le _ _`
Lean finds `a` and `s` itself.

| Before | After |
|---|---|
| `⊢ (insert a s).card ≤ s.card + 1` | closed |

**R6 · `omega`** **closes** a goal of linear arithmetic over ℕ or ℤ: `+`, `-`, `≤`, `<`, `=`, and
multiplication by numerals. It uses the hypotheses of that kind in the context. It knows that ℕ
subtraction stops at 0, so `a - 1` is `0` when `a = 0`. Anything else, such as `(k v).card` or a list
length, it treats as an unknown number. Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `h1 : a ≤ b + c, h2 : b ≤ 1 ⊢ a - 1 ≤ c` | closed |

### A whole trace: induction on the list

**R7 · `induction l generalizing a with | nil => ?_ | cons x l ih => ?_`** changes the **goal list and the
context**. There is one goal for the empty list and one for `x :: l`. In the `cons` goal, `ih` is the
statement for the shorter list `l`. `generalizing a` takes `a` out of the context before the induction
and puts it back in each goal, so `ih` holds for **every** `a`. Without it, `ih` is about the one `a`
you started with. Placeholders: `{α : Type} (P : List α → ℕ → Prop) (l : List α) (a : ℕ)`. The arms
`?_` leave both cases as goals. In your proof, write the cases' tactics after `=>` instead.

| Before | After |
|---|---|
| `a : ℕ ⊢ P l a` | `a : ℕ ⊢ P [] a`, `x : α, l : List α, ih : ∀ (a : ℕ), P l a, a : ℕ ⊢ P (x :: l) a` |
| `a : ℕ ⊢ P l a` (no `generalizing`) | `a : ℕ ⊢ P [] a`, `x : α, l : List α, ih : P l a ⊢ P (x :: l) a` |

**R8 · `rw [List.foldl_cons]`** changes the **goal**. The lemma is
`List.foldl f b (x :: l) = List.foldl f (f b x) l`: the first element is applied to the start value,
and the rest of the list runs from the result. Placeholders:
`{α β : Type} (f : β → α → β) (b : β) (x : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f b (x :: l))` | `⊢ P (List.foldl f (f b x) l)` |

**R9 · `rw [List.filter_cons]`** changes the **goal**: filtering `x :: l` becomes an `if` on whether `x`
passes the test `p`. Placeholders: `{α : Type} (p : α → Bool) (x : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.filter p (x :: l))` | `⊢ P (if p x = true then x :: List.filter p l else List.filter p l)` |

**R10 · `by_cases hd : Q`** changes the **goal list and the context**: one goal becomes two, with
`hd : Q` in the first and `hd : ¬Q` in the second. Placeholders: `(Q G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hd : Q ⊢ G`, `hd : ¬Q ⊢ G` |

**R11 · `simp [hd] at h ⊢`** changes a **hypothesis and the goal**: `simp`, given the fact `hd`, decides
the `if`s in `h` and in the goal. `⊢` in the `at` list stands for the goal. A filter's guard appears as
`decide (c = v) = true`, and `simp` settles it from `hd : c = v` too. It also turns the length of
`x :: l` into `l.length + 1` by itself. Placeholders:
`{α : Type} [DecidableEq α] (c v : α) (A B : List α) (a b n : ℕ)`.

| Before | After |
|---|---|
| `h : n ≤ if c = v then a else b ⊢ n ≤ (if decide (c = v) = true then A else B).length + a` | `h : n ≤ a ⊢ n ≤ A.length + a` |

### The end state: counting a whole set

**R12 · `rw [Finset.card_fin]`** changes the **goal** (or a hypothesis, with `at h`). The lemma is
`(Finset.univ : Finset (Fin n)).card = n`: there are `n` labels. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P Finset.univ.card` | `⊢ P n` |

**R13 · `rw [Finset.card_singleton]`** changes the **goal**. The lemma is `{a}.card = 1`. `simp` applies
it by itself. Placeholders: `{α : Type} (a : α)`.

| Before | After |
|---|---|
| `⊢ P {a}.card` | `⊢ P 1` |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: a running sum, `List.foldl (· + ·) a l = a + l.sum`.** The start value changes at every step,
so the induction generalizes it (R7). In the `cons` goal, R8 moves the first element into the start
value, `ih (a + x)` is the statement at that new start value, and `List.sum_cons` with `omega` (R6)
finish. Without `generalizing a`, `ih` is about `a` only, while the goal now starts from `a + x`, and
`rw [ih]` fails with "Did not find an occurrence of the pattern".

```lean-goal
⊢ List.foldl (fun x1 x2 => x1 + x2) a (x :: l) = a + (x :: l).sum
⊢ List.foldl (fun x1 x2 => x1 + x2) (a + x) l = a + (x :: l).sum
⊢ a + x + l.sum = a + (x :: l).sum
⊢ a + x + l.sum = a + (x + l.sum)
```

**W2: a 6-node counter table, `bumpAt f d = Function.update f d (f d + 1)`.** One bump raises entry `v`
by at most 1. Unfold (R1), split on whether the bumped node is `v` (R10). If it is, `rw [← hd]` and R3
leave `f d + 1 ≤ f d + 1`, which `rw` closes by itself. If not, R4 and R6.

| Before | After `unfold bumpAt` | After `by_cases hd : d = v` |
|---|---|---|
| `⊢ bumpAt f d v ≤ f v + 1` | `⊢ Function.update f d (f d + 1) v ≤ f v + 1` | `hd : d = v ⊢ Function.update f d (f d + 1) v ≤ f v + 1`, `hd : ¬d = v ⊢ Function.update f d (f d + 1) v ≤ f v + 1` |

---

## Part 2 · `receive_bytes`

Statement: `((n : ℚ) - 1) * (M / n) ≤ (count) * (M / n)` with `M ≥ 0`. The vector of `M` bytes is cut into
`n` blocks of `M / n` bytes, so this is Part 1 multiplied by `M / n`. It is stated in ℚ because `M / n`
is a fraction. Use `receive_lower_bound` itself: it is proved above, so you can apply it here.

**R14 · `exact_mod_cast h`** **closes** a goal that is `h` with casts added: `h` is about natural
numbers, the goal says the same about their images `↑a` in ℚ. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `h : a ≤ b + 1 ⊢ ↑a ≤ ↑b + 1` | closed |

**R15 · `apply mul_le_mul_of_nonneg_right`** changes the **goal list**. The lemma is
`b ≤ c → 0 ≤ a → b * a ≤ c * a`: multiplying both sides by a number `a ≥ 0` keeps `≤`. `apply` leaves
its two premises as goals. Placeholders: `(b c a : ℚ)`; ℝ works too.

| Before | After |
|---|---|
| `⊢ b * a ≤ c * a` | `⊢ b ≤ c`, `⊢ 0 ≤ a` |

**R16 · `linarith`** **closes** a linear inequality over ℚ or ℝ that follows from the hypotheses by adding
them up with nonnegative factors. Unlike `omega` it works in ℚ, and unlike `omega` it knows nothing
about ℕ subtraction. Placeholders: `(x y : ℚ)`.

| Before | After |
|---|---|
| `h : x ≤ y + 1 ⊢ x - 1 ≤ y` | closed |

**R17 · `positivity`** **closes** a goal `0 ≤ e` or `0 < e` by the shape of `e`: a quotient of
nonnegative numbers is nonnegative, a cast of a natural number is nonnegative. For a variable such as
`M` it uses a hypothesis `0 ≤ M` from the context. Placeholders: `(M : ℚ) (k : ℕ)`.

| Before | After |
|---|---|
| `hM : 0 ≤ M ⊢ 0 ≤ M / ↑k` | closed |

### Worked combination (W3, not the exercise's objects)

**W3: a ℕ bound with subtraction, moved into ℚ.** From `h : a - 2 ≤ b` in ℕ, prove `(a : ℚ) - 2 ≤ b`.
The cast of `a - 2` is not `↑a - 2` when `a < 2` (ℕ subtraction stopped at 0), so first restate the
fact without `-` with R6, then cast it with R14, then R16:

| After `have h1 : a ≤ b + 2 := by omega` | After `have h2 : (a : ℚ) ≤ b + 2 := by exact_mod_cast h1` |
|---|---|
| `h1 : a ≤ b + 2 ⊢ ↑a - 2 ≤ ↑b` | `h2 : ↑a ≤ ↑b + 2 ⊢ ↑a - 2 ≤ ↑b` |

---

## Traps

- The spec ends in `:=` and the hole is the `sorry` on the next line. Replace it with `by` and indented
  tactics. Without `by`, a bare `omega` gives "Unknown identifier `omega`". A leading `have` still parses
  (terms have a `have` too), so the error appears later, at the first real tactic: "Unknown identifier
  `unfold`".
- Do not start with induction on `receive_lower_bound` itself: `Done tr` is about the whole trace and says
  nothing about its tail. Prove the counting lemma for a trace first, then use it.
- Generalize the start state. In the `cons` case the rest of the trace runs from `deliver k m`, not from
  `k`. Without `generalizing k`, `ih` is about `k` only and cannot be used (W1).
- `split_ifs` names the second guard once in each branch of the first: `with hb hd hd`. With
  `with hb hd`, the last goals get inaccessible names `h✝` that you cannot mention.
- `Function.update_of_ne` wants `v ≠ m.dst` (the point you read first), but the split gives
  `hd : ¬m.dst = v`. Write `Ne.symm hd` (R4).
- Do not cast `n - 1` into ℚ: `((n - 1 : ℕ) : ℚ)` equals `(n : ℚ) - 1` only when `n ≥ 1`. State
  `n ≤ (count) + 1` in ℕ with `omega` and cast that (W3).
- The filter in the goal prints as `List.filter (fun m => decide (m.dst = v)) tr`. To state a helper
  about it, write it as in the spec, `tr.filter (fun m => m.dst = v)`; Lean adds the `decide` itself.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a definition's body, in the goal or in `h` | `unfold d` / `unfold d at h` | R1 |
| both branches of every `if` in the goal | `split_ifs with h₁ h₂ h₂` | R2 |
| read an update at its own point | `rw [Function.update_self]` (after `rw [← hd]`) | R3 |
| read an update at another point | `rw [Function.update_of_ne (Ne.symm hd)]` | R4 |
| one insert adds at most one | `exact Finset.card_insert_le _ _` | R5 |
| linear arithmetic over ℕ, `-` included | `omega` | R6 |
| induction on a list, `ih` for every start value | `induction l generalizing a with \| nil => … \| cons x l ih => …` | R7 |
| first element of a fold | `rw [List.foldl_cons]` | R8 |
| first element of a filter | `rw [List.filter_cons]` | R9 |
| split on a fact | `by_cases hd : Q` | R10 |
| decide the `if`s in `h` and the goal | simp [hd] at h ⊢ | R11 |
| size of `univ` in `Fin n` / of `{a}` | `Finset.card_fin` / `Finset.card_singleton` | R12, R13 |
| a ℕ inequality, read in ℚ | `exact_mod_cast h` | R14 |
| multiply an inequality by `a ≥ 0` | `apply mul_le_mul_of_nonneg_right` | R15 |
| linear arithmetic over ℚ | `linarith` | R16 |
| `0 ≤ M / ↑k` | `positivity` | R17 |
| see the state | infoview | |
