# M328 · Broadcast in the telephone model needs ⌈log₂ n⌉ rounds, and 3 suffice for 8 nodes: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `def` by pattern matching on lists, `have`, `rw`, `simp`,
`decide`. The generic tactics `ring` and `norm_num` from [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).
`Fin n` arithmetic wrapping around mod n (M323). **New here:** finite sets (`Finset`) and their sizes,
induction that generalizes an argument, `calc` chains of inequalities, the ceiling logarithm
`Nat.clog`, and the telephone model of broadcast:

Broadcast sends one message from a root node to all n nodes. In the **telephone model** time runs in
synchronous rounds, and in each round every node that knows the message may place **one** call to any
node, which then knows it too. Nobody else learns anything. This exercise uses the **push** variant:
one outgoing call per node per round, but any number of incoming calls (two callers may reach the
same node). The classical model also allows only one incoming call; it is stricter, so the lower bound
proved here holds for it too. So the informed set can
at most double per round, and reaching all n nodes from one root needs at least ⌈log₂ n⌉ rounds. The
binomial tree meets this bound: in round k every informed node calls a node 2^k away (MPICH's MPI_Bcast
uses the same tree with the distances in the other order, n/2 first, then halving).

## How to read an entry

Each entry is one tactic, one command or one lemma. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[DecidableEq α]`
  is a requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Finset V` | a finite set of nodes of type `V`. Here: the nodes that know the message |
| `[DecidableEq V]` | equality of nodes can be tested; `Finset` needs it to form `∪` and `image`. `Fin 8` has it |
| `[Fintype V]` | `V` has finitely many elements, listed once each. `Fin 8` has it |
| `S.card` | the number of elements of `S`, written \|S\| on paper |
| `S ∪ T` | union of finite sets |
| `Finset.image call S` | `{call v \| v ∈ S}`: the nodes called by members of `S` (written `S.image call` in source) |
| `{root}` | the set with the single node `root` |
| `Finset.univ` | the set of all nodes of `V` |
| `Fintype.card V` | the number of nodes n |
| `Nat.clog 2 n` | ⌈log₂ n⌉: the least k with n ≤ 2^k (and 0 for n ≤ 1) |
| `call :: calls`, `[]` | a list of rounds with first round `call`; the empty list |
| `calls.length` | the number of rounds |
| `pushRound call S`, `run calls S` | the informed set after one round, after all rounds of `calls` |
| `ih : ∀ (S : Finset V), …` | the induction hypothesis for the shorter list, at every starting set (R1) |
| `case nil`, `case cons` | the goal for the empty list, for a list `call :: calls` |
| `inst✝ : DecidableEq V` | an instance argument; you never name or use it |

---

## Part 1 · `card_run_le`

Statement: `(run calls S).card ≤ 2 ^ calls.length * S.card`. Playing the rounds `calls` from the informed
set `S` informs at most 2^(number of rounds) · |S| nodes. One round at most doubles the set, because
`pushRound call S = S ∪ S.image call` and the image has at most |S| elements.

### Induction over the rounds

**R1 · `induction l generalizing s with | nil => … | cons x l ih => …`** changes the **goal list**: one
goal per constructor of `List`. `generalizing s` first removes `s` from the context and puts it back into
each goal, so `ih` says `∀ s, …` and can be used at any `s`. Here `l` is the list of rounds and `s` the
informed set, and the first round changes the set: the IH is needed at `pushRound call S`. Without
`generalizing`, `ih` holds only for the original `S`. Placeholders:
`{α β : Type} (P : List α → β → Prop) (l : List α) (s : β)`.

| Before | After |
|---|---|
| `l : List α, s : β ⊢ P l s` | `s : β ⊢ P [] s`<br>`x : α, l : List α, ih : ∀ (s : β), P l s, s : β ⊢ P (x :: l) s` |

**R2 · `rw [D]`** changes the **goal**: it replaces a defined name by its body. For a definition by
pattern matching (`run`, the guide's `walk`) it uses the equation of the pattern that matches, so
`rw [run]` turns `run (call :: calls) S` into `run calls (pushRound call S)`. On a plain definition
such as `pushRound` it uses the one equation. Placeholders: `walk : List (Fin 6 → Fin 6) → Fin 6 → Fin 6`,
defined by `walk [] v = v` and `walk (f :: fs) v = walk fs (f v)`.

| Before | After |
|---|---|
| `⊢ P (walk [] v)` | `⊢ P v` |
| `⊢ P (walk (f :: fs) v)` | `⊢ P (walk fs (f v))` |

The `nil` case of the exercise is closed by `simp [run]` (TACTIC_STATES): `run [] S` is `S`, and
`2 ^ 0 * S.card` simplifies to `S.card`.

### One round at most doubles the set

**R3 · `Finset.card_union_le s t`** changes the **context** when used as `have hu := Finset.card_union_le s t`.
The lemma is `(s ∪ t).card ≤ s.card + t.card`. Placeholders: `{α : Type} [DecidableEq α] (s t : Finset α)`.

| Before | After |
|---|---|
| `⊢ G` | `hu : (s ∪ t).card ≤ s.card + t.card ⊢ G` |

**R4 · `Finset.card_image_le`** changes the **context** when used as
`have hi := Finset.card_image_le (s := s) (f := f)`. The lemma is `(s.image f).card ≤ s.card`: an image is
never bigger than its source (two nodes may call the same node). Its arguments are implicit (`{…}` in
`#check`), so they are passed by name. Placeholders: `{α β : Type} [DecidableEq β] (s : Finset α) (f : α → β)`.

| Before | After |
|---|---|
| `⊢ G` | `hi : (Finset.image f s).card ≤ s.card ⊢ G` |

**R5 · `omega`** **closes** a goal of linear arithmetic over `ℕ` from the hypotheses. Every other term,
such as `(A ∪ B).card`, is an unknown to it. Two terms are the same unknown only if they are written the
same way: `(pushRound call S).card` and `(S ∪ Finset.image call S).card` are different unknowns, so unfold
`pushRound` (R2) before calling `omega`. Placeholders: `{α : Type} [DecidableEq α] (A B : Finset α)`.

| Before | After |
|---|---|
| `h1 : (A ∪ B).card ≤ A.card + B.card, h2 : B.card ≤ A.card ⊢ (A ∪ B).card ≤ 2 * A.card` | closed |

### Chaining the bounds

**R6 · `calc`** changes the **goal list**: the goal `a ≤ d` becomes one goal per step. Write
`calc a = b := proof` and then one line `_ ≤ c := proof` per step, where `_` is the previous right-hand
side. `=` and `≤` steps may be mixed, and the result is `≤`. A step's proof may be a term (`ih _`) or
`by tactics`. Placeholders: `(a b c d : ℕ)`.

| Before | After |
|---|---|
| `⊢ a ≤ d` | closed by `calc a = b := h1`, `_ ≤ c := h2`, `_ ≤ d := h3` |

**R7 · `Nat.mul_le_mul_left k h`** is a **term** for a `calc` step: from `h : m ≤ n` it gives
`k * m ≤ k * n`. In the exercise `k` is `2 ^ calls.length`; write `_` and Lean finds it. Placeholders:
`(k m n : ℕ) (h : m ≤ n)`.

| Before | After |
|---|---|
| `h : m ≤ n ⊢ k * m ≤ k * n` | closed by `exact Nat.mul_le_mul_left k h` |

**R8 · `List.length_cons`** changes the **goal**: `(x :: l).length = l.length + 1`. After it, `ring`
(TACTIC_STATES) closes `2 ^ calls.length * (2 * S.card) = 2 ^ (calls.length + 1) * S.card`.
Placeholders: `{α : Type} (x : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (x :: l).length` | `⊢ P (l.length + 1)` |

### Worked combination (W1, on an object that is not the exercise's)

**W1: one new node per round.** `joinAll as A` inserts the nodes of the list `as` into `A` one by one.
Its bound `(joinAll as A).card ≤ A.card + as.length` is additive, not multiplicative, but its proof
has the same shape: R1 with `generalizing A`; `simp [joinAll]` for `[]`; for `a :: as`, R2 and R8, then
the one-step fact `Finset.card_insert_le a A : (insert a A).card ≤ A.card + 1`, the IH at the NEW set
`insert a A`, and R5. The `cons` goal after `rw [joinAll, List.length_cons]`:

```lean-goal
⊢ (joinAll as (insert a A)).card ≤ A.card + (as.length + 1)
```

---

## Part 2 · `rounds_lower_bound`

Statement: if the rounds `calls` inform every node starting from `{root}`, then
`Nat.clog 2 (Fintype.card V) ≤ calls.length`: at least ⌈log₂ n⌉ rounds. Part 1 at `S = {root}` gives
n ≤ 2^(number of rounds) · 1, and the ceiling logarithm turns that into the bound.

**R9 · `rw [Nat.clog_le_iff_le_pow (by norm_num)]`** changes the **goal**. The lemma is
`1 < b → (Nat.clog b x ≤ y ↔ x ≤ b ^ y)`; `(by norm_num)` proves `1 < 2`, and `rw` with an `↔` replaces the
left statement by the right one. Placeholders: `(x y : ℕ)`.

| Before | After |
|---|---|
| `⊢ Nat.clog 2 x ≤ y` | `⊢ x ≤ 2 ^ y` |

**R10 · `rw [h] at hb`** changes the **context**: it rewrites inside the hypothesis `hb` instead of the goal.
Here `h : run calls {root} = Finset.univ` turns the left side of `hb` into `Finset.univ.card`.
Placeholders: `{α : Type} (s t : Finset α) (n : ℕ) (h : s = t)`.

| Before | After |
|---|---|
| `hb : s.card ≤ n ⊢ t.card ≤ n` | `hb : t.card ≤ n ⊢ t.card ≤ n` |

**R11 · `Finset.card_univ`** changes the **goal** (or, with `at hb`, the context): the set of all elements has
`Fintype.card α` elements. Placeholders: `{α : Type} [Fintype α]`.

| Before | After |
|---|---|
| `⊢ P Finset.univ.card` | `⊢ P (Fintype.card α)` |

**R12 · `Finset.card_singleton`, then `mul_one`** change the **goal** (or the context, with `at hb`):
`({a} : Finset α).card = 1` and `k * 1 = k`. Placeholders: `{α : Type} (a : α) (k : ℕ)`.

| Before | After `rw [Finset.card_singleton]` | After `rw [mul_one]` |
|---|---|---|
| `⊢ P (k * {a}.card)` | `⊢ P (k * 1)` | `⊢ P k` |

One `rw [h, Finset.card_univ, Finset.card_singleton, mul_one] at hb` applies R10–R12 in order.

**W2: the same step in base 3.** From `h : n ≤ 3 ^ k * 1`, R9 with base 3 and `rw [mul_one] at h`:

```lean-goal
⊢ n ≤ 3 ^ k
```

---

## Part 3 · `sched` (definition body)

You write a list of three functions `Fin 8 → Fin 8`, one per round: entry k says whom each node calls in
round k. Part 1 says 3 rounds reach 2³ = 8 nodes only if every round doubles the informed set, so in
every round each informed node must call a different node that is not yet informed. Find one rule that
does this for the set {0, …, m − 1}, then write the three rounds. `Fin 8` arithmetic wraps around mod 8
(M323), and numerals such as `1` are elements of `Fin 8`.

**R13 · `#eval e`** changes no goal: Lean prints the value of `e`. A `Finset` prints as `{0, 3, 1}`, its
elements in no fixed order. `l.take k` is the first `k` entries of the list `l`, so
`(List.range 4).map fun k => l.take k` lists the prefixes of a 3-entry list. To test your design, print
the informed set after 0, 1, 2 and 3 rounds:

```
#eval (List.range 4).map fun k => run (sched.take k) {0}
```

A correct design prints four sets of sizes 1, 2, 4 and 8. A set that did not double shows which round
wasted a call.

---

## Part 4 · `sched_informs_all`

Statement: `sched.length = 3 ∧ run sched {0} = Finset.univ`. Once `sched` is written, everything in the
statement is concrete: a list of three functions, `{0}`, and the 8 elements of `Fin 8`.

**R14 · `decide`** **closes** a statement about concrete values by evaluating it: here, equations between
finite sets of `Fin n`, including `∪`, `Finset.image`, functions you define by pattern matching and the
length of a list (TACTIC_STATES, "Closing"). It fails with "`decide` failed" when the statement is false,
so a wrong design shows up here, and R13 shows where. Guide example (on `Fin 6`):

| Before | After |
|---|---|
| `⊢ {0, 3} ∪ Finset.image (fun x => x + 1) {0, 3} = {0, 1, 3, 4}` | closed by `decide` |

---

## Traps

- The three spec theorems end in `:=`, and the hole is the `sorry` after `-- END SPEC`. Replace it with
  `by` and indented tactics. Without `by`, Lean reads the first tactic as a term:
  `induction calls generalizing S with` fails with "Unknown identifier `induction`".
- Without `generalizing S`, the IH is `(run calls S).card ≤ 2 ^ calls.length * S.card` for the original
  `S` only. The `cons` goal needs it at `pushRound call S`, and `ih _` then fails with "Function expected".
- `omega` fails on `(pushRound call S).card ≤ 2 * S.card` even with both card bounds in the context: it
  treats `(pushRound call S).card` and `(S ∪ Finset.image call S).card` as unrelated numbers. Unfold with
  `rw [pushRound]` first (R2, R5).
- `Finset.card_image_le` has implicit arguments: `Finset.card_image_le S call` is an error. Write
  `Finset.card_image_le (s := S) (f := call)` (R4).
- `#eval` prints a `Finset` in no fixed order (`{0, 3, 1}`). Compare the sets, not the printed order.
- Design `sched` before proving `sched_informs_all`. While `sched` is `sorry`, `decide` fails with
  "Tactic `decide` failed … did not reduce to `isTrue` or `isFalse`" and `./check` says FAIL, not TODO.
  Keep the `sorry` in `sched_informs_all` until `sched` is written.
- A schedule that type-checks is not yet correct: `decide` failing means the design is wrong, not the proof.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induct on a list, IH at every set | `induction calls generalizing S with \| nil => … \| cons call calls ih => …` | R1 |
| unfold `run` / `pushRound` | `rw [run]`, `rw [pushRound]`; the `nil` case: `simp [run]` | R2 |
| size of a union | `have hu := Finset.card_union_le s t` | R3 |
| size of an image | `have hi := Finset.card_image_le (s := s) (f := f)` | R4 |
| add up card bounds | `omega` (after unfolding) | R5 |
| chain `=` and `≤` | `calc a = b := … ` then `_ ≤ c := …` | R6 |
| `m ≤ n → k * m ≤ k * n` | `Nat.mul_le_mul_left _ h` | R7 |
| `(x :: l).length` | `rw [List.length_cons]`, then `ring` | R8 |
| `Nat.clog 2 x ≤ y` → `x ≤ 2 ^ y` | `rw [Nat.clog_le_iff_le_pow (by norm_num)]` | R9 |
| rewrite a hypothesis | `rw [h] at hb` | R10 |
| `Finset.univ.card`, `{a}.card`, `k * 1` | `Finset.card_univ`, `Finset.card_singleton`, `mul_one` | R11, R12 |
| print the informed sets | `#eval (List.range 4).map fun k => run (sched.take k) {0}` | R13 |
| a concrete set equation | `decide` | R14 |
| see the state | infoview | |
