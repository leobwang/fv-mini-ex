# H194 · Reduce-scatter: every node must send n−1 chunks: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `def`, `structure`, `if … then … else`, `have`, `rw`,
`simp`, `exact`. The collectives of the topic warm-up E170, reduce-scatter among them. **New here:** a
trace as a `List` folded with `List.foldl`, read from its END (`List.reverseRecOn`, `List.foldl_concat`);
an invariant that produces a witness (`∃ m ∈ tr, …`) and the tactics that take witnesses apart and put
them together (`rcases`, `obtain`, `⟨…⟩`); finite sets (`Finset`, `∪`, `erase`, `univ`, `card`) and the
set of a list's entries (`List.toFinset`); casts from ℕ into ℚ. And the bound itself:

Reduce-scatter starts with a whole vector at each of the n nodes, cut into n chunks, and ends with
node c holding chunk c summed over all nodes. NCCL's ring reduce-scatter (the first phase of ring
all-reduce) takes n − 1 steps, and each node sends one chunk per step: n − 1 chunks, (n − 1) · M/n bytes
for an M-byte vector. This problem shows that no algorithm does better: whatever messages are sent,
between whichever nodes, in whatever order, every node must send at least n − 1 messages to other
nodes. The reason is provenance, not counting. Owner c's final sum contains u's data, so u's partial of
chunk c must have left u in some message to another node, and one message carries one chunk. That is
one message for each chunk c ≠ u. The trace lists the messages that were delivered: on a lossy network
a lost message is one more send, so the bound still holds. A message from `u` to itself is allowed by
`Msg` but changes nothing, and the count leaves it out (`m.dst ≠ u`).

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G` is a whole goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type. A bracket such as `[DecidableEq α]`
  is a requirement on `α` (a *type class*). Each entry says which familiar types meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Fin n` | the labels `0, 1, …, n − 1`, used both for nodes and for chunks |
| `Finset (Fin n)` | a finite set of labels. `{w}` has one element; `Finset.univ` has all `n` |
| `supp : Fin n → Fin n → Finset (Fin n)` | a state: `supp w c` is the set of nodes whose data the partial sum of chunk `c` at node `w` contains |
| `s ∪ t` | the union of `s` and `t` |
| `s.erase u` | `s` without `u` |
| `s.card` | the number of elements of `s` (often written `#s`) |
| `m.src`, `m.dst`, `m.chunk` | the sender, the receiver and the chunk of the message `m : Msg n` |
| `List.foldl deliver (init n) l` | the state after the messages of `l`, applied left to right from the start: `run l` written out |
| `l ++ [m]` | the list `l` with one more message `m` at its END |
| `List.filter (fun m => decide (m.src = u ∧ m.dst ≠ u)) tr` | the messages of `tr` sent by `u` to other nodes, in order. `decide` turns the statement into a `Bool` |
| `List.map (fun m => m.chunk) l` | the list of the chunks the messages of `l` carry |
| `l.toFinset` | the set of the entries of `l`: duplicates count once |
| `∃ m ∈ tr, A ∧ B ∧ C` | some message `m` of the trace satisfies `A`, `B` and `C` |
| `m_1` | a bound variable renamed because `m` is already in the context |
| `w ≠ u` | `¬(w = u)` |
| `↑n` | the natural number `n` read as a rational number in ℚ |
| `case nil`, `case append_singleton` | the goal for the empty trace, and for a trace `l ++ [m]` (R7) |
| `case pos`, `case neg` / `case inl`, `case inr` | the branches of an `if` or `by_cases` (R2, R16) / of an `∨` (R4) |
| `![![{0}, {0}, {0}], …]` | how `#eval` prints a state on `Fin 3`: row `w` lists the supports of chunks 0, 1, 2 at node `w` |

You can test the model before proving anything: `#eval run [(⟨0, 1, 0⟩ : Msg 3)]` prints the state after
node 0 sends its partial of chunk 0 to node 1:
`![![{0}, {0}, {0}], ![{1, 0}, {1}, {1}], ![{2}, {2}, {2}]]`. Add a second message
`⟨1, 2, 0⟩` and evaluate `run […] 2 0`: `{2, 1, 0}`. Node 0's data reached node 2 through node 1, and
the provenance milestone finds the message `⟨0, 1, 0⟩` FROM node 0 behind it.

---

## Part 1 · `mem_deliver` (milestone 1)

Statement: after one message `m`, a node `u` in the support of `(w, c)` was already in the support of
`(w, c)`, or `w = m.dst`, `c = m.chunk` and `u` was in the sender's support of `c`. This is the only place where you
open `deliver`. State it for an arbitrary state `supp`, so that unfolding `deliver` does not also unfold
the fold that built the state (see W1 and the Traps).

**R1 · `unfold d at h`** changes a **hypothesis**: the defined name `d` in `h` is replaced by its body. If
the body is `fun x => …` and `d` is applied to arguments, they are substituted. `unfold d` without `at`
works on the goal. Placeholders: `pick` defined by `def pick (a b : ℕ) : ℕ → ℕ := fun x => if x = 0 then a else b`.

| Before | After |
|---|---|
| `hy : pick a b x = y ⊢ P y` | `hy : (if x = 0 then a else b) = y ⊢ P y` |

**R2 · `split_ifs at h with hd`** changes the **goal list and the context**. The `if` in the hypothesis
`h` is split: in the first goal the context gains the guard `hd : Q` and `h` keeps the `then` branch; in
the second, `hd : ¬Q` and the `else` branch. Placeholders: `(Q : Prop) [Decidable Q] (a b : ℕ)`;
`[Decidable Q]` says Lean can compute whether `Q` holds, as for `w = m.dst ∧ c = m.chunk`.

| Before | After |
|---|---|
| `h : (if Q then a else b) = 3 ⊢ G` | `hd : Q, h : a = 3 ⊢ G`, `hd : ¬Q, h : b = 3 ⊢ G` |

**R3 · `rw [Finset.mem_union] at h`** changes a **hypothesis**. The lemma is
`a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t`. Placeholders: `{α : Type} [DecidableEq α] (a : α) (s t : Finset α)`;
`Fin n` has `DecidableEq`.

| Before | After |
|---|---|
| `h : a ∈ s ∪ t ⊢ G` | `h : a ∈ s ∨ a ∈ t ⊢ G` |

**R4 · `rcases h with h | h`** changes the **goal list and the context**: a hypothesis `h : A ∨ B` gives two
goals, one with `h : A` and one with `h : B`. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ G` | `h : A ⊢ G`, `h : B ⊢ G` |

**R5 · `exact Or.inl h` / `exact Or.inr h`** **closes** a goal `A ∨ B`: `Or.inl` proves it from the left
side `h : A`, `Or.inr` from the right side `h : B`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `h : A ⊢ A ∨ B` | closed by `exact Or.inl h` |
| `h : B ⊢ A ∨ B` | closed by `exact Or.inr h` |

**R6 · `hd.1`, `hd.2` and `⟨h₁, h₂, h₃⟩`** are terms. From `hd : A ∧ B`, `hd.1 : A` and `hd.2 : B`. In
the other direction, `⟨h₁, h₂, h₃⟩ : A ∧ B ∧ C` from its three parts: `A ∧ B ∧ C` is `A ∧ (B ∧ C)`, and
the brackets can be written flat. So `exact Or.inr ⟨hd.1, hd.2, h⟩` proves a goal `_ ∨ (A ∧ B ∧ C)`.
Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `hd : A ∧ B, h : C ⊢ A ∧ B ∧ C` | closed by `exact ⟨hd.1, hd.2, h⟩` |

---

## Part 2 · `provenance` (milestone 2)

Statement: if `u ∈ run tr w c` and `w ≠ u`, some message of `tr` was sent by `u` to another node and
carried chunk `c`.
Follow the data backwards: the LAST message `m` of the trace brought `u` into `(w, c)` either from `w`'s
own old support, or from `m.src`'s support of `c`. In the second case either `m.src = u` and `m` is the
message you want, or `u` was already at `m.src`, and the induction hypothesis must be used at `m.src`, a
different node. So the induction runs from the end of the list, and it generalizes `w`. The message
found went to `w` (that is `w = m.dst` from milestone 1), and `w ≠ u`, so it went to another node.

**R7 · `induction l using List.reverseRecOn generalizing w with | nil => ?_ | append_singleton l x ih => ?_`**
changes the **goal list and the context**. There is one goal for the empty list and one for `l ++ [x]`, the
list whose LAST element is `x`. `ih` is the statement for `l`. `generalizing w` takes `w` (and every
hypothesis that mentions it) out of the context before the induction, so `ih` holds for **every** `w`.
Placeholders: `{α : Type} (P : List α → ℕ → Prop) (l : List α) (w : ℕ)`. The arms `?_` leave both cases
as goals; in your proof, write the cases' tactics after `=>` instead.

| Before | After |
|---|---|
| `⊢ P l w` | `⊢ P [] w`, `ih : ∀ (w : ℕ), P l w ⊢ P (l ++ [x]) w` |

`List.reverseRecOn` is the list recursion that adds elements at the end. Plain `induction l` adds them
at the front, `x :: l`, and then the first message is the one in your way: the rest of the trace runs
from the state after it, which is not the start state that `run` and `ih` speak about.

**R8 · `Finset.mem_singleton`** changes a **hypothesis** (with `rw … at h`) or the goal. The lemma is
`a ∈ {b} ↔ a = b`. `simp` applies it by itself, so in the `nil` case `simp [run, init] at hu` turns
`hu : u ∈ run [] w c` into `hu : u = w`. Placeholders: `{α : Type} (a b : α)`.

| Before | After |
|---|---|
| `h : a ∈ {b} ⊢ G` | `h : a = b ⊢ G` |

**R9 · `exact absurd h hn`** **closes** any goal from `h : A` and `hn : ¬A`. A hypothesis `hw : w ≠ u` is
`¬(w = u)`. With `hu : u = w`, the sides are the other way round, and `hu.symm : w = u` turns them.
Placeholders: `{α : Type} (u w : α) (G : Prop)`.

| Before | After |
|---|---|
| `hu : u = w, hw : w ≠ u ⊢ G` | closed by `exact absurd hu.symm hw` |

**R10 · `rw [List.foldl_concat]`** changes the **goal** (or a hypothesis, with `at h`). The lemma is
`List.foldl f b (l ++ [x]) = f (List.foldl f b l) x`: the last element is applied to the fold of the rest.
Placeholders: `{α β : Type} (f : β → α → β) (b : β) (x : α) (l : List α)`. In `hu : u ∈ run (l ++ [m]) w c`,
first `unfold run at hu` (R1), so the fold is visible.

| Before | After |
|---|---|
| `⊢ P (List.foldl f b (l ++ [x]))` | `⊢ P (f (List.foldl f b l) x)` |

**R11 · `rcases e with h | ⟨hb, hc, h⟩`** changes the **goal list and the context**. `e` is a proof of
`A ∨ (B ∧ C ∧ D)`, for example a milestone applied to its arguments, `mem_deliver _ m w c u hu`. There is
one goal per side of the `∨`, and the pattern `⟨hb, hc, h⟩` also splits both `∧` of the right side.
Placeholders: `(A B C D G : Prop) (e : A ∨ B ∧ C ∧ D)`. (`∧` binds tighter than `∨`, so
`A ∨ B ∧ C ∧ D` is `A ∨ (B ∧ (C ∧ D))`.)

| Before | After |
|---|---|
| `e : A ∨ B ∧ C ∧ D ⊢ G` | `h : A ⊢ G`, `hb : B, hc : C, h : D ⊢ G` |

**R12 · `obtain ⟨x, hx, h₁, h₂, h₃⟩ := e`** changes the **context**: from `e : ∃ x ∈ l, A x ∧ B x ∧ C x`
it adds the witness `x` and its four facts. `∃ x ∈ l, …` means `∃ x, x ∈ l ∧ …`, and the pattern is
written flat. Placeholders: `{α : Type} (l : List α) (A B C : α → Prop)`. Use it on `ih w hu hw`, the
induction hypothesis applied to a node and the two facts it needs.

| Before | After |
|---|---|
| `e : ∃ x ∈ l, A x ∧ B x ∧ C x ⊢ G` | `hx : x ∈ l, h₁ : A x, h₂ : B x, h₃ : C x ⊢ G` |

**R13 · `List.mem_append_left _ hx`** is a term: from `hx : a ∈ s`, a proof of `a ∈ s ++ t`. A witness in
`l` is still in `l ++ [m]`. Lean finds `t` from the goal, so write `_`. Placeholders:
`{α : Type} (a : α) (s t : List α)`.

| Before | After |
|---|---|
| `hx : a ∈ s ⊢ a ∈ s ++ t` | closed by `exact List.mem_append_left _ hx` |

**R14 · `List.mem_append_right _ (List.mem_singleton_self a)`** is a term for `a ∈ l ++ [a]`: the last
message is in the trace. `List.mem_singleton_self a : a ∈ [a]`, and `List.mem_append_right l h` turns
`h : a ∈ t` into `a ∈ l ++ t`. Placeholders: `{α : Type} (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ a ∈ l ++ [a]` | closed by `exact List.mem_append_right _ (List.mem_singleton_self a)` |

**R15 · `exact ⟨x, hx, h₁, h₂, h₃⟩`** **closes** a goal `∃ y ∈ l, A y ∧ B y ∧ C y`: the witness, then its
membership and its three facts, in the same flat shape as R12. Any of the parts can be a term such as
R13. Placeholders: `{α : Type} (l : List α) (A B C : α → Prop) (x : α)`.

| Before | After |
|---|---|
| `hx : x ∈ l, h₁ : A x, h₂ : B x, h₃ : C x ⊢ ∃ y ∈ l, A y ∧ B y ∧ C y` | closed |

**R16 · `by_cases hs : Q`** changes the **goal list and the context**: one goal becomes two, with
`hs : Q` in the first and `hs : ¬Q` in the second. Placeholders: `(Q G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hs : Q ⊢ G`, `hs : ¬Q ⊢ G` |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: a 6-register `mov` machine.** `movStep r p` copies register `p.1` into register `p.2`:
`def movStep (r : Fin 6 → ℕ) (p : Fin 6 × Fin 6) : Fin 6 → ℕ := fun w => if w = p.2 then r p.1 else r w`.
Every register ends holding some register's start value: `∃ v, tr.foldl movStep r₀ w = r₀ v`. A value
in register `w` came from register `p.1` in the last move, so the induction runs from the end and
generalizes `w` (R7). Peel the last move (R10), unfold it (R1), split its `if` (R2), and use `ih p.1` or
`ih w`. Look at the third line, the `pos` goal after `split_ifs`: `unfold movStep` unfolded EVERY
`movStep`, also the one inside the fold, which is now written out as a `fun`. `exact ih p.1` still works,
since it is the same function, but the goal is hard to read. The exercise avoids this by unfolding `deliver` only in milestone 1, about an arbitrary state.

```lean-goal
⊢ ∃ v, List.foldl movStep r₀ (l ++ [p]) w = r₀ v
⊢ ∃ v, movStep (List.foldl movStep r₀ l) p w = r₀ v
⊢ ∃ v, List.foldl (fun r p w => if w = p.2 then r p.1 else r w) r₀ l p.1 = r₀ v
```

**W2: lifting a witness from `l` to `l ++ [a]`.** From `h : ∃ x ∈ l, 5 < x ∧ x ≠ 0 ∧ x < 100`, R12 names
the witness, and R15 with R13 rebuilds the statement for the longer list.

| After `obtain ⟨x, hx, h₁, h₂, h₃⟩ := h` |
|---|
| `hx : x ∈ l, h₁ : 5 < x, h₂ : x ≠ 0, h₃ : x < 100 ⊢ ∃ x ∈ l ++ [a], 5 < x ∧ x ≠ 0 ∧ x < 100` |

---

## Part 3 · `erase_subset` (milestone 3)

Statement: if `Done tr`, every chunk `c ≠ u` is among the chunks `u` sends to other nodes:
`univ.erase u ⊆ ((tr.filter (fun m => m.src = u ∧ m.dst ≠ u)).map (fun m => m.chunk)).toFinset`. Take `c ≠ u`; the
owner `c` ends with every node in its support, `u` too; milestone 2 at `w := c` gives the message.

**R17 · `intro c hc`** changes the **goal and the context**: for finite sets, `s ⊆ t` means "every member
of `s` is a member of `t`", so `intro` takes the member `c` and the fact `hc : c ∈ s`. Placeholders:
`{α : Type} (s t : Finset α)`.

| Before | After |
|---|---|
| `⊢ s ⊆ t` | `hc : c ∈ s ⊢ c ∈ t` |

**R18 · `rw [Finset.mem_erase] at h`** changes a **hypothesis** (or the goal, without `at`). The lemma is
`a ∈ s.erase b ↔ a ≠ b ∧ a ∈ s`. Placeholders: `{α : Type} [DecidableEq α] (a b : α) (s : Finset α)`.

| Before | After |
|---|---|
| `h : a ∈ s.erase b ⊢ G` | `h : a ≠ b ∧ a ∈ s ⊢ G` |

**R19 · `Finset.mem_univ a`** is a term: `a ∈ Finset.univ`, for every element of a finite type such as
`Fin n`. Placeholders: `(n : ℕ) (a : Fin n)`.

| Before | After |
|---|---|
| `⊢ a ∈ Finset.univ` | closed by `exact Finset.mem_univ a` |

**R20 · `rw [List.mem_toFinset]`** changes the **goal**. The lemma is `a ∈ l.toFinset ↔ a ∈ l`.
Placeholders: `{α : Type} [DecidableEq α] (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ a ∈ l.toFinset` | `⊢ a ∈ l` |

**R21 · `rw [List.mem_map]`** changes the **goal**. The lemma is `b ∈ l.map f ↔ ∃ a ∈ l, f a = b`: an entry
of the mapped list comes from an entry of `l`. Placeholders: `{α β : Type} (f : α → β) (l : List α) (b : β)`.

| Before | After |
|---|---|
| `⊢ b ∈ List.map f l` | `⊢ ∃ a ∈ l, f a = b` |

**R22 · `List.mem_filter`** changes the **goal** with `rw`. The lemma is
`x ∈ l.filter p ↔ x ∈ l ∧ p x = true`. As a term, `List.mem_filter.mpr ⟨hx, hp⟩` proves the membership
from its two halves (`.mpr` uses an `↔` right to left), so it can fill a slot of R15. Placeholders:
`{α : Type} (p : α → Bool) (l : List α) (x : α)`.

| Before | After |
|---|---|
| `⊢ x ∈ List.filter p l` | `⊢ x ∈ l ∧ p x = true` |

**R23 · `simp [hs, hd]`** **closes** the filter guard `decide (a = b ∧ c ≠ b) = true` from `hs : a = b` and
`hd : c ≠ b`. The filter in the spec tests `decide (m.src = u ∧ m.dst ≠ u) = true`, where `decide` turns
the statement into a `Bool`. Write it in place as `(by simp [hs, hd])`. Placeholders:
`{α : Type} [DecidableEq α] (a b c : α)`.

| Before | After |
|---|---|
| `hs : a = b, hd : c ≠ b ⊢ decide (a = b ∧ c ≠ b) = true` | closed |

---

## Part 4 · `card_chunks_le` (milestone 4)

Statement: the set of chunks `u` sends to other nodes has at most as many elements as there are such
messages.

**R24 · `List.toFinset_card_le l`** is a term: `l.toFinset.card ≤ l.length`. Duplicates count once in the
set, so it is no larger than the list. Placeholders: `{α : Type} [DecidableEq α] (l : List α)`.

| Before | After |
|---|---|
| `⊢ l.toFinset.card ≤ l.length` | closed by `exact List.toFinset_card_le l` |

**R25 · `rw [List.length_map]`** changes the **goal** (or a hypothesis, with `at h`). The lemma is
`(l.map f).length = l.length`. Placeholders: `{α β : Type} (f : α → β) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.map f l).length` | `⊢ P l.length` |

---

## Part 5 · `send_lower_bound`

Statement: if `Done tr`, every node `u` is the sender of at least `n − 1` messages of `tr` to other nodes. The chain is
`n − 1 = #(univ.erase u) ≤ #(chunks u sends) ≤ (messages u sends).length`, from milestones 3 and 4.

**R26 · `Finset.card_le_card h`** is a term: from `h : s ⊆ t`, `s.card ≤ t.card`. Use it in a `have`.
Placeholders: `{α : Type} (s t : Finset α)`.

| Before | After |
|---|---|
| `h : s ⊆ t ⊢ s.card ≤ t.card` | closed by `exact Finset.card_le_card h` |

**R27 · `rw [Finset.card_erase_of_mem ha]`** changes the **goal** (or a hypothesis, with `at h`). The lemma
is `a ∈ s → (s.erase a).card = s.card - 1`, and its argument is the proof that `a` is a member (R19 for
`univ`). Placeholders: `{α : Type} [DecidableEq α] (a : α) (s : Finset α) (ha : a ∈ s)`.

| Before | After |
|---|---|
| `⊢ P (s.erase a).card` | `⊢ P (s.card - 1)` |

**R28 · `rw [Finset.card_fin]`** changes the **goal** (or a hypothesis). The lemma is
`(Finset.univ : Finset (Fin n)).card = n`. Placeholders: `(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P Finset.univ.card` | `⊢ P n` |

**R29 · `omega`** **closes** a goal of linear arithmetic over ℕ or ℤ: `+`, `-`, `≤`, `<`, `=`, and
multiplication by numerals. It uses the hypotheses of that kind in the context and knows that ℕ
subtraction stops at 0. Anything else, such as a `card` or a list length, it treats as an unknown number,
so two hypotheses that share such a term chain. Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `h1 : a - 1 ≤ b, h2 : b ≤ c ⊢ a - 1 ≤ c` | closed |

### Worked combination (W3, not the exercise's objects)

**W3: required labels force a long list.** If every label `0, 1, 2, 3` appears among the `f`-values of
`l`, then `l` has at least 4 entries. R26 on the subset, R24 on the mapped list, R25 to drop the `map`,
`Finset.card_range` (`(Finset.range k).card = k`) to count the labels, then R29:

| After `have h1 := Finset.card_le_card h` | After `have h2 := List.toFinset_card_le (l.map f)` |
|---|---|
| `h1 : (Finset.range 4).card ≤ (List.map f l).toFinset.card ⊢ 4 ≤ l.length` | `h2 : (List.map f l).toFinset.card ≤ (List.map f l).length ⊢ 4 ≤ l.length` |

| After `rw [List.length_map] at h2` | After `rw [Finset.card_range] at h1` |
|---|---|
| `h2 : (List.map f l).toFinset.card ≤ l.length ⊢ 4 ≤ l.length` | `h1 : 4 ≤ (List.map f l).toFinset.card ⊢ 4 ≤ l.length` |

---

## Part 6 · `send_bytes`

Statement: `((n : ℚ) - 1) * (M / n) ≤ (count) * (M / n)` with `M ≥ 0`. The vector of `M` bytes is cut into
`n` chunks of `M / n` bytes, so this is Part 5 multiplied by `M / n`. It is stated in ℚ because `M / n` is
a fraction. Use `send_lower_bound` itself: it is proved above, so you can apply it here.

**R30 · `exact_mod_cast h`** **closes** a goal that is `h` with casts added: `h` is about natural numbers,
the goal says the same about their images `↑a` in ℚ. Placeholders: `(a b : ℕ)`.

| Before | After |
|---|---|
| `h : a ≤ b + 1 ⊢ ↑a ≤ ↑b + 1` | closed |

**R31 · `apply mul_le_mul_of_nonneg_right`** changes the **goal list**. The lemma is
`b ≤ c → 0 ≤ a → b * a ≤ c * a`: multiplying both sides by a number `a ≥ 0` keeps `≤`. `apply` leaves its
two premises as goals. Placeholders: `(b c a : ℚ)`; ℝ works too.

| Before | After |
|---|---|
| `⊢ b * a ≤ c * a` | `⊢ b ≤ c`, `⊢ 0 ≤ a` |

**R32 · `linarith`** **closes** a linear inequality over ℚ or ℝ that follows from the hypotheses by adding
them up with nonnegative factors. Unlike `omega` it works in ℚ, and unlike `omega` it knows nothing about
ℕ subtraction. Placeholders: `(x y : ℚ)`.

| Before | After |
|---|---|
| `h : x ≤ y + 1 ⊢ x - 1 ≤ y` | closed |

**R33 · `positivity`** **closes** a goal `0 ≤ e` or `0 < e` by the shape of `e`: a quotient of nonnegative
numbers is nonnegative, a cast of a natural number is nonnegative. For a variable such as `M` it uses a
hypothesis `0 ≤ M` from the context. Placeholders: `(M : ℚ) (k : ℕ)`.

| Before | After |
|---|---|
| `hM : 0 ≤ M ⊢ 0 ≤ M / ↑k` | closed |

### Worked combination (W4, not the exercise's objects)

**W4: a ℕ bound with subtraction, moved into ℚ.** From `h : a - 3 ≤ b` in ℕ, prove `(a : ℚ) - 3 ≤ b`. The
cast of `a - 3` is not `↑a - 3` when `a < 3` (ℕ subtraction stopped at 0), so first restate the fact
without `-` with R29, then cast it with R30, then R32:

| After `have h1 : a ≤ b + 3 := by omega` | After `have h2 : (a : ℚ) ≤ b + 3 := by exact_mod_cast h1` |
|---|---|
| `h1 : a ≤ b + 3 ⊢ ↑a - 3 ≤ ↑b` | `h2 : ↑a ≤ ↑b + 3 ⊢ ↑a - 3 ≤ ↑b` |

---

## Traps

- The spec theorems end in `:=` and the hole is the `sorry` on the next line. Replace it with `by` and
  indented tactics. Without `by`, `rw [...] at h1` gives "Unknown identifier `rw`". The milestones already
  start with `:= by`.
- Counting does not work here. A node's support never shrinks, and sending does not change what the
  sender holds, so no count at `u` goes up with `u`'s sends. Use provenance: find, for each chunk `c ≠ u`,
  a message from `u` carrying `c`.
- Do not induct on the trace from the front (`induction tr`). The rest of the trace then runs from the state
  after the first message, not from `init n`, and `run` is about `init n`. Induct from the end (R7).
- Generalize `w`. The induction hypothesis is needed at `m.src`, the sender of the last message, not at
  `w`. Without `generalizing w`, `ih` is about the fixed `w` and takes no node argument: the first error
  is already at `ih w hu hw`, "Application type mismatch: The argument w has type Fin n … but is expected
  to have type u ∈ run l w c". `ih m.src hu hs` fails the same way, with "The argument m.src …".
- `unfold deliver` unfolds every `deliver`, also the one inside `List.foldl deliver (init n) l`, and the
  hypothesis becomes a page of `fun supp m w c => …` (W1). Unfold it only in milestone 1, for an arbitrary
  state; in `provenance`, apply milestone 1 to `hu` instead.
- `List.foldl deliver (init n) l` and `run l` are the same thing by definition: `ih` accepts `hu` as it is,
  without folding `run` back.
- The milestone `mem_deliver` gives `c = m.chunk`; the goal wants `m.chunk = c`. Write `hc.symm`.
- The count is of sends to OTHER nodes, so the witness needs `m.dst ≠ u`. `mem_deliver` gives
  `hd : w = m.dst`, and `rw [hd] at hw` turns `hw : w ≠ u` into `hw : m.dst ≠ u`.
- Do not cast `n - 1` into ℚ: `((n - 1 : ℕ) : ℚ)` equals `(n : ℚ) - 1` only when `n ≥ 1`. State
  `n ≤ (count) + 1` in ℕ with `omega` and cast that (W4).
- The filter in the goal prints as `List.filter (fun m => decide (m.src = u ∧ m.dst ≠ u)) tr`. To state a
  helper about it, write it as in the spec, `tr.filter (fun m => m.src = u ∧ m.dst ≠ u)`; Lean adds the
  `decide` itself.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a definition's body in `h` | `unfold d at h` | R1 |
| both branches of an `if` in `h` | `split_ifs at h with hd` | R2 |
| `∈ s ∪ t` → `∨` | `rw [Finset.mem_union] at h` | R3 |
| split `h : A ∨ B` | `rcases h with h \| h` | R4 |
| prove `A ∨ B` | `exact Or.inl h` / `exact Or.inr h` | R5 |
| halves of `∧` / build `A ∧ B ∧ C` | `hd.1`, `hd.2` / `⟨h₁, h₂, h₃⟩` | R6 |
| induction from the end, `ih` for every `w` | `induction l using List.reverseRecOn generalizing w with \| nil => … \| append_singleton l x ih => …` | R7 |
| `∈ {b}` → `= b` | `simp` (or `rw [Finset.mem_singleton]`) | R8 |
| a goal from contradictory facts | `exact absurd h hn` | R9 |
| last element of a fold | `rw [List.foldl_concat]` | R10 |
| split `A ∨ B ∧ C ∧ D` from a lemma | `rcases lemma args with h \| ⟨hb, hc, h⟩` | R11 |
| take apart `∃ x ∈ l, A x ∧ B x ∧ C x` | `obtain ⟨x, hx, h₁, h₂, h₃⟩ := e` | R12 |
| a member of `l` is a member of `l ++ t` | `List.mem_append_left _ hx` | R13 |
| the last element is a member | `List.mem_append_right _ (List.mem_singleton_self a)` | R14 |
| prove `∃ x ∈ l, A x ∧ B x ∧ C x` | `exact ⟨x, hx, h₁, h₂, h₃⟩` | R15 |
| split on a fact | `by_cases hs : Q` | R16 |
| prove `s ⊆ t` | `intro c hc` | R17 |
| `∈ s.erase b` | `rw [Finset.mem_erase] at h` | R18 |
| `a ∈ univ` | `Finset.mem_univ a` | R19 |
| `∈ l.toFinset` / `∈ l.map f` / `∈ l.filter p` | `List.mem_toFinset` / `List.mem_map` / `List.mem_filter` | R20–R22 |
| a filter guard `decide (a = b ∧ c ≠ b) = true` | `by simp [hs, hd]` | R23 |
| set of entries ≤ length; length of a map | `List.toFinset_card_le l`; `rw [List.length_map]` | R24, R25 |
| subset → card ≤ card | `Finset.card_le_card h` | R26 |
| card of `s.erase a` / of `univ` | `Finset.card_erase_of_mem ha` / `Finset.card_fin` | R27, R28 |
| linear arithmetic over ℕ, `-` included | `omega` | R29 |
| a ℕ inequality, read in ℚ | `exact_mod_cast h` | R30 |
| multiply an inequality by `a ≥ 0` | `apply mul_le_mul_of_nonneg_right` | R31 |
| linear arithmetic over ℚ | `linarith` | R32 |
| `0 ≤ M / ↑k` | `positivity` | R33 |
| see the state | infoview | |
