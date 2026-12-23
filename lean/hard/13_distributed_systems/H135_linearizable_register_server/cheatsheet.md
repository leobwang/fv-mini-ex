# H135 · A single-server register is linearizable: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`. The lock
server (E138) and the register histories (M222) of this topic prepare for it, but are not needed.
**New here:** an invariant that says "there is a log …" about a list the state does not contain, lists that are
reorderings of each other (`List.Perm`) and how to prove it by counting, and relations between all pairs of a
list (`List.Pairwise`).

**The model.** An operation takes three steps: `invoke` (the client calls), `apply` (the server executes),
`respond` (the client gets the answer). Between them, other clients may take any number of steps.

```text
client 0   invoke wr 5 ---------------- apply ------ respond
client 1        invoke rd ---- apply ------------------------- respond (0)
                               ^ executed first, so the read returns the old value
```

**What linearizable asks for.** One order of all operations, such that (1) replayed one after the other from
the value 0, every read returns the value in the register; (2) an operation that was answered before another one
was called is not placed after it. Overlapping operations may be placed either way.

**Operations without an answer.** An operation that the server has executed, but not answered, must be in the
list, because other reads may have seen its effect; its record has `res := none`. An operation that the server
has not executed had no effect. The definition of linearizability allows dropping such a call, so `pending`
leaves it out.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`. `G : Prop` is a goal that
  the entry leaves alone.
- "no goals" means that the tactic closes the goal.
- `[DecidableEq α]` is a requirement on `α`: equality can be tested. `ℕ` meets it, and so does the exercise's
  `Rec` (its `deriving DecidableEq` line).
- The guide's toys: `Stop` is a stop of an elevator, with a number `no`, a `move` (`Move.up k` or
  `Move.jump k`) and a `fare`; `ride x ss` is the floor where the elevator ends after the stops `ss` when it
  starts on floor `x`. `Till` is a shop: `cash`, the number of `sales`, and the sales `clerk i` of each of four
  clerks; a `Ring` step is `sell i k` or `leave i`; `Start t` says that all of them are 0.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `{ id := id, op := op, inv := t, res := none }` | a record: the same as `⟨id, op, t, none⟩` |
| `{ reg := …, status := … }.time` | one field of the state that an action builds; `simp only` or `dsimp only` reads it off |
| `Function.update f k v` | the function `f` with its value at `k` replaced by `v` |
| `(serve s.reg q).1`, `(serve s.reg q).2` | the register after the server executes `q`, and what it did |
| `List.finRange c` | the list of all clients, `0` to `c - 1` |
| `List.filterMap f l` | `f` applied to each element of `l`: every `none` is dropped, `some x` gives `x` |
| `List.map Prod.fst L` | the first halves of the pairs in `L`; for a pair `p : α × β`, `p.1` and `p.2` are the halves |
| `K.Perm L` | `K` is a reordering of `L` |
| `l.Nodup` | no element occurs twice in `l` |
| `List.Pairwise R l` | `R a b` holds whenever `a` stands before `b` in `l` |
| `List.count a l` | how often `a` occurs in `l` |
| `(b == a) = true` | the Boolean test `b == a` succeeds: `b = a` |
| `Relation.ReflTransGen Next s₀ s` | zero or more steps lead from `s₀` to `s` |
| `b✝`, `c✝`, `fst✝` | names you did not choose. In a `tail` case, `b✝` and `c✝` are the states before and after the last step |

---

## Part 1 · `legal_append` (milestone 1)

Statement: to replay `σ ++ τ` from `x`, replay `σ` from `x`, then `τ` from the value `after x σ` that `σ`
leaves. The first half says this for `legal`, the second for `after`. One induction on `σ` proves both. W1 is the
same proof for `ride`.

**R1 · `induction σ generalizing x with | nil => ?_ | cons r rs ih => ?_`** changes the **goal list**: one goal
for the empty list, one for `r :: rs`. `generalizing x` puts `∀ x` into `ih`. You need it, because after a write
the tail is replayed from another value than `x`. Placeholders:
`{α : Type} (P : ℕ → List α → Prop) (x : ℕ) (σ : List α)`.

| Before | After |
|---|---|
| `x : ℕ, σ : List α ⊢ P x σ` | `⊢ P x []` (case `nil`) |
| | `ih : ∀ (x : ℕ), P x rs, x : ℕ ⊢ P x (r :: rs)` (case `cons`) |

**R2 · `rcases s with ⟨n, k | k, p⟩`** changes the **goal list**: `⟨…⟩` names the fields of a structure, and `|`
separates the constructors of the second field, so there is one goal for each. For the exercise's `Rec`, which has
four fields, the pattern is `⟨id, v | v, inv, res⟩`. Placeholders: `(P : Stop → Prop) (s : Stop)`.

| Before | After |
|---|---|
| `s : Stop ⊢ P s` | `k : ℕ ⊢ P { no := n, move := Move.up k, fare := p }` |
| | `k : ℕ ⊢ P { no := n, move := Move.jump k, fare := p }` |

**R3 · `simp [ride]`** changes the **goal**: a recursive function on `s :: ss` does one step. The guide uses
`simp only [ride]` to show just that. `simp [ride, ih]` also rewrites with the induction hypothesis, and closes the
goal when both sides become equal. In Part 6, `simp` with definitions and facts evaluates the initial state.
Placeholders: `(P : ℕ → Prop) (x n k : ℕ) (p : Option ℕ) (ss : List Stop)`.

| Before | After |
|---|---|
| `⊢ P (ride x ({ no := n, move := Move.up k, fare := p } :: ss))` | `⊢ P (ride (x + k) ss)` |

**R4 · `rw [Bool.and_assoc]`**, or `simp [Bool.and_assoc]`, changes the **goal**: it moves the brackets of `&&`,
the Boolean "and", to the right. `&&` groups to the left, so `a && b && c` is `(a && b) && c`. Placeholders:
`(P : Bool → Prop) (a b c : Bool)`.

| Before | After |
|---|---|
| `⊢ P (a && b && c)` | `⊢ P (a && (b && c))` |

---

## Part 2 · `pending_perm` (milestone 2)

Statement: two status functions `f` and `g` agree everywhere except at client `i`; `f` gives `i` an executed,
unanswered operation with record `r`, and `g` gives it none. Then `pending f` is `r` together with `pending g`,
in some order. Cut the list of clients at `i`: the two parts give the same records for `f` and `g`, and only the
middle differs.

**R5 · `obtain ⟨A, B, hAB⟩ := List.append_of_mem h`** changes the **context**: a list that contains `a` is cut at
`a`. With `rfl` in place of `hAB`, the variable `l` disappears and `A ++ a :: B` takes its place everywhere
(second row). `List.finRange c` is not a variable, so there you need `hAB`. Placeholders:
`{α : Type} (l : List α) (a : α)`, with `(G : Prop)` in the first row and `(P : List α → Prop)` in the second.

| Before | After |
|---|---|
| `h : a ∈ l ⊢ G` | `A B : List α, hAB : l = A ++ a :: B ⊢ G` |
| `h : a ∈ l ⊢ P l` | `A B : List α, h : a ∈ A ++ a :: B ⊢ P (A ++ a :: B)` |

**R6 · `List.mem_finRange i`, `List.nodup_finRange n`** add facts to the **context**: the list of all elements of
`Fin n` contains each `i`, and contains nothing twice. Then `rw [hAB] at hnd` states the second fact for the cut
list. Placeholders: `(n : ℕ) (i : Fin n) (G : Prop)`.

| Before | After both `have`s |
|---|---|
| `⊢ G` | `hi : i ∈ List.finRange n, hnd : (List.finRange n).Nodup ⊢ G` |

**R7 · `apply List.filterMap_congr`** changes the **goal**: two `filterMap`s of the same list are equal when the
two functions agree on each element of the list. It also applies to a goal `pending f = pending g`.
Placeholders: `{α β : Type} (l : List α) (f g : α → Option β)`.

| Before | After |
|---|---|
| `⊢ List.filterMap f l = List.filterMap g l` | `⊢ ∀ x ∈ l, f x = g x` |

**R8 · `grind`** **closes** such a goal for one part of a cut list: an element of `A` is not `a`, because then
`a` would occur twice. Placeholders: `{α β : Type} (f g : α → β) (A B : List α) (a : α)`.

| Before | After |
|---|---|
| `hnd : (A ++ a :: B).Nodup, hfg : ∀ (x : α), x ≠ a → f x = g x ⊢ ∀ x ∈ A, f x = g x` | no goals |

**R9 · `simp only [List.filterMap_append, List.filterMap_cons, h]`** changes the **goal**: `filterMap` of a cut
list is computed in parts. `List.filterMap_cons` leaves a `match` on `f a`, and `h` decides it: `some r` puts `r`
into the list, and with `h : f a = none` nothing is added. Placeholders:
`{α β : Type} (P : List β → Prop) (f : α → Option β) (A B : List α) (a : α) (r : β)`.

| Before | After |
|---|---|
| `h : f a = some r ⊢ P (List.filterMap f (A ++ a :: B))` | `⊢ P (List.filterMap f A ++ r :: List.filterMap f B)` |

**R10 · `exact List.perm_middle`** **closes** the goal: moving an element from the middle to the front is a
reordering. Placeholders: `{α : Type} (r : α) (X Y : List α)`.

| Before | After |
|---|---|
| `⊢ (X ++ r :: Y).Perm (r :: (X ++ Y))` | no goals |

**W2** cuts a list of numbers at `a` and proves that the rest does not contain `a`: R5, then R8.

---

## Part 3 · `Inv` (milestone 3)

This is a definition, so there is nothing to prove; the work is to find it. The property itself, "the operations
so far can be ordered legally", is not kept by a step on its own. When the server executes a read, you must know
that the order you have ends with the value that is in the register now, and that the read can go to the end of
that order. So `Inv` must describe one particular order.

The state does not store it. That is no problem: `Inv s` may say `∃ L, …`, and each step of the proof says how the
new `L` comes from the old one. Such an `L` is often called a *ghost log*: it exists in the proof and not in the
server. **W5** shows the pattern on the shop. The state `Till` knows how much money was taken and how many sales
there were, but not the sales. `Logged t` says that some list of sales explains both numbers:

```lean
def Logged (t : Till) : Prop := ∃ L : List ℕ, L.length = t.sales ∧ L.sum = t.cash ∧ ∀ k ∈ L, 5 ≤ k
```

In `sell i k` the new log is `L ++ [k]`; in `leave i` it is `L`. Its goals after `cases hstep` (R11):

```lean-goal
⊢ Logged { cash := t.cash + k, sales := t.sales + 1, clerk := Function.update t.clerk i (t.clerk i + 1) }
⊢ Logged { cash := t.cash, sales := t.sales, clerk := Function.update t.clerk i 0 }
```

---

## Part 4 · `inv_step` (milestone 4)

Statement: if `Inv s` holds and `Next s s'`, then `Inv s'`. There is one case per action. Take `h : Inv s` apart
with R26 first; a nested pattern `⟨hw, L, h₁, h₂, h₃⟩` goes through an `∧`, the `∃` and the `∧`s below it.

**R11 · `cases hstep with | sell i k h => ?_ | leave i h => ?_`** changes the **goal list**: one goal per action.
The next state is replaced by the state that the action builds, and the guard enters the context as `h`. In the
exercise the patterns are `| invoke i q h`, `| apply i id q t h` and `| respond i id op t h`. Placeholders:
`(t t' : Till) (P : Till → Prop)`.

| Before | After |
|---|---|
| `hstep : Ring t t' ⊢ P t'` | `h : 5 ≤ k ⊢ P { cash := t.cash + k, sales := t.sales + 1, clerk := Function.update t.clerk i (t.clerk i + 1) }` (case `sell`) |
| | `h : 0 < t.clerk i ⊢ P { cash := t.cash, sales := t.sales, clerk := Function.update t.clerk i 0 }` (case `leave`) |

**R12 · `refine ⟨L ++ [k], ?_, ?_⟩`** changes the **goal list**: you give the witness now, and each `?_` becomes a
goal about it. Placeholders: `(P Q : List ℕ → Prop) (L : List ℕ) (k : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∃ M, P M ∧ Q M` | `⊢ P (L ++ [k])`, `⊢ Q (L ++ [k])` |

**R13 · `grind [Function.update_apply]`** **closes** a goal about every client after one client's status was
updated. The lemma is `Function.update f k v i = if i = k then v else f i`; `grind` splits the `if`, and
uses that different constructors, such as `.idle` and `.waiting …`, are never equal. In the exercise it needs
the name `openRec` too when that occurs in the goal. Placeholders: `(f : Fin 4 → ℕ) (k : Fin 4) (m v : ℕ)`.

| Before | After |
|---|---|
| `hf : ∀ (i : Fin 4), f i ≤ m ⊢ ∀ (i : Fin 4), Function.update f k 0 i ≤ m` | no goals |
| `⊢ ∀ (i : Fin 4), i ≠ k → Function.update f k v i = f i` | no goals |

### Proving `Perm` by counting

**R14 · `rw [List.perm_iff_count]`** changes the **goal**: two lists are reorderings of each other exactly when
every element occurs equally often in both. With `at hp hq ⊢` it changes hypotheses and goal together.
Placeholders: `{α : Type} [DecidableEq α] (K L : List α)`.

| Before | After |
|---|---|
| `⊢ K.Perm L` | `⊢ ∀ (a : α), List.count a K = List.count a L` |

**R15 · `simp only [List.count_append, List.count_cons]`** changes the **goal**: a count becomes a sum over the
parts. Add `List.count_nil` when a list ends in `[]`, and R17 when there is a `List.map` inside. Placeholders:
`{α : Type} [DecidableEq α] (P : ℕ → Prop) (K L : List α) (a b : α)`.

| Before | After |
|---|---|
| `⊢ P (List.count a (K ++ b :: L))` | `⊢ P (List.count a K + (List.count a L + if (b == a) = true then 1 else 0))` |

**R16 · `omega`** **closes** a goal of linear arithmetic over ℕ or ℤ that follows from the hypotheses, or finds
that the hypotheses contradict each other. A count is an unknown number for it, and so is an `if` over ℕ. Below that
is enough: an unknown number of ℕ is at least 0. If you need its value, use `split_ifs` first. Placeholders: as in R15.

| Before | After |
|---|---|
| `h : List.count a K = List.count a L + if (b == a) = true then 1 else 0 ⊢ List.count a L ≤ List.count a K` | no goals |

**W3** chains them for `hp : K.Perm (L ++ M)` and `hq : M.Perm [r]`: `rw [List.perm_iff_count] at hp hq ⊢`,
`intro a`, `have h₁ := hp a`, `have h₂ := hq a`, then R15 `at h₁ h₂ ⊢`, then `omega`. Its goals:

```lean-goal
⊢ K.Perm (r :: L)
⊢ ∀ (a : ℕ), List.count a K = List.count a (r :: L)
⊢ List.count a K = List.count a (r :: L)
⊢ List.count a K = List.count a L + if (r == a) = true then 1 else 0
```

### The log, cut into parts

**R17 · `simp only [List.map_append, List.map_cons]`** changes the **goal**: `map` of a cut list, in parts. A
one-element list `[a]` is `a :: []`, so it needs `List.map_nil` too. Placeholders:
`{α β : Type} (P : List β → Prop) (f : α → β) (K L : List α) (a : α)`.

| Before | After |
|---|---|
| `⊢ P (List.map f (K ++ a :: L))` | `⊢ P (List.map f K ++ f a :: List.map f L)` |

**R18 · `rw [h.mem_iff]`, then `rw [List.mem_append]`** change the **goal**: a list and its reordering have the
same members, and a member of `L ++ M` is in `L` or in `M`. Placeholders:
`{α : Type} (K L M : List α) (a : α)`.

| Before | After `rw [h.mem_iff]` | After `rw [List.mem_append]` |
|---|---|---|
| `h : K.Perm (L ++ M) ⊢ a ∈ K` | `⊢ a ∈ L ++ M` | `⊢ a ∈ L ∨ a ∈ M` |

**R19 · `rw [List.mem_map] at h`, then `obtain ⟨⟨_, k⟩, hk, rfl⟩ := h`** change the **context**: from "`a` is the
first half of some pair in `L`" to that pair. `rfl` replaces `a` by the first half. In the exercise `a` is a
record literal, so it stays and the pair's first half is replaced. Placeholders:
`{α : Type} (G : Prop) (L : List (α × ℕ)) (a : α)`.

| Before | After `rw` | After `obtain` |
|---|---|---|
| `h : a ∈ List.map Prod.fst L ⊢ G` | `h : ∃ a_1 ∈ L, a_1.1 = a ⊢ G` | `k : ℕ, hk : (fst✝, k) ∈ L ⊢ G` |

**R20 · `simpa [List.pairwise_append] using h`** **closes** the goal when `h` and the goal become the same after
`simp`. `List.pairwise_append` says that a cut list is ordered when each part is, and each element of the first
part is before each element of the second. Here the relation reads only the second halves, so replacing the first
half `x` by `y` changes nothing. Placeholders: `(A B : List (ℕ × ℕ)) (x y k : ℕ)`.

| Before | After |
|---|---|
| `h : List.Pairwise (fun a b => a.2 < b.2) (A ++ (x, k) :: B) ⊢ List.Pairwise (fun a b => a.2 < b.2) (A ++ (y, k) :: B)` | no goals |

**R21 · `rw [List.forall_mem_append]`, then `rw [List.forall_mem_cons]`** change the **goal**: a statement about
all members of a cut list becomes one about `A`, one about `a`, and one about `B`. With `at hb ⊢` it does so in the
hypothesis too, and the parts match. Placeholders: `{α : Type} (Q : α → Prop) (A B : List α) (a : α)`.

| Before | After the first `rw` | After the second `rw` |
|---|---|---|
| `⊢ ∀ x ∈ A ++ a :: B, Q x` | `⊢ (∀ x ∈ A, Q x) ∧ ∀ x ∈ a :: B, Q x` | `⊢ (∀ x ∈ A, Q x) ∧ Q a ∧ ∀ x ∈ B, Q x` |

**R22 · `cases m`** changes the **goal list**: one goal per constructor. A function that matches on `m`, such as
`serve` on the request, can only be evaluated after that. `cases m <;> simp [ride]` does both. Placeholders:
`(P : ℕ → Prop) (m : Move) (x n : ℕ)`.

| Before | After |
|---|---|
| `m : Move ⊢ P (ride x [{ no := n, move := m, fare := none }])` | `⊢ P (ride x [{ no := n, move := Move.up k✝, fare := none }])` |
| | `⊢ P (ride x [{ no := n, move := Move.jump k✝, fare := none }])` |

---

## Part 5 · `linearizable_of_inv` (milestone 5)

Statement: `Inv s` implies that `s.hist ++ pending s.status` is linearizable. The witness is the log's order. Only
the real-time condition needs an argument: suppose that `a` stands before `b` in the log, but `b` was answered
before `a` was called. Compare the times of these four events with the two execution times.

**R23 · `rw [List.pairwise_map]`** changes the **goal**: a relation between the images `f a`, `f b` becomes a
relation between the elements of the list itself. Placeholders:
`{α β : Type} (R : β → β → Prop) (f : α → β) (L : List α)`.

| Before | After |
|---|---|
| `⊢ List.Pairwise R (List.map f L)` | `⊢ List.Pairwise (fun a b => R (f a) (f b)) L` |

**R24 · `apply h.imp_of_mem`** changes the **goal**: a list ordered by `R` is ordered by `S`, if `R a b` implies
`S a b` for any two of its elements. The premises `a ∈ L` and `b ∈ L` let you use what you know about the
elements of `L`; the plain `h.imp` does not have them. Placeholders:
`{α : Type} (R S : α → α → Prop) (L : List α)`.

| Before | After |
|---|---|
| `h : List.Pairwise R L ⊢ List.Pairwise S L` | `⊢ ∀ {a b : α}, a ∈ L → b ∈ L → R a b → S a b` |

**R25 · `rintro ⟨t, ht, hlt⟩`** changes the **goal and the context**: to prove `¬ X`, assume `X` and derive
`False`; the pattern takes the `∃` apart at once. It looks through a name such as `precedes`. You can name the
premises of R24 in the same `rintro`: `rintro a b ha hb' hab ⟨t, ht, hlt⟩`. Placeholders: `(A B : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ ¬∃ t, A t ∧ B t` | `t : ℕ, ht : A t, hlt : B t ⊢ False` |

**W4** proves with R23, R24 and `omega` that an order on the second halves of pairs gives an order on the first
halves. Its goals:

```lean-goal
⊢ List.Pairwise (fun a b => a ≤ b) (List.map Prod.fst L)
⊢ List.Pairwise (fun a b => a.1 ≤ b.1) L
⊢ ∀ {a b : ℕ × ℕ}, a ∈ L → b ∈ L → a.2 < b.2 → a.1 ≤ b.1
⊢ a.1 ≤ b.1
```

---

## Part 6 · `server_linearizable`

Statement: in every reachable state, the answered operations together with the executed, unanswered ones are
linearizable. Milestone 5 reduces this to `Inv s`; an induction on the run proves `Inv s`, with milestone 4 for
each step. W5 does the same for the shop.

**R26 · `obtain ⟨x, ha, hb⟩ := h`** changes the **context**: it takes an `∃` and the `∧` under it apart. It also
looks through a definition, so it works on `hs : Reachable s`, `h₀ : Init s₀` and `h : Inv s` directly.
Placeholders: `{α : Type} (A B : α → Prop) (G : Prop)`; in the second row `(t : Till)`, with the pattern
`⟨hc, hs, hz⟩`.

| Before | After |
|---|---|
| `h : ∃ x, A x ∧ B x ⊢ G` | `x : α, ha : A x, hb : B x ⊢ G` |
| `h : Start t ⊢ G` | `hc : t.cash = 0, hs : t.sales = 0, hz : ∀ (i : Fin 4), t.clerk i = 0 ⊢ G` |

**R27 · `induction hr with | refl => ?_ | tail _ hstep ih => ?_`** changes the **goal list**: one goal per rule of
`Relation.ReflTransGen r a b`. `refl` is the run of zero steps, so its goal is about the start `a`. `tail` is a run
to some `b✝` followed by one step `hstep : r b✝ c✝`; `ih` is the goal for `b✝`. Placeholders:
`{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` (case `refl`) |
| | `hstep : r b✝ c✝, ih : P b✝ ⊢ P c✝` (case `tail`) |

---

## Traps

- **Without `generalizing x`** (R1), the write case of `legal_append` stops at
  `legal v (rs ++ τ) = (legal v rs && legal (after v rs) τ) ∧ …`, while `ih` speaks about `x`.
- **Counting stops short.** If `omega` says "omega could not prove the goal", look at its list of unknowns. An
  entry such as `List.count a []` or `List.count a (List.map …)` was not evaluated: add `List.count_nil`,
  `List.map_cons` or `List.map_nil` to the `simp only`.
- **`grind` is not enough for `respond`.** For the order of the log and for the times in it, plain `grind` answers
  "`grind` failed" followed by some hundred lines, although each fact is easy. Ignore that list, and cut the
  statements into parts first (R20, R21). In `apply`, where the entry goes to the end, `grind` alone works.
- **`rw [hq.mem_iff]` before `List.mem_append`** fails with "Did not find an occurrence of the pattern": the goal
  is about `s.hist ++ pending s.status`, and `hq` only about `pending s.status`.
- **`simp [legal, serve]` without `cases q`** leaves a `match q with …` in the goal (R22).
- **`h.imp` instead of `h.imp_of_mem`** (R24) gives you `R a b` but neither `a ∈ L` nor `b ∈ L`, so facts about
  single elements of `L` cannot be used.
- **Use milestone 5 before the induction** in Part 6. If you induct first, `ih` says only that the old history is
  linearizable. `inv_step` needs `Inv`, and Lean answers "Application type mismatch".
- **Induct on the run `hr`, not on `hs`:** `hs : Reachable s` is an `∃`, so `induction hs with | refl …` fails
  with "Invalid alternative name `refl`: Expected `intro`".
- **Changing `Inv` changes every later proof.** Finish `linearizable_of_inv` first: it is short, and it shows
  whether `Inv` says enough about times. Then do `inv_step`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induct on a list, for every start value | `induction l generalizing x with \| nil => ?_ \| cons a l ih => ?_` | R1 |
| a record and the kind of its operation | `rcases r with ⟨id, v \| v, inv, res⟩` | R2 |
| one step of a recursive function | `simp [f, ih]` | R3 |
| move the brackets of `&&` | `simp [Bool.and_assoc]` | R4 |
| cut a list at a member | `obtain ⟨A, B, h⟩ := List.append_of_mem hmem` | R5 |
| facts about the list of all clients | `List.mem_finRange i`, `List.nodup_finRange c` | R6 |
| two `filterMap`s of one list are equal | `apply List.filterMap_congr` | R7, R8 |
| `filterMap` of a cut list | `simp only [List.filterMap_append, List.filterMap_cons, h]` | R9 |
| an element from the middle to the front | `exact List.perm_middle` | R10 |
| one goal per action | `cases hstep with \| … h => ?_` | R11 |
| give a new log | `refine ⟨newLog, ?_, ?_⟩` | R12 |
| a fact about every client after an update | `grind [Function.update_apply]` | R13 |
| `Perm` by counting | `rw [List.perm_iff_count]` at the hypotheses and the goal, `intro a` | R14 |
| evaluate counts, then compare | `simp only [List.count_append, List.count_cons, List.count_nil]` at both, `omega` | R15, R16 |
| `map` of a cut list | `simp only [List.map_append, List.map_cons, List.map_nil]` | R17 |
| membership along a `Perm` | `rw [h.mem_iff, List.mem_append]` | R18 |
| the pair behind a member of `L.map Prod.fst` | `rw [List.mem_map] at h`, `obtain ⟨⟨_, k⟩, hk, rfl⟩ := h` | R19 |
| the order is unchanged by a replacement | `simpa [List.pairwise_append] using h` | R20 |
| "for all members" of a cut list | `rw [List.forall_mem_append, List.forall_mem_cons]` | R21 |
| evaluate a `match` on a variable | `cases q <;> simp [f]` | R22 |
| `Pairwise` of a `map` | `rw [List.pairwise_map]` | R23 |
| one order implies another | `apply h.imp_of_mem` | R24 |
| prove `¬ ∃ …` | `rintro ⟨t, ht, hlt⟩` | R25 |
| take `∃` and `∧` apart | `obtain ⟨x, ha, hb⟩ := h` | R26 |
| induct over a run | `induction hr with \| refl => ?_ \| tail _ hstep ih => ?_` | R27 |
| see the state | infoview | |
