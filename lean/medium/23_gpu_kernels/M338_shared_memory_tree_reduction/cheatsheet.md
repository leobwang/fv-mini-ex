# M338 · Shared-memory tree reduction with __syncthreads: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033), including `induction n with | zero => … | succ n ih => …`, and the
topic's habit (E174, M335) of modelling a kernel as a pure function: here thread `ti` of a barrier phase
stores `phase s sh ti`. **New here:** shared memory as a function `sh : ℕ → ℤ` from slot to value; a
barrier phase (the code between two `__syncthreads()`) as a function from memory to memory; a schedule
of the threads as a list, and running them in place as `List.foldl` with `Function.update`; sums over
`Finset.range` and how to split them; induction whose hypothesis ranges over every memory (`generalizing`
on a number, or a `∀ m` statement on a list); lists with no repeats (`List.Nodup`) and reorderings of a
list (`List.Perm`).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state before
and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- Placeholders are written as Lean binders. `{α β : Type}` are any types. `[Decidable c]` asks that the
  proposition `c` can be tested by an `if`; every comparison `a < n`, `a = n` on `ℕ` qualifies.
- Bound variables get renamed when a rewrite rebuilds a sum (`∑ i` may come back as `∑ x`). The name
  does not matter: `exact`, `rfl` and `rw` compare terms up to it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `sh : ℕ → ℤ` | shared memory: slot `a` holds the integer `sh a` (`sdata[a]`) |
| `phase s sh ti` | what thread `ti` stores after the phase with stride `s`, reading only `sh` |
| `reduce k sh` | the memory after the strides 2^(k-1), …, 2, 1; `reduce k sh 0` is slot 0 |
| `2 ^ k` | 2 to the power k, in `ℕ` |
| `∑ ti ∈ Finset.range n, f ti` | f 0 + f 1 + … + f (n − 1); `Finset.range n` is the set {0, …, n − 1} |
| `List.range n` | the list `[0, 1, …, n − 1]` |
| `t :: l` | the list with first element `t` and rest `l`; `[]` is the empty list |
| `List.foldl f b l` | the loop `m := b; for x in l: m := f m x; return m`, first element first |
| `seqPhase s order sh` | the phase run in place, thread by thread in the order of the list `order` |
| `Function.update m i v` | memory `m` with slot `i` set to `v` (the in-place write `sdata[i] = v`) |
| `l.Nodup` | no element of `l` appears twice (no thread runs twice) |
| `l.Perm l'`, `l ~ l'` | `l'` is `l` reordered: the same elements, each as often |
| `a ∈ l`, `a ∉ l` | `a` is (is not) an element of the list `l` |
| `fun a => if a ∈ l then … else …` | a memory given slot by slot |
| `(fun a => e) x` | `e` with `a := x`; `simp` and `simp only` reduce it (R21) |
| `ih : ∀ (f : ℕ → ℤ), …` | an induction hypothesis that holds for every memory (R1) |
| `h✝`, `inst✝` | a hypothesis Lean named for you; you cannot refer to it by name |
| `case pos`, `case neg` | the goals where the tested condition holds / fails (R15) |

---

## Part 1 · `reduce_eq_sum`

Statement: after the tree reduction on a CTA of 2^k threads, slot 0 holds the sum of slots
0, …, 2^k − 1: `reduce k sh 0 = ∑ ti ∈ Finset.range (2 ^ k), sh ti`. The induction step peels off the
first phase (stride 2^k, the largest), which turns the 2^(k+1) slots into 2^k pair sums
`sh ti + sh (ti + 2^k)`; the rest of the reduction is the same statement for k on that new memory.

The kernel being modelled is the sequential-addressing shared-memory reduction (Harris, "Optimizing
Parallel Reduction in CUDA", kernel 3; `reduce2` in NVIDIA's cuda-samples). Each CTA (thread block) of
`blockDim.x = 2^k` threads has first loaded its 2^k inputs into the shared array `sdata` (slot `ti` holds
`sh ti`); `blockIdx.x` is the CTA's index in the grid, and `out` is the global array that gets one
partial sum per CTA:

```
for (s = blockDim.x / 2; s > 0; s >>= 1) {
  if (ti < s) sdata[ti] += sdata[ti + s];
  __syncthreads();
}
if (ti == 0) out[blockIdx.x] = sdata[0];
```

### Induction over a changing memory

**R1 · `induction k generalizing f with | zero => ?_ | succ k ih => ?_`** changes the **goal list** and
the **context**. `generalizing f` takes `f` out of the context before the induction and puts it back in
each case, so `ih` holds for every memory `f`, not only the one you started with. The arms `?_` leave
both cases as goals. Placeholders: `(P : ℕ → (ℕ → ℤ) → Prop) (k : ℕ) (f : ℕ → ℤ)`.

| Before | After |
|---|---|
| `k : ℕ, f : ℕ → ℤ ⊢ P k f` | `f : ℕ → ℤ ⊢ P 0 f`, `ih : ∀ (f : ℕ → ℤ), P k f ⊢ P (k + 1) f` |

**R2 · `rw [d]`** changes the **goal**: a defined name is replaced by its body. For a recursive
definition it unfolds one level, by the equation for `0` or for `k + 1`; on `d k …` with a variable `k`
it fails ("Failed to rewrite using equation theorems"). `simp [d]` does the same and may close the goal.
Placeholders: the guide's toy memory loop `iter (k + 1) f = iter k (shift f)`, where
`shift f i = f (i + 1)`.

| Before | After |
|---|---|
| `⊢ P (iter (k + 1) f)` | `⊢ P (iter k (shift f))` |

### Splitting the sum in two halves

**R3 · `pow_succ`** changes the **goal**. The lemma is `a ^ (n + 1) = a ^ n * a`. Placeholders:
`(a n : ℕ)`.

| Before | After `rw [pow_succ]` |
|---|---|
| `⊢ P (a ^ (n + 1))` | `⊢ P (a ^ n * a)` |

**R4 · `mul_two`** changes the **goal**. The lemma is `n * 2 = n + n`. Placeholders: `(n : ℕ)`.

| Before | After `rw [mul_two]` |
|---|---|
| `⊢ P (n * 2)` | `⊢ P (n + n)` |

**R5 · `Finset.sum_range_add`** changes the **goal**: a sum of `n + m` terms becomes the first `n` plus the
last `m`. The lemma is `∑ x ∈ range (n + m), f x = ∑ x ∈ range n, f x + ∑ x ∈ range m, f (n + x)`. The
second sum is re-indexed from 0, and its terms are `f (n + x)`, with `n` on the **left** (see R10).
Placeholders: `(f : ℕ → ℤ) (n m : ℕ)`.

| Before | After `rw [Finset.sum_range_add]` |
|---|---|
| `⊢ P (∑ x ∈ Finset.range (n + m), f x)` | `⊢ P (∑ x ∈ Finset.range n, f x + ∑ x ∈ Finset.range m, f (n + x))` |

**R6 · `rw [← Finset.sum_add_distrib]`** changes the **goal**. The lemma is
`∑ x ∈ s, (f x + g x) = ∑ x ∈ s, f x + ∑ x ∈ s, g x`; right to left it merges two sums over the same set
into one sum of pairs. Placeholders: `(s : Finset ℕ) (f g : ℕ → ℤ)`.

| Before | After |
|---|---|
| `⊢ P (∑ x ∈ s, f x + ∑ x ∈ s, g x)` | `⊢ P (∑ x ∈ s, (f x + g x))` |

### Comparing two sums term by term

**R7 · `apply Finset.sum_congr rfl`, then `intro x hx`** changes the **goal**, then the **context**. The
lemma is `Finset.sum_congr : s₁ = s₂ → (∀ x ∈ s₂, f x = g x) → s₁.sum f = s₂.sum g`; `rfl` says the two
sets are the same, and what is left is "every term agrees". This is how to rewrite a term that mentions
the bound variable, which `rw` cannot do under `∑`. Placeholders: `(s : Finset ℕ) (f g : ℕ → ℤ)`.

| Before | After `apply Finset.sum_congr rfl` | After `intro x hx` |
|---|---|---|
| `⊢ ∑ x ∈ s, f x = ∑ x ∈ s, g x` | `⊢ ∀ x ∈ s, f x = g x` | `x : ℕ, hx : x ∈ s ⊢ f x = g x` |

**R8 · `rw [Finset.mem_range] at hx`** changes the **context**. The lemma is
`Finset.mem_range : m ∈ Finset.range n ↔ m < n`. Placeholders: `(x n : ℕ)`.

| Before | After |
|---|---|
| `hx : x ∈ Finset.range n ⊢ G` | `hx : x < n ⊢ G` |

**R9 · `if_pos hc`, `if_neg hc`** change the **goal**: `if c then a else b` becomes `a` when you have
`hc : c`, and `b` when you have `hc : ¬c`. Placeholders: `(c : Prop) [Decidable c] (a b : ℤ)`.

| Before | After `rw [if_pos hc]` (with `hc : c`) |
|---|---|
| `⊢ P (if c then a else b)` | `⊢ P a` |

| Before | After `rw [if_neg hc]` (with `hc : ¬c`) |
|---|---|
| `⊢ P (if c then a else b)` | `⊢ P b` |

**R10 · `rw [add_comm i]`** changes the **goal**. The lemma is `add_comm a b : a + b = b + a`. Plain
`rw [add_comm]` swaps the **first** sum it meets, which on `sh ti + sh (ti + 2 ^ k) = …` is the outer `ℤ`
sum; giving the first argument `i` picks the sum that starts with `i`. Placeholders:
`(i n : ℕ) (f : ℕ → ℤ)`.

| Before | After |
|---|---|
| `⊢ P (f i + f (i + n))` | `⊢ P (f i + f (n + i))` |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1 · an iterated shift**, `iter k f 0 = f k` for every memory `f`. R1 (with `generalizing f`), the base
by R2; in the step R2, then `rw [ih]` at the new memory `shift f`, then R2 for `shift` closes the goal.
Without `generalizing f`, `ih` would be about `f` and `rw [ih]` would find no `iter k f 0` to rewrite.

```lean-goal
⊢ iter (k + 1) f 0 = f (k + 1)
⊢ iter k (shift f) 0 = f (k + 1)
⊢ shift f k = f (k + 1)
```

**W2 · a sum over `range (n + n)` as one sum of pairs:** R5, then R6, which closes the goal (`rw` tries
`rfl`). In Part 1, `rw [pow_succ, mul_two]` (R3, R4) first turns `2 ^ (k + 1)` into `2 ^ k + 2 ^ k`.

```lean-goal
⊢ ∑ i ∈ Finset.range (n + n), f i = ∑ i ∈ Finset.range n, (f i + f (n + i))
⊢ ∑ x ∈ Finset.range n, f x + ∑ x ∈ Finset.range n, f (n + x) = ∑ i ∈ Finset.range n, (f i + f (n + i))
```

**W3 · a masked sum whose mask is always on:** R7, R8, then R9 closes the goal. In Part 1 the mask is
`phase`'s `if ti < 2 ^ k`, and R10 finishes.

```lean-goal
⊢ (∑ i ∈ Finset.range n, if i < n then g i else 0) = ∑ i ∈ Finset.range n, g i
⊢ ∀ x ∈ Finset.range n, (if x < n then g x else 0) = g x
⊢ (if i < n then g i else 0) = g i
```

---

## Part 2 · `seqPhase_eq_phase`

Statement: for every list `order` with `order ~ List.range s` (the threads 0, …, s − 1, each once, in
some order), `seqPhase s order sh = phase s sh`. The left side runs the phase with no barrier, in place,
one thread at a time in the order of the list, each thread reading the memory as the earlier threads
left it. The right side is the barrier semantics, where every thread reads the memory from before the
phase. They agree for every order because thread `a` reads slots `a` and `a + s`, and another thread `t`
writes only slot `t`, which is neither: `t ≠ a` (no thread runs twice) and `t < s ≤ a + s`. This is what
race-free means. A racy phase such as `sdata[ti] += sdata[ti + 1]` fails it: with s = 2 and the order
`[1, 0]`, thread 0 reads slot 1 after thread 1 wrote it.

The proof is a helper `key` about any list `l` of distinct threads below `s`, by induction on `l` with a
statement for every memory `m`, then used at `l = order`.

### Loops over a list of threads

**R11 · `induction l with | nil => ?_ | cons t l ih => ?_`** changes the **goal list** and the
**context**. Induction on a list: one goal for `[]`, one for `t :: l` with `ih` for `l`. When the goal is
`∀ m, …`, so is `ih`: it holds for every memory, the same effect as `generalizing` in R1. Placeholders:
`(P : List ℕ → (ℕ → ℤ) → Prop) (l : List ℕ)`.

| Before | After |
|---|---|
| `l : List ℕ ⊢ ∀ (m : ℕ → ℤ), P l m` | `⊢ ∀ (m : ℕ → ℤ), P [] m`, `t : ℕ, l : List ℕ, ih : ∀ (m : ℕ → ℤ), P l m ⊢ ∀ (m : ℕ → ℤ), P (t :: l) m` |

**R12 · `List.foldl_cons`** changes the **goal**: the first element runs first, then the loop over the
rest starts from the new value. The lemma is `List.foldl f b (a :: l) = List.foldl f (f b a) l`.
Placeholders: `{α β : Type} (f : β → α → β) (b : β) (a : α) (l : List α)`. The new start
`f b a` is a NEW memory, which is why `ih` must hold for every memory.

| Before | After `rw [List.foldl_cons]` |
|---|---|
| `⊢ P (List.foldl f b (a :: l))` | `⊢ P (List.foldl f (f b a) l)` |

**R13 · `rw [List.nodup_cons] at h`** changes the **context**. The lemma is
`List.nodup_cons : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup`. Take the parts with `h.1` and `h.2`.
Placeholders: `(a : ℕ) (l : List ℕ)`.

| Before | After |
|---|---|
| `h : (a :: l).Nodup ⊢ G` | `h : a ∉ l ∧ l.Nodup ⊢ G` |

**R14 · `rw [List.forall_mem_cons] at h`** changes the **context**. The lemma is
`List.forall_mem_cons : (∀ x ∈ a :: l, p x) ↔ p a ∧ ∀ x ∈ l, p x`. Placeholders:
`(a : ℕ) (l : List ℕ) (p : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : ∀ x ∈ a :: l, p x ⊢ G` | `h : p a ∧ ∀ x ∈ l, p x ⊢ G` |

**R15 · `by_cases h : p`** changes the **goal list**: two goals, one with `h : p` (`case pos`) and one with
`h : ¬p` (`case neg`). Placeholders: `(p G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : p ⊢ G`, `h : ¬p ⊢ G` |

**R16 · `subst h`** changes the **context** and the **goal**: with `h : a = n` where `n` is a variable,
`h` disappears and `n` is replaced by `a` everywhere. Placeholders: `(a n : ℕ) (P : ℕ → ℕ → Prop)`.
To prove `a ≠ t`, run `intro h` (now `h : a = t ⊢ False`), `subst h`, and then a hypothesis such as
`t ∉ l` has become `a ∉ l`.

| Before | After |
|---|---|
| `h : a = n ⊢ P a n` | `⊢ P a a` |

### Reading a memory after a write

**R17 · `simp`, `simp [hne]`** change the **goal**: slot `a` of `Function.update f i v` becomes `v` when
`a` is `i`, and `f a` when `hne : a ≠ i` is in the brackets. The lemmas are
`Function.update_self : Function.update f i v i = v` and
`Function.update_of_ne : a ≠ i → Function.update f i v a = f a`. Without `hne`, `simp` leaves
`Function.update f i v a` alone. Placeholders: `(f : ℕ → ℤ) (i a : ℕ) (v : ℤ)`.

| Before | After `simp` |
|---|---|
| `⊢ P (Function.update f i v i)` | `⊢ P v` |

| Before | After `simp [hne]` (with `hne : a ≠ i`) |
|---|---|
| `hne : a ≠ i ⊢ P (Function.update f i v a)` | `⊢ P (f a)` |

**R18 · `simp [ha]`** changes the **goal**: an `if` on list membership becomes its branch. With
`ha : a ∈ l` or `ha : a ∉ l` in the brackets `simp` decides `a ∈ l`; for `a ∈ t :: l` it uses
`List.mem_cons : a ∈ t :: l ↔ a = t ∨ a ∈ l`, so `a ∉ t :: l` also needs `a ≠ t`. Placeholders:
`(a t : ℕ) (l : List ℕ) (x y : ℤ)`.

| Before | After `simp [ha]` (with `ha : a ∈ l`) |
|---|---|
| `ha : a ∈ l ⊢ P (if a ∈ t :: l then x else y)` | `⊢ P x` |

| Before | After `simp [ha, hat]` (with `ha : a ∉ l`, `hat : a ≠ t`) |
|---|---|
| `ha : a ∉ l, hat : a ≠ t ⊢ P (if a ∈ t :: l then x else y)` | `⊢ P y` |

**R19 · `omega`** closes the **goal**: linear arithmetic over `ℕ` and `ℤ`, using the hypotheses, and
`≠` goals among them. It reads the linear part `t < s` of a hypothesis `t < s ∧ ∀ x ∈ l, x < s`. It
knows nothing about lists: `a ≠ t` from `t ∉ l` and `a ∈ l` is not arithmetic (use R16). Placeholders:
`(a s t : ℕ) (l : List ℕ)`.

| Before | After |
|---|---|
| `h : t < s ∧ ∀ x ∈ l, x < s ⊢ a + s ≠ t` | ∅ |

### From a permutation of `List.range n`

**R20 · `rw [hl.nodup_iff]`, then `exact List.nodup_range`** change the **goal**, then close it. With
`hl : l.Perm l'`, `hl.nodup_iff : l.Nodup ↔ l'.Nodup`, and `List.nodup_range : (List.range n).Nodup`.
Placeholders: `(n : ℕ) (l : List ℕ) (hl : l.Perm (List.range n))`.

| Before | After `rw [hl.nodup_iff]` |
|---|---|
| `hl : l.Perm (List.range n) ⊢ l.Nodup` | `⊢ (List.range n).Nodup` |

**R21 · `hl.mem_iff`, `List.mem_range`** change a **hypothesis** or the **goal**: `x ∈ l` becomes
`x ∈ List.range n` (`hl.mem_iff : x ∈ l ↔ x ∈ List.range n`), and that becomes `x < n`
(`List.mem_range`). On a hypothesis use `rw [hl.mem_iff, List.mem_range] at hx`. In the goal the
membership sits inside `(fun a => if a ∈ l …) x`, where it is about the bound `a`, and `rw` fails;
`simp only [hl.mem_iff, List.mem_range]` reduces the `fun` first and then rewrites. Placeholders: as in
R20, with `(x : ℕ) (f g : ℕ → ℤ)`.

| Before | After |
|---|---|
| `hx : x ∈ l ⊢ x < n` | `hx : x < n ⊢ x < n` |
| `⊢ P ((fun a => if a ∈ l then f a else g a) x)` | `⊢ P (if x < n then f x else g x)` |

### Worked combinations (W4, W5, on objects that are not the exercise's)

**W4 · a loop that writes only slots below `s`**, `for (i : l) m[i] = 0;` with every `i < s`, leaves
every slot `a ≥ s` alone. The statement is `∀ l m, (∀ t ∈ l, t < s) → ∀ a, s ≤ a → … = m a`. After
`intro l` and R11 the base is `simp`. The step: `intro m hlt a ha`, R14, then R12 and `rw [ih _ hlt.2 a ha]`
at the new memory `Function.update m t 0`; then `have hne : a ≠ t := by omega` (R19) and `simp [hne]`
(R17). In Part 2 the same frame argument covers both reads, `a` and `a + s`, of a later thread.

```lean-goal
⊢ List.foldl (fun m i => Function.update m i 0) m (t :: l) a = m a
⊢ Function.update m t 0 a = m a
```

**W5 · one slot after one write, by cases on the written slot**,
`Function.update f i v a = if a = i then v else f a`: R15 on `a = i`. In `case pos`, R16 turns the goal
into `Function.update f a v a = if a = a then v else f a`, and `simp` closes it (R17, and `a = a` is
true). In `case neg`, `simp [h]` closes it (R17 with `h : ¬a = i`). In Part 2 the written slot is thread
`t`'s, and the case split is on whether `a` is `t` or a later thread.

---

## Traps

- Part 1 with plain `induction k` (no `generalizing sh`): after `rw [reduce]` the goal is about
  `reduce k (phase (2 ^ k) sh) 0`, but `ih : reduce k sh 0 = …` is about the old memory, and `rw [ih]`
  fails with "Did not find an occurrence of the pattern reduce k sh 0". The reduction applies the
  largest stride first, so the step's memory is `phase (2 ^ k) sh`, and `ih` must hold for every memory.
- `rw [reduce]` before the induction, on `reduce k sh 0` with a variable `k`, fails with "Failed to
  rewrite using equation theorems for `reduce`": the equations are for `0` and `k + 1` only (R2).
- R5 gives the upper half as `sh (2 ^ k + x)`, while `phase` reads `sh (ti + 2 ^ k)`. Plain
  `rw [add_comm]` swaps the outer sum instead, giving `sh (ti + 2 ^ k) + sh ti = sh ti + sh (2 ^ k + ti)`;
  write `rw [add_comm ti]` (R10).
- `rw [phase]` directly under `∑` fails with "Failed to rewrite using equation theorems for `phase`":
  the term `phase (2 ^ k) sh x` mentions the bound variable `x`. Go to one term with R7 first.
- Part 2 by `induction order` directly: the step has `horder : (t :: l).Perm (List.range s)` and
  `ih : l.Perm (List.range s) → seqPhase s l sh = phase s sh`, whose premise is false (a tail of
  `order` is not a reordering of all of 0, …, s − 1), and its memory is still `sh`. State `key` with what
  `horder` gives instead (no repeats, every thread below `s`) and for every memory.
- `key` for the fixed memory `sh` (no `∀ m`): after R12 the rest of the list runs on
  `Function.update sh t (sh t + sh (t + s))`, and `rw [ih …]` fails with "Did not find an occurrence of
  the pattern List.foldl (fun m ti => …) sh l".
- In `case pos` (`a ∈ l`), `simp [ha]` alone stops at
  `Function.update m t (m t + m (t + s)) a + Function.update m t (m t + m (t + s)) (a + s) = m a + m (a + s)`:
  it needs both `a ≠ t` and `a + s ≠ t` (R17). Leaving out `a + s ≠ t` leaves
  `Function.update m t (m t + m (t + s)) (a + s) = m (a + s)`. These two facts are the race freedom.
- `have h1 : a ≠ t := by omega` fails: `t ∉ l` and `a ∈ l` are not arithmetic. Use `intro h`, `subst h`,
  `exact hnd.1 ha` (R16). Without the `subst`, `exact hnd.1 ha` fails with a type mismatch: `hnd.1`
  expects `t ∈ l`, and `ha` is `a ∈ l`.
- In `case neg`, `simp [ha]` alone (no `by_cases` on `a = t`) stops at
  `Function.update m t (m t + m (t + s)) a = if a = t then m a + m (a + s) else m a`; split on `a = t`
  (R15) and use R16 or `hat` (R17, R18).
- `rw [key …]` right after `funext ti` fails: the goal is `seqPhase s order sh ti = phase s sh ti`, and
  the `List.foldl` appears only after `rw [seqPhase]`.
- At the end, `rw [horder.mem_iff]` fails with "Did not find an occurrence of the pattern ?m ∈ order":
  the membership is inside `(fun a => if a ∈ order …) ti`, about the bound `a`. Use
  `simp only [horder.mem_iff, List.mem_range]` (R21).
- `simp`, `simp_all`, `aesop`, `grind`, `exact?` and `try?` prove neither part, and neither do
  `grind [reduce, phase, Finset.sum_range_add]`,
  `induction k generalizing sh <;> simp_all [reduce, phase, pow_succ, mul_two, Finset.sum_range_add]`,
  `simp [seqPhase, phase]`, `grind [seqPhase, phase]` or
  `induction order generalizing sh <;> simp_all [seqPhase, phase]`. Both parts need an induction with
  the right hypothesis.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction whose hypothesis holds for every memory | `induction k generalizing f with \| zero => ?_ \| succ k ih => ?_` | R1, W1 |
| unfold a definition (one level of a recursive one) | `rw [d]`, `simp [d]` | R2 |
| `a ^ (n + 1)` → `a ^ n * a` | `rw [pow_succ]` | R3 |
| `n * 2` → `n + n` | `rw [mul_two]` | R4 |
| sum over `range (n + m)` → two sums | `rw [Finset.sum_range_add]` | R5, W2 |
| two sums over one set → one sum | `rw [← Finset.sum_add_distrib]` | R6, W2 |
| compare two sums term by term | `apply Finset.sum_congr rfl` then `intro x hx` | R7, W3 |
| `x ∈ Finset.range n` → `x < n` | `rw [Finset.mem_range] at hx` | R8 |
| take an `if` branch | `rw [if_pos hc]`, `rw [if_neg hc]` | R9 |
| swap one chosen sum | `rw [add_comm i]` | R10 |
| induction on a list, `ih` for every memory | `induction l with \| nil => ?_ \| cons t l ih => ?_` on `∀ m, …` | R11, W4 |
| run the first thread, then the rest | `rw [List.foldl_cons]` | R12 |
| split `(t :: l).Nodup` | `rw [List.nodup_cons] at h`, then `h.1`, `h.2` | R13 |
| split `∀ x ∈ t :: l, p x` | `rw [List.forall_mem_cons] at h` | R14 |
| memory equation → one slot | `funext a` | TACTIC_STATES |
| case on a condition | `by_cases h : a ∈ l`, `by_cases h : a = t` | R15 |
| replace a variable by its value | `subst h` | R16 |
| read a slot after a write | `simp` (own slot), `simp [hne]` (`hne : a ≠ i`) | R17, W5 |
| decide `if a ∈ l`, `if a ∈ t :: l` | `simp [ha]`, `simp [ha, hat]` | R18 |
| `a + s ≠ t` from `t < s`; linear arithmetic | `omega` | R19 |
| `l ~ List.range n` → `l.Nodup` | `rw [hl.nodup_iff]; exact List.nodup_range` | R20 |
| `l ~ List.range n`: `x ∈ l` → `x < n` | `rw [hl.mem_iff, List.mem_range] at hx`; under `fun`: `simp only [hl.mem_iff, List.mem_range]` | R21 |
| a helper for every list and memory | `have key : ∀ (l : List ℕ) (m : ℕ → ℤ), … := by intro l; induction l with …` | W4 |
| see the state | infoview | |
