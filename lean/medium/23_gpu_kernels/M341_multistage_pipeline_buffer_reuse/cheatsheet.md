# M341 · Multistage cp.async pipeline: when is buffer reuse safe?: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033): `List`, `fun`, `rw`, `have`, `exact`, `rfl`. **New here:** a GPU
pipeline as a state machine: the ring of shared-memory stages is a function `ℕ → ℕ` (stage ↦ tile id),
one cp.async copy is a `Function.update`, and a run is a `List.foldl` of copies over `List.range`.
Proving facts about such a fold: induction on the list with a generalized start, and splitting the
list (`List.range_add`, `List.range_succ`, `List.foldl_append`). Divisibility facts for `%` with a
variable modulus, which `omega` cannot handle by itself.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`have`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `G` is a goal the example does not care about, and a hypothesis
  `hg` only finishes the example.
- Placeholders are written as Lean binders. `{α β : Type}` are any types. `[DecidableEq α]` asks that
  equality on `α` be decidable, which `Function.update` needs; `ℕ` qualifies.
- Bound variables get renamed when a rewrite rebuilds a `∀` or a `fun` (`∀ y ∈ l` may come back as
  `∀ x ∈ l`). The name does not matter.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `buf : ℕ → ℕ` | a ring of stages: `buf b` is the id of the tile in stage `b` (stages ≥ S are never read) |
| `Function.update f a v` | `f` with the value at `a` replaced by `v`: one cp.async copy when `a = j % S`, `v = j` |
| `List.range n` | the list `[0, 1, …, n − 1]` |
| `List.foldl f b [x₁, …, xₙ]` | `f (… (f (f b x₁) x₂) …) xₙ`: start from `b`, apply the steps in order (the loads, in issue order) |
| `List.foldl (load S) init l b` | the tile in stage `b` after the loads in `l`, starting from the ring `init` |
| `l ++ l'` | `l` followed by `l'` |
| `x :: l`, `[x]` | the list with head `x` and tail `l`; the one-element list |
| `List.map (fun x => n + x) l` | `l` with `n` added to every element |
| `∀ j ∈ l, P j`, `∃ a ∈ l, P a` | for every / some element of the list `l` |
| `a ≠ b` | `a = b → False` |
| `s ∣ n` | `s` divides `n` |
| `x % s`, `x / s` | remainder and quotient (`x / 0 = 0`, `x % 0 = x`) |
| `head✝`, `tail✝`, `tail_ih✝` | names Lean made up after `induction`; name them with `with` or `rename_i` (R2) |
| `fun x => 0` | the ring holding tile 0 everywhere (`fun _ => 0` in the source) |

---

## Part 1 · `load_miss`

Statement: if no load in the list `l` writes stage `b` (`∀ j ∈ l, j % S ≠ b`), then folding the loads
of `l` over any ring `buf` leaves stage `b` as it was. This is the frame rule of the pipeline: a copy
touches one stage only.

**R1 · `rw [d]`** changes the **goal**: a defined name applied to its arguments becomes its body. Extra
arguments are kept: `bufAt S D t init (t % S)` and `load S buf j b` unfold with `rw [bufAt]` and
`rw [load]`. Placeholders: `(f g : ℕ → ℕ) (x : ℕ)`, with the guide's `comp2 f g = f ∘ g`.

| Before | After |
|---|---|
| `⊢ P (comp2 f g x)` | `⊢ P ((f ∘ g) x)` |

**R2 · `induction l generalizing a`** changes the **goal list**: one goal for `[]` and one for `x :: l`.
With `generalizing a` the induction hypothesis holds **for every** `a`, not only the `a` you started
with. A fold over `x :: l` restarts from the new start `f a x`, so its IH must be usable there (W1).
Lean names the cons case's variables `head✝ tail✝ tail_ih✝`; name them with
`induction l generalizing a with | nil => … | cons x l ih => …`, or with `rename_i x l ih` as in the
guide. Placeholders: `(Q : ℕ → List ℕ → Prop) (l : List ℕ) (a : ℕ)`.

| Before | After `induction l generalizing a` | After `rename_i x l ih` (cons case) |
|---|---|---|
| `l : List ℕ, a : ℕ ⊢ Q a l` | `a : ℕ ⊢ Q a []`, `tail_ih✝ : ∀ (a : ℕ), Q a tail✝ ⊢ Q a (head✝ :: tail✝)` | `ih : ∀ (a : ℕ), Q a l ⊢ Q a (x :: l)` |

In `load_miss` the hypothesis `h` mentions `l`, so `induction` carries it along: the IH becomes
`ih : ∀ (buf : ℕ → ℕ), (∀ j ∈ l, j % S ≠ b) → List.foldl (load S) buf l b = buf b`, and you use it as
`ih _ hl` (the `_` is the new ring, found by `rw`).

**R3 · `rw [List.forall_mem_cons] at h`** changes the **context**. The lemma is
`(∀ x ∈ a :: l, p x) ↔ p a ∧ ∀ x ∈ l, p x`; `rw … at h` rewrites the hypothesis `h` instead of the goal.
Placeholders: `(p : ℕ → Prop) (x : ℕ) (l : List ℕ)`.

| Before | After |
|---|---|
| `h : ∀ y ∈ x :: l, p y ⊢ G` | `h : p x ∧ ∀ x ∈ l, p x ⊢ G` |

**R4 · `obtain ⟨h1, h2⟩ := h`** changes the **context**: `h : A ∧ B` is replaced by its two halves.
Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `h1 : A, h2 : B ⊢ G` |

**R5 · `rw [List.foldl_cons]`, `rw [List.foldl_nil]`** change the **goal**. The lemmas are
`List.foldl f b (a :: l) = List.foldl f (f b a) l` (do the first step) and `List.foldl f b [] = b`.
Placeholders: `{α β : Type} (f : β → α → β) (b : β) (a : α)`; `[a]` is `a :: []`.

| Before | After `rw [List.foldl_cons]` | After `rw [List.foldl_nil]` |
|---|---|---|
| `⊢ P (List.foldl f b [a])` | `⊢ P (List.foldl f (f b a) [])` | `⊢ P (f b a)` |

**R6 · `rw [Function.update_of_ne hne]`** changes the **goal**. The lemma is
`a ≠ a' → Function.update f a' v a = f a`: reading another entry than the one written gives the old
value. It wants `a ≠ a'` with the **read** index first; from `hne : a' ≠ a` pass `hne.symm`.
Placeholders: `{α β : Type} [DecidableEq α] (f : α → β) (a a' : α) (v : β)`.

| Before | After `rw [Function.update_of_ne hne.symm]` |
|---|---|
| `hne : a' ≠ a ⊢ P (Function.update f a' v a)` | `⊢ P (f a)` |

---

## Part 2 · `safe_of_lt`

Statement: for D < S, every iteration t reads tile t from stage t % S, whatever the initial ring.
The loads before iteration t computes are 0, …, t + D. Split them into 0, …, t, whose last load writes
tile t to stage t % S, and the D prefetches t + 1, …, t + D. A prefetch t + 1 + k (k < D) would hit
stage t % S only if S divides k + 1, and k + 1 ≤ D < S rules that out. So Part 1 applies to them.

**R7 · `rw [Function.update_self]`** changes the **goal**. The lemma is `Function.update f a v a = v`:
reading the entry just written gives the new value. Placeholders:
`{α β : Type} [DecidableEq α] (f : α → β) (a : α) (v : β)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a v a)` | `⊢ P v` |

**R8 · `intro` through a definition** changes the **goal and the context**. `Safe S D` is defined as a
`∀`; `intro` unfolds the definition by itself and introduces the variables. Placeholders:
`(f : ℕ → ℕ)`, with the guide's `AllPos f := ∀ n, 0 < f n`.

| Before | After `intro n` |
|---|---|
| `⊢ AllPos f` | `n : ℕ ⊢ 0 < f n` |

**R9 · `rw [Nat.add_right_comm]`** changes the **goal**. The lemma is `a + b + c = a + c + b`; `+` groups to
the left, so this swaps the last two summands. `rw` rewrites the first sum of three terms it finds; in
the exercise the only one is `t + D + 1`, which becomes `t + 1 + D`, the shape R10 needs.
Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (a + b + c)` | `⊢ P (a + c + b)` |

**R10 · `rw [List.range_add]`** changes the **goal**. The lemma is
`List.range (n + m) = List.range n ++ List.map (fun x => n + x) (List.range m)`: the first n numbers,
then the next m numbers written as n + 0, …, n + (m − 1). With `n := t + 1`, `m := D` this is "up to
tile t" followed by the D prefetches. Placeholders: `(n m : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.range (n + m))` | `⊢ P (List.range n ++ List.map (fun x => n + x) (List.range m))` |

**R11 · `rw [List.foldl_append]`** changes the **goal**. The lemma is
`List.foldl f b (l ++ l') = List.foldl f (List.foldl f b l) l'`: fold `l` first, then fold `l'` from the
result. Placeholders: `{α β : Type} (f : β → α → β) (b : β) (l l' : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f b (l ++ l'))` | `⊢ P (List.foldl f (List.foldl f b l) l')` |

**R12 · `rw [lemma]` when the lemma has a hypothesis** changes the **goal list**: the goal is rewritten,
and the lemma's hypothesis becomes a new goal after it. The guide uses
`Nat.sub_add_cancel : m ≤ n → n - m + m = n`. In the exercise, `rw [load_miss]` rewrites
`List.foldl (load S) ?buf ?l ?b` to `?buf ?b` and adds the goal `∀ j ∈ ?l, j % S ≠ ?b`. **Which fold it
hits:** after R11 the goal is `List.foldl (load S) (List.foldl (load S) init (List.range (t + 1))) (List.map …) (t % S) = t`.
`rw` matches the first fold it meets from the outside, which is the outer one (the inner fold is only
its starting ring). So `?l` is the prefetch list `List.map (fun x => t + 1 + x) (List.range D)`, as
wanted. Placeholders: `(n m : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (n - m + m)` | `⊢ P n`, `⊢ m ≤ n` |

**R13 · `rw [List.range_succ]`** changes the **goal**. The lemma is `List.range (n + 1) = List.range n ++ [n]`:
the last number split off. Use it on `List.range (t + 1)` to reach the load of tile t. Placeholders:
`(n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (List.range (n + 1))` | `⊢ P (List.range n ++ [n])` |

**R14 · `intro j hj heq`** changes the **goal and the context**. The side goal of R12 is
`∀ j ∈ l, f j ≠ c`, which is `∀ j, j ∈ l → (f j = c → False)`: three `intro`s name the element, its
membership and the equation, and leave `False`. Placeholders: `(l : List ℕ) (f : ℕ → ℕ) (c : ℕ)`.

| Before | After |
|---|---|
| `⊢ ∀ j ∈ l, f j ≠ c` | `j : ℕ, hj : j ∈ l, heq : f j = c ⊢ False` |

**R15 · `rw [List.mem_map] at hy`, then `obtain ⟨k, hk, rfl⟩ := hy`** change the **context**. The lemma
is `y ∈ List.map g l ↔ ∃ a ∈ l, g a = y`. `obtain` takes the witness `k`, its membership `hk`, and the
equation `g k = y`; the pattern `rfl` uses that equation to replace `y` by `g k` everywhere (so
`heq` in the exercise becomes `(t + 1 + k) % S = t % S`). Placeholders: `(g : ℕ → ℕ) (l : List ℕ) (y : ℕ)`.

| Before | After `rw [List.mem_map] at hy` | After `obtain ⟨k, hk, rfl⟩ := hy` |
|---|---|---|
| `hy : y ∈ List.map g l ⊢ P y` | `hy : ∃ a ∈ l, g a = y ⊢ P y` | `k : ℕ, hk : k ∈ l ⊢ P (g k)` |

**R16 · `rw [List.mem_range] at hk`** changes the **context**. The lemma is `m ∈ List.range n ↔ m < n`.
Placeholders: `(k n : ℕ)`.

| Before | After |
|---|---|
| `hk : k ∈ List.range n ⊢ G` | `hk : k < n ⊢ G` |

**R17 · `have h1 := Nat.sub_mod_eq_zero_of_mod_eq heq`** changes the **context**. The lemma is
`m % s = n % s → (m - n) % s = 0`: two numbers with the same remainder differ by a multiple of s.
Placeholders: `(m n s : ℕ)`.

| Before | After |
|---|---|
| `heq : m % s = n % s ⊢ G` | `h1 : (m - n) % s = 0 ⊢ G` |

**R18 · `Nat.dvd_of_mod_eq_zero`, then `Nat.le_of_dvd`** change the **context**. The lemmas are
`n % s = 0 → s ∣ n` and `0 < n → s ∣ n → s ≤ n`: a divisor of a positive number is at most that number.
In one line: `have h2 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)`, where `by omega`
proves `0 < n`. Placeholders: `(n s : ℕ)`.

| Before | After `have hd := Nat.dvd_of_mod_eq_zero h1` | After `have h2 := Nat.le_of_dvd hn hd` |
|---|---|---|
| `h1 : n % s = 0 ⊢ G` | `hd : s ∣ n ⊢ G` | `h2 : s ≤ n ⊢ G` |

**R19 · `omega`** **closes** a goal that follows from the hypotheses by linear arithmetic over ℕ or ℤ,
truncated subtraction included (`t + 1 + k - t` is `k + 1` to it). It treats `x % s`, `x / s` and
`s * x` with a variable `s` as unknown numbers, so it cannot prove `(t + 1 + k) % S ≠ t % S` by itself:
R17 and R18 turn that into the linear fact `S ≤ t + 1 + k - t` first. Placeholders: `(a m n : ℕ)`.

| Before | After |
|---|---|
| `h : n ≤ m - a, hm : m < a + n, hn : 0 < n ⊢ False` | (closed) |

### Worked combinations (W1–W3, on objects that are not the exercise's)

**W1 · why `generalizing`.** `l.foldl (· + ·) a = a + l.sum`, a running sum started at `a`. In the cons
case the fold restarts from `a + x`, so the IH is needed at `a + x`:
`induction l generalizing a with | nil => rfl | cons x l ih => rw [List.foldl_cons, ih, List.sum_cons, Nat.add_assoc]`.

```lean-goal
⊢ List.foldl (fun x1 x2 => x1 + x2) a l = a + l.sum
```

**W2 · the last write wins.** `put buf j` stores tile j in slot 2·j. After the writes for 0, …, n, slot
2·n holds n: R13, R11, R5, R1 (`rw [put]`), then R7 closes the goal.

```lean-goal
⊢ List.foldl put buf (List.range (n + 1)) (2 * n) = n
⊢ List.foldl put buf (List.range n ++ [n]) (2 * n) = n
⊢ List.foldl put (List.foldl put buf (List.range n)) [n] (2 * n) = n
⊢ put (List.foldl put buf (List.range n)) n (2 * n) = n
⊢ Function.update (List.foldl put buf (List.range n)) (2 * n) n (2 * n) = n
```

**W3 · two indices 3 apart land in different stages of a ring of size s > 3.** R14 (one `intro`), R17,
R18, then R19:

```lean-goal
⊢ (t + 3) % s ≠ t % s
⊢ False
```

| Step | Context gains |
|---|---|
| `intro heq` | `heq : (t + 3) % s = t % s ⊢ False` |
| `have h1 := Nat.sub_mod_eq_zero_of_mod_eq heq` | `h1 : (t + 3 - t) % s = 0 ⊢ False` |
| `have h2 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)` | `h2 : s ≤ t + 3 - t ⊢ False` |
| `omega` with `hs : 3 < s` | (closed) |

---

## Part 3 · `not_safe_of_le`

Statement: for 0 < S ≤ D the pipeline is not safe. Take the zero ring `fun _ => 0`. At iteration 0 the
loads are 0, …, D, and `Safe S D` says stage 0 then holds tile 0. Now run the distance D % S, which is
below S, so Part 2 applies to it. Its iteration S · (D / S) performs exactly the same loads 0, …, D,
because `S * (D / S) + D % S = D`. Its stage is `S * (D / S) % S = 0`, and Part 2 says it holds tile
S · (D / S). So S · (D / S) = 0, but S ≤ D makes it positive. In pipeline terms, the last load into
stage 0 is tile S · ⌊D/S⌋, which is not tile 0.

**R20 · `intro h` on `¬ …`, then `have h0 := h 0`** change the **context**. `¬ A` is `A → False`, so
`intro h` assumes `A`. When `A` is a defined `∀` such as `Safe S D` or `AllPos f`, apply `h` to
arguments like a function: `h 0 (fun _ => 0)`. Placeholders: `(f : ℕ → ℕ)`.

| Before | After `intro h` | After `have h0 := h 0` |
|---|---|---|
| `⊢ ¬AllPos f` | `h : AllPos f ⊢ False` | `h0 : 0 < f 0 ⊢ False` |

**R21 · `Nat.mod_lt`** gives the **context** a fact: `Nat.mod_lt x : 0 < y → x % y < y`. Pass it where
a lemma wants `D' < S`: `safe_of_lt (Nat.mod_lt D hS)` is Part 2 at distance `D % S`, still waiting for
`t` and `init`. Placeholders: `(x y : ℕ)`.

| Before | After `have h := Nat.mod_lt x hy` |
|---|---|
| `hy : 0 < y ⊢ G` | `h : x % y < y ⊢ G` |

**R22 · `rw [Nat.mul_mod_right]`** changes the **goal** (or a hypothesis with `at h`). The lemma is
`m * n % m = 0`. Placeholders: `(m n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (m * n % m)` | `⊢ P 0` |

**R23 · `rw [Nat.div_add_mod]`** changes the **goal** (or a hypothesis). The lemma is
`n * (m / n) + m % n = m`: quotient and remainder put back together. In the exercise the left side
appears inside `S * (D / S) + D % S + 1`, which is `(S * (D / S) + D % S) + 1`, so `rw` finds it.
Placeholders: `(m n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (n * (m / n) + m % n)` | `⊢ P m` |

**R24 · `rw [Nat.zero_mod]`, `rw [Nat.zero_add]`** change the **goal** (or a hypothesis). The lemmas are
`0 % n = 0` and `0 + n = n`. Placeholders: `(n : ℕ)`.

| Before | After `rw [Nat.zero_mod]` | After `rw [Nat.zero_add]` |
|---|---|---|
| `⊢ P (0 % n) (0 + n)` | `⊢ P 0 (0 + n)` | `⊢ P 0 n` |

**R25 · `Nat.div_pos`, `Nat.mul_pos`** give the **context** positivity facts:
`Nat.div_pos : b ≤ a → 0 < b → 0 < a / b` and `Nat.mul_pos : 0 < m → 0 < n → 0 < m * n`. In the
exercise R19 then closes `False` from h0 (the fold `List.foldl (load S) (fun x => 0) (List.range (D + 1)) 0`
is 0), h1 (the same fold is `S * (D / S)`) and `0 < S * (D / S)`: it treats the fold and `S * (D / S)`
as unknown numbers, which is all it needs. Placeholders: `(a b : ℕ)`.

| Before | After `have hq := Nat.div_pos hba hb` | After `have hp := Nat.mul_pos hb hq` |
|---|---|---|
| `hb : 0 < b, hba : b ≤ a ⊢ G` | `hq : 0 < a / b ⊢ G` | `hp : 0 < b * (a / b) ⊢ G` |

**W4 · a `∀` fact read at a shifted point** (R21, R23). From `hg : ∀ a b, b < s → g (a + b) = a`, read
`g` at `s * (n / s) + n % s` and put n back together:

```lean-goal
⊢ g n = s * (n / s)
```

| Step | Context gains |
|---|---|
| `have h := hg (s * (n / s)) (n % s) (Nat.mod_lt n hs)` | `h : g (s * (n / s) + n % s) = s * (n / s) ⊢ g n = s * (n / s)` |
| `rw [Nat.div_add_mod] at h` | `h : g n = s * (n / s) ⊢ g n = s * (n / s)` |

---

## Traps

- `induction l` **without** `generalizing buf` gives `ih : … → List.foldl (load S) buf l b = buf b` for
  the original `buf` only. After `rw [List.foldl_cons]` the fold starts from `load S buf j`, and
  `rw [ih hl]` fails with "Did not find an occurrence of the pattern `List.foldl (load S) buf l b`".
- `rw [List.range_add]` directly on `List.range (t + D + 1)` splits it as `(t + D) + 1`, i.e.
  `List.range (t + D) ++ List.map (fun x => t + D + x) (List.range 1)`, which is not the split you want.
  Apply R9 first so that the range is `t + 1 + D`.
- `rw [load_miss]` leaves its hypothesis as a **second** goal (R12). Handle the two goals with `·`
  bullets; the main goal comes first.
- `omega` alone does not close the side goal of Part 2: it treats `(t + 1 + k) % S` with a variable
  `S` as an unknown number. Get the linear fact `S ≤ t + 1 + k - t` with R17 and R18 first.
- `Nat.le_of_dvd` needs `0 < n`. Here n is `t + 1 + k - t`, and `by omega` proves it.
- In Part 3, `Safe S D` with `S = 0` is **true**: `j % 0 = j`, so every tile gets its own stage. This
  is why the statement needs `0 < S`, and `Nat.mod_lt` (R21) needs it too.
- Part 3 needs Part 2 at **another** distance and iteration, not at D: `safe_of_lt` only applies to
  distances below S, and D itself is not.
- `rw [Function.update_of_ne hj]` with `hj : j % S ≠ b` fails with "Did not find an occurrence of the
  pattern `Function.update ?f b ?v (j % S)`": the lemma wants the read index first, `b ≠ j % S`. Write
  `hj.symm` (R6).
- `rw` already closes `x = x`, so a trailing `rfl` after the last rewrite fails with "No goals to be
  solved".

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold `bufAt …`, `load …` | `rw [bufAt]`, `rw [load]` | R1 |
| induction on a fold with a changing start | `induction l generalizing buf with \| nil => … \| cons j l ih => …` | R2, W1 |
| `∀ x ∈ a :: l` → head and tail | `rw [List.forall_mem_cons] at h; obtain ⟨hj, hl⟩ := h` | R3, R4 |
| first step of a fold; fold over `[]` | `rw [List.foldl_cons]`, `rw [List.foldl_nil]` | R5 |
| read an update elsewhere / at the written index | `rw [Function.update_of_ne hne]` / `rw [Function.update_self]` | R6, R7 |
| open a defined `∀` | `intro t init` | R8 |
| `a + b + c → a + c + b` | `rw [Nat.add_right_comm]` | R9 |
| `range (n + m)` → two parts; `range (n + 1)` → last split off | `rw [List.range_add]`, `rw [List.range_succ]` | R10, R13 |
| fold over `l ++ l'` | `rw [List.foldl_append]` | R11 |
| rewrite with a lemma that has a hypothesis | `rw [load_miss]`, then prove the side goal | R12 |
| `∀ j ∈ map g l, …` → a `k ∈ l` | `intro j hj heq; rw [List.mem_map] at hj; obtain ⟨k, hk, rfl⟩ := hj` | R14, R15 |
| `k ∈ range n` → `k < n` | `rw [List.mem_range] at hk` | R16 |
| same remainder → S ≤ difference | `Nat.sub_mod_eq_zero_of_mod_eq`, `Nat.dvd_of_mod_eq_zero`, `Nat.le_of_dvd` | R17, R18, W3 |
| linear arithmetic over ℕ | `omega` | R19 |
| refute a defined `∀` | `intro h; have h0 := h 0 init` | R20 |
| `x % y < y` | `Nat.mod_lt x hy` | R21 |
| `m * n % m`, `n * (m / n) + m % n`, `0 % n`, `0 + n` | `Nat.mul_mod_right`, `Nat.div_add_mod`, `Nat.zero_mod`, `Nat.zero_add` | R22–R24, W4 |
| `0 < a / b`, `0 < m * n` | `Nat.div_pos hba hb`, `Nat.mul_pos hm hn` | R25 |
| see the state | infoview | |
