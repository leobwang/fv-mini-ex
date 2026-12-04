# M329 · Pipeline fill: m microbatches on p stages need m + p − 1 cycles: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `exact`, `have`, `simp`, `structure`, natural
numbers. `by_contra!` from E065. **New here:** the pigeonhole principle as
`Finset.card_le_card_of_injOn`, `Set.InjOn` and `Set.MapsTo` on a `Finset.range`, fields of a structure
hypothesis, induction that carries a bound, `omega`, and the pipeline-fill bound itself:

Pipeline parallelism (GPipe) splits a model into p stages on p devices and a batch into m microbatches.
Microbatch k goes through stage 0, then stage 1, …, then stage p − 1, and every stage works on one
microbatch at a time. In the forward pass that gives the classic staircase:

```
cycle    0   1   2   3   4   5        (m = 4 microbatches, p = 3 stages, t k s = k + s)
stage 0  k0  k1  k2  k3  .   .
stage 1  .   k0  k1  k2  k3  .
stage 2  .   .   k0  k1  k2  k3
```

An op started in cycle c finishes at time c + 1, and the next stage can start it in cycle c + 1. The
last op starts in cycle 5 = m + p − 2 and finishes at time 6 = m + p − 1, so the run takes
m + p − 1 = 6 cycles. Every stage s is idle for s cycles before its first op and p − 1 − s cycles after
its last, so each stage, not only the first and the last, has p − 1 idle slots inside the run. These idle
slots on all stages together are the **pipeline bubble**. The exercise proves that no schedule does better and that the staircase
achieves it.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P`, `Q` and `G` stand for "the rest of your goal". The step changes only the part shown.
- Placeholders are written as Lean binders: `(n c : ℕ)` are natural numbers, `(f : ℕ → ℕ)` a function.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `t k s` | the cycle in which stage `s` starts microbatch `k`; it finishes at time `t k s + 1` |
| `Valid m p t` | `t` is a valid schedule: a structure with the two fields `dep` and `oneAtATime` |
| `ht.dep`, `ht.oneAtATime` | the two facts inside `ht : Valid m p t` (R6) |
| `∃ k < m, Q k` | there is a `k` with `k < m` and `Q k`; it is `∃ k, k < m ∧ Q k` (R9) |
| `∀ k < m, Q k` | for every `k` with `k < m`, `Q k` |
| `Finset.range m` | the finite set `{0, 1, …, m − 1}` |
| `↑(Finset.range m)` | the same set, cast to a `Set ℕ` (what `Set.InjOn` and `Set.MapsTo` take) |
| `(Finset.range m).card` | its number of elements, `m` (R4) |
| `Set.InjOn f s` | `f` is injective on `s`: `a ∈ s`, `b ∈ s`, `f a = f b` give `a = b` (R11) |
| `Set.MapsTo f s t` | `f` maps every element of `s` into `t` (R3) |
| `∀ ⦃i⦄, …` | a strict-implicit binder: like `∀ i, …`, but `i` is filled in only once a later explicit argument (here the membership proof) is given; `intro i` introduces it as usual (R3, R11) |
| `m - 1` | subtraction in `ℕ`: it stops at 0, so `0 - 1 = 0`. `omega` knows this (R8) |
| `(fun k => t k s) a` | the function `k ↦ t k s` applied to `a`, that is `t a s` (R12 evaluates it) |
| `case succ`, `case refine_2` | the goal names after `induction` and after `refine ⟨?_, ?_⟩` |

---

## Part 1 · `fill_lower_bound`

Statement: for `m, p ≥ 1` and every valid schedule `t`, some microbatch `k < m` at some stage `s < p`
finishes at time `m + p − 1` or later. The argument: stage 0 runs m ops in m distinct cycles
(`oneAtATime`), so by pigeonhole one of them starts at cycle m − 1 or later. That microbatch then starts
at least one cycle later at every further stage (`dep`), so at stage p − 1 it starts at m + p − 2 or
later and finishes at m + p − 1 or later.

### Pigeonhole at stage 0

**R1 · `by_contra! h`** changes the **goal and the context**: the goal becomes `False`, and `h` is the
negation of the old goal, with the `¬` pushed inside (`¬ ∃ i < n, c ≤ f i` becomes `∀ i < n, f i < c`).
Placeholders: `(n c : ℕ) (f : ℕ → ℕ)`.

| Before | After |
|---|---|
| `⊢ ∃ i < n, c ≤ f i` | `h : ∀ i < n, f i < c ⊢ False` |

**R2 · `Finset.card_le_card_of_injOn f hmaps hinj`** changes the **context**. The lemma is the
pigeonhole principle: `Set.MapsTo f ↑s ↑t → Set.InjOn f ↑s → s.card ≤ t.card`. If `f` maps the finite set
`s` into `t` and is injective on `s`, then `s` has at most as many elements as `t`. Placeholders:
`(n c : ℕ) (f : ℕ → ℕ)`, `s = Finset.range n`, `t = Finset.range c` (the lemma's `t` is a set, not the
schedule). `simp at hc` then counts both sides (R4).

| Before | After `have hc := …` | After `simp at hc` |
|---|---|---|
| `⊢ G` | `hc : (Finset.range n).card ≤ (Finset.range c).card ⊢ G` | `hc : n ≤ c ⊢ G` |

**R3 · proving `Set.MapsTo f ↑(Finset.range n) ↑(Finset.range c)`** changes the **goal and the context**.
`Set.MapsTo f s t` unfolds to `∀ ⦃i⦄, i ∈ s → f i ∈ t`, so `intro i hi` works on it. Then
`simp at hi ⊢` turns membership in a range into `<` in both places: `Finset.coe_range` first turns the
cast `↑(Finset.range n)` into the interval `Set.Iio n`, then `Set.mem_Iio : a ∈ Set.Iio b ↔ a < b`
(`simp? at hi ⊢` prints exactly these two lemmas). Placeholders: `(n c : ℕ) (f : ℕ → ℕ)`.

| Before | After `intro i hi` | After `simp` (at `hi` and the goal) |
|---|---|---|
| `⊢ Set.MapsTo f ↑(Finset.range n) ↑(Finset.range c)` | `hi : i ∈ ↑(Finset.range n) ⊢ f i ∈ ↑(Finset.range c)` | `hi : i < n ⊢ f i < c` |

**R4 · `Finset.card_range`** changes the **context** (here, with `at hc`): `(Finset.range n).card = n`.
`simp at hc` applies it by itself. Placeholders: `(n c : ℕ)`.

| Before | After `rw [Finset.card_range, Finset.card_range] at hc` |
|---|---|
| `hc : (Finset.range n).card ≤ (Finset.range c).card ⊢ n ≤ c` | `hc : n ≤ c ⊢ n ≤ c` |

### Facts with their own proof, and structure fields

**R5 · `obtain ⟨i, hi, hq⟩ : ∃ i < n, Q i := by …`** changes the **context**. You first prove the `∃`
(after `:= by`, indented); then the rest of the proof gets the witness `i`, its bound `hi` and its
property `hq`. This is how the pigeonhole step becomes a microbatch `k` you can work with.
Placeholders: `(n : ℕ) (Q : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `i : ℕ, hi : i < n, hq : Q i ⊢ G` |

**R6 · a field of a structure hypothesis, `hd.gap i hi`**, changes the **context** (with `have`).
`hd : Timetable n d` is a structure: it bundles the facts `gap` and `first`. `hd.gap` is the first one,
and it is applied to its arguments like a function. In the exercise, `ht.dep k hk s hs` and
`ht.oneAtATime 0 h` work the same way. Placeholders: `(n : ℕ) (d : ℕ → ℕ) (hd : Timetable n d)`,
`(i : ℕ) (hi : i + 1 < n)`, with
`structure Timetable (n : ℕ) (d : ℕ → ℕ) : Prop where gap : ∀ i, i + 1 < n → d i + 2 ≤ d (i + 1); first : 1 ≤ d 0`.

| Before | After `have h1 := hd.gap i hi` |
|---|---|
| `⊢ G` | `h1 : d i + 2 ≤ d (i + 1) ⊢ G` |

### Following the late microbatch down the pipeline

**R7 · `induction i with | zero => … | succ j ih => …`** changes the **goal list**: one goal for `0`
and one for `j + 1`. A hypothesis about `i` (here `hi : i < n`) is carried into both cases, and the
induction hypothesis gets it as a premise: `ih : j < n → Q j`. So `intro s hs` first, then
`induction s`, and in the step feed `ih` the bound `j < n` (from `j + 1 < n`, by `omega`).
Placeholders: `(n : ℕ) (Q : ℕ → Prop) (i : ℕ)`.

| Before | After |
|---|---|
| `hi : i < n ⊢ Q i` | `hi : 0 < n ⊢ Q 0`, `ih : j < n → Q j, hi : j + 1 < n ⊢ Q (j + 1)` |

**R8 · `omega`** **closes** a goal of linear arithmetic over `ℕ` or `ℤ` (`+`, `-`, `≤`, `<`, numerals,
multiplication by numerals), using the hypotheses in the context. It knows that `ℕ` subtraction stops at
0. It treats any other expression, such as `t k s` or `diag k s`, as an unknown number, so unfold a
definition before calling it (R12). Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `h1 : a + 2 ≤ b, h2 : c - 1 ≤ a, hc : 1 ≤ c ⊢ c + 1 ≤ b` | closed |

**R9 · `refine ⟨i, hi, j, ?_, ?_⟩`** changes the **goal list**. `∃ i < n, ∃ j < q, Q i j` is
`∃ i, i < n ∧ ∃ j, j < q ∧ Q i j`, so the anonymous constructor lists the witness, its bound, the next
witness, its bound, and the property. Each `?_` becomes a goal; `by omega` in its place proves it on the
spot. Placeholders: `(n q : ℕ) (Q : ℕ → ℕ → Prop)`, witnesses `0` and `q - 1`.

| Before | After `refine ⟨0, hn, q - 1, ?_, ?_⟩` |
|---|---|
| `⊢ ∃ i < n, ∃ j < q, Q i j` | `⊢ q - 1 < q`, `⊢ Q 0 (q - 1)` |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1: five pigeons, four holes.** `f` is injective on `range 5` and every `f i < 4`. Prove the maps-to
fact `hmaps` with R3, then R2 gives `hc`, and `simp at hc` (R4) turns it into `5 ≤ 4`, which `simp`
recognises as false, so the goal closes:

```lean-goal
⊢ False
```

**W2: gaps add up along a timetable.** From `hd : Timetable n d`, prove `∀ i, i < n → d 0 + 2 * i ≤ d i`
by `intro i hi` and R7. The step uses `hd.gap j hi` (R6), `ih (by omega)` and `omega` (R8):

```lean-goal
⊢ ∀ i < n, d 0 + 2 * i ≤ d i
⊢ d 0 + 2 * i ≤ d i
```

---

## Part 2 · `diag_tight`

Statement: the diagonal schedule `diag k s = k + s` (microbatch k enters stage s in cycle k + s, the
staircase above) is valid, and every op finishes by time `m + p − 1`. Together with Part 1 this says the
best makespan is exactly `m + p − 1`.

**R10 · `refine ⟨⟨?_, ?_⟩, ?_⟩`** changes the **goal list**. A structure is built like a pair:
`⟨?_, ?_⟩` asks for its fields in order. Inside an `∧`, the goal `S ∧ B` with a two-field structure
`S` becomes three goals. Placeholders: `(n : ℕ) (d : ℕ → ℕ) (B : Prop)`.

| Before | After |
|---|---|
| `⊢ Timetable n d ∧ B` | `⊢ ∀ (i : ℕ), i + 1 < n → d i + 2 ≤ d (i + 1)`, `⊢ 1 ≤ d 0`, `⊢ B` |

**R11 · proving `Set.InjOn f s` with `intro a ha b hb hab`** changes the **goal and the context**.
`Set.InjOn f s` unfolds to `∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → f a = f b → a = b`, so `intro` takes the two
points, their memberships and the equation. In the exercise the goal starts with `∀ s < p,`, so
introduce `s` and its bound first. Placeholders: `(s : Set ℕ) (f : ℕ → ℕ)`.

| Before | After |
|---|---|
| `⊢ Set.InjOn f s` | `ha : a ∈ s, hb : b ∈ s, hab : f a = f b ⊢ a = b` |

**R12 · `simp only [D] at h ⊢`** changes the **context and the goal**: it unfolds the definition `D` in
the hypothesis `h` and in the goal (`at h ⊢` names the places; leave out `h` or `⊢` to unfold in one
place only). On the way it evaluates `(fun i => D i) a` to `D a`. Placeholders: `(a b : ℕ)` and
`def D (i : ℕ) : ℕ := 3 * i`.

| Before | After |
|---|---|
| `h : (fun i => D i) a = (fun i => D i) b ⊢ D a = D b` | `h : 3 * a = 3 * b ⊢ 3 * a = 3 * b` |

### Worked combination (W3, on an object that is not the exercise's)

**W3: the timetable `odd i = 2 * i + 1` is valid and injective.** R10 gives three goals. The `gap` goal:
`intro`, `simp only [odd]` (R12), then `omega` (R8). The `first` goal `⊢ 1 ≤ odd 0` has nothing to
introduce, and `simp [odd]` closes it alone. The injectivity goal: `intro a _ b _ hab` (R11),
`simp only [odd] at hab` (R12), then `omega` (R8):

```lean-goal
⊢ Timetable n odd ∧ Set.InjOn odd ↑(Finset.range n)
⊢ ∀ (i : ℕ), i + 1 < n → odd i + 2 ≤ odd (i + 1)
```

---

## Traps

- The spec ends in `:=` and the hole is the `sorry` below `-- END SPEC`. Replace it with `by` and
  indented tactics; without `by`, Lean reads your first tactic as a term.
- `Finset.card_le_card_of_injOn (fun k => …) ?_ hinj` with the maps-to fact left as `?_` fails with
  "don't know how to synthesize implicit argument `t`": nothing tells Lean the target set. Prove the
  maps-to fact first as `hmaps` with its target written out (R3), or name it with `(t := Finset.range c)`.
  That `t` is the lemma's target set, not the schedule.
- `omega` sees `diag k s` as an unknown, so `omega` alone fails on `diag k s + 1 ≤ m + p - 1` with
  "omega could not prove the goal". Unfold first: `simp only [diag]` (R12).
- `simp [diag]` is not the same as `simp only [diag]`: on the finish bound it also rewrites
  `k + s + 1 ≤ m + p - 1` to `k + s < m + p - 1`. Harmless for `omega`, but the goal no longer looks like
  the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `∃ …` by contradiction | `by_contra! h` | R1 |
| pigeonhole between two ranges | `Finset.card_le_card_of_injOn f hmaps hinj`, then `simp at hc` | R2, R4 |
| prove `Set.MapsTo f ↑(range n) ↑(range c)` | `intro i hi`, then `simp` at `hi` and the goal | R3 |
| `(range n).card` → `n` | `Finset.card_range` (in `simp`) | R4 |
| an `∃` fact with its own proof | `obtain ⟨k, hk, h0⟩ : ∃ k < m, … := by …` | R5 |
| use a field of `ht : Valid m p t` | `ht.dep k hk s hs`, `ht.oneAtATime s hs` | R6 |
| chain a step fact along `s < p` | `intro s hs; induction s with \| zero => … \| succ j ih => …` | R7 |
| linear arithmetic over `ℕ` | `omega` | R8 |
| prove `∃ k < m, ∃ s < p, …` | `exact ⟨k, hk, s, by omega, by omega⟩` | R9 |
| build `Valid … ∧ …` | `refine ⟨⟨?_, ?_⟩, ?_⟩` | R10 |
| prove `Set.InjOn f s` | `intro a ha b hb hab` | R11 |
| unfold a definition in `h`, in the goal | `simp only [diag] at h`, `simp only [diag]` | R12 |
| see the state | infoview | |
