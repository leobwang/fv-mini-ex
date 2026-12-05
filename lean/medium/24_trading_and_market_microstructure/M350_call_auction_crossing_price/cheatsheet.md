# M350 · Call-auction volume peaks at the crossing tick or the next one: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: structures, `List`, `induction`). **New here:** sums
over a filtered list (`List.filter`, `List.map`, `List.sum`) and induction through them; `by_cases`
on a test inside an `if`; `omega` for linear arithmetic over `ℕ` and `ℤ`, with `min` and `max`;
`Antitone`/`Monotone` as hypotheses and as goals. The trading notions (prices in integer ticks,
sizes in integer lots):

- **call auction**: orders are collected first, then everything trades at one price `p`. (A
  continuous book trades order by order at many prices; that is M349.)
- **bid** / **ask**: a buy order / a sell order. Its **limit** `L` is the worst price it accepts: a
  bid trades at any `p ≤ L`, an ask at any `p ≥ L`.
- **demand** `demand bids p`: total size of the bids willing to buy at `p`. It can only fall as `p`
  rises (a higher price drops bids, never adds them).
- **supply** `supply asks p`: total size of the asks willing to sell at `p`. It can only rise with `p`.
- **volume** `volume bids asks p = min (demand bids p) (supply asks p)`: the most that can trade at
  `p`, since every lot needs a buyer and a seller.
- **crossing tick**: a `p` with `supply ≤ demand` at `p` and `demand ≤ supply` at `p + 1`: excess
  demand, demand minus supply counted as an integer, changes sign between `p` and `p + 1`. (In Lean
  `demand` and `supply` are `ℕ`, where `demand - supply` is truncated at `0` and never negative; this
  exercise only compares them with `≤`, so no subtraction appears.) Real auctions (opening and
  closing auctions on an exchange) clear near it because that is where volume peaks: at `p` or at
  `p + 1`, and either can be strictly larger (bids `[⟨11, 5⟩]`, asks `[⟨10, 1⟩, ⟨11, 10⟩]`, `p = 10`:
  volume `1` at `10`, `5` at `11`).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type: it plays the order type (`Order`).
  `f g : ℤ → ℕ` play the curves `demand bids` and `supply asks`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Order`, `o.limit`, `o.qty` | the order record, its limit price, its size |
| `List.filter (fun o => decide (p ≤ o.limit)) os` | the orders of `os` whose limit is at least `p`, in list order |
| `decide (p ≤ o.limit) = true` | the test "`p ≤ o.limit`" written as a `Bool` that came out `true` |
| `List.map Order.qty l` | the list of sizes of the orders in `l` |
| `(…).sum` | the sum of a list of numbers; `[].sum = 0` |
| `if c then u else v` | `u` when `c` holds, `v` otherwise (from `List.filter_cons`, R5) |
| `Antitone f` | `∀ ⦃a b⦄, a ≤ b → f b ≤ f a`: `f` never goes up |
| `Monotone f` | `∀ ⦃a b⦄, a ≤ b → f a ≤ f b`: `f` never goes down |
| `min a b`, `max a b` | the smaller, the larger of two numbers |
| `case pos`, `case neg` | the goals after `by_cases`: the test holds, the test fails (R6) |
| `case inl`, `case inr` | the goals after `rcases` on an `∨`: left side, right side (R10) |

---

## Part 1 · `demand_antitone`

Statement: `Antitone (demand bids)`: for ticks `p ≤ q`, `demand bids q ≤ demand bids p`. In words:
raising the price never adds bids. Order by order: a bid willing at `q` is also willing at `p`.

### Falling and rising curves

**R1 · `intro a b hab` on `Antitone f`** changes the **goal**. `Antitone f` is a definition,
`∀ ⦃a b⦄, a ≤ b → f b ≤ f a`, and `intro` opens it: the larger point ends up on the LEFT of `≤`.
Placeholders: `(f : ℤ → ℕ)`.

| Before | After |
|---|---|
| `⊢ Antitone f` | `a b : ℤ, hab : a ≤ b ⊢ f b ≤ f a` |

### Induction over a list, through `filter`, `map` and `sum`

**R3 · `induction l with | nil => ?_ | cons x xs ih => ?_`** changes the **goal list and the context**.
The other variables (the two ticks and their order) stay fixed, so `ih` is the same claim for the
tail. No `generalizing` is needed here: nothing in the claim changes from one order to the next.
Placeholders: `{α : Type} (G : List α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `l : List α ⊢ G l` | `⊢ G []`, `ih : G xs ⊢ G (x :: xs)` |

**R4 · `simp`** **closes** the `nil` case: `List.filter_nil`, `List.map_nil` and `List.sum_nil` make
both sides `0`. In the exercise, name the definition so `simp` unfolds it: `simp [demand]`.
Placeholders: `{α : Type} (t₁ t₂ : α → Bool) (w : α → ℕ)`; `t₁`, `t₂` are Bool tests on an order, not ticks.

| Before | After |
|---|---|
| `⊢ (List.map w (List.filter t₁ [])).sum ≤ (List.map w (List.filter t₂ [])).sum` | no goal |

**R5 · `List.filter_cons`** changes the **goal**: one step of a filter. Placeholders:
`{α : Type} (t : α → Bool) (x : α) (xs : List α)`, where `t` is the Bool test. The lemma is
`(x :: xs).filter t = if t x = true then x :: xs.filter t else xs.filter t`. In the exercise the test
is `t = fun o => decide (p ≤ o.limit)` with `p` the tick, so the condition reads
`decide (p ≤ o.limit) = true`. Write `simp only [demand, List.filter_cons] at ih ⊢`: unfolding `demand`
in `ih` as well keeps `ih` and the goal speaking about the same sums (see Traps).

| Before | After |
|---|---|
| `⊢ P (List.filter t (x :: xs))` | `⊢ P (if t x = true then x :: List.filter t xs else List.filter t xs)` |

**R6 · `by_cases h : A`** changes the **goal list and the context**: two goals, one where `A` holds and
one where it fails. In the exercise you split twice, on `p ≤ o.limit` and on `q ≤ o.limit`; chain them
with `<;>` so the second split happens in both goals of the first (four goals). Placeholders: `(a b : ℤ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : a ≤ b ⊢ G`, `h : ¬a ≤ b ⊢ G` |

**R7 · `simp [h]`** changes the **goal**: with `h : A` it turns `if decide A = true then u else v`
into `u`, with `h : ¬A` into `v`. `simp` also evaluates `map` and `sum` on a cons (`List.map_cons`,
`List.sum_cons`: `((x :: xs).map w).sum = w x + (xs.map w).sum`). Placeholders: `(a b : ℤ) (u v : List ℕ)`.

| Before | After |
|---|---|
| `h : a ≤ b ⊢ P (List.map id (if decide (a ≤ b) = true then 7 :: u else v)).sum` | `⊢ P (7 + u.sum)` |
| `h : ¬a ≤ b ⊢ P (List.map id (if decide (a ≤ b) = true then 7 :: u else v)).sum` | `⊢ P v.sum` |

**R8 · `simp` cancels a common summand** in the **goal**: `c + s ≤ c + t` becomes `s ≤ t`
(`add_le_add_iff_left`). When the order is kept on both sides, the goal after R7 is exactly `ih`.
Placeholders: `(c s t : ℕ)`.

| Before | After |
|---|---|
| `⊢ c + s ≤ c + t` | `⊢ s ≤ t` |

**R9 · `omega`** **closes** a linear goal over `ℕ` or `ℤ` that follows from the hypotheses. Anything that
is not `+`, `-`, a numeral, a constant factor, `min` or `max`, such as a sum `(xs.map w).sum`, is one
unknown (an *atom*); two atoms are the same only if written the same. It also closes a goal whose
hypotheses contradict each other: in the impossible case "willing at `q` but not at `p`" you have
`p ≤ q`, `q ≤ o.limit` and `¬p ≤ o.limit`. Placeholders: `(s t c : ℕ) (a b L : ℤ)`.

| Before | After |
|---|---|
| `hab : a ≤ b, hb : b ≤ L, ha : ¬a ≤ L ⊢ c + s ≤ t` | no goal |
| `h : s ≤ t ⊢ s ≤ c + t` | no goal |

**W1: a filtered sum is at most the full sum.** `nearKg ps r` is the weight of the parcels with
`zone ≤ r`. After R3 the `cons` goal is

```lean-goal
⊢ nearKg (x :: xs) r ≤ (List.map Parcel.kg (x :: xs)).sum
```

`simp only [nearKg, List.filter_cons] at ih ⊢` (R5) puts an `if decide (x.zone ≤ r) = true …` in the
goal and the unfolded sum in `ih`. `by_cases hx : x.zone ≤ r <;> simp [hx]` (R6, then R7 and R8 in
both goals) leaves, in the two cases,

```lean-goal
⊢ (List.map Parcel.kg (List.filter (fun x => decide (x.zone ≤ r)) xs)).sum ≤ (List.map Parcel.kg xs).sum
⊢ (List.map Parcel.kg (List.filter (fun x => decide (x.zone ≤ r)) xs)).sum ≤ x.kg + (List.map Parcel.kg xs).sum
```

and `all_goals omega` (R9) closes both from `ih`, whose atoms are written the same.

---

## Part 2 · `supply_monotone`

Statement: `Monotone (supply asks)`: for ticks `p ≤ q`, `supply asks p ≤ supply asks q`. In words:
raising the price never removes asks. The proof is Part 1 with `supply`, the test `o.limit ≤ _`
and the inequality the other way round.

**R2 · `intro a b hab` on `Monotone f`** changes the **goal**. `Monotone f` is
`∀ ⦃a b⦄, a ≤ b → f a ≤ f b`: the smaller point stays on the left. Placeholders: `(f : ℤ → ℕ)`.

| Before | After |
|---|---|
| `⊢ Monotone f` | `a b : ℤ, hab : a ≤ b ⊢ f a ≤ f b` |

Then R3 to R9 as in Part 1.

---

## Part 3 · `crossing_tick_max`

Statement: if `supply asks p ≤ demand bids p` and `demand bids (p + 1) ≤ supply asks (p + 1)`, then
for every tick `p'`, `volume bids asks p' ≤ max (volume bids asks p) (volume bids asks (p + 1))`. In
words: at or left of `p` the volume is capped by supply, which is largest at `p`, where it IS the
volume (by `h1`); right of `p` it is capped by demand, which is largest at `p + 1`, where it IS the
volume (by `h2`).

### Comparing two points of a curve

**R10 · `rcases le_or_gt a b with h | h`** changes the **goal list and the context**. The lemma is
`le_or_gt a b : a ≤ b ∨ b < a`; `rcases … with h | h` gives one goal per side. Over `ℤ`, `b < a` is the
same as `b + 1 ≤ a`, and `omega` converts between the two. Placeholders: `(a b : ℤ)`.

| Before | After |
|---|---|
| `⊢ G` | `h : a ≤ b ⊢ G`, `h : b < a ⊢ G` |

**R11 · `hf hab`** changes the **context** (inside `have`): a `Monotone`/`Antitone` fact applied to an
order fact is the inequality. `hf : Monotone f` and `hab : a ≤ b` give `hf hab : f a ≤ f b`;
`hg : Antitone g` gives `hg hab : g b ≤ g a`. Your theorems work the same way:
`supply_monotone asks h`, `demand_antitone bids h`. If the order fact is not literally a hypothesis,
prove it in place: `hg (by omega)`; the `have` must then state its type, which tells `omega` the
inequality to prove. Placeholders: `(f g : ℤ → ℕ) (hf : Monotone f) (hg : Antitone g) (a b : ℤ)`.

| Before | After `have h1 : f a ≤ f b := hf hab` | After `have h2 : g b ≤ g (a + 1) := hg (by omega)` |
|---|---|---|
| `⊢ f a + g b ≤ f b + g (a + 1)` | `h1 : f a ≤ f b ⊢ f a + g b ≤ f b + g (a + 1)` | `h2 : g b ≤ g (a + 1) ⊢ f a + g b ≤ f b + g (a + 1)` |

**R12 · `simp only [g]`** changes the **goal**: it unfolds the definition `g`. `omega` treats
`volume bids asks p'` as one atom; after `simp only [volume]` it sees the `min` inside. Placeholders:
`(n c : ℕ)` with `cap n c := min n c`.

| Before | After |
|---|---|
| `⊢ P (cap n c)` | `⊢ P (min n c)` |

**R13 · `omega` with `min` and `max`** **closes** the goal: it splits every `min` and `max` into its
cases by itself. Placeholders: `(a b c d : ℕ)`.

| Before | After |
|---|---|
| `h1 : c ≤ d ⊢ min a c ≤ max (min a b) d` | no goal |

**W2: below a rising curve on the left, below a falling curve on the right.** For `hf : Monotone f`
and `hg : Antitone g`, `∀ x, cap (f x) (g x) ≤ f a + g a`. After `intro x`, R10 splits at `a`; R11 gives
the curve fact for each side, and R12 unfolds `cap`:

| Before | After |
|---|---|
| `h : x ≤ a ⊢ cap (f x) (g x) ≤ f a + g a` | no goal, after `have h1 : f x ≤ f a := hf h`, `simp only [cap]`, `omega` |
| `h : a < x, h1 : g x ≤ g a ⊢ min (f x) (g x) ≤ f a + g a` | no goal, after `omega` (R13) |

The `inr` fact is `hg (by omega)`: `hg` needs `a ≤ x`, and `h : a < x` is not literally that.

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads `intro` as a term:
  "Unknown identifier `intro`".
- **A FAIL with no Lean error in sight.** On a failure `./check lean M350` prints only the last 25
  lines, which are the checker's own probe output (`#print axioms`, the elaborated definitions);
  Lean's errors come before them. Run `./check -v lean M350` to see them.
- **`ih` still says `demand os q`.** `simp only [demand, List.filter_cons]` without `at ih ⊢`
  rewrites only the goal and leaves `ih` in terms of `demand`, while the goal has the unfolded sums:
  `omega` sees different atoms and fails. (`simp only [List.filter_cons]` alone makes no progress at
  all: the filter is hidden inside `demand`.) Unfold `demand` in both:
  `simp only [demand, List.filter_cons] at ih ⊢` (R5).
- **`Antitone` swaps the sides.** After `intro p q hpq` the goal is `demand bids q ≤ demand bids p`,
  the LARGER tick on the left (R1). Likewise `demand_antitone bids h` with `h : a ≤ b` gives
  `demand bids b ≤ demand bids a` (R11).
- **`have h3 := demand_antitone bids (by omega)` fails.** Without a stated type Lean does not know
  which two ticks are meant, and `omega` gets a goal with unknowns in it. Write the type out:
  `have h3 : demand bids p' ≤ demand bids (p + 1) := demand_antitone bids (by omega)` (R11). (Passing
  `h : p < p'` itself is also accepted: over `ℤ`, `p < p'` is defined as `p + 1 ≤ p'`.)
- **`omega` does not look inside `volume`.** Without `simp only [volume]` it treats each
  `volume bids asks _` as an unrelated number and fails (R12).
- **Four cases after two `by_cases`.** `by_cases hp : … <;> by_cases hq : …` gives four goals; follow
  with `<;> simp [hp, hq] <;> omega` to treat them all. With `;` instead of `<;>` only the first goal
  gets the next tactic. When `simp` keeps the order on both sides it cancels `o.qty` (R8), and the
  goal is then `ih` itself, which `omega` still closes.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| open `Antitone f` | `intro p q hpq` (goal: `f q ≤ f p`) | R1 |
| open `Monotone f` | `intro p q hpq` (goal: `f p ≤ f q`) | R2 |
| induction over the orders | `induction bids with \| nil => … \| cons o os ih => …` | R3 |
| close the `nil` case | `simp [demand]` | R4 |
| one filter step, in `ih` and goal | simp only [demand, List.filter_cons] at ih ⊢ | R5 |
| split on a test, at both ticks | `by_cases hp : p ≤ o.limit <;> by_cases hq : q ≤ o.limit` | R6 |
| decide the `if`s, evaluate `map`/`sum` | `simp [hp, hq]` | R7, R8 |
| finish linear arithmetic over `ℕ`/`ℤ` | `omega` | R9, R13 |
| split on `p' ≤ p` | `rcases le_or_gt p' p with h \| h` | R10 |
| use a curve fact | `have h3 : … := supply_monotone asks h`, `… := demand_antitone bids (by omega)` | R11 |
| let `omega` see the `min` | `simp only [volume]` | R12 |
| start a tactic proof | replace `sorry` with `by` and the tactics | |
| see the state | infoview | |
