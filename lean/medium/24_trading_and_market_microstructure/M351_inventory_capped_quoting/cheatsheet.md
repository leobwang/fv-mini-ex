# M351 · Inventory-capped quoting keeps inventory bounded: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033: inductive types, `List`, `induction`). The state-machine
pattern of M348 helps but is not required. **New here:** an event type with constructors that carry a
size; splitting on it with `cases`; a step function defined by matching; `omega` on goals with
`Int.toNat`, `min` and casts from `ℕ` to `ℤ`; induction whose hypotheses stay in the goal; a concrete
witness fill for an `∃`. The trading notions (all in integer lots):

- **inventory** `q : ℤ`: the market maker's (MM's) signed position. `q > 0` is long (it owns lots),
  `q < 0` is short (it owes lots).
- **limit** `Q : ℕ`: the risk limit. The MM must keep `-Q ≤ q ≤ Q`, the **band**.
- **bid / ask**: the MM's standing offers to buy (bid) and to sell (ask). A counterparty that sells to the
  MM **hits the bid**; one that buys from the MM **lifts the ask**.
- **fill** `buy n` / `sell n`: a counterparty hits the bid / lifts the ask for `n` lots, so the MM buys
  (inventory up) / sells (inventory down). Sign convention: a quantity `> 0` means the MM buys.
- **posted size** `bidSize Q q = Q - q`, `askSize Q q = Q + q` (each `0` if negative): how much the MM
  offers on each side. They are **skewed** by inventory: a long MM shows a smaller bid and a larger ask.
- **clipping** `min n size`: a fill can take at most the posted size. A bigger order is only partly filled.
- **adversarial fills**: the theorem must hold for EVERY list of fills, since the MM does not choose
  who trades with it.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α σ : Type}` are any types: `α` plays the event type
  (`Fill`), `σ` the state type (here `ℤ`, the inventory). `Coin` is the guide's own event type.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `↑Q` | the natural number `Q` as an integer (a cast `ℕ → ℤ`) |
| `-↑Q ≤ q` | `-Q ≤ q`, the lower edge of the band |
| `a.toNat` | `Int.toNat a`: `a` as a natural number if `0 ≤ a`, else `0` |
| `min n m` | the smaller of `n` and `m` |
| `Fill.buy n`, `.buy n` | the constructor `buy` of `Fill` applied to `n`; `.buy` is short for it when the type is known |
| `[Fill.buy Q]` | the one-element list of fills |
| `List.foldl (step Q) q evs` | start at `q`, apply `step Q` to each fill of `evs` in order (what `run Q q evs` unfolds to) |
| `match e with \| Fill.buy n => … \| Fill.sell n => …` | `step` unfolded on a fill that is not yet split (R7) |
| `ih : ∀ (q : ℤ), -↑Q ≤ q → q ≤ ↑Q → …` | the induction hypothesis, for EVERY start inventory inside the band (R4) |
| `case nil`, `case cons`, `case buy`, `case sell` | the goals after `induction` and after `cases` |
| `case refine_1` … `case refine_4` | the goals left by `refine`, in order (R10) |

---

## Part 1 · `total_size_constant`

Statement: inside the band (`-Q ≤ q` and `q ≤ Q`), `bidSize Q q + askSize Q q = 2 * Q`. In words: the
total the MM shows stays `2Q` lots, only split differently between bid and ask as the inventory moves.
At an edge one side drops to `0` (at `q = Q` the bid is `0`: a full-long MM stops buying), and the
other side shows all `2Q`.

**R1 · `intro h1 h2`** changes the **goal and the context**: the hypotheses written with `→` in the goal
move into the context under the names you give. Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `⊢ A → B → C` | `h1 : A, h2 : B ⊢ C` |

**R2 · `simp only [g]`** changes the **goal**: a plain definition `g` is replaced by its body. `omega`
(R3) sees `bidSize Q q` as an unknown number until you unfold it. Placeholders: `(a : ℤ)` with
`bump a := (a + 1).toNat`.

| Before | After |
|---|---|
| `h : P (a + 1).toNat ⊢ P (bump a)` | `⊢ P (a + 1).toNat` |

**R3 · `omega` with `Int.toNat`** **closes** a linear equation or inequality over `ℕ` and `ℤ`. It knows
that `a.toNat` is `a` when `0 ≤ a` and `0` otherwise, splits the two cases by itself, and uses the
hypotheses in the context. Linear means: `+`, `-`, multiplication by a numeral, `≤`, `<`, `=`, `∧`, `∨`, `¬`.
Placeholders: `(a : ℤ)`.

| Before | After |
|---|---|
| `h : 0 ≤ a, h' : a ≤ 5 ⊢ (5 - a).toNat + a.toNat = 5` | no goal |

---

## Part 2 · `inventory_bounded`

Statement: for every start inventory `q` in the band and every list of fills `evs`,
`-Q ≤ run Q q evs ∧ run Q q evs ≤ Q`. In words: whatever the counterparties do, the clipped quotes keep
the inventory within the limit. Since `evs` is arbitrary, this covers every prefix of a trace too.

### Induction with the hypotheses still in the goal

**R4 · `induction l generalizing s with | nil => ?_ | cons x xs ih => ?_`** changes the **goal list and
the context**. `run Q q (e :: es)` continues from the NEW inventory `step Q q e`, so the induction
hypothesis must hold for every start. With the band hypotheses still written as `→` in the goal, `ih`
also asks for them at that start: `ih : ∀ (s : σ), P s → G s xs`. Then do R1 in each case. (If you
`intro h1 h2` first, `generalizing q` carries them along: `ih` comes out the same, and `h1`, `h2` are
already in the context of each case, so skip R1 there; a second `intro h1 h2` fails.)
Placeholders: `{α σ : Type} (P : σ → Prop) (G : σ → List α → Prop) (l : List α) (s : σ)`.

| Before | After |
|---|---|
| `l : List α, s : σ ⊢ P s → G s l` | `s : σ ⊢ P s → G s []`, `ih : ∀ (s : σ), P s → G s xs, s : σ ⊢ P s → G s (x :: xs)` |

**R5 · `⟨ha, hb⟩` and `h.1`, `h.2`** build and take apart `A ∧ B`: `exact ⟨ha, hb⟩` proves `A ∧ B` from
its halves, and from `h : A ∧ B` you get `h.1 : A` and `h.2 : B`. In the `nil` case, `run Q q []` is `q`
by definition, so the goal is `h1` and `h2` together. Placeholders: `(A B : Prop)`.

| Before | After `have h : A ∧ B := ⟨ha, hb⟩` |
|---|---|
| `ha : A, hb : B ⊢ C` | `h : A ∧ B ⊢ C` |

### One fill keeps the band

**R6 · `cases c with | gold n => ?_ | debt n => ?_`** changes the **goal list and the context**: one goal
per constructor, with the constructor's argument as a new variable. Use it as `cases e` on the fill;
a plain `cases e` shows that variable as the inaccessible `n✝` (fine for `omega`), while
`cases e with | buy n => … | sell n => …` names it `n`.
Placeholders: `(c : Coin)`, where `Coin` has constructors `gold (n : ℕ)` and `debt (n : ℕ)`, like `Fill`.

| Before | After |
|---|---|
| `c : Coin ⊢ P c` | `n : ℕ ⊢ P (Coin.gold n)`, `n : ℕ ⊢ P (Coin.debt n)` |

**R7 · `simp only [f]` on a function defined by matching** changes the **goal**. When the argument is a
constructor, `f` is replaced by that constructor's branch. When the argument is still a variable `c`,
the same call produces `match c with | Coin.gold n => … | Coin.debt n => …` instead, which `omega`
cannot read (the second example in the guide). So split first (R6), then unfold. Placeholders:
`(a : ℤ) (n : ℕ)` with `worth a (.gold n) := a + n`, `worth a (.debt n) := a - n`.

| Before | After |
|---|---|
| `h : P (a + ↑n) ⊢ P (worth a (Coin.gold n))` | `⊢ P (a + ↑n)` |

**R8 · `omega` with `min` and casts** **closes** the goal, as in R3; it also handles `min`, `max` and casts
`↑` from `ℕ` to `ℤ`, nested in any order. After R6 and R7, each case of the one-step `have` is such a goal.
Placeholders: `(n : ℕ) (a : ℤ)`.

| Before | After |
|---|---|
| `h : 0 ≤ a ⊢ ↑(min n a.toNat) ≤ a ∧ 0 ≤ ↑(min n a.toNat)` | no goal |

### Using the induction hypothesis at the next state

**R9 · `exact ih (f s x) ha hb`** **closes** the `cons` goal. `List.foldl f s (x :: xs)` is by definition
`List.foldl f (f s x) xs` (the lemma `List.foldl_cons`, R11), so `exact` accepts `ih` at the start
state `f s x` without a rewrite. In the exercise: `ih (step Q q e)`, then the two halves of the
one-step fact (R5). Placeholders: `{α σ : Type} (f : σ → α → σ) (P G : σ → Prop) (x : α) (xs : List α)`.

| Before | After |
|---|---|
| `ih : ∀ (s : σ), P s → G (List.foldl f s xs), hs : P (f s x) ⊢ G (List.foldl f s (x :: xs))` | no goal |

**W1: a frog that jumps two at a time keeps its parity.** `hop x d := x + 2 * d`, `hopAll x ds :=
ds.foldl hop x`, and the claim `x % 2 = 0 → hopAll x ds % 2 = 0`. After R4 and R1 the `cons` goal is

```lean-goal
⊢ hopAll x (d :: ds) % 2 = 0
```

The one-step `have h1 : hop x d % 2 = 0` unfolds `hop` (R2), which leaves `(x + 2 * d) % 2 = 0` for
`omega`. Then `exact ih (hop x d) h1` (R9) closes the `cons` goal.

**W2: one event keeps a cup's level non-negative.** `level v (.pour n) := v + n` and
`level v (.sip n) := v - min n v.toNat`. After `cases c` (R6) and `simp only [level]` (R7) the `sip` goal is

| Before | After |
|---|---|
| `h : 0 ≤ v ⊢ 0 ≤ v - ↑(min n v.toNat)` | no goal, after `omega` (R8) |

---

## Part 3 · `cap_tight_and_needed`

Statement: `run Q 0 [.buy Q] = Q ∧ run Q 0 [.sell Q] = -Q ∧ ∃ e, run Q 0 [e] = Q ∧ Q < runRaw 0 [e]`.
In words: from a flat book one fill can push the inventory to each edge of the band, so the band cannot
be narrowed; and clipping is what holds it: one and the same oversized fill stops the clipped book at
the edge `Q` but carries the unclipped book past it. (The fill is `.buy (Q + 1)`.)

**R10 · `refine ⟨?_, ?_, w, ?_, ?_⟩`** changes the **goal list**: the anonymous constructor nests to the
right through `∧` and `∃` alike, so one pattern splits the `∧`s (also the one inside the `∃`) and fills
the `∃` with the witness `w`. Each `?_` becomes a goal. Placeholders:
`{α : Type} (A B : Prop) (C D : α → Prop) (w : α)`.

| Before | After |
|---|---|
| `⊢ A ∧ B ∧ ∃ x, C x ∧ D x` | `⊢ A`, `⊢ B`, `⊢ C w`, `⊢ D w` |

**R11 · `simp only [List.foldl_cons, List.foldl_nil]`** changes the **goal**: a fold over a list written
out element by element is computed. `List.foldl_cons : (x :: xs).foldl f s = xs.foldl f (f s x)` and
`List.foldl_nil : [].foldl f s = s`. Add `run` (or `runRaw`), `step` (or `stepRaw`) and the size to the
same `simp only`, then finish with `omega` (R8). Placeholders:
`{α σ : Type} (f : σ → α → σ) (s : σ) (x y : α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f s [x, y])` | `⊢ P (f (f s x) y)` |

**W3: a concrete trace that overshoots.** For `∃ ds, 10 < hopAll 0 ds`, `refine ⟨[6], ?_⟩` gives the
witness (R10 with only an `∃`), and then

| Before | After |
|---|---|
| `⊢ 10 < hopAll 0 [6]` | `⊢ 10 < 0 + 2 * 6`, after `simp only [hopAll, List.foldl_cons, List.foldl_nil, hop]` (R11) |

which `omega` closes.

---

## Traps

- **The proof starts with `by`.** Each theorem ends in `:=` and the hole `sorry` is on the next line.
  Replace `sorry` with `by` followed by the tactics. Without `by`, Lean reads `induction` as a term:
  "Unknown identifier `induction`".
- **A FAIL with no Lean error in sight.** On a failure `./check lean M351` prints only the last 25
  lines, and Lean's errors come first. Run `./check -v lean M351` to see them.
- **`omega` fails on a goal that looks linear.** It treats `bidSize Q q`, `step Q q e` and `run Q 0 […]`
  as unknown numbers and prints them as atoms (`c := ↑(bidSize Q q)`) in its counterexample. Unfold
  them first (R2, R7, R11).
- **`simp only [step]` before `cases e`.** It does not fail: it leaves a `match e with …` in the goal,
  and then `omega` fails. Split on the fill first (R6), then unfold (R7).
- **Missing `generalizing q`.** Then `ih` is about the start `q` only and takes no inventory argument:
  `ih (step Q q e)` fails with "Application type mismatch … `step Q q e` has type `ℤ` … but is expected to
  have type `-↑Q ≤ q`". Generalize (R4).
- **`.buy Q` vs `↑Q`.** The fill size `Q` is a natural number, the inventory an integer; Lean inserts the
  cast `↑Q` in `run Q 0 [.buy Q] = ↑Q`. `omega` handles the casts (R8).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| move `A → B → …` hypotheses into the context | `intro h1 h2` | R1 |
| unfold a plain definition | `simp only [bidSize, askSize]` | R2 |
| linear arithmetic with `Int.toNat` | `omega` | R3 |
| induction over the fills, any start inventory | `induction evs generalizing q with \| nil => … \| cons e es ih => …` | R4 |
| prove / split `A ∧ B` | `exact ⟨h1, h2⟩`; `hs.1`, `hs.2` | R5 |
| one goal per kind of fill | `cases e` | R6 |
| unfold `step` on a known fill | `simp only [step, bidSize, askSize]` (after `cases`) | R7 |
| linear arithmetic with `min` and `↑` casts | `omega` | R8 |
| use `ih` at the next inventory | `exact ih (step Q q e) hs.1 hs.2` | R9 |
| split the claims and give the witness | `refine ⟨?_, ?_, .buy (Q + 1), ?_, ?_⟩` | R10 |
| compute a fold over a written-out list | `simp only [run, List.foldl_cons, List.foldl_nil, …]` | R11 |
| apply a tactic to every goal | `t <;> u` | |
| start a tactic proof | replace `sorry` with `by` and the tactics | |
| see the state | infoview | |
