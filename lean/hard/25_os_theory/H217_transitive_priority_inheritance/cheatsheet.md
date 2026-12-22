# H217 · Transitive priority inheritance: the CPU always serves an urgent thread: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M368 (priority inheritance with three threads and one lock, as a step
relation) is a good warm-up, but nothing here depends on it. **New here:** Mathlib's `Relation.TransGen` (chains);
induction along a *well-founded* relation that you choose; `Finset.sup`, the largest value on a finite set; building a
counterexample state.

A thread *waits* if it has asked for a lock that another thread holds; otherwise it is *runnable*. `t` is *blocked by* `u`
if `t` waits for a lock that `u` holds. `r` *serves* `w` if `w` is `r` or a chain of such links leads from `w` to `r`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` and `G` are "the rest of your goal". A step changes only the part shown.
- Placeholders are written as Lean binders. `{α : Type}` is any type, `(r : α → α → Prop)` any relation. A bracket is a
  requirement: `[Finite α]` and `[Fintype α]` mean that `α` has finitely many elements (`Fintype` also lists them),
  `[Nonempty α]` that it has at least one, `[DecidablePred p]` that Lean can decide `p a` for each `a`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide's toys: `table g` is the table that dinner guest `g` has booked, if any (`table 0 = some 1`, `table 1 = none`,
`table 2 = some 0`). `loudest vol A` is defined as `A.sup vol`, the highest volume among the rooms in `A`.
`NoTableOne` is defined as `∀ g d, table g = some d → g ≠ 1`.

## Reading the goals

| You see | It means |
|---|---|
| `s.waitsOn t = some l`, `= none` | `t` waits for lock `l`; `t` is runnable |
| `s.holder l = some u` | thread `u` holds lock `l` |
| `BlockedBy s t u` | `t` waits for a lock that `u` holds. The waiting thread comes first |
| `Relation.TransGen (BlockedBy s) t u` | a chain: one or more links lead from `t` to `u` |
| `Serves s r w` | `w = r`, or a chain leads from `w` to `r`. The serving thread comes first |
| `Finset.univ` | the finite set of all elements of a type |
| `Finset.filter p Finset.univ`, `{t \| s.waitsOn t = none}` | the finite set of the elements with that property |
| `A.sup f` | the largest value `f a` for `a ∈ A`; `0` if `A` is empty |
| `highest s (Serves s r)` | the same as `eff s r`; Lean treats the two as equal, but `rw` does not |
| `highest s fun w => w = r ∨ BlockedBy s w r` | the same as `direct s r`, in the same way |
| `Picked s prio r` | `r` is runnable, and no runnable thread has a higher `prio` |
| `fun u t => Relation.TransGen r t u` | the flipped chain relation: `u` comes later than `t` |
| `b✝`, `c✝` | names Lean made up. `b✝` has nothing to do with your `b` |

---

## Part 1 · `chain_end`

Statement: from every thread `h`, following the links leads to a runnable thread `r`, and `r` serves `h`. If `h` is
runnable, `r` can be `h` itself.

**R1 · `have : Std.Irrefl q := ⟨…⟩`, `have : IsTrans α q := ⟨…⟩`** change the **context**. `Std.Irrefl q` says that
nothing is related to itself, `IsTrans α q` that `q` is transitive. Lemmas that ask for them in `[…]` find them there, so
they need no name. Here `q` is a flipped chain relation, so the proof of transitivity takes the two chains in the other
order: `⟨fun _ _ _ h₁ h₂ => .trans h₂ h₁⟩`. Placeholders: `{α : Type} (r : α → α → Prop) (G : Prop)`.

| Tactic | Before | After |
|---|---|---|
| `have : Std.Irrefl (fun y x => …) := ⟨h⟩` | `h : ∀ (a : α), ¬Relation.TransGen r a a ⊢ G` | `this : Std.Irrefl fun y x => Relation.TransGen r x y ⊢ G` |
| `have : IsTrans α (fun y x => …) := ⟨…⟩` | `⊢ G` | `this : IsTrans α fun y x => Relation.TransGen r x y ⊢ G` |

**R2 · `have hw := Finite.wellFounded_of_trans_of_irrefl q`** changes the **context**. `WellFounded q` says that you
cannot go "down" along `q` forever; `q y x` reads "`y` is below `x`". On a finite type, transitive and irreflexive is
enough for that. Placeholders: `{α : Type} [Finite α] (q : α → α → Prop) [IsTrans α q] [Std.Irrefl q]`; R1 supplies the
last two.

| Before | After |
|---|---|
| `⊢ G` | `hw : WellFounded q ⊢ G` |

**R3 · `induction a using hw.induction with | _ x ih => …`** changes the **context**: to prove `P x`, you may use `P y`
for every `y` below `x`. Placeholders: `{α : Type} (q : α → α → Prop) (P : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `hw : WellFounded q ⊢ P a` | `x : α, ih : ∀ (y : α), q y x → P y ⊢ P x` |

**R4 · `cases h : f a with | none => … | some b => …`** changes the **goal list**: one goal for each form that `f a` can
have. The `h :` keeps the equation; without it you lose the connection to `f a`. Placeholders:
`{α β : Type} (f : α → Option β) (a : α)`.

| Before | After |
|---|---|
| `⊢ G` | `h : f a = none ⊢ G`, `b : β, h : f a = some b ⊢ G` |

**R5 · `.inl h`, `.inr h`, `⟨…, …⟩`** **close** or change the **goal**: the left half of an `∨`, the right half, and the
parts of an `∃` or `∧`. With `?_` for a part, that part becomes the next goal. Placeholders:
`{α : Type} (a x : α) (A B : Prop) (Q R : α → Prop)`.

| Tactic | Before | After |
|---|---|---|
| `exact .inl rfl` | `⊢ a = a ∨ B` | no goals |
| `refine .inr ?_` | `⊢ A ∨ B` | `⊢ B` |
| `exact ⟨x, hx, hy⟩` | `hx : Q x, hy : R x ⊢ ∃ y, Q y ∧ R y` | no goals |

**R6 · `obtain ⟨x, hx, hy⟩ := h`** changes the **context**: an `∃` or `∧` becomes its parts. `h` can also be a theorem
applied to its arguments. `rintro t u ⟨l, h₁, h₂⟩` is `intro` and `obtain` in one. Placeholders:
`{α : Type} (Q R : α → Prop) (G : Prop)`.

| Before | After |
|---|---|
| `h : ∃ x, Q x ∧ R x ⊢ G` | `x : α, hx : Q x, hy : R x ⊢ G` |

**R7 · `rcases h with rfl | h`** changes the **goal list**: one goal for each half of an `∨`. Where you write `rfl`, the
half is an equation, and one of its two names is replaced by the other everywhere. `rintro w (rfl | h)` does it right
after `intro w`. Use `⟨rfl, rfl⟩` for a half with two equations. Placeholders:
`{α : Type} (P : α → Prop) (B : Prop) (a b : α)`; in the second row `(B : α → Prop)`.

| Tactic | Before | After |
|---|---|---|
| `rcases h with rfl \| h` | `h : a = b ∨ B, ha : P b ⊢ P a` | `ha : P a ⊢ P a`, `h : B, ha : P b ⊢ P a` |
| `rintro w (rfl \| h)` | `hb : P b ⊢ ∀ (w : α), w = b ∨ B w → P w` | `hb : P w ⊢ P w`, `h : B w, hb : P b ⊢ P w` |

**R8 · `.single hr`, `.head hr h`** **close** a goal about chains: one link; one link in front of a chain. Placeholders:
`{α : Type} (r : α → α → Prop) (a b c : α)`. They close these goals:

| Tactic | Before |
|---|---|
| `exact .single hr` | `hr : r a b ⊢ Relation.TransGen r a b` |
| `exact .head hr h` | `hr : r a b, h : Relation.TransGen r b c ⊢ Relation.TransGen r a c` |

**W1: induction towards larger numbers.** A lift goes up one floor at a time; from every floor it can reach floor 7. The
claim for floor `x` follows from the claim for floor `x + 1`, so "`y` is below `x`" must mean `x < y` (R1, R2, R3):

```lean-goal
⊢ Relation.ReflTransGen (fun x y => ↑y = ↑x + 1) x 7
```

with `ih` for all `y` with `x < y`.

---

## Part 2 · `highest_le_iff`

Statement: the highest base priority among the threads with `p` is at most `n` exactly if every one of these priorities
is.

**R9 · `unfold D`; `classical`.** `unfold D` changes the **goal**: the name `D` becomes its body. `classical` changes
nothing that you can see: from there on, Lean accepts every `p` as decidable, which `Finset.univ.filter p` needs when you
write it yourself. Placeholders: `{α : Type} (vol : α → ℕ) (A : Finset α) (P : ℕ → Prop)`.

| Tactic | Before | After |
|---|---|---|
| `unfold loudest` | `⊢ P (loudest vol A)` | `⊢ P (A.sup vol)` |

**R10 · `rw [Finset.sup_le_iff]`** changes the **goal**. The lemma: `A.sup f ≤ n ↔ ∀ b ∈ A, f b ≤ n`. A lemma of this
shape gives a second fact for free: with the largest value itself for `n`, and `le_rfl : m ≤ m` on the left, every value is
at most the largest. Placeholders: `{α : Type} (f : α → ℕ) (A : Finset α) (n m : ℕ) (Q : α → Prop) (w : α)`.

| Tactic | Before | After |
|---|---|---|
| `rw [Finset.sup_le_iff]` | `⊢ A.sup f ≤ n` | `⊢ ∀ b ∈ A, f b ≤ n` |
| `refine Finset.sup_le_iff.2 ?_` | `⊢ loudest vol A ≤ n` | `⊢ ∀ b ∈ A, vol b ≤ n` |
| `exact (h m).1 le_rfl w hw` | `h : ∀ (n : ℕ), m ≤ n ↔ ∀ (w : α), Q w → f w ≤ n, hw : Q w ⊢ f w ≤ m` | no goals |

`rw` needs to see the left side of the lemma as it is written. `refine lemma.2 ?_` also looks through a definition, so use
it when a name such as `loudest` hides the `sup`. In the same way, `refine highest_le_iff.2 ?_` works on a goal
`direct s t ≤ n` or `eff s t ≤ n`, where `rw [highest_le_iff]` fails.

If `n` is an implicit argument of the lemma, as in `highest_le_iff`, leave it out: `lemma.1 le_rfl w hw`.

**R11 · `Finset.mem_filter`**: `a ∈ A.filter p ↔ a ∈ A ∧ p a`, and `Finset.mem_univ a : a ∈ Finset.univ`. With
`simp only` it changes the **goal** everywhere, also under `∀`; with `.2` and `.1` it goes from right to left and from left
to right. A set is shown to be `Nonempty` by `⟨a, …⟩`, an element and the proof that it is in the set. Placeholders:
`{α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (a : α)`.

| Tactic | Before | After |
|---|---|---|
| `simp only [Finset.mem_filter, Finset.mem_univ, true_and]` | `⊢ P (a ∈ Finset.filter p Finset.univ)` | `⊢ P (p a)` |
| `exact Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩` | `h : p a ⊢ a ∈ Finset.filter p Finset.univ` | no goals |
| `exact (Finset.mem_filter.1 h).2` | `h : a ∈ Finset.filter p Finset.univ ⊢ p a` | no goals |

---

## Part 3 · `highest_attained`

Statement: if some thread has `p`, the highest base priority among the threads with `p` belongs to one of them.

**R12 · `obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup A hne f`** changes the **context**: on a nonempty set, the
largest value is the value of some element. You can write `_` for `A`, because `hne` mentions it. Placeholders:
`{α : Type} (f : α → ℕ) (A : Finset α) (hne : A.Nonempty)`.

| Before | After |
|---|---|
| `hne : A.Nonempty ⊢ G` | `a : α, ha : a ∈ A, he : A.sup f = f a ⊢ G` |

The set for `hne` is written with R9, `classical`, and R11:

| Before | After |
|---|---|
| `h : p a ⊢ G` | `hne : (Finset.filter p Finset.univ).Nonempty ⊢ G` |

---

## Part 4 · `picked_exists`

Statement: with the effective priorities, there is a thread to pick.

**R13 · `obtain ⟨a⟩ := ‹Nonempty α›`** changes the **context**: it takes an element of `α`. `‹T›` (typed `\f<` and `\f>`)
stands for the fact of type `T` in the context, here one without a name. Placeholders: `{α : Type} [Nonempty α]`.

| Before | After |
|---|---|
| `⊢ G` | `a : α ⊢ G` |

**R14 · `obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image A f hne`** changes the **context**: some element of a nonempty
set has the largest value. Unlike R12, it compares elements and does not mention `sup`. Placeholders: as in R12.

| Before | After |
|---|---|
| `hne : A.Nonempty ⊢ G` | `a : α, ha : a ∈ A, hmax : ∀ x' ∈ A, f x' ≤ f a ⊢ G` |

---

## Part 5 · `picked_serves_urgent`

Statement: a picked thread `r` has an effective priority of at least `base h`, for every thread `h`, and it serves some
thread that is at least as urgent as `h`.

**R15 · `h₁.trans h₂`, `refine le_trans ?_ h`, `Nat.lt_irrefl _ h`** work on inequalities. The first **closes** the goal by
joining two of them. The second changes the **goal**: only the left step is left to prove. The third **closes** `False`
from `h : a < a`. Placeholders: `(a b c : ℕ)`. `≤` can also be `<`.

| Tactic | Before | After |
|---|---|---|
| `exact h₁.trans h₂` | `h₁ : a ≤ b, h₂ : b ≤ c ⊢ a ≤ c` | no goals |
| `refine le_trans ?_ h` | `h : b ≤ c ⊢ a ≤ c` | `⊢ a ≤ b` |
| `exact Nat.lt_irrefl _ h` | `h : a < a ⊢ False` | no goals |

**R16 · `rw [← h]`** changes the **goal**: it uses `h : a = b` from right to left. Placeholders:
`(a b : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : a = b ⊢ P b` | `⊢ P a` |

---

## Part 6 · `chain_lt`

Statement: if every link leads to a smaller value of `f`, so does every chain.

**R17 · `induction h with | single h => … | tail _ h ih => …`** changes the **goal list**. `single` is a chain of one link.
`tail` is a chain from `a` to some `b✝` and one more link `b✝` to `c✝`; `ih` is the goal for `b✝`, and the `_` skips the
chain to `b✝`. With `cases h with | single h => … | tail _ h => …` you get the last link of the chain and no `ih`.
Placeholders: `{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Tactic | Before | After, `single` | After, `tail` |
|---|---|---|---|
| `induction h` | `h : Relation.TransGen r a b ⊢ P b` | `h : r a b✝ ⊢ P b✝` | `h : r b✝ c✝, ih : P b✝ ⊢ P c✝` |
| `cases h` | `h : Relation.TransGen r a b ⊢ G` | `h : r a b ⊢ G` | `h : r b✝ b ⊢ G` |

---

## Part 7 · `nested` and `nested_inversion`

Statement: in some state with four threads and two locks, the scheduler may pick a thread `r`, both with the base
priorities and with one-level inheritance, although every thread that `r` serves is less urgent than some `h`. You choose
the state (requirements (a) to (c) in its SKELETON), `r` and `h`.

**R18 · `revert x y`, then `decide`.** `revert` changes the **goal**: it puts variables, and all facts about them, back in
front as `∀` and `→`. `decide` then **closes** the goal by computing every case. All types must be finite, here `Fin n`
and `Option (Fin n)`. Placeholders: `(g : Fin 3) (d : Fin 2)`.

| Before | After `revert g d` | After `decide` |
|---|---|---|
| `h : table g = some d ⊢ g ≠ 1` | `⊢ ∀ (g : Fin 3) (d : Fin 2), table g = some d → g ≠ 1` | no goals |

`decide` does not look inside a `def … : Prop`, such as `WellFormed` or `Picked`. Unfold the name first (R9):

| Tactic | Before | After |
|---|---|---|
| `unfold NoTableOne` | `⊢ NoTableOne` | `⊢ ∀ (g : Fin 3) (d : Fin 2), table g = some d → g ≠ 1` |

**R19 · `cases h`, `exact absurd h (by simp)`** **close** any goal when `h` cannot be true. `cases h` works when the two
sides of `h` compute to different forms, such as `some 1` and `none`. In the second, `simp` proves `¬ h`; use it for false
equations between numerals. Placeholders: `(G : Prop)`. They close these goals:

| Tactic | Before |
|---|---|
| `cases h` | `h : table 0 = none ⊢ G` |
| `exact absurd h (by simp)` | `h : 2 = 1 ∨ 3 = 0 ⊢ G` |

**W2: list the links once, then use the list.** Guest `a` passes the salt to guest `b` if `a` sits at table 1 and `b` at
table 0. The fact `hl` lists all passes (R6, R18). No chain of passes ends at guest 1: take its last link (R17), and `hl`
turns it into a false equation (R19). The two states before R19 have `h : Passes a 1` and `h : Passes b✝ 1`:

```lean-goal
⊢ False
```

---

## Traps

- If you do the induction of `chain_end` on the chain relation as it is, `ih` speaks about the threads that wait for `t`.
  Then `ih u (.single hb)` reports "Application type mismatch: … has type `BlockedBy s t u` but is expected to have type
  `BlockedBy s u t`". Flip the relation.
- "failed to synthesize instance of type class `DecidablePred p`" means that `classical` is missing (R9).
- `highest_attained s (.inl rfl)` reports "Invalid dotted identifier notation": Lean does not know which `p` you mean. Say
  it: `(p := Serves s r)`.
- `Serves s r w` and `BlockedBy s w r` name the same two threads in different orders. Read the table above again when a
  mismatch looks like a repetition.
- "Expected type must not contain free variables" from `decide` means that something is still in the context: `revert` it
  first (R18). If a fact that `decide` cannot compute, such as one with `BlockedBy`, comes along, `clear` it before that.
- "failed to synthesize `Decidable (WellFormed nested)`", or the same with `Picked`, comes from `decide` on a name:
  `unfold WellFormed` or `unfold Picked` first (R18).
- `rw [highest_le_iff]` on `direct nested t ≤ …` or `eff s t ≤ …` reports "Did not find an occurrence of the pattern".
  Write `refine highest_le_iff.2 ?_` (R10), or `unfold direct` before the `rw`.
- `decide` cannot compute `direct` or `highest`, which use classical decidability. Go through `highest_le_iff`.
- Theorem 2 does not say that `r` serves `h`. There can be two urgent chains, and the CPU can serve only one of them at a
  time. It says that the thread it does serve is at least as urgent as `h`.
- Nor does it say how long `h` waits, or that `h` ever runs. That needs a model with steps and time.
- Do not look for the place where you need `u ≠ t` from `WellFormed`: there is none. A thread that waits for a lock it holds
  itself is a chain of one link from `t` to `t`, and `Acyclic` rules that out already. It is there to say what waiting means.
- The rest of the hypotheses is needed. With a cycle, all threads can be blocked, and there is nobody to pick. With a lock that is
  waited for and held by nobody, the chain ends in a thread that cannot run. With no threads at all, there is nobody to
  pick either, hence `[Nonempty T]`.
- In theorem 3, `r` is picked with `direct` and with `base`. Showing only `base r < base h` would prove no bug: with
  transitive inheritance, too, a thread with a low base priority runs, because it serves an urgent one.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| give Lean irreflexivity, transitivity | `have : Std.Irrefl q := ⟨h⟩`, `have : IsTrans α q := ⟨h'⟩` | R1 |
| a well-founded relation | `have hw := Finite.wellFounded_of_trans_of_irrefl q` | R2 |
| induction along it | `induction a using hw.induction with \| _ x ih => …` | R3 |
| is `f a` `none` or `some b`? | `cases h : f a with \| none => … \| some b => …` | R4 |
| prove `∨`, `∃`, `∧` | `.inl h`, `.inr h`, `⟨x, hx, hy⟩` | R5 |
| take `∃` or `∧` apart | `obtain ⟨x, hx, hy⟩ := h` | R6 |
| take `∨` apart, use an equation | `rcases h with rfl \| h`, `rintro w (rfl \| h)` | R7 |
| build a chain | `.single hr`, `.head hr h` | R8 |
| open a definition; decide any `p` | `unfold D`; `classical` | R9 |
| `A.sup f ≤ n` | `rw [Finset.sup_le_iff]` | R10 |
| the same, with the `sup` behind a name | `refine lemma.2 ?_` | R10 |
| one value is at most the largest | `(h m).1 le_rfl w hw` | R10 |
| membership in a `filter` | `Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩`, `(Finset.mem_filter.1 h).2` | R11 |
| who has the value `A.sup f`? | `Finset.exists_mem_eq_sup A hne f` | R12 |
| an element of a nonempty type | `obtain ⟨a⟩ := ‹Nonempty α›` | R13 |
| an element with the largest value | `Finset.exists_max_image A f hne` | R14 |
| join inequalities | `h₁.trans h₂`, `refine le_trans ?_ h` | R15 |
| `a < a` | `Nat.lt_irrefl _ h` | R15 |
| rewrite from right to left | `rw [← h]` | R16 |
| induction on a chain; its last link | `induction h with \| single h => … \| tail _ h ih => …`; `cases h with …` | R17 |
| check finitely many cases | `revert x y`, `decide` | R18 |
| the same for a `def D : Prop` | `unfold D`, `decide` | R9, R18 |
| an impossible fact | `cases h`, `exact absurd h (by simp)` | R19 |
