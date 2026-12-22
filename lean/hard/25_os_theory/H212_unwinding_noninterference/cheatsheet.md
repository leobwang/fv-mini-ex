# H212 · The unwinding theorem for noninterference: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), including lists, structures and recursive functions. M361 (page
tables isolate processes) helps with the last part, but nothing from it is needed. **New here:**

- *Noninterference.* Take a run and remove every action that domain `u` is not allowed to notice. If `u` always
  observes the same as before, nothing leaks to `u`.
- *Unwinding.* Noninterference speaks about runs of any length. The unwinding conditions speak about one step. They
  use a relation `eqv u s t`, "`u` cannot tell `s` from `t`", and the theorem says that they are enough.
- Mathlib's `Function.update`, and core Lean's `Equivalence`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℤ → Prop`, for example). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal. `R` and `Q` are any relation and any statement.
- Placeholders are written as Lean binders: `(f : ℕ → ℤ) (a b : ℕ)`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide has its own objects. `total a ns` starts at `a` and adds the numbers of the list `ns`. `big m ns` keeps the
numbers that are at least `m`. `Mono f` says that `f` never decreases. `Tidy R` is a structure with two facts about a
relation `R`: `same` and `up`. `Key` is a calculator key, `Key.set n` or `Key.add a b`. `mute f r` sets the volume of
room `r` to 0.

## Reading the goals

| You see | It means |
|---|---|
| `step s a` | the state after action `a` in state `s` |
| `run step s as` | the state after all actions of the list `as`, started in `s` |
| `dom a` | the domain that performs `a` |
| `ifr d u` | the policy: `d` may interfere with `u`, so `u` may notice what `d` does |
| `purge dom ifr u as` | the list `as` without the actions that `u` must not notice |
| `obs u s` | all that `u` observes in state `s` |
| `eqv u s t` | `u` cannot tell `s` from `t` |
| `Equivalence (eqv u)` | `eqv u` is reflexive, symmetric and transitive |
| `DecidableRel ifr` | Lean can compute whether `ifr d u` holds; `purge` needs this |
| `pt d v` | the frame that holds page `v` of process `d` |
| `s (pt d v)` | what process `d` reads in its page `v`, in memory `s` |
| `Function.update f a x` | the function `f`, except that it returns `x` at `a` |
| `¬(c, i).fst = d` | `c ≠ d`: the first part of the pair `(c, i)` is `c` |
| `h✝` | a hypothesis without a usable name; `rename_i h` names it (R23) |

---

## Part 1 · `purge_cons_pos`, `purge_cons_neg`

Statement: if `dom a` may interfere with `u`, then `purge` keeps the first action `a`. If not, `purge` drops it. These two
milestones are used in Parts 2 and 4.

**R1 · `simp [D, h]`** **closes** a goal that follows from the definition `D` and the fact `h`. When `D` is a
`List.filter`, `h` says whether the first element passes the test. Placeholders: `(m n : ℕ) (ns : List ℕ)`; the
example closes these two goals:

| Before |
|---|
| `h : m ≤ n ⊢ big m (n :: ns) = n :: big m ns` |
| `h : ¬m ≤ n ⊢ big m (n :: ns) = big m ns` |

---

## Part 2 · `run_respects`

Statement: if `u` cannot tell `s` from `t`, then `u` cannot tell the result of all actions, started in `s`, from the
result of the allowed actions, started in `t`. This milestone is the main induction.

**R2 · `induction ns generalizing a b with`** changes the **goal list and the context**: one goal for `[]`, and one for
`n :: ns` with the induction hypothesis `ih`. Because of `generalizing`, `ih` holds for every `a` and `b`. A hypothesis
about `a` and `b` turns into a premise of `ih`. In the guide `?_` leaves a case open; in your proof, write the tactics
of the case after `=>`. Placeholders: `(R : ℕ → ℕ → Prop) (Q : List ℕ → ℕ → ℕ → Prop) (ns : List ℕ) (a b : ℕ)`.

| Before | After, `nil` | After, `cons` |
|---|---|---|
| `h : R a b ⊢ Q ns a b` | `h : R a b ⊢ Q [] a b` | `ih : ∀ (a b : ℕ), R a b → Q ns a b, h : R a b ⊢ Q (n :: ns) a b` |

**R3 · `by_cases h : q`** changes the **goal list and the context**: prove the goal once with `q` and once with `¬q`.
Placeholders: `(q G : Prop)`.

| Before | After, first | After, second |
|---|---|---|
| `⊢ G` | `h : q ⊢ G` | `h : ¬q ⊢ G` |

**R4 · `rw [e h]`** changes the **goal**, or with `at k` the **context**. `e : q → x = y` is an equation with a
premise, and `h : q` proves the premise. A milestone is such an `e`: give it all its arguments, the proof last.
Placeholders: `{α : Type} (q G : Prop) (x y : α)`.

| Tactic | Before | After |
|---|---|---|
| `rw [e h]` | `⊢ P x` | `⊢ P y` |
| `rw [e h] at k` | `k : P x ⊢ G` | `k : P y ⊢ G` |

**R5 · `change T`** changes the **goal** to `T`, if both are the same after computing. It is the way to do one step of
a fold: `total a (n :: ns)` computes to `total (a + n) ns`. Placeholders: `(a n : ℕ) (ns : List ℕ)`.

| Before | After |
|---|---|
| `⊢ P (total a (n :: ns))` | `⊢ P (total (a + n) ns)` |

**R7 · `refine e _ _ ?_`** changes the **goal**: `e` is an implication whose conclusion is your goal, and its premise
is what you prove next. Lean finds the values for `_` in the goal. `e` may be an induction hypothesis.
Placeholders: `(R Q : ℕ → ℕ → Prop) (a b : ℕ)`.

| Before | After |
|---|---|
| `e : ∀ (x y : ℕ), R x y → Q x y ⊢ Q a b` | `⊢ R a b` |

**R8 · `have h1 := e t`** changes the **context**: it adds the `∀` statement `e` at a value `t` that you choose.
Placeholders: `(Q : List ℕ → Prop) (G : Prop) (n : ℕ) (ns : List ℕ)`.

| Before | After |
|---|---|
| `e : ∀ (l : List ℕ), Q l ⊢ G` | `h1 : Q (n :: ns) ⊢ G` |

**R10 · `h.up`** reads one field of a structure `h`. Here it is used as the `e` of R7, so it changes the **goal**. It
can also stand in a `have` (R8) or an `exact`. Placeholders: `(R : ℕ → ℕ → Prop) (a b : ℕ)`.

| Before | After `refine h.up _ _ ?_` |
|---|---|
| `h : Tidy R ⊢ R (a + 1) (b + 1)` | `⊢ R a b` |

**R12 · `hE.refl a`, `hE.symm h`, `hE.trans h h'`** are the three facts in `hE : Equivalence R`. The first **closes** the
goal `R a a`. The others are shown here in a `have`, so they change the **context**. `h.symm` and `h.trans h'` exist
for equations too, and `h.symm` for `≠`. Placeholders: `{α : Type} (R : α → α → Prop) (a b c : α)`.

| Tactic | Before | After |
|---|---|---|
| `have h1 := hE.symm h` | `h : R a b ⊢ G` | `h1 : R b a ⊢ G` |
| `have h2 := hE.trans h h'` | `h : R a b, h' : R b c ⊢ G` | `h2 : R a c ⊢ G` |

**W1: two folds from two related starts.** The claim is `total a ns ≤ total b ns`, given `h : a ≤ b`. After R2, the
`cons` goal goes through R5 and then R7 with `ih`:

```lean-goal
⊢ total a (n :: ns) ≤ total b (n :: ns)
⊢ total (a + n) ns ≤ total (b + n) ns
⊢ a + n ≤ b + n
```

The last goal speaks about one step only.

**W2: go round a triangle.** From `h : R a b` and `h' : R a c`, prove `R b c`. Turn `h` round, then chain:
`exact hE.trans (hE.symm h) h'`.

---

## Part 3 · `unwinding`

Statement: if some `eqv` meets the unwinding conditions, then noninterference holds from every start state `s₀`.

**R6 · `intro a b h`** changes the **goal and the context**. It also works when the goal is a name whose definition
starts with `∀`. Placeholders: `(f : ℕ → ℕ)`.

| Before | After |
|---|---|
| `⊢ Mono f` | `h : a ≤ b ⊢ f a ≤ f b` |

Then use R10 with R7, and R12.

---

## Part 4 · `unwinding_complete`

Statement: if noninterference holds from every start state, then there is a relation that meets the unwinding conditions.
So if no `eqv` exists, noninterference fails from some start state, perhaps one that your system never reaches.

**R11 · `refine ⟨w, ?_⟩`** changes the **goal**: you give the witness. Here the witness is a relation, written
`fun a b => …`. Placeholders: `(Q : (ℕ → ℕ → Prop) → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ R, Q R` | `⊢ Q fun a b => a % 2 = b % 2` |

**R9 · `refine ⟨?_, ?_⟩`** on a structure changes the **goal list**: one goal per field, in the order of the
definition. Write as many `?_` as there are fields. Placeholders: `(R : ℕ → ℕ → Prop)`.

| Before | After, `same` | After, `up` |
|---|---|---|
| `⊢ Tidy R` | `⊢ ∀ (a : ℕ), R a a` | `⊢ ∀ (a b : ℕ), R a b → R (a + 1) (b + 1)` |

**R13 · `refine ⟨?_, ?_, ?_⟩`** on `Equivalence R` changes the **goal list**: reflexive, symmetric, transitive. The
braces `{x y : α}` mark arguments that Lean fills in; `intro x y h` introduces them as usual.
Placeholders: `{α : Type} (R : α → α → Prop)`.

| Before | After, 1 | After, 2 | After, 3 |
|---|---|---|---|
| `⊢ Equivalence R` | `⊢ ∀ (x : α), R x x` | `⊢ ∀ {x y : α}, R x y → R y x` | `⊢ ∀ {x y z : α}, R x y → R y z → R x z` |

**W3: a relation made from what you can measure.** For `f : ℕ → ℕ`, find an equivalence relation `R` such that `R a b`
implies `f a = f b`. The witness is `fun a b => f a = f b`. The equivalence is inherited from `=`:

```lean-goal
⊢ Equivalence fun a b => f a = f b
⊢ f b = f a
⊢ f a = f c
```

The exercise asks for more than this. Its relation must also survive every step.

---

## Part 5 · `tables_ne`

Statement: if no frame is in both tables, then `pt d v ≠ pt e w` for any two different domains `d` and `e`. This
milestone removes the names `A` and `B` from the rest of the proof.

**R14 · `cases c <;> cases d`** changes the **goal list**: one goal per pair of constructors. `t <;> u` runs `u` on every
goal that `t` leaves. Placeholders: `(P : Bool → Bool → Prop) (c d : Bool)`.

| Before | After (four goals) |
|---|---|
| `c d : Bool ⊢ P c d` | `⊢ P false false`, `⊢ P false true`, `⊢ P true false`, `⊢ P true true` |

**R18 · `exact absurd h h'`** **closes** any goal when the context contradicts itself. The proof of `q` comes first, the
proof of `¬q` second. For `h' : a ≠ a`, the first one is `rfl`. Placeholders: `(q G : Prop)`; the example closes this
goal:

| Before |
|---|
| `h : q, h' : ¬q ⊢ G` |

---

## Part 6 · `tables_unwinding`

Statement: for disjoint tables, the relation "`d` finds the same content in each of its own pages" meets the unwinding
conditions. Use R9 and R13 as in Part 4. The other steps need the entries below.

**R19 · `funext v`** changes the **goal and the context**: two functions are equal when they agree at every `v`.
Placeholders: `(f g : Fin 3 → ℤ)`.

| Before | After |
|---|---|
| `⊢ f = g` | `v : Fin 3 ⊢ f v = g v` |

**R16 · `intro ⟨c, i⟩`** changes the **goal and the context**: it introduces a pair and names its two parts. It can
stand among other names, as in `intro d ⟨c, i⟩ s`. Placeholders: `{α β : Type} (P : α × β → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (a : α × β), P a` | `c : α, i : β ⊢ P (c, i)` |

**R15 · `cases i with`** changes the **goal list**: one goal per constructor of the type of `i`. The names after
`| set` are yours. Placeholders: `(P : Key → Prop) (i : Key)`.

| Before | After |
|---|---|
| `i : Key ⊢ P i` | `⊢ P (Key.set n)`, `⊢ P (Key.add a b)` |

**R20 · `simp only [D]`** changes the **goal**: a defined name with its arguments becomes its body. Several names go in
one list, `simp only [D, E]`. Placeholders: `(f : ℕ → ℤ) (r : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (mute f r)` | `⊢ P (Function.update f r 0)` |

**R21 · `rw [Function.update_of_ne h]`** changes the **goal**: a read at `b` skips an update at `a`. `h : b ≠ a` names
the input being read first. If `h` starts with `∀ w`, write `(h w)` with the `w` you need.
Placeholders: `(f : ℕ → ℤ) (a b : ℕ) (x : ℤ)`.

| Before | After |
|---|---|
| `h : b ≠ a ⊢ P (Function.update f a x b)` | `⊢ P (f b)` |

**R22 · `simp only [Function.update_apply]`** changes the **goal**: a read of an update becomes an `if`. Use it when you do
not know whether the read hits the update. Placeholders as in R21.

| Before | After |
|---|---|
| `⊢ P (Function.update f a x b)` | `⊢ P (if b = a then x else f b)` |

**R23 · `split`** changes the **goal list and the context**: one goal where the condition of an `if` holds, one where it
does not. If both sides have an `if` with the same condition, both are decided. `rename_i h` names the
condition in the first goal. `next h => …` does so too, and holds the whole proof of that goal (W4). Placeholders: `(q : Prop) (x y x' y' : ℤ)`.

| Before | After, first | After, second |
|---|---|---|
| `⊢ (if q then x else y) = if q then x' else y'` | `h : q ⊢ x = x'` | `h : ¬q ⊢ y = y'` |

**R17 · `subst h`** changes the **goal and the context**: for `h : a = b`, `b` disappears and `a` stands in its place
everywhere. Placeholders: `{α : Type} (R : α → α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `h : a = b ⊢ R a b` | `⊢ R a a` |

**W4: the same update on two functions.** The claim is `mute f r b = mute g r b`, given `h : f b = g b`. After
`simp only [mute, Function.update_apply]` (R20, R22), and then R23, the goals are

```lean-goal
⊢ (if b = r then 0 else f b) = if b = r then 0 else g b
⊢ 0 = 0
⊢ f b = g b
```

---

## Part 7 · `tables_NI`

Statement: for disjoint tables, the shared machine satisfies noninterference with the policy `Eq`, from every memory. All
the work is in Parts 3 and 6; use R7 with `unwinding`.

---

## Traps

- Without `generalizing s t`, `ih` is about the old `s` and `t` only, and it has no premise. `refine ih _ _ ?_` then
  reports "Function expected at `ih`" (R2).
- `eqv u s t` is not an equation, so `rw` cannot use it: "Invalid rewrite argument: Expected an equality or iff proof or
  definition name". Chain with `trans` instead (R12).
- `(h.equiv u).trans (h.respect u a s ha) hst` reports "Application type mismatch". `respect` goes from `s` to
  `step s a`; turn it round with `symm` first (W2).
- `hc.symm` fails for `hc : ¬(c, i).fst = d` with "Invalid field `symm`", because `hc` is written with `¬` and not
  with `≠`. `Ne.symm hc` works.
- `rw [Function.update_of_ne …]` before `tstep` and `exec` are unfolded reports "Did not find an occurrence of the
  pattern" (R20).
- With the relation "same observation now" in `unwinding_complete`, you get stuck at step consistency, on
  `obs u (step s a) = obs u (step t a)`. No tactic helps: for that relation the claim is false in general.
- `unwinding_complete` needs noninterference from *every* state. From a single `s₀`, nothing is known about states that
  no run from `s₀` reaches.
- What `NI` does not say: `obs` is all that counts. A channel that `obs` leaves out, such as timing or a cache, is not
  covered. In `NI` the actions of all domains form one list, fixed in advance, and each action is atomic. So a scheduler
  that looks at secrets is not covered. The page-table machine also leaves out faults and changes to the page tables.
- `purge` fits transitive policies. If A may inform B, and B may inform C, but A may not inform C directly, then `NI`
  forbids B to pass on what it learned from A. Such policies need another `purge` (Rushby's `ipurge`).
- The policy should allow every domain to notice itself. `unwinding` does not need this, but without it `NI` would
  forbid `u` to notice its own actions. `Eq` allows exactly that.
- The model matters for `tables_NI`. If the tables shared one frame, or if `copy` could take a frame number as its
  source, a process could read the data of the other one, and the theorem would be false.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `filter` on `n :: ns` | `simp [D, h]` | R1 |
| induction when the start values change | `induction ns generalizing a b with` | R2 |
| case split on a statement | `by_cases h : q` | R3 |
| equation with a premise | `rw [e h]`, `rw [e h] at k` | R4 |
| one step of a fold | `change …` | R5 |
| open a definition that starts with `∀` | `intro a b h` | R6 |
| goal is the conclusion of `e` | `refine e _ _ ?_` | R7 |
| use a `∀` at a value you choose | `have h1 := e t` | R8 |
| prove a structure | `refine ⟨?_, ?_⟩` | R9 |
| use a field of a structure | `h.up` | R10 |
| give a relation as witness | `refine ⟨fun a b => …, ?_⟩` | R11 |
| chain, or turn round, related states | `hE.trans h h'`, `hE.symm h`, `hE.refl a` | R12 |
| prove `Equivalence R` | `refine ⟨?_, ?_, ?_⟩` | R13 |
| all pairs of constructors | `cases c <;> cases d` | R14 |
| one goal per constructor | `cases i with` | R15 |
| introduce a pair | `intro ⟨c, i⟩` | R16 |
| replace `b` by `a` everywhere | `subst h` | R17 |
| contradiction in the context | `exact absurd h h'` | R18 |
| equal functions | `funext v` | R19 |
| replace a name by its body | `simp only [D]` | R20 |
| read past an update | `rw [Function.update_of_ne h]` with `h : read ≠ written` | R21 |
| read that may hit the update | `simp only [Function.update_apply]`, then `split` | R22, R23 |
