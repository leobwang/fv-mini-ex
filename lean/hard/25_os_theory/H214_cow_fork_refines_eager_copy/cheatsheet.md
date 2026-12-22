# H214 · Copy-on-write fork refines eager copying: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). M361 (page tables, `Function.update`) is a good warm-up. **New here:**

- *Copy-on-write.* After a fork, parent and child have the same content in every page. The kernel lets both page
  tables point to the same frames and copies a page only when one of them writes to it.
- *Refinement.* There are two models of the same system: a simple one (`astep`: a fork copies everything) and a real
  one (`cstep`: a fork copies only the table). The *abstraction function* `view` turns a real state into a simple one.
  The real model refines the simple one if running and then viewing gives the same as viewing and then running.
- *Invariant.* A property that holds at the start and that every operation keeps. So it holds in every state that the
  system can reach.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (for example `P : ℕ → Prop`). The step changes only the part inside `P (…)`, wherever
  it sits in a larger goal.
- Placeholders are written as Lean binders. `{A C : Type}` are any types. `[DecidableEq A]` says that `x = a` can be
  decided for elements of `A`, which `Function.update` and `if` need. `ℕ`, `Fin n`, `P` and `Pg` of the exercise meet it.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `c.pt q w` | the number of the frame that holds page `w` of process `q` |
| `c.frames n` | the content of frame `n` |
| `view c q w` | what process `q` reads in its page `w`: `c.frames (c.pt q w)` |
| `Function.update f a y` | the function `f`, except that it returns `y` at `a` |
| `Function.update f p (Function.update (f p) v x)` | the table `f` with one entry changed: row `p`, column `v` is now `x` |
| `fun x x_1 => 0` | the memory with 0 in every page (`fun _ _ => 0` in the spec) |
| `{ pt := …, frames := …, fresh := … }.pt q w` | field `pt` of a state that is written out; R9 reduces it |
| `∃ q w, ¬(q = p ∧ w = v) ∧ c.pt q w = c.pt p v` | another page is mapped to the frame of page `v` of `p`: the frame is shared |
| `[Fintype P]` | `P` has finitely many elements. So Lean can decide the `∃` in the `if` of `cwrite` by trying all pages |
| `inst✝` | an unnamed fact such as `[Fintype P]`; ignore it |

The guide has its own object, a tally of button presses. `t : Tally` has two numbers, `t.fives` and `t.ones`.
`press t` adds a stroke, or closes a bundle of five: `if t.ones < 4 then { t with ones := t.ones + 1 } else
⟨t.fives + 1, 0⟩`. `presses t n` is `n` presses, and `count t` is the number `5 * t.fives + t.ones`.

---

## Part 1 · `Inv`

No tactic is needed here, but a decision is. `Inv c` must hold in `init`, survive every operation, and be strong enough
for the write into frame `c.fresh`. The tally shows the three questions. Its bound is `t.ones ≤ 4`:

- It holds for the empty tally.
- `press` keeps it (W1).
- It is needed: `count (press t) = count t + 1` is false for `t.ones = 9` (W2).

---

## Part 2 · `update_page`

Statement: reading a table at `q`, `w` after its entry at `p`, `v` was changed to `x` gives `x` if `q = p ∧ w = v`,
and the old entry otherwise. The kernel changes page tables in this way, and the abstract model changes its memory in
this way, so one lemma serves both.

**R1 · `by_cases h : p`** changes the **goal list**: the same goal twice, first with `h : p`, then with
`h : ¬p`. Placeholders: `(p G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : p ⊢ G`, `h : ¬p ⊢ G` |

**R2 · `subst h`** for `h : x = a` changes the **goal and the context**: `a` disappears, and `x` takes its place
everywhere. Placeholders: `(x a : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : x = a ⊢ P a` | `⊢ P x` |

**R3 · `Function.update_self`, `Function.update_of_ne`** change the **goal**. A read at the updated place gives the new
value. A read at another place skips the update; for this the lemma needs `h : x ≠ a`, first the place that is read,
then the place that is written. Placeholders: `{A C : Type} [DecidableEq A] (f : A → C) (a x : A) (y : C)`.

| Step | Before | After |
|---|---|---|
| `rw [Function.update_self]` | `⊢ P (Function.update f a y a)` | `⊢ P y` |
| `rw [Function.update_of_ne h]` | `h : x ≠ a ⊢ P (Function.update f a y x)` | `⊢ P (f x)` |

The value `C` may itself be a function: a whole row of the table. Then `Function.update f a y x w` still
matches, and the argument `w` stays behind.

**R4 · `simp only [e, …]`** changes the **goal**: it rewrites with every name in the list, as often as possible. The
name of a definition stands for "unfold it". `Function.update_apply` turns a read into an `if`. On the way, `simp only`
also turns a trivial equation such as `q = q` into `True`. Placeholders as in R3, and `(t : Tally)`.

| Step | Before | After |
|---|---|---|
| `simp only [count]` | `⊢ P (count t)` | `⊢ P (5 * t.fives + t.ones)` |
| `simp only [Function.update_apply]` | `⊢ P (Function.update f a y x)` | `⊢ P (if x = a then y else f x)` |

**R5 · `if_pos`, `if_neg`** change the **goal**: an `if` whose condition you can prove or refute becomes its branch.
Placeholders: `{C : Type} (p : Prop) [Decidable p] (x y : C)`.

| Step | Before | After |
|---|---|---|
| `rw [if_pos h]` | `h : p ⊢ P (if p then x else y)` | `⊢ P x` |
| `rw [if_neg h]` | `h : ¬p ⊢ P (if p then x else y)` | `⊢ P y` |

The proof can be written on the spot. If `hq : ¬q = p`, then `fun h => hq h.1` proves `¬(q = p ∧ w = v)`. At the
written page itself the condition is `p = p ∧ v = v`, and `if_pos ⟨rfl, rfl⟩` takes the first branch.

---

## Part 3 · `view_cwrite`

Statement: `Inv c → view (cwrite c p v x) = Function.update (view c) p (Function.update (view c p) v x)`. After a
write, the processes see `x` in page `v` of `p` and everything else as before, whether the kernel copied or not.

**R6 · `funext x y`** changes the **goal and the context**: two functions are equal when they agree at all arguments.
Placeholders: `{A B C : Type} (f g : A → B → C)`.

| Before | After |
|---|---|
| `⊢ f = g` | `x : A, y : B ⊢ f x y = g x y` |

**R7 · `unfold f`** changes the **goal**: every `f …` becomes its body. **`rw [f]`** unfolds only the first `f …` that
it meets from outside to inside, and other uses with the same arguments. Both take `at e` for a hypothesis `e`.
Placeholders: `(t : Tally)`.

| Step | Before | After |
|---|---|---|
| `unfold count` | `⊢ P (count t)` | `⊢ P (5 * t.fives + t.ones)` |
| `rw [press]` | `⊢ P (press (press t))` | `⊢ P (if (press t).ones < 4 then { fives := (press t).fives, ones := (press t).ones + 1 } else { fives := (press t).fives + 1, ones := 0 })` |

**R8 · `split_ifs with h`** changes the **goal list**: one goal per branch, with the condition or its negation as
`h`. For several `if`s it makes all combinations. Give one name per split, in the order in which Lean makes them: two
`if`s take `with h h1 h1`, one name for the first and one inside each of its branches. `split_ifs at e with h` does
the same for a hypothesis. Placeholders as in R5.

| Before | After |
|---|---|
| `⊢ P (if p then x else y)` | `h : p ⊢ P x`, `h : ¬p ⊢ P y` |

**R9 · `dsimp only`** changes the **goal**: a field of a structure that is written out becomes its value.
Placeholders: `(t : Tally) (n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P { fives := t.fives, ones := n }.ones` | `⊢ P n` |

**R10 · `Nat.ne_of_lt`** proves `a ≠ b` from `h : a < b`. It is a term, so it can stand inside another
lemma: `Function.update_of_ne (Nat.ne_of_lt h)`. Placeholders: `(a b : ℕ)`; the example closes this goal:

| Before |
|---|
| `h : a < b ⊢ a ≠ b` |

**R11 · `obtain ⟨rfl, rfl⟩ := h`** for `h : x = a ∧ y = b` changes the **goal and the context**: it takes `h` apart and
substitutes both equations, as in R2. Placeholders: `(x a y b : ℕ) (P : ℕ → ℕ → Prop)`.

| Before | After |
|---|---|
| `h : x = a ∧ y = b ⊢ P a b` | `⊢ P x y` |

**R12 · `fun e => h ⟨x, hx, e⟩`** uses `h : ¬∃ …`. If `r x` were true, `x` would be a witness, and `h` says that there is
none. So the term proves `¬r x`; put it into the **context** with `have`. If `r x` is an equation, this is a proof
of `≠`. Placeholders: `(q r : ℕ → Prop) (x : ℕ)`.

| Before | After `have hn : ¬r x := fun e => h ⟨x, hx, e⟩` |
|---|---|
| `h : ¬∃ x, q x ∧ r x, hx : q x ⊢ G` | `hn : ¬r x ⊢ G` |

**W2: one step, seen as a number.** The claim is `count (press t) = count t + 1`, for `h : t.ones ≤ 4`. After R7 and R8
there are two goals. The second one, after R9, is

```lean-goal
⊢ 5 * (t.fives + 1) + 0 = 5 * t.fives + t.ones + 1
```

With `h1 : ¬t.ones < 4` alone this is not provable. The bound `h` gives `t.ones = 4`, and `omega` closes the goal. The
invariant of the exercise has the same job.

---

## Part 4 · `inv_cstep`

Statement: `Inv c → Inv (cstep c op)`. The invariant survives one operation, a write or a fork.

**R13 · `cases o with`** changes the **goal list**: one goal per constructor, with names for its arguments:
`cases o with | add n => … | clear => …`. The guide writes `=> ?_` to leave a case for the lines below.
Placeholders: `(o : Key)`; a `Key` is `add n` or `clear`.

| Before | After, `add n` | After, `clear` |
|---|---|---|
| `⊢ P o` | `n : ℕ ⊢ P (Key.add n)` | `⊢ P Key.clear` |

**R14 · `omega`** **closes** linear facts about `ℕ` and `ℤ`. It uses all hypotheses about numbers, but it does not
use a hypothesis with `∀`: put the instance you need into the context first. Placeholders: `(a b : ℕ)`.

| Before |
|---|
| `h : a < b ⊢ a < b + 1` |

`split_ifs <;> omega` runs `omega` on every goal that `split_ifs` makes. `all_goals tac` runs `tac` on every open goal.

**W1: one step keeps a bound.** The claim is `(press t).ones ≤ 4`, for `h : t.ones ≤ 4`. R4, R8 and R9 lead to these two
goals, and `omega` closes both:

| State |
|---|
| `h : t.ones ≤ 4, h1 : t.ones < 4 ⊢ t.ones + 1 ≤ 4` |
| `h : t.ones ≤ 4, h1 : ¬t.ones < 4 ⊢ 0 ≤ 4` |

---

## Part 5 · `crun_of_inv`

Statement: from any state `c` with `Inv c`, a run of the kernel seen through `view` is the abstract run from `view c`,
and the state at the end has the invariant again.

**R15 · `induction l generalizing b with`** changes the **goal list**: a goal for `[]` and one for `a :: l`. In the
second one, `ih` holds for every `b`. Without `generalizing b` it would hold only for the `b` of the
goal, and the rest of the run starts from another state. Hypotheses about `b`, such as `hc : Inv c`, are carried along: `ih`
then asks for them. Placeholders: `{A B : Type} (step : B → A → B) (Q : B → List A → Prop) (l : List A) (b : B)`.

| Before | After, `nil` | After, `cons a l ih` |
|---|---|---|
| `⊢ Q b l` | `⊢ Q b []` | `ih : ∀ (b : B), Q b l ⊢ Q b (a :: l)` |

Then use `ih` at the state after the first step, `ih (step b a)`:

| State |
|---|
| `ih : ∀ (b : B), Q b l ⊢ Q (step b a) l` |

**W3: a whole run.** The claim is `count (presses t n) = count t + n ∧ (presses t n).ones ≤ 4`, for every `t` with
`t.ones ≤ 4`. The induction is on the number `n`. In the second case the hypothesis is

| State |
|---|
| `ih : ∀ (t : Tally), t.ones ≤ 4 → count (presses t n) = count t + n ∧ (presses t n).ones ≤ 4 ⊢ count (presses t (n + 1)) = count t + (n + 1) ∧ (presses t (n + 1)).ones ≤ 4` |

Use it at `press t`. W1 supplies its premise, and W2 says what `count (press t)` is.

---

## Part 6 · `view_crun`

Statement: `view (crun init ops) = arun (fun _ _ => 0) ops`. This is Part 5 for the state `init`, and
`(crun_of_inv ops init h0).1` is its first part. The proof that `init` has the invariant is a computation: `simp` with
`Inv` and `init` in its list. An induction on this statement itself fails: `ih` would speak of runs from `init`,
but the rest of the run starts from `cstep init op`.

---

## Part 7 · `view_cwrite_other`

Statement: `q ≠ p → view (cwrite (crun init ops) p v x) q = view (crun init ops) q`. It compares the whole
memory of `q`, all pages at once. The entries are those of the earlier parts; `hc := (crun_of_inv ops init h0).2` is the
invariant for the state in question, and in R3 the row `C` is a function type.

---

## Part 8 · `fresh_second_cwrite`

Statement: `(cwrite (cwrite c p v x) p v y).fresh = (cwrite c p v x).fresh` for every reachable `c`. After the first write
the page has a frame of its own, so a second write directly after it goes to the same frame. Theorem 1 does not say
this: a kernel that copies on every write satisfies it as well.

**R16 · `generalize e = x at h ⊢`** changes the **goal and the context**: the term `e` becomes a new variable `x`. Do this
when only a few facts about `e` matter, and they are in the context. Placeholders: `(f : ℕ → ℕ) (n : ℕ) (Q P : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : Q (f n) ⊢ P (f n)` | `x : ℕ, h : Q x ⊢ P x` |

**R17 · `rintro ⟨x, hx, e⟩`** changes the **goal and the context**. `¬A` is `A → False`, so the goal `¬∃ …` becomes
`False`, and the witness and its properties become hypotheses. Placeholders: `(q r : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ ¬∃ x, q x ∧ r x` | `x : ℕ, hx : q x, e : r x ⊢ False` |

**W4: nothing of this kind exists.** The claim is that `(press (presses ⟨0, 0⟩ n)).ones` is never `k + 5`. R16 forgets the
run and keeps its bound, R17 introduces `k`:

| State |
|---|
| `h : t.ones ≤ 4, e : (press t).ones = k + 5 ⊢ False` |

Then `unfold press at e` (R7), `split_ifs at e with h1` (R8) and `dsimp only at e` (R9). In the first branch

| State |
|---|
| `h1 : t.ones < 4, e : t.ones + 1 = k + 5 ⊢ False` |

is left, which `omega` closes. In the second one, `e` became `0 = k + 5`, and `dsimp only` saw by itself that this is
false.

---

## Traps

- "No page is mapped to `c.fresh`" is true in every reachable state, but it is not an invariant that you can prove. It says
  nothing about frame `c.fresh + 1`, which is the next `fresh`. Make the statement stronger.
- A wrong `Inv` still compiles. If it is too strong (`False`), `init` does not have it. If it is too weak (`True`), the
  shared case of `view_cwrite` cannot be proved.
- `rw [update_page]` rewrites the first table read it finds, and all copies of it. For two different reads in one equation
  write it twice.
- `rw [update_page]` needs both arguments of the read. Use it after `funext q w`, not before.
- In `fresh_second_cwrite`, `unfold cwrite` in the goal opens both writes and leaves an `if` inside an `if`. `rw [cwrite]`
  opens the outer one only.
- `split_ifs` without names calls the conditions `h✝`, and you cannot use them. Name them with `with`.
- A kernel that writes in place without the check makes `view_crun` false: after a fork, a write of the child would
  appear in the parent.
- After `unfold` and `split_ifs`, a read can look like `{ pt := …, frames := Function.update … }.frames (…)`. There
  `rw [Function.update_self]` fails with "Did not find an occurrence of the pattern". Use `dsimp only` (R9) first.
- `fresh_second_cwrite` is about two writes with nothing in between. It does not say that a page is copied only once: a
  fork by `p` between the two writes makes the page shared again, and the second write copies it again.
- The theorems do not say that memory is used well. Frames are never freed here, not even a frame that no page uses any
  more after a fork over its owner. And `view_cwrite_other` is about writes. A fork may change what another process sees,
  namely the child.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| true or false? | `by_cases h : p` | R1 |
| replace a variable by its equal | `subst h`; `obtain ⟨rfl, rfl⟩ := h` for two | R2, R11 |
| read at the updated place | `rw [Function.update_self]` | R3 |
| read past an update | `rw [Function.update_of_ne h]` with `h : read ≠ written` | R3 |
| a read as an `if`, definitions unfolded | `simp only [Function.update_apply, f]` | R4 |
| decide an `if` | `rw [if_pos h]`, `rw [if_neg h]` | R5 |
| equal functions of two arguments | `funext x y` | R6 |
| unfold all, or only the outer one | `unfold f`, `rw [f]` | R7 |
| one goal per branch | `split_ifs with h`, `split_ifs at e with h` | R8 |
| field of a written-out structure | `dsimp only` | R9 |
| `a ≠ b` from `a < b` | `Nat.ne_of_lt h` | R10 |
| use `h : ¬∃ …` | `have hn : ¬r x := fun e => h ⟨x, hx, e⟩` | R12 |
| which operation? | `cases o with` | R13 |
| arithmetic | `omega` | R14 |
| a fact about runs from any state | `induction l generalizing b with`, then `ih (step b a)` | R15 |
| forget how a state was reached | `generalize e = x at …`, naming the hypotheses and the goal | R16 |
| prove `¬∃ …` | `rintro ⟨x, hx, e⟩` | R17 |
