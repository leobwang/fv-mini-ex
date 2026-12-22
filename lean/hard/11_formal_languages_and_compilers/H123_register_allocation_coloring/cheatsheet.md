# H123 · Register allocation by interference-graph coloring: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular induction on lists (E015) and
pattern-matching definitions (E018). The language and `live` are those of M047 (liveness analysis) and M203
(dead-code elimination). You do not need their theorems, but doing one of them first helps. **New here:** a
*renaming* pass, where the two programs use different names for the same values; a graph given as a list of
pairs, with facts read off its edges; and a concrete coloring checked by `decide`. Core Lean only, no Mathlib.

The guide never uses the exercise's objects. It uses toy environments `Env := Nat → Int` with a point update
`put s x v`, counter programs (`bump q s` adds 1 to each variable listed in `q`), binary trees `Tree` with a
number at every leaf (`leaves`, and `total`, their sum), `ups w l`, the pairs `(w, z)` for every `z` of `l`
larger than `w`, and `top l`, the largest number of `l`.

**The compiler pass.** `L` is the list of output variables. A variable is *live* at a point of the program if
its value there may still matter for `L`. `live p L` walks `p` backwards from `L`: for `x := a` it drops `x` (its
old value is overwritten) and adds every variable of `a` (they are read). An *allocation* `r` gives variable `x`
the register `r x`. Writing to `r x` destroys the values of all variables that share this register, so a sharing
variable must not be live at that moment. This is what the edges of the *interference graph* say:

- `interf p L` has the edges `(x, z)` for every assignment `x := a` of `p` and every `z ≠ x` that is live just
  after it. This holds even if `x` itself is dead, because the write happens anyway. The exception is the *move*
  `x := z`: it stores the value of `z`, so it may store it in the register of `z`. In that case the renamed move
  copies a register to itself, and a later pass can delete it.
- `clique (live p L)` has an edge between any two variables that are live at the start. No assignment of `p`
  creates them, so `interf` does not see them, but they all need a register of their own.

A *coloring* gives different colors (here: registers) to the two ends of every edge. `load r (live p L) s` is the
register file at the start: the value `s z` of every input `z` stands in register `r z`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`.
- `{α β : Type}` are arbitrary types; `(Q : Nat → Prop)` is any statement about a number.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s`, `s'` | the state of the variables, and the state of the registers. Both are functions `Nat → Int` |
| `s' (r z) = s z` | the register of `z` holds the value of `z` |
| `aeval s a` | the value of expression `a` in state `s` |
| `update s x v` | `s` with `x` now holding `v`: `fun y => if y = x then v else s y` |
| `exec p s y` | `(exec p s) y`: the value of `y` after running `p` from `s` |
| `exec ((x, a) :: p) s` | run `x := a`, then `p`; computes to `exec p (update s x (aeval s a))` |
| `renameA r a`, `rename r p` | the expression, the program, with `r x` in place of every variable `x` |
| `live p L`, in the goal for `(x, a) :: p` | the variables live just after `x := a` |
| `live ((x, a) :: p) L` | the variables live just before `x := a`; computes to `(live p L).filter (· ≠ x) ++ fv a` |
| `interf ((x, a) :: p) L` | computes to `((live p L).filter (fun z => z ≠ x ∧ a ≠ .var z)).map (fun z => (x, z)) ++ interf p L` |
| `Proper r E` | `∀ e ∈ E, r e.1 ≠ r e.2`: use it like any `∀` |
| `(x, z).fst`, `(x, z).snd` | `x` and `z` |
| `∀ (z : Nat), z ∈ l → Q z` | how Lean prints the bounded `∀ z ∈ l, Q z` |
| `(∀ (z : Nat), z ∈ fv a → …) → …` | a statement with a premise that is itself a bounded `∀` |
| `AExp.var z`, `.var z` | the expression that only reads `z`; the short form works when Lean expects an `AExp` |
| `Fin 3` | the type of the numbers 0, 1, 2 |
| `↑(reg x)`, `(reg x).val` | the number `reg x : Fin 3` as a `Nat` |

---

## Part 1 · `renameA_agree` (milestone 1)

Statement: if the register of every variable of `a` holds the value of that variable, then `a` with registers for
variables has the same value as `a`.

**R1 · `induction t with | leaf n => … | node l r ihl ihr => …`** changes the **goal list**: one goal per
constructor. For a constructor with two subtrees, the context gains one induction hypothesis for each of them.
`AExp` has four constructors: `| num n | var x | plus a b iha ihb | times a b iha ihb`. Placeholders:
`(Q : Tree → Prop)`, `(t : Tree)`.

| Before | After |
|---|---|
| `t : Tree ⊢ Q t` | `n : Nat ⊢ Q (Tree.leaf n)`, `l r : Tree, ihl : Q l, ihr : Q r ⊢ Q (l.node r)` |

**R2 · `rfl`** **closes** an equation whose two sides compute to the same thing. Placeholders: `(n : Nat)`.

| Before | After |
|---|---|
| `⊢ total (Tree.leaf n) = n` | closed |

**R3 · `exact h` up to unfolding** **closes** the goal when `h` has the goal's type after computing.
`bump [] s` computes to `s`. Placeholders: `(s : Env)`, `(P : Env → Prop)`.

| Before | After |
|---|---|
| `h : P s ⊢ P (bump [] s)` | closed |

**R4 · a bounded `∀` at one element: `h z (by simp [defs, hz])`** turns the **goal** `Q z` into the claim that
`z` is in the list, and `simp` proves this claim. Give `simp` the definition that builds the list (`fv`, `live`,
`interf`, `clique`) and the facts that decide membership. It already knows

- `List.mem_append : a ∈ s ++ t ↔ a ∈ s ∨ a ∈ t`,
- `List.mem_cons : a ∈ b :: l ↔ a = b ∨ a ∈ l`,
- `List.mem_filter : a ∈ l.filter p ↔ a ∈ l ∧ p a = true` (`p` is a `Bool` test; `decide c` is the `Bool` of `c`),
- `List.mem_map : b ∈ l.map f ↔ ∃ a, a ∈ l ∧ f a = b`.

Placeholders: `(Q : Nat → Prop) (l m : List Nat) (x z : Nat)`.

| Before | After `apply h` | After `simp [hz, hzx]` |
|---|---|---|
| `hz : z ∈ l, hzx : ¬z = x ⊢ Q z` | `⊢ z ∈ List.filter (fun x_1 => decide (x_1 ≠ x)) l ++ m` | closed |

**R5 · `simp only [f, g]`** changes the **goal**: functions defined by pattern matching are replaced by their
equation for the constructor in the goal. Placeholders: `(l r : Tree) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P (total (l.node r))` | `⊢ P (total l + total r)` |

**R6 · `rw [ih e]`** changes the **goal**. `ih` is an equation with a premise, and `e` proves the premise. When
the premise is a bounded `∀` about a smaller list, `e` is a function that calls the hypothesis about the larger
one: `fun w hw => h w (by simp [hw])` (R4). Placeholders: `(l m : List Nat) (a b : Nat)`,
`ih : (∀ w ∈ m, Q w) → a = b`, `h : ∀ w ∈ l ++ m, Q w`.

| Before | After |
|---|---|
| `⊢ P a` | `⊢ P b` |

**W1** in the guide does this for a tree: if all leaves are 0, the total is 0.

After R1, automation can also finish this milestone:
`induction a <;> simp_all [aeval, fv, renameA]`. The manual proof is the practice for
`rw [ih …]` with a premise (R6) and for R4, which the later parts need. `rename_sim` does not close this way.

---

## Part 2 · `step_preserves` (milestone 2)

Statement: `x := a` runs on the variables, and its renamed form runs on the registers. If all variables live
before it had the right values in their registers, then so do all variables live after it.

**R7 · `have h : T := e`** changes the **context**: it adds `h`. The goal stays the same. Placeholders:
`(T G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : T ⊢ G` |

**R8 · `intro z hz`** changes the **goal and the context**: a bounded `∀` becomes an element `z` and the fact that
it is in the list. Placeholders: `(Q : Nat → Prop) (l : List Nat)`.

| Before | After |
|---|---|
| `⊢ ∀ (z : Nat), z ∈ l → Q z` | `z : Nat, hz : z ∈ l ⊢ Q z` |

**R9 · `by_cases hx : c`** changes the **goal list**: one goal where `c` holds and one where it does not.
Placeholders: `(c G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hx : c ⊢ G`, `hx : ¬c ⊢ G` |

**R10 · `subst h`** changes the **goal and the context**. The equation `h : t = e` is used up, and the variable `t`
is replaced by `e` everywhere. For `hzx : z = x` between two variables, `x` is replaced by `z`. Placeholders:
`(t l r : Tree) (P : Tree → Prop)`.

| Before | After |
|---|---|
| `ht : t = l.node r ⊢ P t` | `⊢ P (l.node r)` |

**R11 · `simp only [put, if_pos]`** changes the **goal**: reading the variable that was just written gives the new
value. The lemma is `if_pos : c → (if c then t else e) = t`. Placeholders:
`(s : Env) (z : Nat) (v : Int)`.

| Before | After |
|---|---|
| `⊢ P (put s z v z)` | `⊢ P v` |

**R12 · `simp only [put, if_neg hzx]`** changes the **goal**: reading another variable gives its old value. The
lemma is `if_neg : ¬c → (if c then t else e) = e`. With `simp only [put]` alone the `if` stays, which is what you
want while you do not know yet whether the condition holds. Placeholders: `(s : Env) (x z : Nat) (v : Int)`,
`hzx : ¬z = x`.

| Before | After `simp only [put]` | After `simp only [if_neg hzx]` |
|---|---|---|
| `⊢ P (put s x v z)` | `⊢ P (if z = x then v else s z)` | `⊢ P (s z)` |

**R13 · `ite_self`** changes the **goal**. The lemma is `(if c then a else a) = a`: an `if` with two equal
branches is that branch, and you need not know whether `c` holds. If an equation makes the branches equal, give it
to `simp only` too: `simp only [hab, ite_self]`. Placeholders: `(c : Prop) [Decidable c] (a b : Int)`,
`hab : b = a`.

| Before | After `simp only [hab]` | After `simp only [ite_self]` |
|---|---|---|
| `⊢ P (if c then a else b)` | `⊢ P (if c then a else a)` | `⊢ P a` |

**R14 · `have hne : f x ≠ f z := h (x, z) (by simp [defs, …])`** changes the **context**. `h` speaks about every pair
`e` of a list `E`, and you use it at the pair `(x, z)`. The second argument proves `(x, z) ∈ E`. Write the type
of `hne`: without it, Lean shows `f (x, z).fst ≠ f (x, z).snd`. Placeholders:
`(f : Nat → Nat) (E : List (Nat × Nat))`, `h : ∀ e ∈ E, f e.1 ≠ f e.2`.

| Before | After |
|---|---|
| `⊢ G` | `hne : f x ≠ f z ⊢ G` |

For a list built with `map` and `filter`, `simp` turns the membership goal into facts about `z`. If you pass these
facts as well, it closes the goal (W2). `ups x l` is `(l.filter (x < ·)).map (fun z => (x, z))`:

| Before | After `simp [ups]` |
|---|---|
| `⊢ (x, z) ∈ ups x l` | `⊢ z ∈ l ∧ x < z` |

**R15 · `hne.symm`** turns `hne : a ≠ b` into `b ≠ a`. `if_neg` needs the negation of exactly the condition in the
`if`, so check which side comes first. Placeholders: `(a b : Nat) (u v : Int)`, `hne : a ≠ b`.

| Before | After `simp only [if_neg hne.symm]` |
|---|---|
| `⊢ P (if b = a then u else v)` | `⊢ P v` |

---

## Part 3 · `rename_sim`

Statement: let `r` be a coloring of Chaitin's edges of `p`. If at the start every live variable has its value in its
register, then after the runs of `p` and `rename r p` every output variable has its value in its register.

**R16 · `induction l generalizing b c with | nil => … | cons x l ih => …`** changes the **goal list**: one goal for
`[]` and one for `x :: l`. After `generalizing b c`, the induction hypothesis holds for all `b` and `c`, so you can
use it on states that have changed. A hypothesis about `l` itself always becomes a premise of `ih` (W4).
Placeholders: `(Q : List α → β → β → Prop)`.

| Before | After |
|---|---|
| `l : List α, b c : β ⊢ Q l b c` | `b c : β ⊢ Q [] b c`, `ih : ∀ (b c : β), Q l b c, b c : β ⊢ Q (x :: l) b c` |

**R17 · `obtain ⟨x, a⟩ := xa`** changes the **context**: a pair becomes its two components. Placeholders:
`(xa : α × β) (P : α × β → Prop)`.

| Before | After |
|---|---|
| `xa : α × β ⊢ P xa` | `x : α, a : β ⊢ P (x, a)` |

**R18 · `apply ih` up to unfolding** changes the **goal list**: the goal must be the conclusion of `ih` after
computing, and the premises of `ih` become the new goals, in order. `bump (x :: q) s` computes to
`bump q (put s x (s x + 1))`, so Lean uses `ih` at this changed state. Placeholders: `(A : Prop) (P Q : Env → Prop)`,
`ih : ∀ s, A → Q s → P (bump q s)`.

| Before | After |
|---|---|
| `⊢ P (bump (x :: q) s)` | `⊢ A`, `⊢ Q (put s x (s x + 1))` |

A premise "for all elements of the smaller list" is closed by a function, as in R6:
`exact fun y hy => h y (by simp [hy])`. **W3** in the guide is such an induction.

---

## Part 4 · `load_correct` (milestone 3)

Statement: `clique zs` has an edge between any two different variables of `zs`. If `r` is a coloring of it, then
after `load` the register of every `z` in `zs` holds the value of `z`. The list may contain a variable twice.

The induction is R16. The hypothesis about `clique zs` becomes a premise of `ih`. The case split and the write are
R8–R15, now with the edges of `clique`.

**R19 · `contradiction`** **closes** any goal when a hypothesis is impossible. Nothing is in the empty list.
Placeholders: `(z : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `hz : z ∈ [] ⊢ G` | closed |

**R20 · `simpa [hzw] using hz`** **closes** the goal: `simp` simplifies `hz` and the goal until they agree. Here
`hz` says `z = w ∨ z ∈ l`, and `hzw` rules out the first half. Placeholders: `(z w : Nat) (l : List Nat)`.

| Before | After |
|---|---|
| `hz : z ∈ w :: l, hzw : ¬z = w ⊢ z ∈ l` | closed |

**W5** in the guide proves a bounded `∀` about a list in this way.

---

## Part 5 · `alloc_correct`

Statement: let `r` be a coloring of the whole graph. Start the renamed program with `load r (live p L) s`, the
register file that holds the inputs. Then it computes the outputs of `p` from `s`.

**R21 · `apply gen`** changes the **goal list**. `gen` is a theorem about any two related states `a` and `b`. Lean
reads `a` and `b` off the goal, and the premises of `gen` become the new goals. Placeholders:
`{σ : Type} (A : Prop) (R Q : σ → σ → Prop)`, `gen : ∀ a b, A → R a b → Q a b`.

| Before | After |
|---|---|
| `⊢ Q a b` | `⊢ A`, `⊢ R a b` |

**R22 · `List.mem_append_left m hw`, `List.mem_append_right l hw`** prove `w ∈ l ++ m`, from `hw : w ∈ l` and from
`hw : w ∈ m`. The explicit argument is the *other* list, and `_` is enough. A coloring of `E₁ ++ E₂` is a coloring
of `E₁`: `fun e he => hr e (List.mem_append_left _ he)`. This also works when `E₁ ++ E₂` is hidden behind a
definition such as `graph`. Placeholders: `(w : Nat) (l m : List Nat)`.

| Before | After `apply List.mem_append_left` | After `apply List.mem_append_right` |
|---|---|---|
| `⊢ w ∈ l ++ m` | `⊢ w ∈ l` | `⊢ w ∈ m` |

---

## Part 6 · `three_registers`

Statement: there is an allocation of `prog` to the three registers 0, 1, 2 that is a coloring of its graph, and with
it the program computes the right `x4` for all inputs.

**R23 · `refine ⟨a, ?_, ?_⟩`** changes the **goal list**: you give the witness, and each half of the `∧` is a goal.
Placeholders: `{α : Type} (A B : α → Prop) (a : α)`.

| Before | After |
|---|---|
| `⊢ ∃ x, A x ∧ B x` | `⊢ A a`, `⊢ B a` |

**R24 · `fun x => [a, b, c].getD x d`** is a function given by a table: entry `x` of the list (counted from 0), and
`d` if there is none. It computes, so `decide` and `rfl` can evaluate it. The entries may have type `Fin n`; Lean
reads this off the expected type. Placeholders: `(P : Fin 6 → Prop)`.

| Before | After `change P 5` |
|---|---|
| `⊢ P ([2, 5, 1].getD 1 0)` | `⊢ P 5` |

**R25 · `decide`** **closes** a true statement without variables by computing it, including a bounded `∀` over a
concrete list. When the statement is false, it says so.

| Before | After |
|---|---|
| `⊢ ∀ (e : Nat × Nat), e ∈ [(1, 2), (3, 5)] → e.fst < e.snd` | closed |

**W6** in the guide gives a table as a witness and checks it.

---

## Traps

- **No edge at a move.** In `step_preserves`, `by simp [interf, hz, hzx]` fails with the unsolved goal
  `¬a = AExp.var z ∨ (x, z) ∈ interf p L`. This is a dead end, not a missing lemma: for the move `x := z` there may be
  no such edge. Split on `a = .var z` first (R9). In the "no" case, pass this fact to `simp` as well.
- **Induction without `generalizing s s'`** (R16). `ih` then speaks about the start states only, and `apply ih` says
  ``Tactic `apply` failed: could not unify the conclusion of `ih` ``.
- **`if_neg` with the wrong direction.** The edge gives `r x ≠ r z`, but the goal contains `if r z = r x`. With
  `simp only [if_neg hne]` the error is `` `simp` made no progress ``. Use `hne.symm` (R15).
- **A literal that is too large for `Fin 3`** wraps around: `(3 : Fin 3)` is `0`, without a warning. Use only 0, 1, 2.
- **A wrong table.** `decide` answers ``Tactic `decide` proved that the proposition … is false``. Then two ends of an
  edge have the same register. `x % 3` is not a coloring either: 0 and 3 are both inputs.
- **The second half of `three_registers`** also closes with `intro s; rfl`, because `prog` has only three
  assignments. That is a proof for this program. `alloc_correct` works for programs of any size.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on an expression | `induction a with \| num n => … \| var x => … \| plus a b iha ihb => … \| times a b iha ihb => …` | R1 |
| both sides compute | `rfl`, `exact h` | R2, R3 |
| use `h : ∀ z ∈ l, Q z` | `h z (by simp [defs, hz, hzx])` | R4 |
| one step of a recursive function | `simp only [f, g]` | R5 |
| rewrite with an IH that has a premise | `rw [ih fun w hw => h w (by simp [defs, hw])]` | R6 |
| add a fact | `have h : T := e` | R7 |
| take one element | `intro z hz` | R8 |
| two cases | `by_cases hx : c` | R9 |
| use up `x = e` | `subst h` | R10 |
| read what was written | `simp only [update, if_pos]` | R11 |
| read something else | `simp only [update, if_neg h]` | R12 |
| both branches are equal | `simp only [h, ite_self]` | R13 |
| a fact from an edge | `have hne : r x ≠ r z := hr (x, z) (by simp [defs, …])` | R14 |
| turn `a ≠ b` around | `hne.symm` | R15 |
| induction with changing states | `induction p generalizing s s' with …` | R16 |
| split a pair | `obtain ⟨x, a⟩ := xa` | R17 |
| IH at changed states | `apply ih` | R18 |
| `z ∈ []` | `contradiction` | R19 |
| `z ∈ w :: l` and `z ≠ w` | `simpa [hzw] using hz` | R20 |
| special case of a theorem | `apply thm` | R21 |
| one part of `E₁ ++ E₂` | `List.mem_append_left _ he`, `List.mem_append_right _ he` | R22 |
| `∃` with two parts | `refine ⟨a, ?_, ?_⟩` | R23 |
| a function from a table | `fun x => [a, b, c].getD x d` | R24 |
| a check without variables | `decide` | R25 |
