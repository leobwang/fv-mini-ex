# M203 · Dead-code elimination, and why one pass is not enough: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular induction on lists (E015) and
pattern-matching definitions (E018). The language and `live` are those of M047 (liveness analysis). You
do not need its theorem, but doing M047 first makes this one easier. **New here:** a *program
transformation* that deletes instructions, so the two programs you compare have different lengths; finding
the more general lemma that makes the induction work; a transformation defined with `if`; and disproving
"one pass is enough" with a concrete program checked by `decide`. Core Lean only, no Mathlib.

The guide never uses the exercise's objects. It uses toy environments `Env := Nat → Int` with a point update
`set s x v`, counter programs (`bump q s` adds 1 to each variable listed in `q`), a list function `keep l m`
(the elements of `l` that are also in `m`, defined with an `if`), and nested boxes `Box` with `peel`, which
removes the outermost box.

**The compiler pass.** `L` is the list of output variables: the ones somebody reads after the program.
`live p L` walks `p` backwards from `L`. For `x := a` it drops `x` from what is live after the assignment
(the old value is overwritten) and adds every variable of `a` (they are read). `x := a` is *dead* when `x` is
not live just after it, and `dce p L` deletes the dead assignments. `dce_demo` in the spec is an example.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**),
lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`.
- `{α β : Type}` are arbitrary types; `(Q : Nat → Prop)` is any statement about a variable name.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `State` | `Nat → Int`: variable `x` has value `s x` |
| `Prog` | `List (Nat × AExp)`: the assignments `x := a`, first one first |
| `aeval s a` | the value of expression `a` in state `s` |
| `fv a` | the list of variables occurring in `a` |
| `update s x v` | `s` with `x` now holding `v`: `fun y => if y = x then v else s y` |
| `exec ((x, a) :: p) s` | run `x := a`, then `p`; computes to `exec p (update s x (aeval s a))` |
| `exec p s y` | `(exec p s) y`: the value of variable `y` in the final state |
| `live ((x, a) :: p) L` | the variables live before `x := a`; computes to `List.filter (fun x_1 => decide (x_1 ≠ x)) (live p L) ++ fv a` |
| `live p L`, in the goal for `(x, a) :: p` | the variables live just after `x := a` |
| `dce ((x, a) :: p) L` | computes to `if x ∈ live p L then (x, a) :: dce p L else dce p L` |
| `∀ (y : Nat), y ∈ L → Q y` | how Lean prints the bounded `∀ y ∈ L, Q y` |
| `List.filter (fun x_1 => decide (x_1 ≠ x)) l` | `l.filter (· ≠ x)`: the elements of `l` other than `x` |
| `¬x ∈ l` | `x ∉ l` |
| `if True then v else s z` | what `simp only [update]` leaves at the updated variable; `if_pos` removes it (R11) |
| `AExp.num 0`, `.num 0` | the constant expression 0; the short form works when Lean expects an `AExp` |
| `head✝`, `tail✝`, `tail_ih✝` | inaccessible names made by Lean; name them in a `with` pattern (R2) |
| `z_1` | a bound variable renamed because a variable `z` is in the context (after `subst`, R10) |

---

## Part 1 · `dce_sound`

Statement: for every program `p`, output list `L` and state `s`, running `dce p L` from `s` and running `p`
from `s` give the same value to every variable in `L`. Other variables may end up different, since their
assignments may be gone.

### A theorem from a more general lemma

**R1 · `apply gen`** changes the **goal**: a statement about one state used twice follows from a lemma about
two states, once you show that the state is related to itself. If `gen` takes the pair and the relation as
arguments, one term does it: `exact gen a a (hr a)`. "Every variable in some list has the same value in `s` and
in `s`" is proved by `fun _ _ => rfl`. Placeholders:
`{σ : Type} (R Q : σ → σ → Prop) (gen : ∀ a b, R a b → Q a b) (a : σ)`.

| Before | After |
|---|---|
| `⊢ Q a a` | `⊢ R a a` |

**R2 · `induction l generalizing b c`** changes the **goal list and the context**: `b` and `c` are put back
into the goal before the induction, so the IH reads `∀ b c, …` and can be used at any two values. Hypotheses
about `b` and `c` are generalized with them and become premises of the IH. In the exercise write
`induction p generalizing s1 s2 with | nil => … | cons xa p ih => …`. Placeholders:
`{α β : Type} (P : List α → β → β → Prop) (l : List α) (b c : β)`.

| Before | After |
|---|---|
| `l : List α, b c : β ⊢ P l b c` | `b c : β ⊢ P [] b c`, `head✝ : α, tail✝ : List α, tail_ih✝ : ∀ (b c : β), P tail✝ b c, b c : β ⊢ P (head✝ :: tail✝) b c` |

**R3 · `exact h`** **closes** a goal that equals the type of `h` after unfolding definitions on constructors.
In the `nil` case `live [] L` is `L`, `dce [] L` is `[]` and `exec [] s` is `s`. Placeholders:
`(s : Env) (P : Env → Prop)`.

| Before | After |
|---|---|
| `h : P s ⊢ P (bump [] s)` | no goal |

**R4 · `obtain ⟨x, a⟩ := xa`** changes the **context and the goal**: a pair is replaced by its two
components. Placeholders: `{α β : Type} (P : α × β → Prop) (xa : α × β)`.

| Before | After |
|---|---|
| `xa : α × β ⊢ P xa` | `x : α, a : β ⊢ P (x, a)` |

### A function with an `if`

**R5 · `by_cases hx : c`** changes the **goal list**: two copies of the goal, one with `hx : c` and one with
`hx : ¬c`. In the exercise you use it twice: is `x` live after the assignment (`x ∈ live p L`), and is `z` the
assigned variable (`z = x`)? Placeholders: `(c G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hx : c ⊢ G`, `hx : ¬c ⊢ G` |

**R6 · `simp only [keep, if_pos hx]`** changes the **goal**: it unfolds the function to its `if` and keeps the
`then` part. The lemma is `if_pos : c → (if c then t else e) = t`. Placeholders:
`(x : Nat) (l m : List Nat) (hx : x ∈ m)`.

| Before | After |
|---|---|
| `hx : x ∈ m ⊢ P (keep (x :: l) m)` | `⊢ P (x :: keep l m)` |

**R7 · `simp only [keep, if_neg hx]`** changes the **goal**: the same for the `else` part. The lemma is
`if_neg : ¬c → (if c then t else e) = e`. Placeholders: `(x : Nat) (l m : List Nat) (hx : ¬x ∈ m)`.

| Before | After |
|---|---|
| `hx : ¬x ∈ m ⊢ P (keep (x :: l) m)` | `⊢ P (keep l m)` |

### The IH on changed states

**R8 · `apply ih`** changes the **goal**: the goal must match the conclusion of `ih` after unfolding, and it
becomes the premise of `ih`. `exec ((x, a) :: p) s` computes to `exec p (update s x (aeval s a))`, so Lean uses
the IH at that state. In the exercise the goal has two runs and Lean unfolds each of them only if its
program still starts with `(x, a)`. Read the new goal to see which states you got. Placeholders:
`(q : List Nat) (x : Nat) (s : Env) (P Q : Env → Prop)`.

| Before | After |
|---|---|
| `ih : ∀ (s : Env), Q s → P (bump q s) ⊢ P (bump (x :: q) s)` | `⊢ Q (set s x (s x + 1))` |

**R9 · `intro z hz`** changes the **context and the goal**: a bounded `∀` gives a variable and its membership
hypothesis. Placeholders: `(Q : Nat → Prop) (l : List Nat)`.

| Before | After |
|---|---|
| `⊢ ∀ (z : Nat), z ∈ l → Q z` | `z : Nat, hz : z ∈ l ⊢ Q z` |

**R10 · `subst hzx`** changes the **context and the goal**: `hzx : z = x` is used up, `x` disappears, and every
`x` becomes `z`, in the hypotheses too. Placeholders: `(P : Nat → Nat → Prop) (x z : Nat)`.

| Before | After |
|---|---|
| `x z : Nat, hzx : z = x ⊢ P x z` | `z : Nat ⊢ P z z` |

**R11 · `simp only [set, if_pos]`** changes the **goal**: at the updated variable the update returns the new
value. `simp only` turns `z = z` into `True` by itself, and `if_pos` then keeps the `then` part.
Placeholders: `(s : Env) (z : Nat) (v : Int)`.

| Before | After |
|---|---|
| `⊢ P (set s z v z)` | `⊢ P v` |

**R12 · `simp only [set, if_neg hzx]`** changes the **goal**: at any other variable the update returns the old
value. `z ≠ x` means `¬z = x`, so `hzx` may have either form. Placeholders:
`(s : Env) (x z : Nat) (v : Int) (hzx : ¬z = x)`.

| Before | After |
|---|---|
| `hzx : ¬z = x ⊢ P (set s x v z)` | `⊢ P (s z)` |

### Membership facts

**R13 · `have hzx : z ≠ x := fun e => hx (e ▸ hz)`** changes the **context**: if `z` is in a list and `x` is
not, they differ. `z ≠ x` is `z = x → False`; for `e : z = x`, the term `e ▸ hz` is `hz` with `z` replaced by
`x`, which contradicts `hx`. Placeholders: `(l : List Nat) (x z : Nat)`.

| Before | After |
|---|---|
| `hz : z ∈ l, hx : ¬x ∈ l ⊢ G` | `hzx : z ≠ x ⊢ G` |

**R14 · `List.mem_filter`** changes the **goal**. The lemma is `a ∈ l.filter p ↔ a ∈ l ∧ p a = true`. Here the
second half is `decide (z ≠ x) = true`, which `simp` turns into `¬z = x`. Placeholders:
`(x z : Nat) (l : List Nat)`.

| Before | After |
|---|---|
| `⊢ z ∈ List.filter (fun x_1 => decide (x_1 ≠ x)) l` | `⊢ z ∈ l ∧ decide (z ≠ x) = true` |

**R15 · `List.mem_append`** changes the **goal**. The lemma is `a ∈ s ++ t ↔ a ∈ s ∨ a ∈ t`. `simp` uses R14
and R15 by itself (W4). Give it the function to unfold as well: `z ∈ live ((x, a) :: p) L` is proved by
`simp [live, hz, hzx]`, with `hz : z ∈ live p L` and `hzx : z ≠ x`. Placeholders:
`(z : Nat) (l m : List Nat)`.

| Before | After |
|---|---|
| `⊢ z ∈ l ++ m` | `⊢ z ∈ l ∨ z ∈ m` |

**R16 · `apply lem`** changes the **goal**: the goal becomes the premise of `lem`, a `∀` over a list. If you
have the same fact for a larger list, `h : ∀ w ∈ l ++ m, Q w`, a function closes it:
`fun w hw => h w (by simp [hw])`. In the exercise `lem` is `aeval_agree a s1 s2`, and the larger list is
`live ((x, a) :: p) L`, which contains `fv a`; so the membership proof is `by simp [live, hw]`.
Placeholders: `(Q : Nat → Prop) (l m : List Nat) (G : Prop) (lem : (∀ w ∈ m, Q w) → G)`.

| Before | After |
|---|---|
| `lem : (∀ (w : Nat), w ∈ m → Q w) → G ⊢ G` | `⊢ ∀ (w : Nat), w ∈ m → Q w` |

### Worked combinations (toy objects)

**W1: induction through an `if`.** Every element of `l` that is in `m` is in `keep l m`. R2 (named
alternatives), R5, then R6 in one case and R7 in the other:

```lean-goal
⊢ y ∈ keep l m
```

**W2: induction with the state generalized.** A counter program does not change a variable that is not in it.
R2, R8, R12:

```lean-goal
⊢ bump q s z = n
```

**W3: a general lemma first, then the special case.** `sumFrom l n` adds the elements of `l` to `n`, and its
second argument changes in every recursive call. So first prove the claim for every `n`, then take `n = 0`:

```lean-goal
⊢ sumFrom l n = n + l.sum
⊢ sumFrom l 0 = l.sum
⊢ 0 + l.sum = l.sum
```

**W4: membership in `filter … ++ …`** in one call, `simp [hz, hzx]` (R14, R15):

```lean-goal
⊢ z ∈ List.filter (fun x_1 => decide (x_1 ≠ x)) l ++ m
```

---

## Part 2 · `dce_not_idempotent`

Statement: there are a program `p` and an output list `L` for which `dce (dce p L) L` is not `dce p L`: the
second pass finds more to delete. (A function `f` is *idempotent* when `f (f x) = f x`.) One
remedy is to repeat the pass until nothing changes. Another is a stronger liveness that adds `fv a` only when
`x` is live after `x := a`, so that dead assignments keep nothing alive and one pass is enough.

**R17 · `refine ⟨a, b, ?_⟩`** changes the **goal**: an `∃` over two variables is replaced by the statement about
the two values you give. Placeholders: `{α β : Type} (Q : α → β → Prop) (a : α) (b : β)`.

| Before | After |
|---|---|
| `⊢ ∃ x y, Q x y` | `⊢ Q a b` |

**R18 · `decide`** **closes** a true statement without variables: Lean computes both sides and compares them.
Comparing needs a `DecidableEq` instance, which is why `AExp` (and the toy `Box`) say `deriving DecidableEq`.
If the statement is false, `decide` says so, which makes it a quick way to test a candidate.

| Before | After |
|---|---|
| `⊢ peel Box.dot.box ≠ Box.dot.box` | no goal |

**W5: twice is not once.** `peel` removes only the outermost box. R17 with one value, a box in a box, then R18:

```lean-goal
⊢ ∃ b, peel (peel b) ≠ peel b
⊢ peel (peel Box.dot.box.box) ≠ peel Box.dot.box.box
```

---

## Traps

- **Induction on `dce_sound` itself.** The kept case works. In the dropped case `apply ih` fails with
  ``Tactic `apply` failed: could not unify the conclusion of `ih` ``: the IH is about
  `exec (dce p L) ?s y = exec p ?s y`, one state for both runs, but the goal is
  `exec (dce p L) s y = exec ((x, a) :: p) s y`, where only the right run changes its state. There is a way out
  (rewrite with the IH, then prove M047's `live_sound` as a second lemma), but it costs a second induction.
- **A hypothesis that is too weak or too strong.** If the two states agree only on `L`, the lemma is false:
  take the program `x0 := x1` and `L = [0]`. If they must agree on every variable, the dropped case leaves
  `s1 z = update s2 x (aeval s2 a) z` for every `z`, which fails at `z = x` in general.
- **No `generalizing s1 s2`.** The IH is then about the original `s1` and `s2`, and `apply ih` fails with the
  same error in both cases.
- `simp only [dce]` alone stops at `if x ∈ live p L then … else …`. Add `if_pos hx` or `if_neg hx`, or use
  `split`, which makes the two goals by itself with an unnamed hypothesis.
- `simp only [update]` alone stops at `if True then … else …` for the updated variable (R11), and at
  `if z = x then … else …` for another one (R12).
- `simp [live, hz]` without `hzx` leaves `¬z = x ∨ z ∈ fv a`. `simp [hz, hzx]` without `live` says
  `` `simp` made no progress ``.
- Your lemma goes above `dce_sound` and outside the spec regions.
- `decide` on the whole `∃` says `failed to synthesize Decidable …`: Lean cannot search all programs. Give the
  program and the list first (R17).
- A candidate that does not work gives ``Tactic `decide` proved that the proposition … is false``. That is about
  your candidate, not about the theorem. `[(2, .num 7)]` with `[0]` fails this way: its dead assignment reads
  nothing, so the first pass already finds everything.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| special case of a two-state lemma | `exact gen a a (hr a)`, with `fun _ _ => rfl` for "`s` agrees with `s`" | R1 |
| induction, IH for all pairs of states | `induction p generalizing s1 s2 with \| nil => … \| cons xa p ih => …` | R2 |
| `nil` case | `exact h` | R3 |
| split the assignment | `obtain ⟨x, a⟩ := xa` | R4 |
| is `x` live after `x := a`? is `z` the assigned variable? | `by_cases hx : x ∈ live p L`, `by_cases hzx : z = x` | R5 |
| `dce` keeps / drops the assignment | `simp only [dce, if_pos hx]` / `simp only [dce, if_neg hx]` | R6, R7 |
| use the IH on the changed states | `apply ih` | R8 |
| open the bounded `∀` | `intro z hz` | R9 |
| replace `x` by `z` | `subst hzx` | R10 |
| `update s z v z` → `v` | `simp only [update, if_pos]` | R11 |
| `update s x v z` → `s z` | `simp only [update, if_neg hzx]` | R12 |
| `z ≠ x` from `hz : z ∈ l`, `hx : ¬x ∈ l` | `fun e => hx (e ▸ hz)` | R13 |
| `z ∈ live ((x, a) :: p) L` | `simp [live, hz, hzx]` | R14, R15 |
| a premise about `fv a` from a fact about `live` | `fun w hw => h w (by simp [live, hw])` | R16 |
| give a concrete program and list | `refine ⟨p, L, ?_⟩` | R17 |
| check a concrete statement | `decide` | R18 |
| see the state | infoview | |
