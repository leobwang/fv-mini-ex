# E148 · Security labels and low-equivalence: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular your own `inductive` enumeration, `match` and `cases`
(E018), `↔` (E005), `rfl` (E001) and `<;>` (E016, E031). **New here:** the two-point security lattice
that every information-flow problem of the security topic uses (`Lbl`, `Lbl.join`, the labelling `Γ`, memories
`Mem`, low-equivalence `lowEq`), and proving that a relation is an `Equivalence`. No library lemmas beyond
`Eq.symm` and `Eq.trans`.

## How to read an entry

Each entry is one tactic or one term. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter. (In this
  problem `Γ` is also the name of the labelling; the context of a proof state is never called `Γ` in a cell.)
- `P` is "the rest of your goal" (`P : Lvl → Prop`). The step changes only the part inside `P (…)`,
  wherever it sits in a larger goal.
- "no goals" means the tactic closed the goal.
- The label entries use the guide's type `Lvl` (constructors `pub | priv`) and `Lvl.meet` (`priv` only when
  both arguments are `priv`), which, like `Lbl.join`, matches on its first argument only. In the exercise,
  `Lbl` plays the role of `Lvl` and `Lbl.join` the role of `Lvl.meet`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## The model in one paragraph: what the attacker can see

A program's variables are names (`String`). The labelling `Γ : String → Lbl` marks each one `low` (public:
the attacker can read it) or `high` (secret). A memory `s : Mem` is a function from names to integers.
`a.join b` is the label of a value computed from an `a`-labelled and a `b`-labelled value: it is `low` only if
both inputs are, because anything touched by a secret is secret. Two memories are **low-equivalent**,
`lowEq Γ s₁ s₂`, when they agree on every low variable; they may differ arbitrarily on high ones. So
`lowEq Γ s₁ s₂` says exactly: *an attacker who reads only low variables cannot tell `s₁` from `s₂`*. Later
problems state noninterference as "low-equivalent inputs give low-equivalent outputs"; for that to make sense,
"cannot tell apart" must be an equivalence relation, which is the second theorem here.

## Reading the goals

| You see | It means |
|---|---|
| `Lbl.low`, `.low` | the constructor `low` of `Lbl`; `.low` is the short form where a `Lbl` is expected. The infoview prints `Lbl.low` |
| `a.join b` | `Lbl.join a b`, the least upper bound of the two labels |
| `Lbl.low.join b` | `join` with a constructor as first argument: it computes to `b` (R2) |
| `Γ x` | the label of variable `x` |
| `Mem` | `String → Int`; `s x` is the value of variable `x` in memory `s` |
| `lowEq Γ s₁ s₂` | `∀ x, Γ x = Lbl.low → s₁ x = s₂ x`: `s₁` and `s₂` agree on low variables |
| `Equivalence r` | `r` is reflexive, symmetric and transitive: a structure with fields `refl`, `symm`, `trans` |
| `∀ {x y : Mem}, …` | a `∀` whose variables are implicit (braces); `intro x y` introduces them as usual (R5) |
| `case refl`, `case symm`, `case trans` | after `constructor` on `Equivalence r`: the goal for each field (R4) |
| `case low`, `case high` | after `cases a`: the goal with `a` replaced by that constructor (R1) |

---

## Part 1 · `join_eq_low`

Statement: `∀ a b : Lbl, a.join b = .low ↔ a = .low ∧ b = .low`. `Lbl.join` is defined by matching on its
first argument (`| .low, b => b | .high, _ => .high`), so with `a` a variable nothing computes. Split `a`
(R1); in each goal `join` computes (R2), and what remains are equations between constructors and `True`/`False`
connectives, which `simp` settles (R3). `simp [Lbl.join]` does R2 and R3 in one call.

**R1 · `cases a`** changes the **goal list and the context**: `a` leaves the context, and there is one goal per
constructor with `a` replaced by it. Placeholders: `(P : Lvl → Prop) (a : Lvl)`.

| Before | After |
|---|---|
| `a : Lvl ⊢ P a` | `⊢ P Lvl.pub`, `⊢ P Lvl.priv` |

**R2 · `simp only [Lvl.meet]`** changes the **goal**: `meet` applied to a constructor as its first argument
is replaced by that arm's value. The second argument may stay a variable, since the match never looks at it.
Placeholders: `(P : Lvl → Prop) (b : Lvl)`.

| Before | After |
|---|---|
| `⊢ P (Lvl.priv.meet b)` | `⊢ P b` |

**R3 · `simp`** **closes** a goal that becomes `p ↔ p` (or `True`) after these rewrites, all built in:
`c = c` becomes `True`; `c₁ = c₂` for two different constructors becomes `False`; `True ∧ q` becomes `q`;
`False ∧ q` becomes `False`; `True ∨ q` becomes `True`; `False ∨ q` becomes `q`. Placeholders: `(Q : Prop)`.

| Before | After |
|---|---|
| `⊢ Lvl.priv = Lvl.priv ∧ Q ↔ Q` | no goals |

**W1: `meet` is `pub` when either side is.** `cases a` (R1), then `simp only [Lvl.meet]` on both goals (R2;
on the `pub` goal it also turns `Lvl.pub = Lvl.pub` into `True`), then `simp` (R3):

```lean-goal
⊢ a.meet b = Lvl.pub ↔ a = Lvl.pub ∨ b = Lvl.pub
⊢ Lvl.pub.meet b = Lvl.pub ↔ Lvl.pub = Lvl.pub ∨ b = Lvl.pub
⊢ Lvl.priv.meet b = Lvl.pub ↔ Lvl.priv = Lvl.pub ∨ b = Lvl.pub
⊢ True ↔ True ∨ b = Lvl.pub
⊢ b = Lvl.pub ↔ Lvl.priv = Lvl.pub ∨ b = Lvl.pub
```

## Part 2 · `lowEq_equiv`

Statement: `∀ Γ, Equivalence (lowEq Γ)`. Split the structure into its three fields (R4). Each field is a `∀`
over memories, then (after the hypotheses) a `lowEq`, which is itself a `∀` over a variable `x` with a premise
`hx : Γ x = Lbl.low`. Introduce all of it (R5, R6). Each goal is then one equation between integers:
`s x = s x` (`rfl`), the flip of `h x hx` (R7, R8), or the chain of `h₁ x hx` and `h₂ x hx` (R7, R9).

**R4 · `constructor`** on `Equivalence r` changes the **goal list**: one goal per field of the structure,
labelled `case refl`, `case symm`, `case trans`. The term form is `⟨hrefl, hsymm, htrans⟩`. Placeholders:
`{α : Type} (r : α → α → Prop)`.

| Before | After |
|---|---|
| `⊢ Equivalence r` | `⊢ ∀ (x : α), r x x`, `⊢ ∀ {x y : α}, r x y → r y x`, `⊢ ∀ {x y z : α}, r x y → r y z → r x z` |

**R5 · `intro x y hxy`** on a `∀` with braces changes the **goal and the context**: implicit binders `{x y}`
are introduced exactly like explicit ones, then the premise. Placeholders: `{α : Type} (r : α → α → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ {x y : α}, r x y → r y x` | `x y : α, hxy : r x y ⊢ r y x` |

**R6 · `intro n`** on a defined predicate changes the **goal and the context**. The goal `Bounded f c` is a
name, not literally a `∀`, but `intro` unfolds the name to its body `∀ n, f n ≤ c` and introduces `n`. The same
happens with `lowEq Γ s₁ s₂`: `intro x hx` opens it. Placeholders: `(f : Nat → Int) (c : Int)` and
`def Bounded (f : Nat → Int) (c : Int) : Prop := ∀ n, f n ≤ c`.

| Before | After |
|---|---|
| `⊢ Bounded f c` | `n : Nat ⊢ f n ≤ c` |

**R7 · `have e := h x hx`** changes the **context**: `h x hx` applies the hypothesis
`h : ∀ x, S x → f x = g x` to the point `x` and to the proof `hx : S x` of its premise, giving `f x = g x`.
You can also write `h x hx` directly inside a term, as in `(h x hx).symm`. Placeholders:
`{β γ : Type} (S : β → Prop) (f g : β → γ) (x : β)`.

| Before | After |
|---|---|
| `⊢ P` | `e : f x = g x ⊢ P` |

**R8 · `exact e.symm`** **closes** the goal. `Eq.symm` turns `e : a = b` into `e.symm : b = a`.
Placeholders: `{γ : Type} (a b : γ)`.

| Before | After |
|---|---|
| `e : a = b ⊢ b = a` | no goals |

**R9 · `exact e₁.trans e₂`** **closes** the goal. `Eq.trans` chains `e₁ : a = b` and `e₂ : b = c` into
`e₁.trans e₂ : a = c`; the middle terms must match. Placeholders: `{γ : Type} (a b c : γ)`.

| Before | After |
|---|---|
| `e₁ : a = b, e₂ : b = c ⊢ a = c` | no goals |

**W2: same remainder mod 2 is an equivalence.** `constructor` (R4) gives the three goals below; then refl is
`intro a; rfl`, symm is `intro a b h; exact h.symm` (R5, R8), trans is `intro a b c h₁ h₂; exact h₁.trans h₂`
(R9). There is no inner `∀ x` here, so no R6/R7 step: in `lowEq` there is one more layer to open and to
instantiate.

```lean-goal
⊢ Equivalence fun a b => a % 2 = b % 2
⊢ ∀ (x : Nat), x % 2 = x % 2
⊢ ∀ {x y : Nat}, x % 2 = y % 2 → y % 2 = x % 2
⊢ ∀ {x y z : Nat}, x % 2 = y % 2 → y % 2 = z % 2 → x % 2 = z % 2
```

---

## Traps

- Split `a`, not `b`. `join` matches on its first argument, so after `cases b` the goal still contains
  `match a, Lbl.low with …` and `simp [Lbl.join]` stops there.
- `decide` on `a.join b = .low ↔ …` fails with "Expected type must not contain free variables": `a` and `b`
  are variables. `cases a <;> cases b <;> decide` works, since then every goal is concrete.
- `simp [lowEq]` on `Equivalence (lowEq Γ)` makes no progress: `Equivalence` is a structure. Split it with
  `constructor` first.
- In `case refl`, `intro s; rfl` fails with "No `[refl]` lemma registered for relation lowEq Γ". `rfl`
  works on `=`, so introduce `x` and `hx` first (R6) to reach `s x = s x`.
- In `case symm`, `h.symm` fails ("Invalid field `symm`"): `h : lowEq Γ s₁ s₂` is a `∀`, not an equation.
  Apply it to a point first: `(h x hx).symm` (R7, R8).
- `cases a; simp [Lbl.join]` runs `simp` on the **first** goal only. Use `<;>` or `all_goals`
  (TACTIC_STATES, "Structure").

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one goal per label | `cases a` | R1 |
| compute `join` on a constructor first argument | `simp only [Lbl.join]` | R2 |
| settle `c = c`, `low = high`, `True ∧ q` and close | `simp` | R3 |
| both at once, on every goal | `cases a <;> simp [Lbl.join]` | R1–R3 |
| split `Equivalence r` | `constructor`, or the term `⟨_, _, _⟩` | R4 |
| introduce `{x y}` and premises | `intro x y h` | R5 |
| open `lowEq Γ s₁ s₂` | `intro x hx` | R6 |
| use `h : lowEq Γ s₁ s₂` at a low `x` | `h x hx : s₁ x = s₂ x` | R7 |
| flip / chain equations | `e.symm` / `e₁.trans e₂` | R8, R9 |
| `s x = s x` | `rfl` | TACTIC_STATES |
| run a tactic on every goal | `t <;> u` | TACTIC_STATES |
| see the state | infoview | |
