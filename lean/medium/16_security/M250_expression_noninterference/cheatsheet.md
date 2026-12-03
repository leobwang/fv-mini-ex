# M250 · Noninterference for expressions and assignment: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): inductive types, pattern-matching definitions, `induction`,
`exact`, `rw`, `simp`, `rfl`. E148: the labels `Lbl` (`low`, `high`) and `Lbl.join`, memories
`Mem := String → Int`, low-equivalence `lowEq`, `intro` through a definition, and feeding a hypothesis
`h x hx`. **New here:** *noninterference*, the security property "secret inputs cannot change what the
attacker sees", for a small expression language and one assignment. Technically: structural induction where
a hypothesis rides along into every induction hypothesis as a premise, splitting `join` with an `↔` lemma
inside a hypothesis, and reasoning about one updated memory cell by cases. Core Lean only, no Mathlib.

The objects, all frozen in the spec:

- `Γ : String → Lbl` labels each variable `low` (public: the attacker sees it) or `high` (secret).
- `lowEq Γ s₁ s₂`: memories `s₁`, `s₂` agree on every `low` variable. The attacker cannot tell them apart.
- `Expr`: `lit n` (an integer), `var x`, `add a b`, `mul a b`, `lt a b` (1 if `a < b`, else 0).
  `e.eval s : Int` is its value in memory `s`. `e.label Γ : Lbl` is the join of the labels of the
  variables it reads (`low` for a literal): `low` exactly when every variable it reads is `low`.
- `upd s x v`: the memory `s` with variable `x` set to `v`, i.e. `fun y => if y = x then v else s y`.
  The assignment `x := e` runs as `upd s x (e.eval s)`.
- `join_eq_low` (given, proved): `a.join b = .low ↔ a = .low ∧ b = .low`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed. (In the exercise `Γ` is also the name of the labelling; in a cell
  it means "the hypotheses".)
- `P`, `Q` and `G` are "the rest of your goal". The step changes only the part shown.
- Entries use the guide's toy objects, **not** the exercise's: tags `Tag` (`pub`, `sec`) with
  `a.both b` (`pub` iff both are, lemma `Tag.both_eq_pub`); stores `Store := Nat → Nat`;
  `agree vis σ τ` (the stores agree on every cell that `vis : Nat → Tag` tags `pub`);
  `set σ j v` (cell `j` overwritten by `v`); terms `Tm` (`num n`, `rd i`, `max a b`, `sub a b`) with
  value `t.val σ` and tag `t.tag vis`. They play the roles of `Lbl`, `join`, `Mem`, `lowEq`, `upd`,
  `Expr`, `eval` and `label`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Lbl.low` | the label `.low` you write in the source |
| `(a.add b).eval s₁` | `Expr.eval (Expr.add a b) s₁`: the value of `a + b` in `s₁`. Lean prints `Expr.f x …` as `x.f …` when `x : Expr` is the first argument (*dot notation*) |
| `(a.label Γ).join (b.label Γ)` | `Lbl.join (Expr.label a Γ) (Expr.label b Γ)`: what `(a.add b).label Γ` computes to |
| `(Expr.var x).label Γ` | the label of the expression `var x`; it computes to `Γ x` |
| `iha : a.label Γ = Lbl.low → a.eval s₁ = a.eval s₂` | the induction hypothesis for `a`: it has the premise "`a` is low" (R4) |
| `case add`, `case mul`, `case lt` | the goals for those constructors after `induction` |
| `lowEq Γ s₁ s₂` | `∀ x, Γ x = Lbl.low → s₁ x = s₂ x` (`intro` opens it, R7) |
| `upd s₁ x (e.eval s₁) y` | the updated memory read at variable `y` |
| `if y = x then e.eval s₁ else s₁ y` | `upd` unfolded (R9, R10) |
| `case pos`, `case neg` | after `by_cases h : y = x`: the goal with `h : y = x`, and with `h : ¬y = x` |
| `¬y = x` | `y ≠ x` (`¬ A` is `A → False`) |
| `if a.eval s₁ < b.eval s₁ then 1 else 0` | the value of `lt a b` |

---

## Part 1 · `expr_ni`

Statement: for every labelling `Γ`, memories `s₁ s₂` and expression `e`: if `e.label Γ = .low` (`he`) and
`lowEq Γ s₁ s₂` (`hs`), then `e.eval s₁ = e.eval s₂`. A public expression cannot see the secret part of memory.

### Induction with a hypothesis that mentions `e`

**R4 · `induction e with`** changes the **goal list**: one goal per constructor. A hypothesis `h` that
mentions `e` is moved into each goal, so every induction hypothesis gets `h`'s statement as a premise.
Constructors with the same shape can share one alternative, `| max a b iha ihb | sub a b iha ihb => …`
(the IH names must agree). Placeholders: `(vis : Nat → Tag) (Q : Tm → Prop) (e : Tm)`.

| Before | After |
|---|---|
| `h : e.tag vis = Tag.pub ⊢ Q e` | `h : (Tm.num n).tag vis = Tag.pub ⊢ Q (Tm.num n)` |
| | `h : (Tm.rd i).tag vis = Tag.pub ⊢ Q (Tm.rd i)` |
| | `iha : a.tag vis = Tag.pub → Q a, ihb : b.tag vis = Tag.pub → Q b, h : (a.max b).tag vis = Tag.pub ⊢ Q (a.max b)` |
| | `iha : a.tag vis = Tag.pub → Q a, ihb : b.tag vis = Tag.pub → Q b, h : (a.sub b).tag vis = Tag.pub ⊢ Q (a.sub b)` |

The `lit` case needs nothing: both sides compute to `n`, so `rfl` (TACTIC_STATES) closes it.

### The variable case

**R5 · `exact hs i hi`** closes the **goal**. `hs : agree vis σ τ` unfolds to
`∀ i, vis i = Tag.pub → σ i = τ i`, so `hs i hi : σ i = τ i`. `exact` also computes: `(Tm.rd i).val σ`
is `σ i` and `(Tm.rd i).tag vis` is `vis i`, so nothing needs unfolding first. A proved theorem is used the
same way: its name, then its arguments in order (`expr_ni Γ s₁ s₂ e (hflow hy) hs` in Part 2).
Placeholders: `(vis : Nat → Tag) (σ τ : Store) (i : Nat)`.

| Before | After |
|---|---|
| `hs : agree vis σ τ, hi : (Tm.rd i).tag vis = Tag.pub ⊢ (Tm.rd i).val σ = (Tm.rd i).val τ` | ∅ |

### The binary cases: take `he` apart

**R1 · `simp only [f] at h`** changes the **context**: `f` applied to a constructor inside `h` is replaced by
that arm of `f`. The goal is untouched (without `at h`, the same call works on the goal). Placeholders:
`(vis : Nat → Tag) (a b : Tm)`, `f := Tm.tag`.

| Before | After |
|---|---|
| `h : (a.max b).tag vis = Tag.pub ⊢ Q` | `h : (a.tag vis).both (b.tag vis) = Tag.pub ⊢ Q` |

**R2 · `rw [Tag.both_eq_pub] at h`** changes the **context**: an `↔` lemma rewrites inside `h`, its left
side replaced by its right side. The lemma is `Tag.both_eq_pub (a b : Tag) : a.both b = .pub ↔ a = .pub ∧ b = .pub`;
in the exercise, `join_eq_low` plays this role. `rw` and `simp only` both accept it, and one
`simp only [f, lemma] at h` does R1 and R2 together. Placeholders: `(a b : Tag)`.

| Before | After |
|---|---|
| `h : a.both b = Tag.pub ⊢ Q` | `h : a = Tag.pub ∧ b = Tag.pub ⊢ Q` |

**R3 · `obtain ⟨ha, hb⟩ := h`** changes the **context**: `h : A ∧ B` is replaced by its two halves.
Placeholders: `(A B Q : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ Q` | `ha : A, hb : B ⊢ Q` |

### The binary cases: the goal

Compute `eval` on the constructor first, with `simp only [Expr.eval]` (TACTIC_STATES: `simp [d₁]`): the
goal becomes e.g. `a.eval s₁ + b.eval s₁ = a.eval s₂ + b.eval s₂`. W1 in the guide shows the same chain on
`sub`.

**R6 · `simp only [iha ha, ihb hb]`** changes the **goal** and here closes it. `iha : p → x₁ = x₂` is an
equation with a premise; `iha ha : x₁ = x₂` is a plain equation, once `ha : p` supplies the premise. After both
rewrites the sides are identical and `simp only` finishes. It rewrites inside `if … then 1 else 0` too. Placeholders:
`(F : Nat → Nat → Nat) (x₁ x₂ y₁ y₂ : Nat) (p q : Prop)`.

| Before | After |
|---|---|
| `iha : p → x₁ = x₂, ihb : q → y₁ = y₂, ha : p, hb : q ⊢ F x₁ y₁ = F x₂ y₂` | ∅ |

---

## Part 2 · `assign_ni`

Statement: if `hflow : Γ x = .low → e.label Γ = .low` (a low variable only receives a low expression) and
`hs : lowEq Γ s₁ s₂`, then the memories after `x := e` are still low-equivalent:
`lowEq Γ (upd s₁ x (e.eval s₁)) (upd s₂ x (e.eval s₂))`. No induction: one variable `y` at a time, and
`expr_ni` does the work for the assigned variable.

**R7 · `intro i hi`** on `agree vis σ τ` changes the **goal and the context**: `intro` looks through the
name `agree` to its `∀ i, vis i = Tag.pub → …`. Placeholders: `(vis : Nat → Tag) (σ τ : Store)`.

| Before | After |
|---|---|
| `⊢ agree vis σ τ` | `i : Nat, hi : vis i = Tag.pub ⊢ σ i = τ i` |

**R8 · `by_cases h : i = j`** changes the **goal list**: the same goal twice, once with `h : i = j`
(`case pos`) and once with `h : ¬i = j` (`case neg`). Placeholders: `(i j : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : i = j ⊢ G` |
| | `h : ¬i = j ⊢ G` |

**R9 · `simp only [set, if_pos h]`** changes the **goal**: `simp only [set]` unfolds `set σ j v i` to
`if i = j then v else σ i`, and `if_pos h` (`h : c` gives `(if c then t else e) = t`) picks the `then`
branch. Placeholders: `(σ : Store) (i j v : Nat) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `h : i = j ⊢ P (set σ j v i)` | `⊢ P v` |

**R10 · `simp only [set, if_neg h]`** changes the **goal**: the same with `h : ¬c`, which picks the `else`
branch. Placeholders as in R9.

| Before | After |
|---|---|
| `h : ¬i = j ⊢ P (set σ j v i)` | `⊢ P (σ i)` |

**R11 · `rw [h] at hi`** changes the **context**: with `h : i = j`, every `i` in `hi` becomes `j`. In the
exercise this turns `hy : Γ y = Lbl.low` into `Γ x = Lbl.low`, the premise `hflow` wants.
Placeholders: `(vis : Nat → Tag) (i j : Nat)`.

| Before | After |
|---|---|
| `hi : vis i = Tag.pub ⊢ Q` | `hi : vis j = Tag.pub ⊢ Q` |

W2 in the guide chains R7, R8, R9/R10 and R5 for writing the same value into a cell:

| Before | After `intro i hi` |
|---|---|
| `hs : agree vis σ τ ⊢ agree vis (set σ j v) (set τ j v)` | `i : Nat, hi : vis i = Tag.pub ⊢ set σ j v i = set τ j v i` |

## Traps

- **Take `he` apart before using it.** `obtain ⟨ha, hb⟩ := he` on the raw `he : (a.add b).label Γ = Lbl.low`
  fails with "Dependent elimination failed": `he` is not yet an `∧`. Compute `label` and apply
  `join_eq_low` first (R1, R2).
- **Compute `eval` before rewriting with the IHs.** `simp only [iha ha, ihb hb]` on
  `(a.add b).eval s₁ = …` makes no progress: `a.eval s₁` does not occur until `Expr.eval` is unfolded.
- **Feed each IH its premise.** `simp only [iha, ihb]` makes no progress: `simp only` cannot prove the premise
  `a.label Γ = Lbl.low` itself. `rw [iha]` does rewrite, but leaves that premise as an extra goal to close
  with `exact ha`. `iha ha` supplies it at once (R6); `rw [iha ha, ihb hb]` works as well.
- **`hy` is about `y`, `hflow` wants `x`.** In the `y = x` case, rewrite `hy` with `h` (R11) or
  `subst h`, before feeding `hflow`.
- **Banned:** `grind`, `try?` and `simp_all`. `induction e <;> grind [Expr.eval, Expr.label, join_eq_low, lowEq]`
  closes `expr_ni`, and `induction e <;> simp_all [Expr.eval, Expr.label, join_eq_low, lowEq]` does too:
  both split the join and feed each IH its premise for you, which is the technique this problem teaches.
  `grind [expr_ni, upd, lowEq]` closes `assign_ni`. (With Mathlib imported, `try?` finds such a `grind` call.)
- `decide` cannot help: memories are functions `String → Int`, and `lowEq` quantifies over all strings.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one goal per constructor, IHs with `he` as premise | `induction e with \| lit n => … \| var x => … \| add a b iha ihb \| mul a b iha ihb \| lt a b iha ihb => …` | R4 |
| close the `lit` case | `rfl` | TACTIC_STATES |
| close the `var` case | `exact hs x he` | R5 |
| compute `label` and split the join in `he` | `simp only [Expr.label, join_eq_low] at he` | R1, R2 |
| the two halves of `he` | `obtain ⟨ha, hb⟩ := he` | R3 |
| compute `eval` in the goal | `simp only [Expr.eval]` | TACTIC_STATES |
| use the IHs | `simp only [iha ha, ihb hb]` | R6 |
| open `lowEq` in the goal | `intro y hy` | R7 |
| is `y` the assigned variable? | `by_cases h : y = x` | R8 |
| `upd` at the assigned variable | `simp only [upd, if_pos h]` | R9 |
| `upd` at another variable | `simp only [upd, if_neg h]` | R10 |
| move `hy` from `y` to `x` | `rw [h] at hy` | R11 |
| use `expr_ni` | `exact expr_ni …`: its arguments in order, the label premise built from `hflow` | R5 |
| see the state | infoview | |
