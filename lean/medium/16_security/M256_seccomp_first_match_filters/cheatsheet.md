# M256 · Seccomp filters: when rule order matters: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): inductive types and structures, pattern-matching
definitions, `induction` on a list, `intro`, `exact`, `rw`, `simp`, `rfl`, `decide`. **New here:**
seccomp-style sandbox policies as first-match rule lists. Technically: induction on an inductive
*proposition* (`List.Perm`, four constructors) with a hypothesis that rides along into every IH,
case splits on a `Bool` term while keeping the equation, a membership-bounded predicate carried from
one list to another, and a concrete counterexample checked by `decide`. Core Lean only, no Mathlib.

The objects, all frozen in the spec. They model a named subset of Linux seccomp-BPF: a filter
returns one of two actions; BPF bytecode, syscall arguments, and the errno/trace/log actions are
left out.

- `Action`: `allow` or `kill`.
- `Rule α`: `hit : α → Bool` says whether the rule fires on syscall `x : α` (in the exercise `α`
  stays general, or `Nat` for syscall numbers), and `act : Action` is what it then decides.
- `firstMatch dflt rules x`: the `act` of the first rule in `rules` whose `hit x` is true; if none
  fires, the default `dflt`. Within one filter, earlier rules win.
- `ConflictFree rules`: any two rules of the list that fire on the same `x` have the same `act`.
- `l.Perm l'` (core's `List.Perm`): `l'` is a reordering of `l`. It is an inductive proposition,
  built by `nil` (`[] ~ []`), `cons` (add the same head to two reorderings), `swap`
  (`y :: x :: l ~ x :: y :: l`) and `trans` (chain two reorderings).
- `Filter α`: a default action `dflt` and a rule list `rules`; `f.eval x := firstMatch f.dflt f.rules x`.
- `Action.meet a b`: `kill` if either is `kill`. It matches on its FIRST argument:
  `allow.meet b = b`, `kill.meet _ = kill`.
- `stack fs x`: the decision of filters `fs` installed on top of each other: `allow` for no filter,
  otherwise the `meet` of all their decisions (Linux: the most restrictive return value wins).

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`/`exact`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed.
- `P`, `Q` and `G` are "the rest of your goal". The step changes only the part shown.
- Entries use the guide's toy objects, **not** the exercise's: verdicts `Verdict` (`pass`, `drop`)
  with `a.worst b` (`drop` if either is); table entries `Entry` with `test : Nat → Bool` and
  `out : Verdict`; `SameOut l` (every two entries of `l` give the same verdict); `countHits n l`
  (how many entries of `l` fire on `n`, a recursive function with an `if`); and `total l` (the sum
  of a `List Nat`). They play the roles of `Action`, `Action.meet`, `Rule` (`hit`, `act`),
  `ConflictFree`, and the recursive `firstMatch` and `stack`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `{ hit := fun n => n == 59, act := Action.kill }` | the rule you wrote as `⟨fun n => n == 59, .kill⟩` (R2) |
| `n == 59` | a `Bool` test (`true`/`false`), which `decide` and `if` can compute |
| `rules.Perm rules'` | `List.Perm rules rules'`: `rules'` reorders `rules` |
| `if r.hit x = true then r.act else …` | `if r.hit x then …`: Lean shows a `Bool` condition as `… = true` |
| `ih : ConflictFree l₁ → firstMatch dflt l₁ x = …` | the IH for the shorter permutation: it has the premise `ConflictFree l₁` (R8) |
| `case nil`, `case cons`, `case swap`, `case trans` | the goals after `induction hp`, one per constructor of `List.Perm` |
| `case swap.true.false` | after `cases ha : a.hit x <;> cases hb : b.hit x`: the goal with `a.hit x = true`, `b.hit x = false` |
| `l₁✝` | a name Lean made up and you cannot type; the proofs never need to type it, but `@cons r l₁ l₂ hp ih` names it if you want readable goals (R8) |
| `rules rules' : List (Rule α)` after `induction hp` | the old names stay in the context but no goal mentions them any more |
| `∀ (r : Rule α), r ∈ l₁ → r ∈ l₂` | `∀ r ∈ l₁, r ∈ l₂`: every member of `l₁` is a member of `l₂` |
| `(f.eval x).meet (stack l x)` | `Action.meet (Filter.eval f x) (stack l x)`: one step of `stack` unfolded |
| `Action.allow.meet b` | `Action.meet .allow b`, which computes to `b` |

---

## Part 1 · `order_matters`

Statement: it is **not** true that every reordering of every list of `Rule Nat`s gives the same
`firstMatch .allow` decision on every syscall number. You prove a `¬ ∀` by producing one
counterexample: a rule that kills syscall 59 (`execve` on x86-64) and a rule that allows
everything decide 59 differently depending on which comes first.

**R1 · `intro h`** on a goal `¬A` changes the **goal and the context**. `¬A` is `A → False`, so the
`∀` statement becomes a hypothesis and the goal is `False`. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬A` | `h : A ⊢ False` |

**R2 · `have hx := h ⟨f, v⟩ n`** changes the **context**: it adds `h` instantiated at the given
arguments. `⟨f, v⟩` builds a structure from its fields in declaration order; the infoview prints it
as `{ test := …, out := … }`. A list of structures is written `[⟨…⟩, ⟨…⟩]`. Placeholders:
`(P : Entry → Nat → Prop)`.

| Before | After |
|---|---|
| `h : ∀ (e : Entry) (n : Nat), P e n ⊢ Q` | `hx : P { test := fun n => n == 3, out := Verdict.drop } 3 ⊢ Q` |

**R3 · `List.Perm.swap x y l : (y :: x :: l).Perm (x :: y :: l)`** **closes** a goal that swaps the
first two elements. The SECOND argument `y` comes first on the left. Write `List.Perm.swap _ _ []`
and Lean reads `x` and `y` off the two lists. Placeholders: `(a b : Entry)`.

| Before | After |
|---|---|
| `⊢ [b, a].Perm [a, b]` | ∅ |

**R4 · `revert hx`** changes the **goal and the context**: the hypothesis moves back in front of the
goal. `decide` ignores hypotheses, but once the instance is part of the goal, `A → False` is a closed
statement about concrete rules, and `decide` evaluates both `firstMatch` calls (W4). This is one
route: anything that computes `hx` down to `Action.kill = Action.allow` closes the goal too, for
example `simp [firstMatch] at hx`. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `hx : A ⊢ False` | `⊢ A → False` |

---

## Part 2 · `perm_of_conflict_free`

Statement: if `hc : ConflictFree rules` and `hp : rules.Perm rules'`, then
`firstMatch dflt rules x = firstMatch dflt rules' x`. Without conflicts, the first rule that fires
and any later rule that fires agree, so the order is irrelevant. The proof is an induction on `hp`.

### Carrying `ConflictFree` to another list

**R5 · `intro e₁ h₁ e₂ h₂`** on `SameOut l` changes the **goal and the context**. `∀ e₁ ∈ l, …` is
`∀ e₁, e₁ ∈ l → …`, and `intro` looks through the name `SameOut`. In the exercise `ConflictFree`
has three more binders (`x` and the two hits). You only need names for the four you use:
`intro r₁ h₁ r₂ h₂` leaves `∀ x, r₁.hit x = true → r₂.hit x = true → r₁.act = r₂.act` as the goal,
and `hc r₁ _ r₂ _` (membership proofs in the `_`s, the last three arguments left off) has exactly
that type, so `exact` closes it. Naming all seven also works; then pass all seven to `hc`.
Placeholders: `(l : List Entry)`.

| Before | After |
|---|---|
| `⊢ SameOut l` | `e₁ : Entry, h₁ : e₁ ∈ l, e₂ : Entry, h₂ : e₂ ∈ l ⊢ e₁.out = e₂.out` |

**R6 · `List.mem_cons_of_mem y : a ∈ l → a ∈ y :: l`** changes the **goal** when applied: a member of
the tail is a member of the list. As a term, `List.mem_cons_of_mem y h` (W2). Placeholders:
`(e e' : Entry) (l : List Entry)`.

| Before | After `apply List.mem_cons_of_mem` |
|---|---|
| `⊢ e' ∈ e :: l` | `⊢ e' ∈ l` |

**R7 · `List.Perm.mem_iff : l₁.Perm l₂ → (a ∈ l₁ ↔ a ∈ l₂)`** changes the **goal**: reordering keeps
the members. `hp.mem_iff.mpr h` turns `h : a ∈ l₂` into `a ∈ l₁` as a term. Placeholders:
`(e : Entry) (l₁ l₂ : List Entry)`.

| Before | After `rw [← hp.mem_iff]` |
|---|---|
| `hp : l₁.Perm l₂ ⊢ e ∈ l₂` | `⊢ e ∈ l₁` |

W2 chains R5 and R6: `SameOut (e :: l) → SameOut l`. Prove the more general `mono` of the
skeleton the same way, with a hypothesis `∀ r ∈ l₁, r ∈ l₂` in place of `List.mem_cons_of_mem`.

### Induction on the permutation

**R8 · `induction hp with`** on `hp : m.Perm m'` changes the **goal list**: one goal per constructor of
`List.Perm`. A hypothesis `h` that mentions the list is moved into each goal, so every IH gets `h`'s
statement as a premise. `cons` and `trans` have implicit list arguments; the `@` form names them
(optional: without it they print as `l₁✝`, and `| cons r hp ih`, `| trans h₁₂ h₂₃ ih₁ ih₂` work too).
Placeholders: `(m m' : List Entry) (G : List Entry → List Entry → Prop)`.

| Before | After |
|---|---|
| `h : SameOut m, hp : m.Perm m' ⊢ G m m'` | `h : SameOut [] ⊢ G [] []` |
| | `hp : l₁.Perm l₂, ih : SameOut l₁ → G l₁ l₂, h : SameOut (e :: l₁) ⊢ G (e :: l₁) (e :: l₂)` |
| | `h : SameOut (b :: a :: l) ⊢ G (b :: a :: l) (a :: b :: l)` |
| | `h₁₂ : l₁.Perm l₂, h₂₃ : l₂.Perm l₃, ih₁ : SameOut l₁ → G l₁ l₂, ih₂ : SameOut l₂ → G l₂ l₃, h : SameOut l₁ ⊢ G l₁ l₃` |

In the `swap` case the hypothesis is about `b :: a :: l`, the LEFT side (R3's order). The `nil` case
of the exercise is `firstMatch dflt [] x = firstMatch dflt [] x`: `rfl`.

**R9 · `simp only [f]`** changes the **goal**: `f` applied to a `::` is replaced by that arm of `f`.
Use it on the goal before anything else in `cons` and `swap`: until then `firstMatch dflt l₁ x` does
not occur in `firstMatch dflt (r :: l₁) x`. Placeholders: `(n : Nat) (e : Entry) (es : List Entry)`,
`f := countHits`.

| Before | After |
|---|---|
| `⊢ P (countHits n (e :: es))` | `⊢ P (if e.test n = true then countHits n es + 1 else countHits n es)` |

**R10 · `rw [ih h]`** changes the **goal**. `ih : p → x = y` is an equation with a premise;
`ih h : x = y` is a plain equation once `h : p` supplies the premise. The premise can be any term:
in `cons` and `trans` it is `mono` applied to a membership proof and to `hc`. With no premise
(`stack_comm`), plain `rw [ih]`. Placeholders: `(x y : Nat) (p : Prop)`.

| Before | After |
|---|---|
| `ih : p → x = y, h : p ⊢ P x` | `⊢ P y` |

### The swap case: both rules fire

**R11 · `cases hb : t`** on a `Bool` term changes the **goal list and the context**: one goal with
`t` replaced by `false`, one by `true`, each with the equation `hb`. The equation is what you need
later to feed `hc`. Placeholders: `(e : Entry) (n : Nat) (P : Bool → Prop)`.

| Before | After |
|---|---|
| `⊢ P (e.test n)` | `hb : e.test n = false ⊢ P false` |
| | `hb : e.test n = true ⊢ P true` |

Run it twice with `<;>` to get four goals (`cases ha : a.hit x <;> cases hb : b.hit x`).

**R12 · `simp`** on `if true = true …` and `if false = true …` changes the **goal**: each `if`
becomes its branch. Where both sides still differ it leaves the equation between the branches;
otherwise it closes the goal. In the exercise only `case swap.true.true` survives, as
`b.act = a.act`.

| Before | After |
|---|---|
| `⊢ (if true = true then u else w) = if false = true then w else v` | `⊢ u = v` |

**R13 · `by simp`** **closes** a membership in a list written with `::`. Use it inline for the
membership arguments of `hc`: `hc b (by simp) a (by simp) x hb ha`.

| Before | After |
|---|---|
| `⊢ b ∈ a :: b :: l` | ∅ |

---

## Part 3 · `stack_comm`

Statement: for any reordering `fs'` of the filters `fs`, `stack fs x = stack fs' x`. The same
induction as Part 2 (R8, then R9 and R10 in `cons` and `trans`), with no hypothesis riding along.
The `swap` case needs no conflict-freedom: `meet` itself does not care about order.

**R14 · `cases t`** on a term of a two-constructor type changes the **goal list**: every occurrence
of `t` in the goal is replaced by each constructor in turn. `t` need not be a variable
(`cases f.eval x`). Placeholders: `(e : Entry) (P : Verdict → Prop)`.

| Before | After |
|---|---|
| `⊢ P e.out` | `⊢ P Verdict.pass` |
| | `⊢ P Verdict.drop` |

After splitting both filters' decisions, every goal is `meet` on constructors, which computes, so
`rfl` closes it. W3 does the same with `Verdict.worst`.

### Worked combinations (W1–W4, on the toy objects)

**W1.** `total` does not depend on the order (R8; R9 → R10 in `cons`; `omega` in `swap`):

| Before | After `induction hp with …` |
|---|---|
| `hp : l.Perm l' ⊢ total l = total l'` | four goals, as in R8 |

**W2.** `SameOut (e :: l) → SameOut l`: R5, then `exact h e₁ (List.mem_cons_of_mem e h₁) e₂ …` (R6).

**W3.** `cases e₁.out <;> cases e₂.out <;> rfl` closes

```lean-goal
⊢ e₁.out.worst (e₂.out.worst Verdict.drop) = Verdict.drop
```

**W4.** `revert h; decide` on a false fact about concrete entries; `revert` turns

```lean-goal
⊢ False
```

into a closed implication that `decide` evaluates, function fields included.

## Traps

- **`decide` cannot use hypotheses.** Calling it with `hx` still in the context gives
  "Tactic `decide` proved that the proposition False is false". Move `hx` into the goal first (R4).
- **`decide` cannot do the whole theorem.** On the `¬ ∀ rules rules', …` statement it fails with
  "failed to synthesize Decidable": the `∀` ranges over all lists of rules. Pick the counterexample
  yourself.
- **Unfold before you split.** `cases ha : a.hit x` on the folded goal
  `firstMatch dflt (b :: a :: l) x = …` only adds `ha`: there is no `a.hit x` to replace yet. After
  `simp only [firstMatch]` the `if`s still say `a.hit x`, and `simp` makes no progress. The same in
  `stack_comm`: `cases f.eval x` before `simp only [stack]` leaves the goal unchanged and `rfl` fails
  ("not definitionally equal").
- **Unfold before you rewrite with the IH.** `rw [ih h]` on `firstMatch dflt (r :: l₁) x = …` fails
  with "Did not find an occurrence of the pattern": the tail call appears only after R9.
- **Keep the equations.** `cases a.hit x` without `ha :` still splits, but the true/true goal then has
  no `ha`, `hb`, and `hc` has nothing to be fed ("Unknown identifier `hb`").
- **Feed `hc` in the goal's order.** The goal is `b.act = a.act`, so the first rule is `b`.
  `hc a … b … x ha hb` has type `a.act = b.act` ("Type mismatch").
- **Feed each IH its premise.** `rw [ih]` in `cons` rewrites, but leaves `ConflictFree l₁` as an extra
  goal. Build it with `mono` inside the `rw` (R10).
- **Banned:** `grind` and `try?`. `induction hp <;> grind [firstMatch, ConflictFree]` closes
  `perm_of_conflict_free`, and so does `induction hp <;> simp [firstMatch, ConflictFree] at * <;> grind`:
  they split the `if`s and feed conflict-freedom for you, which is what this problem teaches.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove a `¬ ∀` | `intro h`, then find a counterexample | R1 |
| instantiate `h` at concrete structures | `have hx := h [⟨…, …⟩, …] … n` | R2 |
| a two-element swap | `List.Perm.swap _ _ []` | R3 |
| let `decide` see a hypothesis | `revert hx`, then `decide` | R4 |
| open a `∀ r ∈ l, …` predicate | `intro r₁ h₁ r₂ h₂` (more names optional) | R5 |
| member of the tail → member of the list | `List.mem_cons_of_mem _ h` | R6 |
| membership across a reordering | `hp.mem_iff.mpr h` | R7 |
| induction on a permutation | `induction hp with \| nil => … \| cons … \| swap … \| trans …` (`@` to name the lists) | R8 |
| one step of a recursive function | `simp only [f]` | R9 |
| use an IH with a premise | `rw [ih (…)]` | R10 |
| split on a `Bool`, keep the fact | `cases ha : t` | R11 |
| evaluate `if true = true …` | `simp` | R12 |
| a concrete membership | `(by simp)` | R13 |
| split on an `Action`-valued term | `cases t` | R14 |
| see the state | infoview | |
