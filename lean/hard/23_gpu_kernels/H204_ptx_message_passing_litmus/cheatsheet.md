# H204 · PTX message passing: release/acquire at GPU scope: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (E001–E033): structures, `inductive`, `∧`/`∨`/`∀`/`→`, `intro`, `exact`,
`refine`, `simp`. **New here:** a weak memory model as an operational semantics: a state machine whose
memory is a list of timestamped messages and whose threads carry **views**; an inductive step relation
(`Step c s s'`, one constructor per instruction); runs as `Relation.ReflTransGen` (Mathlib's "zero or
more steps"); an **inductive invariant** you write yourself; and an explicit bad execution as a
witness. Tools: `l[t]?` (list lookup that returns an `Option`), structure updates `{ s with … }`,
`cases`/`rcases`/`obtain` on hypotheses, and induction on a run.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`, `exact` or `rcases`. It says what changes
(**goal**, **context**, or **goal list**), lists the placeholders with their types, then shows the
proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal" (`P : α → Prop`, or `P : Prop` for a goal the step does not touch).
  The step changes only the part inside `P (…)`.
- Placeholders are written as Lean binders. `{α : Type}` is any type (`Msg` here), `(l : List α)` any
  list, `(b : Bool)` any Boolean (`c.sync` here).
- The guide's stand-in machine is a counter `Ctr` (`x : ℕ`, `done : Bool`) whose step relation `CStep`
  adds 2 or stops. It has the shape of `Step`: one constructor per kind of step, each with a side
  condition, the target written as `{ s with … }`.
- Two goals after one step are written `⊢ G₁` \| `⊢ G₂`, worked on in that order. "no goals" means the
  step closed the goal.
- Names such as `b✝` are inaccessible: Lean made them up and you cannot type them. Name them in the
  `with | tail _ hstep ih` pattern when you need them.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Loc.data`, `Loc.flag` | the two memory locations `[data]`, `[flag]` |
| `View` (`Loc → ℕ`), `v Loc.data` | a thread's view; `v Loc.data` is the oldest timestamp it may still read at `data` |
| `Function.update v Loc.data t` | the view `v` with its `data` entry replaced by `t` |
| `join a b` | the view `fun l => max (a l) (b l)`: entrywise maximum |
| `{ loc := Loc.flag, val := 1, view := w }` | a message: a store of 1 to flag, carrying the writer's view `w` |
| `s.msgs[t]?` | `some m` if the message list has an entry `m` at index (timestamp) `t`, else `none` |
| `l₁ ++ l₂`, `[a]` | list append; the one-element list. A store makes `msgs ++ [m]`, so `m` gets timestamp `msgs.length` |
| `{ s with v1 := e, pc1 := 1 }` | the state `s` with those fields replaced; Lean prints it with every field, `{ msgs := s.msgs, pc0 := s.pc0, pc1 := 1, … }` |
| `{ msgs := …, … }.pc1` | a field of that new state, not yet reduced; `dsimp only` (R7) reduces it to the field's value |
| `c.sync = true` | the Bool `Cfg.sync c` is `true`: the flag store is a release, the flag load an acquire, and their scope covers both threads |
| `if c.sync = true then a else b` | T1's view after the flag load: `a` (with T0's released view joined in) under sync, else `b` |
| `Relation.ReflTransGen (Step c) init s` | `s` is reachable: a run of zero or more `Step c` from `init` |
| `case refl`, `case tail` | induction on a run: the empty run, and a shorter run plus one last step |
| `case stData`, `case ldFlag` … | `cases` on a step: one goal per instruction (constructor of `Step`) |
| `case inl`, `case inr` | the left and right side of an `∨` after `rcases` |
| `a✝`, `b✝` | inaccessible names Lean invented (see How to read) |

---

## Part 1 · `msg_snoc` (milestone)

Statement: a message read from `l ++ [a]` at timestamp `t` is a message of `l` at `t`, or it is `a`
and `t = l.length`. This is the one list fact behind both stores: a store appends exactly one message
at the end. The proof turns the lookup into nested `if`s and splits them.

**R1 · `rw [List.getElem?_append] at h`** changes the **context**. The lemma is
`(l₁ ++ l₂)[i]? = if i < l₁.length then l₁[i]? else l₂[i - l₁.length]?`. Placeholders:
`{α : Type} (l₁ l₂ : List α) (i : ℕ) (x : α)`.

| Before | After |
|---|---|
| `h : (l₁ ++ l₂)[i]? = some x ⊢ P` | `h : (if i < l₁.length then l₁[i]? else l₂[i - l₁.length]?) = some x ⊢ P` |

**R2 · `split_ifs at h with hc`** changes the **goal list**: one goal per branch of the `if` inside `h`.
In the first, `hc : c` and `h` holds the `then` branch; in the second, `hc : ¬c` and the `else` branch.
If a branch turns `h` into `none = some x`, which is false, `split_ifs` closes that goal by itself:
in Part 1 the second `split_ifs` leaves only one goal. Placeholders:
`{α : Type} (c : Prop) [Decidable c] (a b : Option α) (x : α)`.

| Before | After |
|---|---|
| `h : (if c then a else b) = some x ⊢ P` | `hc : c, h : a = some x ⊢ P` \| `hc : ¬c, h : b = some x ⊢ P` |

**R3 · `exact Or.inl h`** (or `Or.inr h`) closes a **goal** `A ∨ B` with a proof of `A` (or of `B`).
For `B = C ∧ D` write `Or.inr ⟨hc, hd⟩`, each part a proof (`by omega`, `rfl`). Placeholders:
`(A B : Prop)`.

| Before | After |
|---|---|
| `ha : A ⊢ A ∨ B` | no goals |

**R4 · `rw [List.getElem?_singleton] at h`** changes the **context**. The lemma is
`[a][i]? = if i = 0 then some a else none`. Placeholders: `{α : Type} (a x : α) (i : ℕ)`. In Part 1
`i` is `t - l.length`, so the `if` asks `t - l.length = 0`.

| Before | After |
|---|---|
| `h : [a][i]? = some x ⊢ P` | `h : (if i = 0 then some a else none) = some x ⊢ P` |

**R5 · `cases h`** on an equation `some a = x` changes the **goal and the context**: Lean replaces the
variable side by the other side everywhere. On `some a = some m` it strips `some` and identifies
`a` and `m` (one of the two variables disappears; in Part 1 the following `rfl` works either way). On
`none = some m` there is no way the two sides can be equal, and `cases h` closes the goal (R8 shows
it). Placeholders: `{α : Type} (a : α) (x : Option α)`.

| Before | After |
|---|---|
| `h : some a = x ⊢ P x` | `⊢ P (some a)` |

**R6 · `omega`** closes a **goal** that follows from the hypotheses by linear arithmetic over ℕ or ℤ. It
reads negations such as `¬t < n` and truncated subtraction `t - n` (which is 0 when `t ≤ n`). In Part 1
it turns `hlt : ¬t < l.length` and `h0 : t - l.length = 0` into `t = l.length`.

| Before | After |
|---|---|
| `h1 : ¬t < n, h2 : t - n = 0 ⊢ t = n` | no goals |

---

## Part 2 · `Inv` (milestone: your invariant)

`Inv c s : Prop` is yours to write. It must (1) hold at `init`, (2) survive every `Step c`, and (3) give
r2 = 1 under sync when T1 is done with r1 = 1. A property of reachable states alone, such as the
outcome (3) itself, is not enough for (2): the proof of one step needs facts about the state before
it. The SKELETON lists six conjunct roles. To see why each is needed, here is memory after T0 has run
both stores (views written as (data, flag)):

| timestamp t | loc | val | view the message carries | written by |
|---|---|---|---|---|
| 0 | data | 0 | (0, 0) | launch |
| 1 | flag | 0 | (0, 0) | launch |
| 2 | data | 1 | (2, 0) | T0 line 1 (T0's view after it) |
| 3 | flag | 1 | (2, 3) | T0 line 2 (T0's view after it) |

T1's flag load may read t = 1 or t = 3. If it reads t = 3 (r1 = 1) under sync, its view becomes
`join (… flag ↦ 3) (2, 3)`, so its data view is 2, and the data load may then read only t = 2, value 1.
Without sync the data view stays 0 and the data load may read t = 0, value 0: that is mp_weak. The
invariant records the facts this story uses, for every state along the way, not just the final one.
Which guard each fact needs (which pc, which register value, `c.sync`) and which bound it states is
the part you find; a missing guard shows up as a case of inv_step you cannot close.

A conjunct that quantifies over messages needs its binder types written (`∀ (m : Msg), …`). Without
them Lean cannot elaborate `m.loc` ("Invalid field notation: Type of m is not known").

---

## Part 3 · `inv_init` (milestone)

Statement: `Inv c init`. Unfold, split, and check each conjunct on the launch state: two messages,
pcs 0, views 0.

**R7 · `dsimp only [d]`** changes the **goal**: it unfolds the definition `d` and reduces field accesses
of structure literals, `{ x := e, … }.x` to `e`. A step's target `{ s with x := e }` is printed with
every field, and its fields stay unreduced until this step. `dsimp only [Inv]` at the start of
Part 3 and of each case of Part 4 is optional (`refine` and `exact` see through `Inv` and the
projections), but it makes the goals readable. It does not evaluate the pc equations that
appear: in the ldFlag case, conjuncts e and f read `1 = 1 → …` and `1 = 2 → …`, so the goal is still a
six-part conjunction and `refine ⟨…, ?_, ?_⟩` matches it. Placeholders: `(s : Ctr)` and `def EvenX (s : Ctr) : Prop := s.x % 2 = 0`.

| Before | After |
|---|---|
| `⊢ EvenX { x := s.x + 2, done := s.done }` | `⊢ (s.x + 2) % 2 = 0` |

**R8 · `rw [List.getElem?_eq_none hi] at h`** changes the **context**. The lemma is
`l.length ≤ i → l[i]? = none`. Pass the bound as a proof (`(by simp [init]; omega)`). Then `cases h`
(R5) closes the goal, since `none = some x` cannot hold. Placeholders: `{α : Type} (l : List α) (i : ℕ)`.

| Before | After `rw` | After `cases h` |
|---|---|---|
| `hi : l.length ≤ i, h : l[i]? = some x ⊢ P` | `h : none = some x ⊢ P` | no goals |

**R9 · `rcases t with _ | _ | t`** changes the **goal list**: it splits a natural number into 0, 1 and
`t + 2` (written `t + 1 + 1`). After it, `simp [init] at hm` evaluates the lookup
`init.msgs[t]?` in each case: the third case becomes `none = some m` and closes. Placeholders:
`(P : ℕ → Prop) (t : ℕ)`.

| Before | After |
|---|---|
| `t : ℕ ⊢ P t` | `⊢ P 0` \| `⊢ P (0 + 1)` \| `t : ℕ ⊢ P (t + 1 + 1)` |

**R10 · `subst h`** changes the **context and the goal**: for `h : e = x` with `x` a variable, it
replaces `x` by `e` everywhere and removes `h`. In Part 3, `hm : { loc := Loc.data, … } = m` turns
`hloc : m.loc = Loc.flag` into a fact about the literal. Placeholders: `(x : Ctr)`.

| Before | After |
|---|---|
| `h : { x := 1, done := true } = x ⊢ P x` | `⊢ P { x := 1, done := true }` |

**R11 · `simp at h`** with a false `h` closes the **goal**: `simp` evaluates `h` to `False` (two
different constructors such as `Loc.data = Loc.flag`, or two different numerals such as `0 = 1`), and
a false hypothesis proves anything.

| Before | After |
|---|---|
| `h : { x := 1, done := true }.done = false ⊢ P` | no goals |

---

## Part 4 · `inv_step` (milestone)

Statement: `Inv c s → Step c s s' → Inv c s'`. Take `hs` apart, split on which instruction ran, and
rebuild `Inv` for the new state. Two loads leave memory and T0 alone, so most conjuncts pass through
unchanged; two stores leave T1 alone.

**R12 · `obtain ⟨h1, h2, -⟩ := h`** changes the **context**: a hypothesis `A ∧ B ∧ C` becomes its parts
(`-` drops one). It sees through your definition `Inv`, so `obtain ⟨hlen, hdata, …⟩ := hs` works without
unfolding. Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ∧ C ⊢ P` | `h1 : A, h2 : B ⊢ P` |

**R13 · `cases h with | add2 hd => ?_ | stop => ?_`** changes the **goal list**: one goal per
constructor of the step relation. The source `s` stays; the target `s'` is replaced by that
constructor's state, and the names after the constructor bind its other arguments in order. For
`Step` these are `| stData hpc | stFlag hpc | ldFlag t m hpc hm hloc hv | ldData t m hpc hm hloc hv`.
Placeholders: `(s s' : Ctr) (h : CStep s s')`.

| Before | After |
|---|---|
| `h : CStep s s' ⊢ P s'` | `hd : s.done = false ⊢ P { x := s.x + 2, done := s.done }` \| `⊢ P { x := s.x, done := true }` |

After `dsimp only [Inv]` (R7), give the conjuncts that did not change by name and `?_` for the rest:
`refine ⟨hlen, hdata, hflag, hv0, ?_, ?_⟩` in a load case. Of those two `?_`, one is the T1
conjunct about the new pc (R15–R17); the other's pc premise is false at the new pc (ldFlag sets
`pc1 := 1`, ldData `pc1 := 2`), so `simp` closes it.

**R14 · `rcases h with h | ⟨rfl, rfl⟩`** changes the **goal list**: one goal per side of `∨`. On the
right, each `rfl` uses an equation to substitute a variable away (as R10). A variable is replaced only when the
other side is not one. In the example both sides are variables, and Lean replaces the right-hand ones
(`n`, `a`): the table shows `P t x`, not `P n a`. On `msg_snoc hm` (Part 1) the right-hand sides
`s.msgs.length` and the literal message are not variables, so `t` and `m` are the ones replaced: the
left goal is "an old message", the right one "the new message", with `t` replaced by `s.msgs.length`
and `m` by the literal message. Placeholders: `{α : Type} (Q : ℕ → α → Prop) (t n : ℕ) (x a : α)`.

| Before | After |
|---|---|
| `h : Q t x ∨ t = n ∧ x = a ⊢ P t x` | `h : Q t x ⊢ P t x` \| `ha : P t x ⊢ P t x` |

In the right goal, the new message's own fields decide the conjunct: `rfl` (its value is 1),
`simp at hloc` (R11, wrong location), or the view: `simpa using hv0 (by omega)` (its data entry is T0's).
Here `by omega` proves conjunct d's guard from `hpc : s.pc0 = 1`, so the line works for any guard
that pc0 = 1 implies (`s.pc0 = 1`, `0 < s.pc0`, `1 ≤ s.pc0`); plain `hv0 hpc` type-checks only when d
is guarded by exactly `s.pc0 = 1`.

**R15 · `rw [if_pos hc]`** changes the **goal**: `if c then a else b` becomes `a`, given `hc : c`. In the
ldFlag case, `hc : c.sync = true` picks the `join` branch. Placeholders:
`{α : Type} (b : Bool) (x y : α)`.

| Before | After |
|---|---|
| `hc : b = true ⊢ P (if b = true then x else y)` | `⊢ P x` |

After R15 the goal bounds `join (Function.update s.v1 Loc.flag t) m.view Loc.data`, which is
`max (…) (m.view Loc.data)` by definition: `exact` sees through `join`.

**R16 · `le_max_of_le_right`** is the lemma `a ≤ c → a ≤ max b c`; `exact le_max_of_le_right h` closes
the **goal**. The bound on `m.view Loc.data` comes from conjunct c. Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `h : a ≤ c ⊢ a ≤ max b c` | no goals |

**R17 · `le_trans`** is the lemma `a ≤ b → b ≤ c → a ≤ c`; it closes the **goal** by chaining. In the
ldData case: the bound on `s.v1 Loc.data` (conjunct e) and `s.v1 Loc.data ≤ t` (`hv`) give the bound
on `t` that conjunct b needs. Placeholders: `(a b c : ℕ)`.

| Before | After |
|---|---|
| `h1 : a ≤ b, h2 : b ≤ c ⊢ a ≤ c` | no goals |

---

## Part 5 · `inv_safe` (milestone)

Statement: `Inv c s → c.sync = true → s.pc1 = 2 → s.r1 = 1 → s.r2 = 1`. With the six conjuncts of the
SKELETON, this is conjunct f applied to the three facts.

**R18 · `exact h.2.2 hc`** closes the **goal**: `.1` and `.2` take a conjunction apart (`A ∧ B ∧ C` is
`A ∧ (B ∧ C)`, so the third part is `.2.2`), and a part that is an implication is applied to its
premises. Placeholders: `(A B C D : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ∧ (C → D), hc : C ⊢ D` | no goals |

---

## Part 6 · `mp_safe`

Statement: under `c.sync = true`, every reachable `s` with `s.pc1 = 2` and `s.r1 = 1` has `s.r2 = 1`.
First show `Inv c s` by induction on the run `hs`, then use Part 5.

**R19 · `clear h`** changes the **context**: `h` is removed. Needed before inducting on `hs` when other
hypotheses (`h1`, `hr1`) mention `s`: `induction` would otherwise generalize them, and `ih` would become
`b✝.pc1 = 2 → b✝.r1 = 1 → Inv c b✝`, useless for the step (the state before the last step need not
have `pc1 = 2`). Clear them inside the `have`; they are back outside it. Placeholders: `(n : ℕ) (h : n = 2)`.

| Before | After |
|---|---|
| `h : n = 2 ⊢ P n` | `⊢ P n` (no `h`) |

**R20 · `induction hs with | refl => ?_ | tail _ hstep ih => ?_`** changes the **goal list**: for
`hs : Relation.ReflTransGen r a b`, one goal for the empty run (`b` is `a`) and one for a run to some
`b✝` followed by one step `hstep : r b✝ c✝`, with `ih` the claim for `b✝`. Placeholders:
`{α : Type} (r : α → α → Prop) (a b : α) (P : α → Prop)`.

| Before | After |
|---|---|
| `hs : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` \| `hstep : r b✝ c✝, ih : P b✝ ⊢ P c✝` |

In mp_safe, `P` is `Inv c`, `refl` is inv_init and `tail` is `inv_step c _ _ ih hstep`.

**W1 · the counter stays even along any run.** R19, R20, R13 on the `add2` step, R7 on `ih` and the
goal, then R6. The goal sequence:

```lean-goal
⊢ EvenX s ∧ s.done = true
⊢ EvenX s
⊢ EvenX c✝
⊢ EvenX { x := b✝.x + 2, done := b✝.done }
⊢ (b✝.x + 2) % 2 = 0
```

---

## Part 7 · `mp_weak`

Statement: under `c.sync = false`, some reachable state has both threads done, r1 = 1 and r2 = 0.
Give the run: stData, stFlag, ldFlag at timestamp 3 (flag = 1), ldData at timestamp 0 (data = 0).
This one witness serves every non-synchronizing configuration: relaxed store, relaxed load, or
`.cta` scope across two CTAs.

**R21 · `.tail (.tail .refl s₁) s₂`** proves a **goal** `Relation.ReflTransGen r a c` as a term: `.refl`
is the empty run, and `Relation.ReflTransGen.tail : ReflTransGen r a b → r b c → ReflTransGen r a c`
adds a step at the end, so the first step is innermost. Each step is a constructor applied to its
arguments (`.stData _ rfl`, `.ldFlag _ 3 _ rfl rfl rfl (by decide)`): `_` lets Lean compute the
state or message, `rfl` proves a side condition that holds by computation (a pc, a lookup
`msgs[3]? = some ?m`, a location), and `?_` leaves one to prove after. Inside `refine ⟨_, run, rfl, …⟩`
the final state is computed from the run, so the outcome facts are `rfl` too. A `(by decide)` inside
the term is safe: tactic blocks run after the `_` states are filled in, so it sees a closed goal
(`{ … }.v1 Loc.flag ≤ 3`, every state built from `init`), which `decide` evaluates.

| Before | After |
|---|---|
| `⊢ ∃ s, Relation.ReflTransGen CStep { x := 0, done := false } s ∧ s.x = 2 ∧ s.done = true` | no goals |

**R22 · `simp [hc]`** with `hc : b = false` changes the **goal**: the `if b = true` takes its `else`
branch. In mp_weak the goal left by `?_` is T1's data view after the flag load: `simp [hc, init]` also
evaluates the view updates and closes it. Placeholders: `{α : Type} (b : Bool) (x y : α)`.

| Before | After |
|---|---|
| `hc : b = false ⊢ P (if b = true then x else y)` | `⊢ P y` |

**W2 · a run of the counter to x = 4, then stop.** R21 with three steps:

```lean-goal
⊢ ∃ s, Relation.ReflTransGen CStep { x := 0, done := false } s ∧ s.x = 4 ∧ s.done = true
```

---

## Traps

- `simp`, `simp_all`, `aesop`, `grind`, `norm_num`, `decide`, `omega`, `linarith`, `nlinarith`,
  `positivity`, `fun_prop`, `exact?` and `try?` prove neither mp_safe nor mp_weak. The invariant and
  the witness run are yours.
- `induction hs` with `h1 : s.pc1 = 2` and `hr1 : s.r1 = 1` in context makes `ih` conditional on
  them, and the `tail` case cannot be closed. `clear h1 hr1` first, inside the `have` (R19).
- Without `dsimp only [Inv]`, the goals show `{ msgs := …, pc1 := s.pc1, … }.pc1` instead of `s.pc1`,
  and passing `hv1` for a conjunct about that still works (the two are equal by definition), but
  reading the goals is hard. `rw` also reaches through these projections.
- `rw [List.getElem?_append] at h` rewrites the hypothesis; without `at h` it looks for the pattern in
  the goal and fails.
- In `mp_weak`, the flag load must read timestamp 3 and the data load timestamp 0. Reading data at
  timestamp 2 gives r2 = 1, and reading flag at timestamp 1 gives r1 = 0. Under sync, ldData at
  timestamp 0 is impossible: its side condition `T1's data view ≤ 0` is false after the join.
- `c.sync` is a `Bool`. Hypotheses read `c.sync = true` or `c.sync = false`, and the `if` in `ldFlag` is
  `if c.sync = true then …`: `rw [if_pos hc]` (R15) and `simp [hc]` (R22) take these forms as they are.
- The model writes every store at the end of the list (timestamp `msgs.length`): a frozen
  simplification of PTX's coherence order, not something to prove. The data conjunct (b) needs no
  view argument: the two launch messages fill timestamps 0 and 1, and the only later data store is
  T0's `stData`, which writes 1. Views matter only for which message a load may read (c, d, e).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| lookup in `l₁ ++ l₂` | `rw [List.getElem?_append] at h` | R1 |
| split an `if` in a hypothesis | `split_ifs at h with hc` | R2 |
| prove `A ∨ B` | `exact Or.inl ha` / `Or.inr ⟨…, …⟩` | R3 |
| lookup in `[a]` | `rw [List.getElem?_singleton] at h` | R4 |
| use `some a = m` / refute `none = some m` | `cases h` | R5 |
| linear arithmetic, contradictions | `omega` | R6 |
| unfold `Inv`, reduce `{ … }.field` | `dsimp only [Inv]` | R7 |
| lookup past the end | `rw [List.getElem?_eq_none hi] at h` | R8 |
| cases t = 0, 1, t + 2 | `rcases t with _ \| _ \| t` | R9 |
| substitute `e = x` | `subst h` | R10 |
| close with a false hypothesis | `simp at h` | R11 |
| split a conjunction hypothesis | `obtain ⟨h1, h2, -⟩ := h` | R12 |
| one goal per instruction | `cases h with \| stData hpc => … \| …` | R13 |
| old message or new message | `rcases msg_snoc hm with hm \| ⟨rfl, rfl⟩` | R14 |
| take the `then` branch | `rw [if_pos hc]` | R15 |
| `a ≤ c → a ≤ max b c` | `le_max_of_le_right h` | R16 |
| chain two bounds | `le_trans h1 h2` | R17 |
| a conjunct of a hypothesis | `h.2.2 hc` | R18 |
| drop a hypothesis before induction | `clear h1 hr1` | R19 |
| induction on a run | `induction hs with \| refl => … \| tail _ hstep ih => …` | R20, W1 |
| write a run | `.tail (.tail .refl (.c₁ _ rfl)) (.c₂ _ rfl)` | R21, W2 |
| take the `else` branch (Bool false) | `simp [hc]` | R22 |
| split a conjunction goal | `refine ⟨h1, ?_, ?_⟩` | TACTIC_STATES |
| see the state | infoview | |
