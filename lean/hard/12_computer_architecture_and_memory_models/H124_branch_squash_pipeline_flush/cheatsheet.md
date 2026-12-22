# H124 · Burch-Dill flushing for a 2-stage pipeline with branch squash: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). The instruction set is the one of E133 and M207, but nothing
from their proofs is needed. **New here:** a pipeline, and a proof that it *refines* the ISA:

- **The ISA** (instruction set architecture) is the machine the programmer sees. `istep prog s` executes one
  whole instruction, and `run prog n s` executes `n`. A state `⟨pc, rf⟩ : St` is the program counter and the
  register file.
- **The pipeline** works on two instructions in each clock cycle: it executes the one in the **latch**
  (stage EX) and fetches the next one into the latch (stage IF). `pstep prog p` is one cycle.
- **Predict not taken**: while a branch `beq` waits in the latch, the pipeline already fetches the instruction
  after it. If the branch is taken, that was the wrong one. The cycle then **squashes** the fetch: the latch
  stays empty, and `pc` becomes the branch target.
- **Burch-Dill flushing** compares the two machines. `flush p` is the ISA state that the pipeline state `p`
  stands for: complete the instruction in the latch and fetch nothing. The theorem is a square: a cycle and then
  `flush` gives the same state as `flush` and then `k p` ISA steps.
- **Stuttering**: a squash cycle is 0 ISA steps, because `flush p` has already taken the branch. So `k p` is 0
  or 1.

One cycle on paper, with `rf'` the registers after the latched instruction:

| Latch of `p` | `flush p` | `pstep prog p` | `k p` |
|---|---|---|---|
| empty | `⟨pc, rf⟩` | fetch at `pc` | 1 |
| `add`, `xor`, `addi`, or `beq` not taken, at `q` | `⟨q + 1, rf'⟩` | write `rf'`, fetch at `pc` | 1 |
| taken `beq`, at `q` | `⟨target, rf⟩` | `⟨target, rf, none⟩` | 0 |

In the second row the ISA goes on at `q + 1` and the pipeline fetches at `pc`. They agree because of the
invariant `Inv`: `pc = q + 1`.

## How to read an entry

Each entry is one tactic. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Nat → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- The guide has its own objects. They play these roles:

| Guide | Exercise | What it is |
|---|---|---|
| `Paper.memo w`, `Paper.form a b` | `Instr.add …`, `Instr.beq …` | a kind without and with a condition |
| `Desk`, with fields `seen` and `tray` | `Pipe`, with `pc`, `rf`, `latch` | a state with an optional item |
| `urgent d.tray` | `redirect p.latch p.rf` | `some _` in one special case, else `none` |
| `bell d` | `k p` | a number defined by a `match` on it |
| `Numbered d` | `Inv prog p` | a claim about the item, if there is one |

- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Word`, `Reg` | `BitVec 8`, an 8-bit word whose `+` wraps around at 256; `Fin 8`, a register number from 0 to 7 |
| `v ^^^ w` | bitwise exclusive or of two words: a bit of the result is 1 where `v` and `w` differ |
| `Function.update f r v` | the function `f`, except that it returns `v` at `r` |
| `wr f r v` | the registers `f` after writing `v` to register `r`; just `f` if `r` is 0. The proofs never open it |
| `exec i s` | the ISA state after instruction `i` runs in state `s`: new registers and `pc + 1`, or a jump for a taken `beq` |
| `{ pc := a, rf := f, latch := none }` | the pipeline state `⟨a, f, none⟩`: empty latch |
| `{ pc := …, rf := …, latch := l }.latch` | a field of a state written out in full. It is `l`; `rfl`, `exact` and `contradiction` see through it |
| `latch := some (q, i)` | the latch holds instruction `i`, which was fetched at pc `q` |
| `prog[q]? = some i` | the program has instruction `i` at index `q`; `none` means past the end |
| `match redirect p.latch p.rf with …` | a case distinction: is there a taken branch in the latch? |
| `(↑q + off).toNat` | the branch target: `q` as an integer, plus the offset, back to a natural number. A negative target becomes 0 |
| `t✝`, `heq✝`, `x✝` | names you cannot type. Name them with `rename_i` (R2), or ignore them |
| `¬rf a = rf b` | the same as `rf a ≠ rf b` |
| `run prog 1 s` | one ISA step from `s`. By computation it is `istep prog s` |

---

## Part 1 · `inv_step`

Statement: after any cycle, the latch is empty, or it holds the program's instruction at `q` and the next fetch
is at `q + 1`. Nothing is assumed about the state before the cycle.

**R1 · `unfold f`** changes the **goal**: the name `f` is replaced by its body. `unfold f g` does two names.
Placeholders: `(d : Desk) (P : Nat → Prop)`, and `bell` defined in the guide by a `match`.

| Before | After |
|---|---|
| `⊢ P (bell d)` | `⊢ P (match urgent d.tray with \| some val => 1 \| none => 0)` |

**R2 · `split`, then `rename_i t ht`** change the **goal list**: one goal per branch of a `match` in the goal.
Each goal gets an equation that says which branch it is. `rename_i t ht` gives names to the last two hypotheses
that have a `✝`; with one name it renames only the last. All `match`es on the same expression, written in the same
way, are decided at once (if they are written differently, see R12). Placeholders: `(d : Desk) (P : Nat → Nat → Prop)`.

| Before | After `split` | After `rename_i t ht`, in the first goal |
|---|---|---|
| `⊢ P (match urgent d.tray with \| some t => t \| none => 7) (match urgent d.tray with \| some val => 0 \| none => 1)` | `heq✝ : urgent d.tray = some val✝ ⊢ P val✝ 0`, `heq✝ : urgent d.tray = none ⊢ P 7 1` | `t : Nat, ht : urgent d.tray = some t ⊢ P t 0` |

**R3 · `intro n x hx`** changes the **goal** and the **context**: the variables and the hypothesis of a
`∀ n x, A → B` move to the context. A name defined as such a statement, here `Numbered`, needs no `unfold`.
Placeholders: `(m : Nat) (o : Option (Nat × Paper))`.

| Before | After |
|---|---|
| `⊢ Numbered { seen := m, tray := o }` | `n : Nat, x : Paper, hx : { seen := m, tray := o }.tray = some (n, x) ⊢ 0 < n ∧ { seen := m, tray := o }.seen = n + 1` |

**R4 · `contradiction`** closes the **goal** when a hypothesis is impossible. It computes both sides far enough
to see `none = some _` or `1 = 0`. Placeholders: `(m n w t : Nat) (x : Paper) (G : Prop)`.

| Before | After |
|---|---|
| `hx : { seen := m, tray := none }.tray = some (n, x) ⊢ G` | closed |
| `h : urgent (some (n, Paper.memo w)) = some t ⊢ G` | closed (`urgent` of a memo is `none`) |
| `h : 1 = 0 ⊢ G` | closed |

**R5 · `cases h`**, with `h` an equation between two `some (_, _)`, changes the **context** and the **goal**: the
two sides must agree part by part, so the variables on one side are replaced by the terms on the other.
Placeholders: `(m n : Nat) (x y : Paper) (P : Nat → Paper → Prop)`.

| Before | After |
|---|---|
| `h : some (m, x) = some (n, y) ⊢ P n y` | `⊢ P m x` |

**W2 · an invariant after a step** (guide W2): R1, R2, then in each branch R3 and R5 or R4. `refill l m` puts the
paper at position `m` of the pile `l` in the tray, if there is one. After R3 and R5 the goal is the equation `hy`
that `split` gave (`cases` has written `x` for `y`):

```lean-goal
⊢ (refill l m).tray = some (n, x) → l[n]? = some x
⊢ { seen := m, tray := some (m, y) }.tray = some (n, x) → l[n]? = some x
⊢ l[m]? = some x
```

---

## Part 2 · `redirect_some`, `redirect_none`, `flush_fetch` (milestones)

Statements: if the latch holds a taken branch with target `t`, then `flush p` is `⟨t, p.rf⟩`. If it does not,
and `Inv` holds, then `flush p` is the pc of the next fetch with the written-back registers. And a fetch followed
by `flush` is one ISA step.

**R6 · `obtain ⟨m, _ | ⟨n, x⟩⟩ := d`** changes the **goal list**: the state `d` is replaced by its fields, and the
`Option` field is split into `none` and `some (n, x)`. For `p : Pipe` there is one more field:
`⟨pc, rf, _ | ⟨q, i⟩⟩`. Placeholders: `(P : Desk → Prop) (d : Desk)`.

| Before | After |
|---|---|
| `d : Desk ⊢ P d` | `m : Nat ⊢ P { seen := m, tray := none }`, `m n : Nat, x : Paper ⊢ P { seen := m, tray := some (n, x) }` |

**R7 · `cases x with \| form a b => … \| _ => …`** changes the **goal list**: one goal per kind of `x`. The branch
`| _ =>` runs its tactics on every kind that is not listed. Placeholders: `(P : Paper → Prop) (x : Paper)`.

| Before | After |
|---|---|
| `x : Paper ⊢ P x` | `a b : Nat ⊢ P (Paper.form a b)`, `⊢ P (Paper.memo w✝)` |

**R8 · `simp [f] at h`** changes the **context**: it evaluates `f` in `h`. If `h` says that an `if` returned
`some t`, you get the condition and the equation. If it returned `none`, you get the negated condition.
Placeholders: `(a b n t : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `h : urgent (some (n, Paper.form a b)) = some t ⊢ G` | `h : a = b ∧ n + 100 = t ⊢ G` |
| `h : urgent (some (n, Paper.form a b)) = none ⊢ G` | `h : ¬a = b ⊢ G` |

**R9 · `obtain ⟨h₁, h₂⟩ := h`** changes the **context**: `h : A ∧ B` becomes two hypotheses. Placeholders:
`(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ G` | `h₁ : A, h₂ : B ⊢ G` |

**R10 · `simp [f, h]`** changes the **goal**: it evaluates `f`, and uses `h` to decide the `if` and to rewrite.
Placeholders: `(a b n t : Nat) (P : Option Nat → Prop)`.

| Before | After |
|---|---|
| `hab : a = b, ht : n + 100 = t ⊢ P (urgent (some (n, Paper.form a b)))` | after `simp [urgent, hab, ht]`: `⊢ P (some t)` |
| `hab : ¬a = b ⊢ P (urgent (some (n, Paper.form a b)))` | after `simp [urgent, hab]`: `⊢ P none` |

**R11 · `obtain ⟨_, rfl⟩ := h n x rfl`** changes the **context** and the **goal**: it applies the `∀ n x, A → B` in
`h` and uses the equation in the result. The `rfl` after `x` proves `A`, here `some (n, x) = some (n, x)`. The
pattern `rfl` substitutes the equation `m = n + 1`: `m` disappears. The pattern `_` keeps the other part without
a name. Placeholders: `(m n : Nat) (x : Paper) (P : Desk → Prop)`.

| Before | After |
|---|---|
| `h : Numbered { seen := m, tray := some (n, x) } ⊢ P { seen := m, tray := some (n, x) }` | `⊢ P { seen := n + 1, tray := some (n, x) }` |

**R12 · `cases l[i]?`** changes the **goal list**: the expression is replaced by `none` in one goal and by
`some _` in the other. Use it when both sides of an equation look up the same thing; both sides then compute. Unlike `split`, it also
finds the expression where it is written differently but computes to the same, such as
`prog[{ pc := pc, rf := rf }.pc]?` for `prog[pc]?`.
Placeholders: `(l : List Nat) (i : Nat) (P : Option Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P l[i]?` | `⊢ P none`, `⊢ P (some val✝)` |

**W3 · two look-ups of the same thing** (guide W3): R1 on both names, R12, then `rfl` in both goals. `topNo l m`
is `m` if the pile has a paper at position `m`, and 0 otherwise.

```lean-goal
⊢ label (refill l m) = topNo l m
⊢ label (match l[m]? with | some x => { seen := m, tray := some (m, x) } | none => { seen := m, tray := none }) = match l[m]? with | none => 0 | some val => m
```

---

## Part 3 · `commute`

Statement: a cycle followed by `flush` is `flush` followed by `k p` ISA steps.

Unfold `pstep` and `k` together (R1). Both are a `match` on `redirect p.latch p.rf`, so one `split` (R2) decides
both, and gives the equation that milestones 1 and 2 ask for.

**R13 · `rw [lem x h]`** changes the **goal**: the left side of the equation proved by the lemma becomes its right
side. Give the arguments in order, premises included. `rw [lem x h] at h'` does the same in a hypothesis. In the
exercise the lemmas are the milestones and `commute`. Placeholders:
`(f f' : Desk → Nat) (Q : Desk → Prop) (lem : ∀ d, Q d → f d = f' d) (d : Desk) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `h : Q d ⊢ P (f d)` | `⊢ P (f' d)` |

---

## Part 4 · `progress`

Statement: if a cycle is a squash, the next one is not.

**R14 · `unfold f at h`, then `split at h`** change the **goal list**: as R1 and R2, for a `match` in the
hypothesis `h`. In each goal, `h` has the value of that branch. Placeholders: `(d : Desk) (G : Prop)`.

| Before | After both |
|---|---|
| `h : bell d = 1 ⊢ G` | `heq✝ : urgent d.tray = some val✝, h : 1 = 1 ⊢ G`, `heq✝ : urgent d.tray = none, h : 0 = 1 ⊢ G` |

**R15 · `rw [h]`** with `h : e = some t` changes the **goal**: a `match` on `e` becomes a `match` on `some t`, which
computes. `rw [h] at h'` works the same way in a hypothesis, for example with `h0 : k p = 1`. Placeholders:
`(d : Desk) (t : Nat) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `h : urgent d.tray = some t ⊢ P (match urgent d.tray with \| some val => 1 \| none => 0)` | `⊢ P (match some t with \| some val => 1 \| none => 0)` |

---

## Part 5 · `sim` (milestone) and `refines`

Statement of `refines`: from a start state with an empty latch, `n` cycles followed by `flush` are `m` ISA steps,
with `m ≤ n` and `n ≤ 2 * m`. So the pipeline never gets ahead, and at least half of its cycles are ISA steps. (Once
the program has ended, a cycle still counts as one ISA step, and that step changes nothing.)

`refines` itself is not a good induction statement: after one cycle the latch is not empty. `sim` starts from any
state with `Inv`. Its bound is `n + k p ≤ 2 * m + 1`:

| First cycle | What the bound says | Why |
|---|---|---|
| a squash, `k p = 0` | `n ≤ 2 * m + 1` | one cycle may be lost at the start |
| not a squash, `k p = 1` | `n ≤ 2 * m` | the bound of `refines` |

**R16 · `exact Or.inl e`, `exact Or.inr e`** close the **goal** `A ∨ B`, with `e` a proof of `A` or of `B`.
Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `a : A ⊢ A ∨ B` | closed by `exact Or.inl a` |

**R17 · `induction n generalizing s with`** changes the **goal list**: one goal becomes two, and `ih` speaks about
**every** `s`. Write the cases as `| zero => …` and `| succ n ih => …`. Hypotheses about `s` are generalized with
it: in `sim`, `ih` asks for a proof of `Inv` for the state you choose. Placeholders:
`{σ : Type} (P : Nat → σ → Prop) (n : Nat) (s : σ)`.

| Before | After |
|---|---|
| `n : Nat, s : σ ⊢ P n s` | `s : σ ⊢ P 0 s`, `ih : ∀ (s : σ), P n s, s : σ ⊢ P (n + 1) s` |

**R18 · `obtain ⟨m, h1, h2⟩ := h a ha`** changes the **context**: `h` gives an `∃` for each state that satisfies
`Q`; you get its witness `m` and the facts about it. Use one more name for each further `∧`. Placeholders:
`{σ : Type} (Q : σ → Prop) (A B : Nat → σ → Prop) (G : Prop) (a : σ)`.

| Before | After |
|---|---|
| `ha : Q a, h : ∀ (s : σ), Q s → ∃ m, A m s ∧ B m s ⊢ G` | `m : Nat, h1 : A m a, h2 : B m a ⊢ G` |

**R19 · `rcases h with h0 \| h0`** changes the **goal list**: one goal for each side of an `∨`. Placeholders:
`(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ G` | `h0 : A ⊢ G`, `h0 : B ⊢ G` |

**R20 · `omega`** closes a **goal** that follows from the linear facts about natural numbers in the context. Terms
it cannot read, such as `f a` or `k p`, count as unknown numbers, so a fact like `f a = 0` must be in the context.
Placeholders: `{σ : Type} (f : σ → Nat) (a b : σ) (n m : Nat)`.

| Before | After |
|---|---|
| `h2 : n + f b ≤ 3 * m, h0 : f a = 0, h4 : f b = 2 ⊢ n + 2 + f a ≤ 3 * m` | closed |

**W1 · 0 or 1** (guide W1): R1, R2, then R16 with `rfl`.

```lean-goal
⊢ bell d = 1 ∨ bell d = 0
⊢ 1 = 1 ∨ 1 = 0
⊢ 0 = 1 ∨ 0 = 0
```

**W4, W5 · `n` days of a hiker** (guide W4, W5). `day h` is one day, which adds 2 to the distance or nothing, and
`days n h` is `n` days. `twice m s` adds 2 to `s`, `m` times. The claim is `∃ m, m ≤ n ∧ …`. The case `n + 1`: use
`ih` at `day h` (R18), split on what the first day did (R19), rewrite (R13), and give `m` or `m + 1` (R20).

| After | State |
|---|---|
| R17 | `ih : ∀ (h : Hiker), ∃ m, m ≤ n ∧ (days n h).dist = twice m h.dist ⊢ ∃ m, m ≤ n + 1 ∧ (days (n + 1) h).dist = twice m h.dist` |
| R18 | `h1 : m ≤ n, h2 : (days n (day h)).dist = twice m (day h).dist ⊢ ∃ m, m ≤ n + 1 ∧ (days (n + 1) h).dist = twice m h.dist` |
| R19, R13, second case | `h2 : (days n (day h)).dist = twice m (twice 1 h.dist) ⊢ ∃ m, m ≤ n + 1 ∧ (days (n + 1) h).dist = twice m h.dist` |

In the last row `h2` is already the second part of the goal for `m + 1`: `twice m (twice 1 h.dist)` and
`twice (m + 1) h.dist` compute to the same term, and so do `days n (day h)` and `days (n + 1) h`. The exercise ends
in the same way, with `run` for `twice` and `prun` for `days`.

---

## Traps

- **`contradiction` before `intro`** in `inv_step` fails with "Tactic `contradiction` failed". The impossible
  equation is still inside the goal `Inv prog { … }`. Do `intro q i hq` first (R3).
- **`simp [redirect] at hr` before `p` is taken apart** leaves the `match` on `p.latch, p.rf` in `hr`. Do R6 and
  R7 first.
- **`h _ _ rfl` before `p` is taken apart** fails with "Application type mismatch": `p.latch` is not yet a
  `some (…)`. Do R6 first (R11).
- **`unfold pstep` without `k`** in `commute`. The `split` then decides only the left side, and the last `rfl`
  fails: "`flush { pc := t, … }` is not definitionally equal to `run prog (k p) { pc := t, … }`".
- **`split` instead of `cases prog[pc]?`** in milestone 3 decides only the left side, and `rfl` fails on a goal
  whose right side still has the `match`. The reason: on the right, the expression is written
  `prog[{ pc := pc, rf := rf }.pc]?`. It computes to `prog[pc]?`, but `split` does not see that. `cases` does
  (R12).
- **One name in `rename_i`** where the goal has a target and an equation: `rename_i t` names the *equation* `t`.
  `redirect_some p t` then fails with "Application type mismatch". Write `rename_i t ht`.
- **No `generalizing p`** in `sim`: `ih` is then a fact about the start state only, and `ih (pstep prog p)` fails
  with "Function expected at `ih`".
- **Induction directly on `refines`.** Even with `generalizing pc₀ rf`, `ih` is about states with an empty latch,
  and the goal is about `pstep prog { pc := pc₀, rf := rf, latch := none }`. That is why `sim` is needed.
- **`omega` fails and lists `k p` as an unknown** with `a ≥ 2`: it does not know that `k p` is 0 or 1. Add
  `hk p` to the context. If it lists `k (pstep prog p)`, add the fact from `progress`. In `refines` it needs
  `k ⟨pc₀, rf, none⟩ = 1`, which is `rfl`.
- **`exact ⟨m + 1, …, h3⟩` with `k p` still in `h3`** fails with "Application type mismatch":
  `run prog (k p) …` does not compute until `k p` is a number. `rw [h0] at h3` first (R15).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| see the `match` in a definition | `unfold pstep k` (in a hypothesis: `at h`) | R1, R14 |
| one goal per branch, with its equation | `split`, then `rename_i t ht` (in a hypothesis: `split at h`) | R2, R14 |
| prove `Inv prog _` | `intro q i hq` | R3 |
| `none = some _` or `1 = 0` in the context | `contradiction` | R4 |
| `some (a, b) = some (c, d)` in the context | `cases hq` | R5 |
| empty latch or an instruction | `obtain ⟨pc, rf, _ \| ⟨q, i⟩⟩ := p` | R6 |
| one instruction apart, the others together | `cases i with \| beq a b off => … \| _ => …` | R7 |
| what does `redirect … = some t` mean | `simp [redirect] at hr` | R8 |
| `h : A ∧ B` → two facts | `obtain ⟨hab, ht⟩ := hr` | R9 |
| evaluate a definition with known facts | `simp [flush, exec, hab, ht]` | R10 |
| use `Inv`, and replace `pc` by `q + 1` | `obtain ⟨_, rfl⟩ := h q i rfl` | R11 |
| both sides look up `prog[pc]?` | `cases prog[pc]?` | R12 |
| use a milestone that is an equation | `rw [redirect_some p t ht]` (in a hypothesis: `at h3`) | R13 |
| put a known value into a `match` | `rw [ht]` | R15 |
| prove one side of an `∨` | `exact Or.inl rfl`, `exact Or.inr rfl` | R16 |
| induct when the state changes | `induction n generalizing p with` | R17 |
| use `ih` at the next state | `obtain ⟨m, h1, h2, h3⟩ := ih (pstep prog p) _` | R18 |
| two cases from an `∨` | `rcases hk p with h0 \| h0` | R19 |
| bounds on `m` and `n` | `omega` | R20 |
| both sides compute to the same term | `rfl`, or `exact h` | W3, W5 |
| see the state | infoview | |
