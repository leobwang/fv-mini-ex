# H151 · Bytecode verifier never stuck: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033) and M254 (case splits on an instruction and a stack
shape). **New here:** a typed operand stack and a stack map with a frame at every pc (a simplified JVM
StackMapTable),
type safety as an invariant (`wf`) with preservation and progress, turning a Bool checker into Prop
facts, and induction on an inductive reachability relation.

## How to read an entry

Each entry is one tactic or one lemma used with `simp only`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. In a cell, the part before `⊢` lists only the
  hypotheses that change, separated by `, `. (`Γ` means these hypotheses; it is not a label or a
  typing context of the exercise.)
- `P`, `Q`, `G` are "the rest of your goal". A hypothesis `k` only finishes the example.
- `∅` means the step closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide works on toy objects, never the exercise's. Each plays one role:

| Guide object | Plays the role of |
|---|---|
| `Cell` (`num k`, `flag b`), `Kind`, `Cell.kind` | `Val`, `Ty`, `Val.ty` |
| `Op` (`put`, `sum2`, `test t`, `stop`) | `Instr` (`test t` is like `jz t`, `stop` like `halt`) |
| `Cfg` (`loc`, `cells`) | `State` (`pc`, `stack`) |
| `Op.run`, `Op.sig` | `Instr.exec`, `Instr.transfer` |
| `fetchRun` | `step` (look up, then run) |
| `Steps f a b`, `bump` | `Reach p s₀ s`, a step function |
| `prog`, `done` | `bad`, `halted` |
| `allBelow n f` | the `(List.range p.length).all …` part of `check` |

## Reading the goals

| You see | It means |
|---|---|
| `p[pc]?` | `some` of the instruction at index `pc` of the list `p`, or `none` when `pc ≥ p.length` |
| `{ pc := 0, stack := [] }` | the state written `⟨0, []⟩` in the source |
| `List.map Val.ty s.stack` | `s.stack.map Val.ty`: the stack's list of types, top first |
| `(a && b) = true` | a Bool conjunction that came out `true` (R5 turns it into `∧`) |
| `decide (q < n)` | the Bool test of the Prop `q < n` (R6 turns `= true` back into the Prop) |
| `l.all f = true` | `f x = true` for every `x` in `l` (R7) |
| `List.range n` | the list `[0, 1, …, n - 1]` (R8: membership is `< n`) |
| `h : (match e with \| … ) = some c` | `h` still has a `match` that has not reduced; split it (R9) or give `simp` the equation for `e` (R20) |
| `x✝`, `m✝`, `heq✝` | inaccessible names made by `split`/`cases`; name them with R10 |
| `case h_1`, `case h_2` | the goals `split` made, one per arm of the `match`, in order |
| `case refine_1` | the first `?_` of a `refine` |
| `case pos`, `case neg` | the two goals of `by_cases` |

---

## Part 1 · `unchecked_sticks`

Statement: some state reachable in `bad` is not halted and cannot step. `bad` adds a Bool to an Int,
which is exactly what the verifier would reject. Find the state by running `bad` by hand.

**R1 · `refine ⟨w, ?_, ?_, ?_⟩`** changes the **goal list**: the witness `w` goes in, and each
conjunct becomes a goal. Placeholders: `(A B C : Nat → Prop) (w : Nat)`.

| Before | After |
|---|---|
| `⊢ ∃ x, A x ∧ B x ∧ C x` | `⊢ A w`, `⊢ B w`, `⊢ C w` |

**R2 · `exact .more (.more .here rfl) rfl`** **closes** a reachability goal by building the
derivation from the constructors: `here` is zero steps, and `more` adds one step at the END. So the
last step is the outermost `more`, and each step premise `f b = some c` is a computation that `rfl`
proves. Placeholders: the toy `Steps bump 0 2`.

| Before | After |
|---|---|
| `⊢ Steps bump 0 2` | ∅ |

**R3 · `simp [done, prog]`** **closes** "this location does not hold `stop`": `simp` unfolds both
names, looks up the index in the literal list, and sees two different constructors.

| Before | After |
|---|---|
| `⊢ ¬done prog 1` | ∅ |

**W1** (R1, R2, then `decide` and `rfl`): a path of `bump` that ends.

```lean-goal
⊢ ∃ n, Steps bump 0 n ∧ n ≠ 0 ∧ bump n = none
⊢ Steps bump 0 3
⊢ 3 ≠ 0
⊢ bump 3 = none
```

---

## Part 2 · `wf` (the invariant)

A `def` you write. It must hold at `⟨0, []⟩` in a checked program, survive every step
(`preservation`), and be strong enough that a non-halted state can step (`exec_progress` needs the
stack's types). The SKELETON names the two facts. No new tactic: it is a `Prop`, a conjunction.

---

## Part 3 · `check_at`

Statement: in a checked program, every `pc < p.length` holds an instruction `i` whose transfer
function accepts `ann pc`, giving `out`, and every successor `q` is in range with `ann q = out`. All
the work is turning the Bool `check` into these Prop facts.

**R4 · `unfold allBelow at h`** changes the **context**: a defined name in `h` is replaced by its
body. Without `at h` it works on the goal. Placeholders: `(n : Nat) (f : Nat → Bool)`.

| Before | After |
|---|---|
| `h : allBelow n f = true ⊢ Q` | `h : (List.range n).all f = true ⊢ Q` |

**R5 · `simp only [Bool.and_eq_true] at h`** changes the **context**. The lemma is
`(a && b) = true ↔ a = true ∧ b = true`. Placeholders: `(a b : Bool)`.

| Before | After |
|---|---|
| `h : (a && b) = true ⊢ Q` | `h : a = true ∧ b = true ⊢ Q` |

**R6 · `simp only [decide_eq_true_eq] at h`** changes the **context**: `decide p = true` becomes the
Prop `p`. Placeholders: `(m n : Nat)`.

| Before | After |
|---|---|
| `h : decide (m < n) = true ⊢ Q` | `h : m < n ⊢ Q` |

**R7 · `simp only [List.all_eq_true] at h`** changes the **context**. The lemma is
`l.all f = true ↔ ∀ x, x ∈ l → f x = true`. Placeholders: `(l : List Nat) (f : Nat → Bool)`.

| Before | After |
|---|---|
| `h : l.all f = true ⊢ Q` | `h : ∀ (x : Nat), x ∈ l → f x = true ⊢ Q` |

**R8 · `simp only [List.mem_range] at h`** changes the **context**. The lemma is
`m ∈ List.range n ↔ m < n`; `simp only` rewrites under the `∀`. Placeholders: `(n : Nat)`.

| Before | After |
|---|---|
| `h : ∀ (x : Nat), x ∈ List.range n → f x = true ⊢ Q` | `h : ∀ (x : Nat), x < n → f x = true ⊢ Q` |

R5–R8 go in one `simp only [...] at h`.

**W2** (R5, R6, R11, R4, R7, R8): from a Bool check to one index.

| Step | State |
|---|---|
| start | `h : (decide (0 < n) && allBelow n f) = true ⊢ f m = true` |
| R5, R6 | `h : 0 < n ∧ allBelow n f = true ⊢ f m = true` |
| R11 (drop the left part) | `h : allBelow n f = true ⊢ f m = true` |
| R4 | `h : (List.range n).all f = true ⊢ f m = true` |
| R7, R8 | `h : ∀ (x : Nat), x < n → f x = true ⊢ f m = true` |

**R9 · `split at h`** changes the **goal list**: one goal per arm of the `match` in `h`. In each goal
`h` holds that arm's value, and `heq✝` says which arm was taken. Placeholders:
`(f : Nat → Option Nat) (n : Nat)`. Before (from the infoview):

```text
h :
  (match f n with
    | none => false
    | some m => decide (m < 5)) =
    true
⊢ G
```

| After (goal `h_1`) | After (goal `h_2`) |
|---|---|
| `heq✝ : f n = none, h : false = true ⊢ G` | `m✝ : Nat, heq✝ : f n = some m✝, h : decide (m✝ < 5) = true ⊢ G` |

The `none` arms of `checkAt` give `h : false = true`; R13 closes those goals.

**R10 · `next m hm => …`** focuses the first goal and names its **context**'s last inaccessible
variables, in order (here `m✝`, `heq✝`). `next => …` only focuses. `rename_i m hm` names without
opening a block; the guide uses it so the result is visible.

| Before | After `rename_i m hm` |
|---|---|
| `m✝ : Nat, heq✝ : f n = some m✝ ⊢ G` | `m : Nat, hm : f n = some m, h : decide (m < 5) = true ⊢ G` |

**R11 · `obtain ⟨x, ha, hb, -⟩ := h`** changes the **context**: an `∃`/`∧` is taken apart, and `-`
drops a part. The same brackets build one: `exact ⟨w, ha, hb⟩`. Placeholders: `(A B C : Nat → Prop)`.

| Before | After |
|---|---|
| `h : ∃ x, A x ∧ B x ∧ C x ⊢ Q` | `x : Nat, ha : A x, hb : B x ⊢ Q` |

To **build** an `∃`/`∧`, write the same brackets as a term: the witness first, then one proof per
conjunct in the statement's order.

| Before `exact ⟨w, ha, hb, hc⟩` | After |
|---|---|
| `⊢ ∃ x, A x ∧ B x ∧ C x` | ∅ |

The brackets must follow how the `∧`s nest. `∧` written out nests to the right, so `⟨ha, hb, hc⟩` is
flat. But `a && b && c` means `(a && b) && c`, and R5 keeps that grouping, so its pattern nests to
the left. Placeholders: `(a b c : Bool)`.

| Before `obtain ⟨⟨ha, hb⟩, -⟩ := h` | After |
|---|---|
| `h : (a = true ∧ b = true) ∧ c = true ⊢ Q` | `ha : a = true, hb : b = true ⊢ Q` |

---

## Part 4 · `exec_typed`

Statement: if one instruction runs (`exec` gives `s'`) on a stack whose types the transfer function
accepts (giving `out`), then the new pc is one of the instruction's successors and the new stack has
types `out`. This is preservation for one instruction.

**R12 · `unfold Op.run at h`** changes the **context**: a function defined by pattern matching
becomes a `match` on ALL its arguments, one arm per equation, and the catch-all `_, _, _ => none`
last. Placeholders: `(o : Op) (l : Nat) (cs : List Cell) (c : Cfg)`.

| Before |
|---|
| `h : o.run l cs = some c ⊢ Q` |

After (from the infoview):

```text
h :
  (match o, l, cs with
    | Op.put k, l, cs => some { loc := l + 1, cells := Cell.num k :: cs }
    | Op.sum2, l, Cell.num a :: Cell.num b :: cs => some { loc := l + 1, cells := Cell.num (a + b) :: cs }
    | Op.test t, l, Cell.flag b :: cs => some { loc := if b = true then l + 1 else t, cells := cs }
    | x, x_1, x_2 => none) =
    some c
⊢ Q
```

`split at h` (R9) then gives one goal per arm, and in each the arguments have that arm's shape.

**R13 · `cases h`** on an equation between constructors. On `some a = some c` with `c` a local
variable, it changes the **goal**: `c` is replaced by `a` everywhere. On an impossible equation it
**closes** the goal. Placeholders: `(a c : Cfg)`.

| Before | After |
|---|---|
| `h : some a = some c ⊢ P c` | `⊢ P a` |
| `h : none = some c ⊢ G` | ∅ |
| `h : false = true ⊢ G` | ∅ |

**R14 · `simp [Op.sig, Cell.kind] at h`** changes the **context**: it computes the function on the
concrete shape in `h`. A successful arm leaves an equation; a mismatch turns `h` into `False`, which
**closes** the goal. Write `at h ⊢` to simplify the goal as well. Placeholders:
`(a b : Nat) (cs : List Cell) (ks : List Kind)`.

| Before | After |
|---|---|
| `h : Op.sum2.sig (List.map Cell.kind (Cell.num a :: Cell.num b :: cs)) = some ks ⊢ Q` | `h : Kind.num :: List.map Cell.kind cs = ks ⊢ Q` |
| `h : Op.sum2.sig (List.map Cell.kind (Cell.flag b :: cs)) = some ks ⊢ G` | ∅ |

**R15 · `subst h`** changes the **goal**: with `h : t = ks` and `ks` a local variable, `ks` is
replaced by `t` everywhere, and `h` and `ks` disappear.

| Before | After |
|---|---|
| `h : Kind.num :: List.map Cell.kind cs = ks ⊢ P ks` | `⊢ P (Kind.num :: List.map Cell.kind cs)` |

**R16 · `split`** changes the **goal list**: an `if c then x else y` in the goal gives a `then` goal
with `h✝ : c` and an `else` goal with `h✝ : ¬c`. Placeholders: `(b : Bool) (l t : Nat)`.

| Before | After |
|---|---|
| `⊢ P (if b = true then l + 1 else t)` | `h✝ : b = true ⊢ P (l + 1)`, `h✝ : ¬b = true ⊢ P t` |

**R17 · `all_goals (try split)`** changes the **goal list**: `try t` runs `t` and does nothing if it
fails, so only the goals with an `if` are split.

| Before | After |
|---|---|
| `⊢ P (l + 1)`, `⊢ P (if b = true then l + 1 else t)` | `⊢ P (l + 1)`, `h✝ : b = true ⊢ P (l + 1)`, `h✝ : ¬b = true ⊢ P t` |

**W3** (R12, R9, R13, R14, R15, R17, then `simp` with the hypotheses): with `l + 1 ≤ n` and every
`test` target at most `n`, a successful `run` lands at most at `n` and leaves as many cells as `sig`
gives kinds. The chain is one `<;>` line after `unfold`, and it starts from the goal below. Without
R17, `simp` leaves the `test` goal at `⊢ (if b✝ = true then l + 1 else t✝) ≤ n`.

```lean-goal
⊢ c.loc ≤ n ∧ c.cells.length = ks.length
```

---

## Part 5 · `exec_progress`

Statement: an instruction other than `halt` whose transfer function accepts the stack's types can run.
This is progress for one instruction.

**R18 · `cases o`** changes the **goal list**: one goal per constructor of `Op`. Arguments get
inaccessible names.

| Before | After |
|---|---|
| `o : Op ⊢ P o` | `k✝ : Nat ⊢ P (Op.put k✝)`, `⊢ P Op.sum2`, `t✝ : Nat ⊢ P (Op.test t✝)`, `⊢ P Op.stop` |

**R19 · `rcases cs with _ | ⟨_ | _, cs⟩`** changes the **goal list**: the list is empty, or its head
is each constructor of `Cell`. `_ | ⟨hd, tl⟩` splits the list, and the head pattern `_ | _` splits
the cell. Nest once more for a second cell. Placeholders: `(cs : List Cell)`.

| Before | After |
|---|---|
| `cs : List Cell ⊢ P cs` | `⊢ P []`, `k✝ : Nat ⊢ P (Cell.num k✝ :: cs)`, `b✝ : Bool ⊢ P (Cell.flag b✝ :: cs)` |

**W4** (R18, R19, R14 with `at h ⊢`): the converse direction, a run that succeeds had a stack whose
kinds `sig` accepts. Why one `simp` finishes every goal: after both splits the operation and the top
two cells are constructors, so `run` and `sig` each match exactly one arm and `simp` computes them. A
wrong shape makes `h` read `none = some c`, which is `False`; a right shape leaves an `∃` whose
witness is the value `sig` computed.

```lean-goal
⊢ ∃ ks, o.sig (List.map Cell.kind cs) = some ks
```

---

## Part 6 · `preservation`

Statement: in a checked program, one step from a `wf` state gives a `wf` state. It glues `check_at`
and `exec_typed` together.

**R20 · `simp only [fetchRun, ho] at h`** changes the **context**: `fetchRun`'s body is a `match` on
`ops[c.loc]?`, and with `ho : ops[c.loc]? = some o` the `match` reduces to the `some` arm. Without `at h`
(`simp only [fetchRun, ho]`) it does the same in the goal, as in `never_stuck`'s `no` branch.

| Before | After |
|---|---|
| `ho : ops[c.loc]? = some o, h : fetchRun ops c = some d ⊢ Q` | `h : o.run c.loc c.cells = some d ⊢ Q` |

**R21 · `rw [← e] at h`** changes the **context**: with `e : x = y`, every `y` in `h` becomes `x`.

| Before | After |
|---|---|
| `e : List.map Cell.kind cs = ks, h : o.sig ks = some out ⊢ Q` | `h : o.sig (List.map Cell.kind cs) = some out ⊢ Q` |

---

## Part 7 · `never_stuck`

Statement: every state reachable from `⟨0, []⟩` in a checked program is halted or can step.

**R22 · `induction hs with | here => … | more _ hf ih => …`** changes the **goal list**: one goal per
rule of the relation. The recursive rule gives the earlier derivation (named `_` here), its step
premise `hf`, and the IH `ih` for the earlier end point. Placeholders:
`(f : Nat → Option Nat) (hs : Steps f 0 b)`.

| Before | After |
|---|---|
| `hs : Steps f 0 b ⊢ Q b` | `⊢ Q 0`, `a✝ : Steps f 0 b✝, hf : f b✝ = some c✝, ih : Q b✝ ⊢ Q c✝` |

Put the induction inside `have hw : wf p ann s := by …`, so it proves the invariant only.

**R23 · `by_cases hh : o = .stop`** changes the **goal list**: the same goal twice, once with each
answer.

| Before | After |
|---|---|
| `⊢ G` | `hh : o = Op.stop ⊢ G`, `hh : ¬o = Op.stop ⊢ G` |

**R24 · `left` / `right`** changes the **goal**: pick one side of an `∨`.

| Before | After `right` |
|---|---|
| `⊢ A ∨ B` | `⊢ B` |

---

## Traps

- Write the derivation in R2 with exactly as many `.tail` as steps. With one too few, the term
  `.tail .refl rfl` fails with "Application type mismatch: The argument `rfl` has type
  `?m.32 = ?m.32` but is expected to have type `step bad { pc := 0, stack := [] } = some { pc := 2,
  stack := [Val.int 1, Val.bool true] }`": one step does not reach pc 2.
- `decide` cannot prove `¬ halted bad s`: "failed to synthesize Decidable ¬halted bad { … }", because
  `halted` is a plain `def`. Unfold it with `simp` (R3).
- `simp only [step] at h` without the lookup equation leaves `h : (match p[s.pc]? with …) = some s'`.
  Give `simp only` the equation `p[s.pc]? = some i` too (R20).
- In `exec_typed`, skip the `split` of step 4 and `simp` turns the `jz` goal into
  `(b✝ = false → t✝ = pc + 1) ∨ (b✝ = true → pc + 1 = t✝)` and stops (R16, R17).
- In `exec_progress`, split the values as well as the list (`⟨_ | _, …⟩`, R19). With `⟨_, …⟩` the
  heads stay unknown, `exec` cannot pick an arm, and `simp` leaves goals with
  `match head✝¹ with | Val.int n => Ty.int | …` inside.
- The initial state: `exact ⟨h0, ha⟩` with `ha : ann 0 = []` fails with "Application type mismatch":
  `wf` wants `List.map Val.ty { pc := 0, stack := [] }.stack = ann { pc := 0, stack := [] }.pc`, which
  is `[] = ann 0` after computing. Flip it: `ha.symm`.
- `&&` groups to the left. After R5, `check`'s first two facts sit together:
  `(0 < p.length ∧ ann 0 = []) ∧ (List.range p.length).all (checkAt p ann) = true`. A flat
  `obtain ⟨h0, ha, -⟩ := hc` binds `h0` to the whole pair and then tries to take the Bool equation
  apart: "Dependent elimination failed: Failed to solve equation `true = (List.range p.length).all
  (checkAt p ann)`". Nest the pattern the way the `∧`s nest: `⟨⟨…, …⟩, -⟩` (R11).
- `exacts [a, b]` is Mathlib's, not core's: in this file it is an "unknown tactic". Write one
  `exact` per goal.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| witness and three conjuncts | `refine ⟨…, ?_, ?_, ?_⟩` | R1 |
| a concrete run | constructors, last step outermost, `rfl` premises | R2 |
| "not this instruction" on a literal program | `simp [defs]` | R3 |
| open a definition in a hypothesis | `unfold d at h` | R4, R12 |
| Bool check → Prop facts | `simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h` | R5–R8 |
| a `match` in a hypothesis | `split at h`, then `next … => …` per goal | R9, R10 |
| take facts apart / build them | `obtain ⟨…⟩ := h` / `⟨…⟩` | R11 |
| `some a = some x`, `none = some x`, `false = true` | `cases h` | R13 |
| compute in hypotheses and the goal | `simp [defs] at h h'` and the goal | R14 |
| replace a variable by its value | `subst h` | R15 |
| an `if` in some of the goals | `all_goals (try split)` | R16, R17 |
| every instruction, every stack shape | `cases …`, then a nested `rcases` | R18, R19 |
| reduce a lookup `match` | `simp only [f, lookup_eq] at h` | R20 |
| rewrite a hypothesis backwards | `rw [← e] at h` | R21 |
| induction on reachability | `induction h with \| … => … \| … => …` | R22 |
| halted or not | `by_cases`, then `left` / `right` | R23, R24 |
| see the state | infoview | |
