# H150 · Constant-time type system: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): inductive types, pattern-matching definitions, `induction`,
`exact`, `rw`, `simp`, `rfl`, `have`. E148 and M250: the labels `Lbl` (`low`, `high`) and `Lbl.join`, memories
`Mem := String → Int`, low-equivalence `lowEq` (what the attacker can see), the update `upd`, expressions `Expr`
with `eval` and `label`, and expression noninterference `expr_ni` (given, already proved, in the spec). H149 is
the closest earlier problem: it also compares two big-step runs by rule induction; every entry it shares with
this problem is repeated here.
**New here:** a big-step semantics that also *outputs* something: a leakage trace and a cycle count. The
*constant-time* property says that the attacker's view of a run (its trace and its running time, plus the final
public variables) is the same for any two secrets. Core Lean only, no Mathlib.

The objects, all frozen in the spec:

- `Com`: `skip`, `assign x e` (`x := e`), `load x e` (`x := T[e]`, a lookup in the public table `T`), `seq c d`
  (`c; d`), `ite b c d` (run `c` when `b` is nonzero, else `d`) and `while b c` (run `c` again and again while
  `b` is nonzero).
- `Obs`, what the attacker observes, one per executed instruction: `op` (an assignment), `branch taken` (the
  outcome of a test), `addr a` (a lookup at address `a`). This is the *baseline constant-time model*: branch
  outcomes and memory addresses leak, data values do not.
- `Obs.cost cached o`: 1 cycle for `op` and `branch`; for `addr a`, 1 cycle if `cached a` (a cache hit), else 10.
  `cached : Int → Bool` is a fixed cache. `cost cached tr` is the sum over a trace `tr`.
- `Exec T cached c s t tr n`: `c`, started in memory `s`, terminates in `t`, emitting the trace `tr` and taking
  `n` cycles. One rule per way a command can run: `skip`, `assign`, `load`, `seq` (through a middle memory
  `u`), `ifTrue`/`ifFalse`, `whileFalse` (stop) and `whileTrue` (run the body to `u`, then the loop again).
- `CT Γ c`, the *constant-time type system*: guards and lookup indices are low, and a low variable only gets a
  low right-hand side. A function by recursion on `c`, so `CT Γ (c.seq d)` IS `CT Γ c ∧ CT Γ d`.
- `ct_secure`: for a `CT` program, two runs from low-equivalent memories have equal traces, equal cycle
  counts, and low-equivalent final memories. `sbox_leaks`: the table lookup `h := T[h]` on the secret `h`,
  which `CT` rejects, takes 10 cycles for one secret and 1 for another (the cache-timing attack on
  table-based AES), while the final public variables agree.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed. (In the exercise `Γ` is also the name of the labelling; in a cell
  it means "the hypotheses".)
- `P`, `Q` and `G` are "the rest of your goal". The step changes only the part shown.
- Entries use the guide's toy objects, **not** the exercise's: tags `Tag` (`pub`, `sec`) play `Lbl`; stores
  `Store := Nat → Nat` play `Mem`; `agree vis σ τ` plays `lowEq Γ s₁ s₂`; `set σ j v` plays `upd`. Toy events
  `Ev` (`tick`, `peek i`) play `Obs`, `Ev.price` plays `Obs.cost cached`, and `total` plays `cost cached`. Toy
  commands `Cmd` (`nop`, `put j v`, `both c d`, and the loop `rep i c`, which repeats `c` while cell `i` is
  nonzero) play `Com`. The toy run relation `Runs c σ τ es n` (rules `nop`, `put`, `both`, `stop`, `go`) plays
  `Exec`, with `stop`/`go` in the roles of `whileFalse`/`whileTrue`. The toy check `Ok vis c` (every loop tests
  a `pub` cell) plays `CT`. `vis₀` (cell 0 secret) plays `Γ₀`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Lbl.low`, `Lbl.high` | the labels `.low`, `.high` you write in the source |
| `Exec T cached (c.seq d) s₂ t₂ tr₂ cyc₂` | a derivation: `c; d` run from `s₂` stops in `t₂` with trace `tr₂` in `cyc₂` cycles |
| `Com.load x e` | the lookup `x := T[e]` |
| `Obs.branch true :: tr` | the trace that starts with a taken branch, then `tr` |
| `trc ++ trd` | the trace `trc` followed by the trace `trd` |
| `Obs.cost cached o` | the cycles one observation `o` costs; `simp only [Obs.cost]` computes it once `o` is a constructor (R3) |
| `hc : CT Γ (Com.load x e)` | by definition `e.label Γ = Lbl.low`: Lean accepts `hc` wherever that is expected. Likewise `CT Γ (Com.assign x e)` is an implication and can be applied, `hc hx` |
| `ihc : ∀ (s₂ t₂ : Mem) (tr₂ : List Obs) (cyc₂ : Nat), CT Γ c → lowEq Γ s s₂ → Exec … → trc = tr₂ ∧ lowEq Γ u t₂` | in `trace_eq`: the IH after `generalizing s₂ t₂ tr₂ cyc₂`. Feed it the four values (as `_`), then the check, the `lowEq` and the run (R16) |
| `s✝`, `c✝`, `tr✝` | the theorem's own variables, shadowed by the rule's names; you never need them |
| `case seq.seq`, `case ifTrue.ifFalse` | after `induction` and then `cases h₂`: first run's rule, then second run's rule |
| `(Expr.var "h").eval fun x => 0` | `eval` of the variable `h` in the all-zero memory; Lean computes it to `0` |
| `if cached₀ … = true then 1 else 10` | the cycle count of one lookup; with concrete addresses it computes |

---

## Part 1 · `cost_append` (milestone)

Statement: `cost cached (tr₁ ++ tr₂) = cost cached tr₁ + cost cached tr₂`: the cost of a trace is the sum of the
costs of its two halves. Induct on `tr₁`; in each case compute both sides one step, then finish the arithmetic.

**R1 · `induction es with | nil => … | cons e es ih => …`** changes the **goal list**: one goal for the empty
list and one for `e :: es`, with the IH `ih` for the tail. Placeholders: `(P : List Ev → Prop) (es : List Ev)`.

| Before | After |
|---|---|
| `⊢ P es` | `⊢ P []` |
| | `e : Ev, es : List Ev, ih : P es ⊢ P (e :: es)` |

**R2 · `simp only [List.nil_append]`, `simp only [List.cons_append]`** change the **goal**: an append whose first
list is known computes one step. `List.nil_append : [] ++ l = l` and
`List.cons_append : a :: as ++ bs = a :: (as ++ bs)`. Placeholders: `(e : Ev) (es fs : List Ev)`.

| Before | After |
|---|---|
| `⊢ P ([] ++ fs)` | `⊢ P fs` |
| `⊢ P (e :: es ++ fs)` | `⊢ P (e :: (es ++ fs))` |

**R3 · `simp only [total]`, then `simp only [Ev.price]`** change the **goal**: each computes one function defined
by cases, wherever its argument starts with a constructor. They are two functions, so name both: `simp only
[total, Ev.price]` does both steps at once. In the exercise: `simp only [cost, Obs.cost]`. Placeholders:
`(es : List Ev)`.

| Before | After `simp only [total]` | After `simp only [Ev.price]` |
|---|---|---|
| `⊢ P (total (Ev.tick :: es))` | `⊢ P (Ev.tick.price + total es)` | `⊢ P (2 + total es)` |

**R4 · `omega`** **closes** a goal of linear arithmetic over `Nat` or `Int`. Any other term (`total es`,
`cost cached tr`) is treated as an unknown, and linear hypotheses are used. Placeholders: `(es fs : List Ev) (n : Nat)`.

| Before | After |
|---|---|
| `h : n = total es ⊢ n + total fs + 3 = 3 + total es + total fs` | ∅ |

**W1.** `total (es ++ [Ev.tick]) = total es + 2` by R1, then `simp only [List.nil_append, total, Ev.price]` in
`nil` and `simp only [List.cons_append, total]` plus `omega` in `cons` (R2, R3, R4). `omega` reads `ih` from the
context, so `ih` need not be rewritten first.

---

## Part 2 · `cycles_of_trace` (milestone)

Statement: if `h : Exec T cached c s t tr cyc`, then `cyc = cost cached tr`: the running time is a function of
the trace alone. So equal traces give equal times, and Part 5 needs nothing else.

**R5 · `induction h with`** on a derivation changes the **goal list**: one goal per rule. Each premise of a rule
that is itself a derivation gets an IH. The names after `| rule` go to that rule's fields in the order of its
constructor: first its arguments, then its premises, then one IH per run premise. So count them out field by
field: `both` has 9 arguments (`c d σ σ' τ es₁ es₂ n₁ n₂`), 2 premises and 2 IHs, 13 names in all; in the
exercise `seq` likewise takes the 9 arguments `c d s u t trc trd nc nd`, then 2 premises, then 2 IHs. Placeholders: `(Q : Cmd → List Ev → Nat → Prop) (c : Cmd) (σ τ : Store)
(es : List Ev) (n : Nat)`.

| Before | After |
|---|---|
| `h : Runs c σ τ es n ⊢ Q c es n` | `⊢ Q Cmd.nop [] 0` |
| | `⊢ Q (Cmd.put j v) [Ev.tick] 2` |
| | `ihc : Q c es₁ n₁, ihd : Q d es₂ n₂ ⊢ Q (c.both d) (es₁ ++ es₂) (n₁ + n₂)` |
| | `hi : σ i = 0 ⊢ Q (Cmd.rep i c) [Ev.peek i] 3` |
| | `hi : σ i ≠ 0, ihc : Q c es₁ n₁, ihr : Q (Cmd.rep i c) es₂ n₂ ⊢ Q (Cmd.rep i c) (Ev.peek i :: (es₁ ++ es₂)) (n₁ + n₂ + 3)` |

In the exercise, the rules without a run premise (`skip`, `assign`, `load`, `whileFalse`) have a concrete trace,
and both sides compute to the same number: `rfl`. In `seq`, `rw` with the two IHs and `cost_append` closes the
goal. In `ifTrue`, `ifFalse` and `whileTrue`, R3 (with `cost_append` for an appended trace), then R4: `omega` uses the
IHs (`ih : n = cost cached tr`) as hypotheses, as in R4's example.

---

## Part 3 · `upd_lowEq` (milestone)

Statement: if `hs : lowEq Γ s₁ s₂` and `hv : Γ x = .low → v₁ = v₂`, then the two memories updated at `x` with
`v₁` and `v₂` are low-equivalent. This is M250's `assign_ni` with the two values left open, so the `assign` and
`load` cases of Part 4 can share it.

**R6 · `intro i hi`** changes the **goal and the context**: `intro` looks through `agree` (in the exercise
`lowEq`), which unfolds to `∀ i, vis i = Tag.pub → …`. Placeholders: `(vis : Nat → Tag) (σ τ : Store)`.

| Before | After |
|---|---|
| `⊢ agree vis σ τ` | `i : Nat, hi : vis i = Tag.pub ⊢ σ i = τ i` |

**R7 · `by_cases h : i = j`** changes the **goal list**: the same goal twice, with `h : i = j` (`case pos`) and
with `h : ¬i = j` (`case neg`). Placeholders: `(i j : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : i = j ⊢ G` |
| | `h : ¬i = j ⊢ G` |

**R8 · `simp only [set, if_pos h]`** changes the **goal**: with `h : i = j`, `set σ j v i` is the new value `v`.
In the exercise: `simp only [upd, if_pos h]`. Placeholders: `(σ : Store) (i j v : Nat)`.

| Before | After |
|---|---|
| `h : i = j ⊢ P (set σ j v i)` | `⊢ P v` |

**R9 · `simp only [set, if_neg h]`** changes the **goal**: with `h : ¬i = j`, `set σ j v i` is the old value
`σ i`. The goal closes only when its two sides become the same term (second row: in the exercise, `sbox_leaks`,
where both sides are `0`). If the two old values differ (first row: in the exercise, `upd_lowEq`, where
`s₁ y = s₂ y` is left), finish with R11. Placeholders: `(σ τ : Store) (i j v w : Nat)`.

| Before | After |
|---|---|
| `h : ¬i = j ⊢ set σ j v i = set τ j w i` | `⊢ σ i = τ i` |
| `h : ¬i = j ⊢ (fun x => 0) i = set (fun x => 0) j v i` | ∅ |

**R10 · `rw [h] at hi`** changes the **context**: with `h : i = j`, every `i` in `hi` becomes `j`.
Placeholders: `(vis : Nat → Tag) (i j : Nat)`.

| Before | After |
|---|---|
| `hi : vis i = Tag.pub ⊢ Q` | `hi : vis j = Tag.pub ⊢ Q` |

**R11 · `exact hs i hi`** **closes** the goal by feeding a hypothesis its arguments. `hs : agree vis σ τ` is a `∀`
and `hv : Γ x = Lbl.low → v₁ = v₂` an implication; both are functions, applied by writing the arguments after
them. Placeholders: `(vis : Nat → Tag) (σ τ : Store) (i : Nat)`.

| Before | After |
|---|---|
| `hs : agree vis σ τ, hi : vis i = Tag.pub ⊢ σ i = τ i` | ∅ |

---

## Part 4 · `trace_eq` (milestone, the heart of the problem)

Statement: if `hc : CT Γ c`, `hs : lowEq Γ s₁ s₂` and `c` runs from `s₁` (`h₁`) and from `s₂` (`h₂`), the two
traces are equal and the final memories low-equivalent. Induct on the first run, generalizing what the second
run fixes; in each case take the second run apart. Because `CT` makes every guard low, `expr_ni` says both runs
see the same guard value, so they take the same branch; the mixed cases are contradictions.

### Two runs at once

**R12 · `induction h generalizing σ₂ τ₂ es₂ n₂ with`** changes the **goal list**: one goal per rule of the first
run, and every IH is `∀ σ₂ τ₂ es₂ n₂, …`. `hq`, `hs` and `h₂` mention the command or the generalized values,
so they become premises of the IHs, AFTER the generalized values. In every case they also come back into the
context under their own names (`hq`, `hs`, `h₂`), now about that case's command and start memory (the After
cell shows `hq` and `h₂`). They come back after the case's own names: a case name `hc` for a run premise is
then hidden as `hc✝` by the returning check `hc` (in the exercise this costs nothing, since `trace_eq` never
uses the first run's premises, but `hc₁`, `hd₁` keep both visible). Placeholders: `(vis : Nat → Tag) (c : Cmd)
(σ τ σ₂ τ₂ : Store) (es es₂ : List Ev) (n n₂ : Nat)`. The `both` goal:

| Before | After (case `both`) |
|---|---|
| `hq : Ok vis c, hs : agree vis σ σ₂, h₂ : Runs c σ₂ τ₂ es₂ n₂ ⊢ Q τ τ₂` | `ihc : ∀ (σ₂ τ₂ : Store) (es₂ : List Ev) (n₂ : Nat), Ok vis c → agree vis σ σ₂ → Runs c σ₂ τ₂ es₂ n₂ → Q σ' τ₂, hq : Ok vis (c.both d), h₂ : Runs (c.both d) σ₂ τ₂ es₂ n₂ ⊢ Q τ τ₂` |

**R13 · `cases h₂`** when only one rule fits changes the **goal**: `Runs Cmd.nop σ₂ τ₂ es₂ n₂` holds only by
the rule `nop`, so `τ₂`, `es₂` and `n₂` are replaced by `σ₂`, `[]` and `0` everywhere. In the exercise this
is the `skip`, `assign` and `load` cases. Placeholders: `(σ₂ τ₂ : Store) (es₂ : List Ev) (n₂ : Nat)`.

| Before | After |
|---|---|
| `h₂ : Runs Cmd.nop σ₂ τ₂ es₂ n₂ ⊢ P τ₂ es₂ n₂` | `⊢ P σ₂ [] 0` |

**R14 · `cases h₂ with | rule _ … names => …`** changes the **goal list and the context**: one goal per rule
that can have built `h₂`, with its premises named. Name what you will use (the middle memory, the premises);
`_` for what Lean already knows. One rule fits `both`; two rules fit `rep`, each with its own test on the cell.
Placeholders: `(c d : Cmd) (i : Nat) (σ₂ τ₂ : Store) (es₂ : List Ev) (n₂ : Nat)`.

| Before | After |
|---|---|
| `h₂ : Runs (c.both d) σ₂ τ₂ es₂ n₂ ⊢ Q` | `h₃ : Runs c σ₂ σ₂' es₃ n₃, h₄ : Runs d σ₂' τ₂ es₄ n₄ ⊢ Q` |
| `h₂ : Runs (Cmd.rep i c) σ₂ τ₂ es₂ n₂ ⊢ G` | `h0 : σ₂ i = 0 ⊢ G` |
| | `hne : σ₂ i ≠ 0, h₃ : Runs c σ₂ σ₂' es₃ n₃, h₄ : Runs (Cmd.rep i c) σ₂' τ₂ es₄ n₄ ⊢ G` |

**R15 · `obtain ⟨hi, hc⟩ := hq`** changes the **context**: a conjunction is replaced by its two halves.
`Ok vis (Cmd.rep i c)` computes to `vis i = Tag.pub ∧ Ok vis c`, so `obtain` splits it directly (in the
exercise: `CT Γ (c.seq d)`, and `⟨hbl, hcc, hcd⟩` for the three parts of `CT Γ (Com.ite b c d)`). It also
splits a theorem's conclusion: `obtain ⟨htr, ht⟩ := trace_eq …`. Placeholders: `(vis : Nat → Tag) (i : Nat) (c : Cmd)`.

| Before | After |
|---|---|
| `hq : Ok vis (Cmd.rep i c) ⊢ Q` | `hi : vis i = Tag.pub, hc : Ok vis c ⊢ Q` |

**R16 · `obtain ⟨he, ht⟩ := ih _ _ _ _ hq hs h₂`** changes the **context**: the IH, fed its arguments, gives its
two conclusions. The generalized values come FIRST; `_` lets Lean read them off the run that follows. Then the
check, the `agree` (`lowEq`), the second run. Placeholders: as R12.

| Before | After |
|---|---|
| `h₂ : Runs c σ₂ τ₂ es₂ n₂ ⊢ Q` | `he : es = es₂, ht : agree vis σ' τ₂ ⊢ Q` |

**R17 · `exact absurd h0 hne`** **closes** the goal from `h0 : A` and `hne : ¬A`. `x ≠ 0` is `¬(x = 0)`, so
the `=` fact goes first and the `≠` fact second. Placeholders: `(σ₂ : Store) (i : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `hne : σ₂ i ≠ 0, h0 : σ₂ i = 0 ⊢ G` | ∅ |

**R18 · `exact ⟨rfl, hs⟩`** **closes** `A ∧ B` from its two halves (the anonymous constructor). `rfl` proves an
equation whose sides are the same. `⟨_, _⟩` also builds what a definition computes to a conjunction: when the IH
for the rest of a loop asks for `CT Γ (Com.while b c)` again, give it `⟨hbl, hcc⟩`. Placeholders:
`(vis : Nat → Tag) (σ σ₂ : Store) (es : List Ev) (i : Nat) (c : Cmd)`.

| Before | After |
|---|---|
| `hs : agree vis σ σ₂ ⊢ es = es ∧ agree vis σ σ₂` | ∅ |
| `hi : vis i = Tag.pub, hc : Ok vis c ⊢ Ok vis (Cmd.rep i c)` | ∅ |

### Worked combinations

**W2: two runs of `both`, with the IHs given.** Invert the second run (R14), feed each IH (R16; the second IH
gets the `agree` that the first produced, at the middle stores), rewrite both trace equations into the goal with
`rw`, then R18:

```lean-goal
⊢ es₁ ++ es₂ = fs ∧ agree vis τ τ₂
```

**W3: two runs of `rep` on a public cell.** With `hg : σ i = σ₂ i` (from `expr_ni` in the exercise), the case
where the second run stops (`h0 : σ₂ i = 0`) but the first went on (`hne : σ i ≠ 0`) is impossible:
`rw [hg] at hne` (R10), then R17.

---

## Part 5 · `ct_secure`

Statement: `tr₁ = tr₂ ∧ cyc₁ = cyc₂ ∧ lowEq Γ t₁ t₂`. No new entries: split `trace_eq`'s conclusion with R15, give
the two parts you have with `refine ⟨htr, ?_, ht⟩` (TACTIC_STATES), and for the cycles rewrite each count with
`cycles_of_trace` (fed its run), then with `htr`. The goal after the two `cycles_of_trace` rewrites is
`cost cached tr₁ = cost cached tr₂`; `htr` makes the two sides the same, and `rw` closes it.

---

## Part 6 · `sbox_leaks`

Statement: there are two low-equivalent memories on which `sbox` (`h := T[h]`) runs with low-equivalent results
but different cycle counts, under the cache `cached₀` that holds only address 0. The secret is the lookup
address. You give the two starting memories and both runs; Lean computes the rest.

**R19 · `refine ⟨σ, _, _, _, ?_, run⟩`** changes the **goal**: an `∃` with several witnesses becomes the parts
marked `?_`. A `_` asks Lean to find that witness from the rest, here from the type of `run`; a `?_` is left as a
goal. Placeholders: `(σ : Store) (P : Store → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ σ' τ es n, P σ' ∧ Runs (Cmd.put 0 1) σ' τ es n` | `⊢ P σ` |

**R20 · `Runs.put j v σ`**: a rule is a function from its arguments (and premises) to its conclusion,
`Runs.put j v σ : Runs (Cmd.put j v) σ (set σ j v) [Ev.tick] 2`. A rule with premises takes them too:
`Runs.stop i c σ h0`. In the exercise: `Exec.load x e s`. Use it as a witness of a run (R19) or to finish.
Placeholders: `(j v : Nat) (σ : Store)`.

| Before | After |
|---|---|
| `k : ∀ (τ : Store) (es : List Ev) (n : Nat), Runs (Cmd.put j v) σ τ es n → Q ⊢ Q` | ∅ |

**R21 · `cases hy`** on an impossible computed equation **closes** the goal. `vis₀ 0` computes to `Tag.sec`
(`0 = 0` is decided by computation), and `Tag.sec = Tag.pub` equates two different constructors, so no case is
left. The argument must be concrete: move `hy` to the cell first (R10). Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `hy : vis₀ 0 = Tag.pub ⊢ G` | ∅ |

**W4: a loop on a secret cell leaks through its step count.** `rep 0 (put 0 0)` on two stores that differ only
in the secret cell 0: R19 with both runs built by R20, then the `agree` goal by R6, R7, R10, R21, R9, and the
counts by `decide`. After the `refine`:

```lean-goal
⊢ agree vis₀ (fun x => 0) (set (fun x => 0) 0 1)
⊢ 3 ≠ 2 + 3 + 3
```

In the exercise the last goal is two `if cached₀ … then 1 else 10` with concrete addresses; `decide` evaluates them.

---

## Traps

- **Generalize the second run.** With plain `induction h₁ with`, the IHs speak about the original `s₂ t₂ tr₂ cyc₂`
  only, and in `seq` the second run of `d` starts at the middle memory `u₂`. Feeding the IH then fails with
  "Function expected at ihc ?m… but this term has type trc = trc₂ ++ trd₂ ∧ lowEq Γ u t₂". Use
  `generalizing s₂ t₂ tr₂ cyc₂` (R12).
- **IH arguments come in binder order.** After `generalizing`, the IH starts with the four generalized values:
  `ihc _ _ _ _ hcc hs hc₂`. Starting with the check (`ihc hcc hs hc₂`) fails with "Application type mismatch: The
  argument hcc has type CT Γ c … but is expected to have type Mem".
- **Name the second run's premises.** A bare `cases h₂` leaves them as inaccessible `a✝`; using `hc₂` afterwards
  fails with "Unknown identifier `hc₂`". Write `cases h₂ with | seq _ _ _ u₂ _ … hc₂ hd₂ => …` (R14).
- **`obtain` uses up what it splits.** In `whileTrue`, after `obtain ⟨hbl, hcc⟩ := hc`, passing `hc` to the loop's
  IH fails with "Unknown identifier `hc`". Rebuild it: `⟨hbl, hcc⟩` (R18).
- **Make the two sides equal before `rfl`.** In `load`, the traces are `[Obs.addr (e.eval s)]` and
  `[Obs.addr (e.eval s₂)]`, and the stored values `T (e.eval s)` and `T (e.eval s₂)`. Without the
  `rw [expr_ni …]` that turns `e.eval s` into `e.eval s₂`, the value premise `fun _ => rfl` fails with "Type
  mismatch … expected to have type T (e.eval s) = T (e.eval s₂)". In `seq`, without `rw` with both trace
  equations, `⟨rfl, ht⟩` fails with "Application type mismatch … expected to have type trc ++ trd = trc₂ ++ trd₂".
- **`rfl` does not prove `lowEq`.** In `skip`, `⟨rfl, rfl⟩` fails with "Application type mismatch … expected to
  have type lowEq Γ s s₂". The second half is `hs` itself.
- **`absurd` takes the plain fact first.** `absurd hb hb₂` with `hb : b.eval s₂ ≠ 0` and `hb₂ : b.eval s₂ = 0` fails
  with "Application type mismatch: The argument hb₂ has type b.eval s₂ = 0 but is expected to have type
  ¬b.eval s₂ ≠ 0". Write `absurd hb₂ hb` (R17). The roles swap when the SECOND run took the branch
  (ifFalse/ifTrue, whileFalse/whileTrue): there `hb` is the `= 0` fact, so `absurd hb hb₂`.
- **Name `Obs.cost` too.** In `cycles_of_trace`, `simp only [cost]` alone leaves `Obs.cost cached (Obs.branch true)`,
  which `omega` treats as an unknown: "omega could not prove the goal". Use `simp only [cost, Obs.cost]` (R3). In
  `seq` and `whileTrue`, `cost (trc ++ trd)` also needs `cost_append`: in `seq`, `rw [ihc, ihd]` alone leaves
  `cost cached trc + cost cached trd = cost cached (trc ++ trd)`; in `whileTrue`, `omega` fails on the unknown
  `cost cached (trc ++ trw)`.
- **`cases hy` needs a concrete variable.** In `sbox_leaks`, `cases hy` on `hy : Γ₀ y = Lbl.low` before
  `rw [h] at hy` fails with "Dependent elimination failed: Failed to solve equation Lbl.low = Decidable.rec …":
  Lean cannot compute `Γ₀ y` for an unknown `y`.
- **`decide` cannot prove a `lowEq`.** It quantifies over all strings: "failed to synthesize Decidable (lowEq Γ₀ …)",
  and once `T` appears, "Expected type must not contain free variables". Open it with `intro y hy` (R6).
- **Banned:** `grind`, `try?` and `simp_all`, the rule for every information-flow problem in this topic.
  `induction h₁ generalizing s₂ t₂ tr₂ cyc₂ <;> cases h₂ <;> grind [CT, lowEq, upd, cost, expr_ni]` closes
  `ct_secure` on its own.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induct on a list | `induction … with \| nil => … \| cons … ih => …` | R1 |
| compute an append, a recursive function | `simp only [List.nil_append / List.cons_append, f, g]` | R2, R3 |
| finish linear arithmetic | `omega` | R4 |
| induct on a run | `induction … with \| rule args… ihs… => …` | R5 |
| … comparing it with a second run | `induction … generalizing … with` | R12 |
| invert the second run: the result fixed / one or more rules | `cases …` / `cases … with \| rule _ … names => …` | R13, R14 |
| open `lowEq` | `intro y hy` | R6 |
| the updated variable or another one | `by_cases`, `rw [h] at …`, `simp only [upd, if_pos h]` / `if_neg h` | R7, R10, R8, R9 |
| feed a hypothesis, IH or theorem | `exact … args…` / `obtain ⟨…, …⟩ := … _ _ _ _ args…` | R11, R16 |
| split a check or a conclusion | `obtain ⟨…, …⟩ := …` | R15 |
| the two runs disagree on a low guard | `rw [… ] at …`, `exact absurd … …` | R10, R17 |
| build a conjunction or a check | `⟨…, …⟩` | R18 |
| give witnesses, some found by Lean | `refine ⟨…, _, ?_, …⟩` | R19 |
| a run as a term | `Rule.name args…` | R20 |
| an impossible computed label | `cases …` | R21 |
| concrete numbers differ | `decide` | TACTIC_STATES |
| see the state | infoview | |
