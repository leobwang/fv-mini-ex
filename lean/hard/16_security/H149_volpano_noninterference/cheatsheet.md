# H149 · Volpano noninterference: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): inductive types, pattern-matching definitions, `induction`,
`exact`, `rw`, `simp`, `rfl`, `have`. E148, M250 and M251: the labels `Lbl` (`low`, `high`) and `Lbl.join`
(written `⊔`), memories `Mem := String → Int`, low-equivalence `lowEq`, the update `upd`, expressions `Expr` with
`eval` and `label`, expression noninterference `expr_ni` (given, already proved, in the spec), and M251's two
ideas: the *pc label* and *confinement* (code that runs in a secret context never changes a public variable).
**New here:** loops, and with them two *inductive relations* in place of M251's total `run` and Bool checker:
a *big-step semantics* `BigStep` and a *type system* `WT`. A proof about a derivation of such a relation goes by
*rule induction* (induction over the rules that built it), and reads a derivation's premises off by *inversion*
(`cases`). Two runs are compared by inducting on the first and inverting the second. Core Lean only, no Mathlib.

The objects, all frozen in the spec:

- `Com`: M251's `skip`, `assign x e` (`x := e`), `seq c d` (`c; d`) and `ite b c d` (run `c` when `b` is
  nonzero, else `d`), plus `whileDo b c`: run `c` again and again while `b` is nonzero. (`while` is a Lean
  keyword, hence the name.)
- `BigStep c s t`: `c`, started in memory `s`, terminates in memory `t`. One rule per way a command can run:
  `skip`, `assign`, `seq` (through a middle memory `s'`), `iteT`/`iteF` (guard nonzero / zero), `whileF` (guard
  zero: stop, `t = s`) and `whileT` (guard nonzero: run the body to `s'`, then the whole loop again from `s'`). A
  loop that never stops has no derivation at all.
- `WT Γ pc c` (*Volpano-Smith-Irvine typing*): `c` is well typed in a context of label `pc`. `x := e` needs
  `pc ⊔ label e ⊑ Γ x`; with two labels that reads `Γ x = low → pc ⊔ label e = low`. The body of an `ite` or
  `whileDo` with guard `b` is typed at `pc ⊔ label b`: under a secret guard, the context is secret.
- `volpano_ni` is *termination-insensitive noninterference*: if `c` is typed at `low`, both runs terminate,
  and the starting memories are low-equivalent, the final memories are low-equivalent. It says nothing about a
  run that does not terminate.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed. (In the exercise `Γ` is also the name of the labelling; in a cell
  it means "the hypotheses".)
- `P`, `Q` and `G` are "the rest of your goal". The step changes only the part shown.
- Entries use the guide's toy objects, **not** the exercise's: tags `Tag` (`pub`, `sec`) play `Lbl`;
  `a.both b` plays `join`; stores `Store := Nat → Nat` play `Mem`; `agree vis σ τ` plays `lowEq Γ s₁ s₂`;
  `set σ j v` plays `upd`. Toy commands `Cmd` (`nop`, `put j v`, `both c d`, and the loop `rep i c`, which repeats
  `c` while cell `i` is nonzero) play `Com`. The toy run relation `Runs c σ τ` (rules `nop`, `put`, `both`, `stop`,
  `go`) plays `BigStep`, with `stop`/`go` in the roles of `whileF`/`whileT`. The toy checking relation
  `Quiet vis t c` (a write to a `pub` cell needs `t = pub`; a loop body is checked at `t.both (vis i)`) plays `WT`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Lbl.low`, `Lbl.high` | the labels `.low`, `.high` you write in the source |
| `BigStep (c.seq d) s t` | a derivation: `c; d` run from `s` stops in `t` |
| `Com.whileDo b c` | the loop `whileDo b c` |
| `WT Γ Lbl.high c` | `c` is well typed in a secret context |
| `WT Γ (Lbl.low.join (b.label Γ)) c` | the body of a guard `b`, typed at `low ⊔ label b`; once `b.label Γ` is known, `simp only [hb, Lbl.join]` computes it (R16) |
| `ihc : WT Γ Lbl.high c → lowEq Γ s s'` | in `confine`: the IH. `hc` mentioned the command, so it became the premise (R1) |
| `ihc : ∀ (s₂ t₂ : Mem), WT Γ Lbl.low c → BigStep c s₂ t₂ → lowEq Γ s s₂ → lowEq Γ s' t₂` | in `volpano_ni`: the IH after `generalizing s₂ t₂`. Feed it the second run's memories first, then the typing, the run and the `lowEq` (R10) |
| `s✝`, `t✝`, `c✝` | the theorem's own `s`, `t`, `c`, shadowed by the rule's names; you never need them |
| `case iteT`, `case whileT` | after `induction`: the goal for that rule |
| `case high`, `case low` | after `cases hb : b.label Γ with`: the goal with `hb : b.label Γ = Lbl.high`, resp. `Lbl.low` (R15) |

---

## Part 1 · `confine` (milestone 1)

Statement: if `hc : WT Γ .high c` and `h : BigStep c s t`, then `lowEq Γ s t`. A command typed in a secret context
never changes a public variable, however many times its loops run. You induct on the run `h`; at each rule, you
read the typing of the parts off `hc`.

**R1 · `induction h with`** on a derivation changes the **goal list**: one goal per rule. Each premise of a rule
that is itself a derivation gets an IH. A hypothesis that mentions the command (here `hq`, in the exercise `hc`)
is moved into every goal and becomes a premise of every IH: `ihc : Quiet vis t c → …`. Placeholders:
`(vis : Nat → Tag) (t : Tag) (Q : Cmd → Store → Store → Prop) (c : Cmd) (σ τ : Store)`.

| Before | After |
|---|---|
| `hq : Quiet vis t c, h : Runs c σ τ ⊢ Q c σ τ` | `hq : Quiet vis t Cmd.nop ⊢ Q Cmd.nop σ σ` |
| | `hq : Quiet vis t (Cmd.put j v) ⊢ Q (Cmd.put j v) σ (set σ j v)` |
| | `ihc : Quiet vis t c → Q c σ σ', ihd : Quiet vis t d → Q d σ' τ, hq : Quiet vis t (c.both d) ⊢ Q (c.both d) σ τ` |
| | `hi : σ i = 0, hq : Quiet vis t (Cmd.rep i c) ⊢ Q (Cmd.rep i c) σ σ` |
| | `hi : σ i ≠ 0, ihc : Quiet vis t c → Q c σ σ', ihr : Quiet vis t (Cmd.rep i c) → Q (Cmd.rep i c) σ' τ, hq : Quiet vis t (Cmd.rep i c) ⊢ Q (Cmd.rep i c) σ τ` |

The last row is the loop rule: one IH for the body (`ihc`) and one for the rest of the loop (`ihr`), whose premise
is the typing of the whole loop again.

**R2 · `cases hq with | rep _ _ _ hc => …`** on a typing changes the **context** (*inversion*). The command in
`hq` is a known constructor, so only the rule for that constructor can have built it: `cases` gives that rule's
premises, and `hq` itself is gone. Write `_` for the arguments Lean already knows. In the exercise:
`cases hc with | seq _ _ _ hc₁ hc₂ => …`, `| ite _ _ _ _ hc₁ hc₂ => …`, `| assign _ _ _ hflow => …`.
Placeholders: `(vis : Nat → Tag) (t : Tag) (i : Nat) (c : Cmd)`.

| Before | After |
|---|---|
| `hq : Quiet vis t (Cmd.rep i c) ⊢ Q` | `hc : Quiet vis (t.both (vis i)) c ⊢ Q` |

**R3 · `cases hp hj`** on an impossible equation closes the **goal**. `hp hj : Tag.sec.both a = Tag.pub`, and
`Tag.sec.both a` computes to `Tag.sec` (`both` matches on its FIRST argument): two different constructors, so
no case is left. In the exercise: `cases hflow hy`, where `hflow hy : Lbl.high.join (e.label Γ) = Lbl.low`.
Placeholders: `(vis : Nat → Tag) (j : Nat) (a : Tag) (G : Prop)`.

| Before | After |
|---|---|
| `hp : vis j = Tag.pub → Tag.sec.both a = Tag.pub, hj : vis j = Tag.pub ⊢ G` | ∅ |

**R4 · `intro i hi`** changes the **goal and the context**: `intro` looks through `agree` (in the exercise
`lowEq`), which unfolds to `∀ i, vis i = Tag.pub → …`. Placeholders: `(vis : Nat → Tag) (σ τ : Store)`.

| Before | After |
|---|---|
| `⊢ agree vis σ τ` | `i : Nat, hi : vis i = Tag.pub ⊢ σ i = τ i` |

**R5 · `by_cases h : i = j`** changes the **goal list**: the same goal twice, with `h : i = j` (`case pos`) and
with `h : ¬i = j` (`case neg`). Placeholders: `(i j : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : i = j ⊢ G` |
| | `h : ¬i = j ⊢ G` |

**R6 · `rw [h] at hi`** changes the **context**: with `h : i = j`, every `i` in `hi` becomes `j`.
Placeholders: `(vis : Nat → Tag) (i j : Nat) (Q : Prop)`.

| Before | After |
|---|---|
| `hi : vis i = Tag.pub ⊢ Q` | `hi : vis j = Tag.pub ⊢ Q` |

**R7 · `simp only [set, if_neg h]`** changes the **goal**: `simp only [set]` unfolds `set σ j v i` to
`if i = j then v else σ i`, and `if_neg h` (`h : ¬c` gives `(if c then t else e) = e`) picks the `else` branch.
When both sides then agree (`s y = s y`), the goal closes. In the exercise: `simp only [upd, if_neg h]`.
Placeholders: `(σ : Store) (i j v : Nat) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `h : ¬i = j ⊢ P (set σ j v i)` | `⊢ P (σ i)` |

**R8 · `exact h₁.trans h₂`, `h.symm`** close an equation by chaining: `h₁.trans h₂ : a = c` from `h₁ : a = b`
and `h₂ : b = c` (`Eq.trans`); `h.symm : b = a` from `h : a = b` (`Eq.symm`). On a `lowEq` hypothesis, feed
it first: `(k₁ y hy).symm`, since `k₁` itself is a `∀`. Placeholders: `(a b c : Nat)`.

| Before | After |
|---|---|
| `h₁ : b = a, h₂ : b = c ⊢ a = c` | ∅ |

**R9 · `have k := ih hq`** changes the **context**: a `∀`/`→` hypothesis fed its arguments, in the order of its
binders. A proved theorem (`expr_ni`, `confine`, `ni_high`) is fed the same way, and `exact ih hq` closes the
goal directly when the result is the goal. Placeholders: `(vis : Nat → Tag) (t : Tag) (c : Cmd) (σ τ : Store)`.

| Before | After |
|---|---|
| `⊢ agree vis σ τ` | `k : agree vis σ τ ⊢ agree vis σ τ` |

In the `whileT` case, feed `ihw hc` BEFORE you invert `hc`: `cases hc` removes `hc` (R2, Traps).

W1 in the guide inverts a check and chains two IHs (R2, R4, R8):

| Before | After |
|---|---|
| `ih₁ : Quiet vis Tag.sec c → agree vis σ σ', ih₂ : Quiet vis Tag.sec d → agree vis σ' τ, hq : Quiet vis Tag.sec (c.both d) ⊢ agree vis σ τ` | ∅ |

---

## Part 2 · `ni_high` (milestone 2)

Statement: two runs of the same command `c`, typed at `high`, from low-equivalent memories end in low-equivalent
memories. No induction: by `confine`, each run leaves its own low part unchanged (R9), so for a low `y` the chain
`t₁ y = s₁ y = s₂ y = t₂ y` holds (R4, R8). This is the high-guard case of `volpano_ni`, where the two runs may
take different branches or loop a different number of times.

W4 in the guide chains three `agree`s for four stores (R4, R8):

| Before | After `intro i hi` |
|---|---|
| `h₁ : agree vis σ σ', hs : agree vis σ τ, h₂ : agree vis τ τ' ⊢ agree vis σ' τ'` | `i : Nat, hi : vis i = Tag.pub ⊢ σ' i = τ' i` |

---

## Part 3 · `volpano_ni`

Statement: `WT Γ .low c → BigStep c s₁ t₁ → BigStep c s₂ t₂ → lowEq Γ s₁ s₂ → lowEq Γ t₁ t₂`. Induct on the first
run, and in each case invert the second run: it ran the same command, so only the rules for that command are left.

**R10 · `induction h generalizing σ₂ τ₂ with`** changes the **goal list**: one goal per rule, and every IH is
quantified over the second run's stores again (`∀ (σ₂ τ₂ : Store), …`), so it can be used at another store,
such as the middle store of the second run. The hypotheses that mention `σ₂`, `τ₂` or the command (`h₂`, `hs`;
in the exercise also `hwt`) become premises of the IHs, after the stores. Placeholders:
`(vis : Nat → Tag) (Q : Store → Store → Prop) (c : Cmd) (σ τ σ₂ τ₂ : Store)`.

| Before | After |
|---|---|
| `h : Runs c σ τ, h₂ : Runs c σ₂ τ₂, hs : agree vis σ σ₂ ⊢ Q τ τ₂` | `h₂ : Runs Cmd.nop σ₂ τ₂, hs : agree vis σ σ₂ ⊢ Q σ τ₂` |
| | `ihc : ∀ (σ₂ τ₂ : Store), Runs c σ₂ τ₂ → agree vis σ σ₂ → Q σ' τ₂, ihd : ∀ (σ₂ τ₂ : Store), Runs d σ₂ τ₂ → agree vis σ' σ₂ → Q τ τ₂, h₂ : Runs (c.both d) σ₂ τ₂ ⊢ Q τ τ₂` |
| | `ihc : ∀ (σ₂ τ₂ : Store), Runs c σ₂ τ₂ → agree vis σ σ₂ → Q σ' τ₂, ihr : ∀ (σ₂ τ₂ : Store), Runs (Cmd.rep i c) σ₂ τ₂ → agree vis σ' σ₂ → Q τ τ₂, h₂ : Runs (Cmd.rep i c) σ₂ τ₂ ⊢ Q τ τ₂` |

(The `put` and `stop` goals are left out of the table.)

**R11 · `cases h₂`** when the only rule fixes the result changes the **goal**: `Runs .nop σ₂ τ₂` holds only by the
rule `nop`, whose result is its start, so `τ₂` is replaced by `σ₂` everywhere and `h₂` is gone. In the exercise:
`skip` (`t₂` becomes `s₂`) and `assign` (`t₂` becomes `upd s₂ x (e.eval s₂)`). Placeholders:
`(σ₂ τ₂ : Store) (P : Store → Prop)`.

| Before | After |
|---|---|
| `h₂ : Runs Cmd.nop σ₂ τ₂ ⊢ P τ₂` | `⊢ P σ₂` |

**R12 · `cases h₂ with | both _ _ _ σ₂' _ h₃ h₄ => …`** changes the **context**: one rule fits, and you name its
middle store and its premises. Placeholders: `(c d : Cmd) (σ₂ τ₂ : Store) (Q : Prop)`.

| Before | After |
|---|---|
| `h₂ : Runs (c.both d) σ₂ τ₂ ⊢ Q` | `σ₂' : Store, h₃ : Runs c σ₂ σ₂', h₄ : Runs d σ₂' τ₂ ⊢ Q` |

W2 in the guide finishes such a step with the IHs given (R12, R9): the IH for `c` at `σ₂`, `σ₂'` gives the
`agree` that the IH for `d` needs at `σ₂'`.

| Before | After |
|---|---|
| `h₂ : Runs (c.both d) σ₂ τ₂, hs : agree vis σ σ₂ ⊢ agree vis τ τ₂` | ∅ |

**R13 · `cases h₂ with | stop … | go …`** changes the **goal list**: both loop rules conclude
`Runs (Cmd.rep i c) …`, so both stay, each with its own test on the cell. In the exercise the same holds for
`iteT`/`iteF` and for `whileF`/`whileT`. Placeholders: `(i : Nat) (c : Cmd) (σ₂ τ₂ : Store) (G : Prop)`.

| Before | After |
|---|---|
| `h₂ : Runs (Cmd.rep i c) σ₂ τ₂ ⊢ G` | `h0 : σ₂ i = 0 ⊢ G` |
| | `σ₂' : Store, hne : σ₂ i ≠ 0, h₃ : Runs c σ₂ σ₂', h₄ : Runs (Cmd.rep i c) σ₂' τ₂ ⊢ G` |

**R14 · `simp only [set, if_pos h]`** changes the **goal**: as R7, but `h : c` picks the `then` branch. In the
exercise: `simp only [upd, if_pos h]` in the `assign` case. Placeholders as in R7.

| Before | After |
|---|---|
| `h : i = j ⊢ P (set σ j v i)` | `⊢ P v` |

### The guard: public or secret

**R15 · `cases hb : vis i with | pub => … | sec => …`** changes the **goal list**: one goal per value, each
with the equation `hb`. In the exercise: `cases hb : b.label Γ with | high => … | low => …`. Placeholders:
`(vis : Nat → Tag) (i : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hb : vis i = Tag.pub ⊢ G` |
| | `hb : vis i = Tag.sec ⊢ G` |

**R16 · `simp only [hb, Tag.both] at h₁ h₂`** changes the **context**: in both hypotheses, rewrite with `hb`,
then compute `both`. In the exercise: `simp only [hb, Lbl.join] at hw₁ hw₂` turns `WT Γ (Lbl.low.join (b.label Γ)) c`
into `WT Γ Lbl.high c` (high guard) or `WT Γ Lbl.low c` (low guard). Placeholders:
`(vis : Nat → Tag) (i : Nat) (c d : Cmd) (Q : Prop)`.

| Before | After |
|---|---|
| `hb : vis i = Tag.sec, h₁ : Quiet vis (Tag.pub.both (vis i)) c, h₂ : Quiet vis (Tag.pub.both (vis i)) d ⊢ Q` | `h₁ : Quiet vis Tag.sec c, h₂ : Quiet vis Tag.sec d ⊢ Q` |

**High guard.** The runs may take different branches, so no IH applies (Traps). Use `ni_high` on the WHOLE
command. It needs the whole first run and the whole command typed at `high`, and the case only gives their parts:

**R17 · a rule used as a function** builds a derivation, here passed straight to `k`. Each rule is a function
from its arguments and premises to its conclusion; `_` lets Lean fill the arguments from the premises and the
expected type. A premise whose label still has to compute is accepted as it is: `.rep _ _ _ hc` wants
`Quiet vis (Tag.sec.both (vis i)) c`, and Lean computes that to `Quiet vis Tag.sec c`, the type of `hc`. In the
exercise: `(.iteT _ _ _ _ _ hne hct)` for the first run and `(.ite _ _ _ _ hw₁ hw₂)` for the typing at
`Lbl.high` (after R16). The second run is `h₂`, still whole: do not invert it in this case. Placeholders:
`(i : Nat) (c : Cmd) (σ σ' τ : Store) (vis : Nat → Tag) (P : Prop)`.

| Before | After |
|---|---|
| `hi : σ i ≠ 0, h₁ : Runs c σ σ', h₂ : Runs (Cmd.rep i c) σ' τ, hc : Quiet vis Tag.sec c ⊢ P` | ∅ |

**Low guard.** `expr_ni` gives `hbe : b.eval s = b.eval s₂` (R9), so the second run took the same rule as the
first. Invert `h₂` with both rules (R13); the other rule is impossible:

**R18 · `rw [hg] at hne`, then `exact absurd h0 hne`** closes the **goal**. With `hg : σ i = σ₂ i`, the first
run's test `hne : σ i ≠ 0` becomes `σ₂ i ≠ 0`, which contradicts the second run's `h0 : σ₂ i = 0`; `absurd h0 hne`
proves any goal from `h0 : A` and `hne : ¬A`. Rewrite whichever test is about `s` (the first run). Placeholders:
`(σ σ₂ : Store) (i : Nat) (G : Prop)`.

| Before | After `rw [hg] at hne` | After `exact absurd h0 hne` |
|---|---|---|
| `hne : σ i ≠ 0, h0 : σ₂ i = 0 ⊢ G` | `hne : σ₂ i ≠ 0 ⊢ G` | ∅ |

W3 in the guide does both rules of a second `rep` run on a cell the two stores agree on (R13, R18):

| Before | After |
|---|---|
| `hne : σ i ≠ 0, hg : σ i = σ₂ i, h₂ : Runs (Cmd.rep i c) σ₂ τ₂ ⊢ G` | ∅ |

In the matching rule, compute the body's typing with R16, then feed the IHs as in W2. In `whileT` the IH for
the rest of the loop also wants the loop's own typing `hwt`, which you inverted to get the body's: keep a copy.

## Traps

- **`rfl` does not prove `lowEq`.** In `confine`'s `skip` case, `rfl` on `lowEq Γ s s` fails with "No `[refl]`
  lemma registered for relation lowEq Γ". Open it first (`intro y hy`, R4), then `rfl`.
- **Generalize the second run's memories.** With plain `induction h₁ with`, the IHs speak about the original
  `s₂ t₂` only. In `seq`, the second run of `d` starts at the middle memory `s₂'`, and feeding it fails with
  "Application type mismatch" (`BigStep d s₂' t₂` given, `BigStep d s₂ t₂` expected). Use `generalizing s₂ t₂` (R10).
- **IH arguments come in binder order.** After `generalizing s₂ t₂` the IH starts with the two memories:
  `ihd s₂' t₂ hw₂ hdt₂ …`. Starting with the typing (`ihd hw₂ …`) fails with "Application type mismatch": a
  `WT …` given where a `Mem` is expected.
- **`cases` removes what it inverts.** In `confine`'s `whileT` case, using `ihw hc` after `cases hc with …`
  fails with "Unknown identifier `hc`". Feed `ihw hc` first (R9). In `volpano_ni`'s `whileT` case, copy `hwt`
  (`have hwt' := hwt`) before inverting it, for the IH for the rest of the loop.
- **Compute the body's typing before using it.** After inverting `hwt`, the body's typing is
  `WT Γ (Lbl.low.join (b.label Γ)) c`. Fed to an IH as it is, it fails with "Application type mismatch" (expected
  `WT Γ Lbl.low c`); used for the `high` typing in R17, it fails the same way (expected
  `WT Γ (Lbl.high.join …) …`). `simp only [hb, Lbl.join] at …`
  (R16) first. `join` matches on its FIRST argument, so both `Lbl.low.join l` (to `l`) and `Lbl.high.join _`
  (to `Lbl.high`) compute on their own. What is missing here is `b.label Γ = Lbl.low`, which only `hb` supplies.
  That is why `assign` needs no `simp`: `hflow hy : Lbl.low.join (e.label Γ) = Lbl.low` is accepted where
  `expr_ni` wants `e.label Γ = Lbl.low`. And in `confine` the context is `Lbl.high`, so no step is needed.
- **High guard: the IHs do not apply.** The two runs may take different branches (`iteT` against `iteF`), or a
  loop may run a different number of times, so there is no IH relating them. That is what `ni_high` is for, on the
  whole command (R17), with `h₂` left whole.
- **`symm` needs an equation.** `k₁.symm` on `k₁ : lowEq Γ s₁ t₁` fails: `k₁` is a `∀`. Use `(k₁ y hy).symm` (R8).
- **Banned:** `grind`, `try?` and `simp_all`, the rule for every information-flow problem in this topic.
  `induction h <;> grind [lowEq, upd, Lbl.join, WT]` closes `confine` on its own.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induct on a run | `induction … with \| rule args… ihs… => …` | R1 |
| … comparing it with a second run | `induction … generalizing … with` | R10 |
| read the premises off a typing | `cases … with \| rule _ … names => …` | R2 |
| invert the second run: one rule / the result fixed / two rules | `cases … with` / `cases …` | R12, R11, R13 |
| an impossible computed equation | `cases …` | R3 |
| open `lowEq` | `intro y hy` | R4 |
| the assigned variable or another one | `by_cases`, `rw [h] at …`, `simp only [upd, if_pos h]` / `if_neg h` | R5, R6, R14, R7 |
| chain equations | `….trans …`, `(… y hy).symm` | R8 |
| feed a hypothesis, IH or theorem | `have … := … args…` / `exact … args…` | R9 |
| case on the guard's label, keeping the equation | `cases hb : … with \| high => … \| low => …` | R15 |
| compute a typing once the label is known | `simp only [hb, Lbl.join] at …` | R16 |
| build a whole run or typing from its parts | `(.rule _ … premises…)` | R17 |
| the two runs disagree on a low guard | `rw [hbe] at …`, `exact absurd … …` | R18 |
| keep a hypothesis you are about to invert | `have … := …` | TACTIC_STATES |
| see the state | infoview | |
