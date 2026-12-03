# M251 · Implicit flows and the pc label: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): inductive types, pattern-matching definitions, `induction`,
`exact`, `rw`, `simp`, `rfl`, `have`. E148 and M250: the labels `Lbl` (`low`, `high`) and `Lbl.join`,
memories `Mem := String → Int`, low-equivalence `lowEq`, the update `upd`, expressions `Expr` with
`eval` and `label`, and expression noninterference `expr_ni`. Here `expr_ni` is given, already proved, in the spec.
**New here:** *implicit flows*. A secret can leak through *which branch runs*, not only through
what is assigned. The *pc label* (program-counter label) blocks that: inside a branch on a secret guard, the
context is secret, and the checker refuses every write to a public variable there. Technically: a
counterexample to a `∀` statement on concrete memories, a Bool-valued checker taken apart with
`Bool.and_eq_true`, induction that generalizes a variable, a case split on a value that keeps its
equation, and chaining equations with `trans` and `symm`. Core Lean only, no Mathlib.

The objects, all frozen in the spec:

- `Com`: `skip`; `assign x e` (`x := e`); `seq c d` (`c; d`); `ite b c d` (run `c` when `b` is nonzero,
  else `d`). `c.run s : Mem` is the memory after running `c` from `s`. It is total, since there are no loops.
- `NI Γ c` (*noninterference*): `∀ s₁ s₂, lowEq Γ s₁ s₂ → lowEq Γ (c.run s₁) (c.run s₂)`. An observer who
  sees the low variables at the start and at the end cannot learn anything about the high ones.
- `a.flows b : Bool` is `a ⊑ b`: data labelled `a` may be stored in a variable labelled `b`. Only
  `high` into `low` is refused. `flows_low` (given, proved): `a.flows .low = true ↔ a = .low`.
- `naiveOk Γ c` checks only explicit flows: `x := e` needs `label e ⊑ Γ x`. `pcOk Γ pc c` also carries the
  context label `pc`: `x := e` needs `pc ⊔ label e ⊑ Γ x`, and both branches of `ite b c d` are checked at
  `pc ⊔ label b` (`⊔` is `Lbl.join`).
- `Γ₀` labels `"h"` high and every other variable low. `leak` is `if h ≠ 0 then l := 1 else l := 0`.
  `naive_accepts` and `pc_rejects` (given, proved by `decide`) say that `naiveOk` accepts it and `pcOk` rejects it.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed. (In the exercise `Γ` is also the name of the labelling; in a cell
  it means "the hypotheses".)
- `P`, `Q` and `G` are "the rest of your goal". The step changes only the part shown.
- Entries use the guide's toy objects, **not** the exercise's: tags `Tag` (`pub`, `sec`) play `Lbl`;
  `a.both b` plays `join`, with lemma `Tag.both_eq_pub`; `a.leq b` plays `flows`, with lemma `Tag.leq_pub`;
  stores `Store := Nat → Nat` play `Mem`; `agree vis σ τ` plays `lowEq Γ s₁ s₂`; `set σ j v` plays `upd`;
  `vis₀` (cell 7 secret) plays `Γ₀`. Toy commands `Cmd` (`nop`, `put j v`, `both c d`, `pick i c d`) with
  `c.exec σ` play `Com` and `run`, and the toy checker `Cmd.avoids k c` ("never writes cell `k`") plays
  the Bool checkers.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Lbl.low`, `Lbl.high` | the labels `.low`, `.high` you write in the source |
| `¬NI Γ₀ leak` | `NI Γ₀ leak → False` (R1) |
| `upd (fun x => 0) "h" 1` | the all-zero memory with `"h"` set to 1. Lean prints `fun _ => 0` as `fun x => 0` |
| `(Com.assign x e).run s₁ y` | the memory after `x := e`, read at `y`. It computes to `upd s₁ x (e.eval s₁) y` |
| `(c.seq d).run s` | computes to `d.run (c.run s)` |
| `(Com.ite b c d).run s` | computes to `if b.eval s = 0 then d.run s else c.run s` |
| `pcOk Γ Lbl.high c = true` | the checker is a `Bool` function, so "accepted" is written `= true` |
| `(Lbl.high.join (e.label Γ)).flows (Γ x) = true` | what `pcOk Γ Lbl.high (Com.assign x e) = true` computes to |
| `pcOk Γ Lbl.low c = true ∧ pcOk Γ Lbl.low d = true` | a checked `seq` or `ite`, after `Bool.and_eq_true` (R11) |
| `ihc : ∀ (s : Mem), pcOk Γ Lbl.high c = true → lowEq Γ s (c.run s)` | in `confine`: the IH, usable at ANY memory, thanks to `generalizing s` (R10) |
| `ihc : pcOk Γ Lbl.low c = true → NI Γ c` | in `pc_sound`: the IH. `NI` itself quantifies over the memories |
| `hc : Lbl.high = Lbl.low` | an impossible hypothesis: `cases hc` closes the goal (R5) |
| `case pos`, `case neg` | after `by_cases h : …`: the goal with `h`, and with `¬ …` |
| `case low`, `case high` | after `cases hb : b.label Γ with`: the goal with `hb : b.label Γ = Lbl.low`, resp. `Lbl.high` (R16) |

---

## Part 1 · `leak_not_NI`

Statement: `¬ NI Γ₀ leak`. The naive checker accepts `leak`, but `leak` copies a bit of the secret `h` into
the public `l`. You prove that by exhibiting two low-equivalent memories after which `l` differs.

**R1 · `intro h`** on `¬ P` changes the **goal and the context**: `¬ P` is `P → False`, so `intro` names
the hypothesis `P` and leaves `False` to prove. Placeholders: `(P : Prop)`.

| Before | After |
|---|---|
| `⊢ ¬P` | `h : P ⊢ False` |

**R2 · `intro σ τ hs i hi`** changes the **goal and the context**: `intro` opens `∀`s and `→`s, and looks
through a definition, such as `agree`, `lowEq` or `NI`, that unfolds to more of them. Here the last two names
come from `agree`. Placeholders: `(vis : Nat → Tag) (P : Store → Store → Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ ∀ (σ τ : Store), agree vis σ τ → ∀ (i : Nat), vis i = Tag.pub → P σ τ i` | `σ τ : Store, hs : agree vis σ τ, i : Nat, hi : vis i = Tag.pub ⊢ P σ τ i` |

**R3 · `by_cases h : i = j`** changes the **goal list**: the same goal twice, once with `h : i = j`
(`case pos`) and once with `h : ¬i = j` (`case neg`). Placeholders: `(i j : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : i = j ⊢ G` |
| | `h : ¬i = j ⊢ G` |

**R4 · `rw [h] at hi`** changes the **context**: with `h : i = j`, every `i` in `hi` becomes `j`.
Placeholders: `(vis : Nat → Tag) (i j : Nat)`.

| Before | After |
|---|---|
| `hi : vis i = Tag.pub ⊢ Q` | `hi : vis j = Tag.pub ⊢ Q` |

**R5 · `cases h`** on an impossible equation closes the **goal**. When the two sides of `h` compute to
different constructors (`vis₀ 7` computes to `Tag.sec`), there is no case left. It also works on
`h : Tag.sec = Tag.pub` directly. In the exercise: `hy : Γ₀ "h" = Lbl.low`, and in Part 2, `hc : Lbl.high = Lbl.low`.
Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `h : vis₀ 7 = Tag.pub ⊢ G` | ∅ |

**R6 · `simp only [set, if_pos h]`** changes the **goal**: `simp only [set]` unfolds `set σ j v i` to
`if i = j then v else σ i`, and `if_pos h` (`h : c` gives `(if c then t else e) = t`) picks the `then`
branch. When `set` sits inside a command, as in `(Cmd.put j v).exec σ i`, name **both** definitions:
`simp only [Cmd.exec, set, if_pos h]` (second row). `Cmd.exec` exposes `set`, then `set` exposes the `if`;
`simp only [set, if_pos h]` alone makes no progress there. In the exercise, an assignment's run
`(Com.assign x e).run s y` needs `simp only [Com.run, upd, if_pos h]`. With `Com.run` alone (no `upd`) it
unfolds an `ite` and picks the branch. With no definition at all, it picks the branch of every `if` whose
condition is `h`'s, on both sides of the goal. Placeholders: `(σ : Store) (i j v : Nat) (P : Nat → Prop)`.

| Before | After |
|---|---|
| `h : i = j ⊢ P (set σ j v i)` | `⊢ P v` |
| `h : i = j ⊢ P ((Cmd.put j v).exec σ i)` | `⊢ P v` |

**R7 · `simp only [set, if_neg h]`** changes the **goal**: the same with `h : ¬c`, which picks the `else`
branch. When the two sides then agree (`s y = s y`), the goal closes. Inside a command, name both
definitions again: `simp only [Cmd.exec, set, if_neg h]` (second row); in the exercise
`simp only [Com.run, upd, if_neg h]`. Placeholders as in R6.

| Before | After |
|---|---|
| `h : ¬i = j ⊢ P (set σ j v i)` | `⊢ P (σ i)` |
| `h : ¬i = j ⊢ P ((Cmd.put j v).exec σ i)` | `⊢ P (σ i)` |

**R8 · `have hq := h a b …`** changes the **context**: a `∀`/`→` hypothesis fed its arguments in order. A
premise that holds by computation, such as `vis₀ 0 = Tag.pub` or `Γ₀ "l" = Lbl.low`, is proved by `rfl`. A
proved theorem (`expr_ni`, `confine`) is fed its arguments the same way. Placeholders:
`(Q : Store → Nat → Prop) (σ : Store)`.

| Before | After |
|---|---|
| `⊢ Q σ 0` | `hq : Q σ 0 ⊢ Q σ 0` |

**R9 · `simp [f, g] at h`** closes the **goal** when `h` computes to `False`. On concrete memories, plain
`simp` runs the definitions you name, decides the tests (`3 = 3`, `"l" = "h"`), and turns `5 = 0` into
`False`. A hypothesis `False` proves anything. Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `h : (Cmd.put 3 5).exec (fun x => 0) 3 = 0 ⊢ G` | ∅ |

W1 in the guide chains R1, R8 and R9 into a counterexample to a `∀`:

| Before | After `intro h` and `have h0 := h (fun _ => 0)` |
|---|---|
| `⊢ ¬∀ (σ : Store), (Cmd.put 3 5).exec σ 3 = σ 3` | `h0 : (Cmd.put 3 5).exec (fun x => 0) 3 = 0 ⊢ False` |

---

## Part 2 · `confine`

Statement: if `hc : pcOk Γ .high c = true` (the command passes the checker in a secret context), then
`lowEq Γ s (c.run s)` for every memory `s`. Code that may run because of a secret never changes a public variable.

**R10 · `induction c generalizing σ with`** changes the **goal list**: one goal per constructor. With
`generalizing σ` every IH is quantified over the memory again (`∀ (σ : Store), …`), so it can be used at a
different memory, such as `c.exec σ`. A hypothesis that mentions `c` (here `h`) becomes a premise of every IH.
Placeholders: `(k : Nat) (Q : Store → Cmd → Prop) (c : Cmd) (σ : Store)`.

| Before | After |
|---|---|
| `h : Cmd.avoids k c = true ⊢ Q σ c` | `h : Cmd.avoids k Cmd.nop = true ⊢ Q σ Cmd.nop` |
| | `h : Cmd.avoids k (Cmd.put j v) = true ⊢ Q σ (Cmd.put j v)` |
| | `ihc : ∀ (σ : Store), Cmd.avoids k c = true → Q σ c, ihd : ∀ (σ : Store), Cmd.avoids k d = true → Q σ d, h : Cmd.avoids k (c.both d) = true ⊢ Q σ (c.both d)` |
| | `ihc : ∀ (σ : Store), Cmd.avoids k c = true → Q σ c, ihd : ∀ (σ : Store), Cmd.avoids k d = true → Q σ d, h : Cmd.avoids k (Cmd.pick i c d) = true ⊢ Q σ (Cmd.pick i c d)` |

The skip case needs no entry: after R2, the goal `s y = Com.skip.run s y` holds by computation, so `rfl`
(TACTIC_STATES) closes it.

**R11 · `simp only [Cmd.avoids, Bool.and_eq_true] at h`** changes the **context**: the checker is computed
on the constructor, and the lemma `Bool.and_eq_true : (a && b) = true ↔ a = true ∧ b = true` turns the
Boolean "and" into a logical one. In the exercise `pcOk` takes the place of `Cmd.avoids`. In the `ite` case, add `Lbl.join` to the list so
that `hc₁` reads `pcOk Γ Lbl.high c = true`, the IH's premise. (`exact` would also accept the uncomputed
`pcOk Γ (Lbl.high.join (b.label Γ)) c = true`, since `join` on `high` computes, but it is harder to read.) Placeholders: `(c d : Cmd) (k : Nat)`.

| Before | After |
|---|---|
| `h : Cmd.avoids k (c.both d) = true ⊢ Q` | `h : Cmd.avoids k c = true ∧ Cmd.avoids k d = true ⊢ Q` |

**R12 · `obtain ⟨h₁, h₂⟩ := h`** changes the **context**: `h : A ∧ B` is replaced by its two halves.
Placeholders: `(A B Q : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ⊢ Q` | `h₁ : A, h₂ : B ⊢ Q` |

**R13 · `exact h₁.trans h₂`** closes the **goal** `a = c` from `h₁ : a = b` and `h₂ : b = c`
(`Eq.trans`). In the seq case the middle term is the memory between `c` and `d`, read at `y`. The IHs
give the two halves once they are fed a memory, a premise, `y` and `hy`. Placeholders: `(a b c : Nat)`.

| Before | After |
|---|---|
| `h₁ : a = b, h₂ : b = c ⊢ a = c` | ∅ |

**R14 · `simp only [Tag.both, hj, Tag.leq_pub] at h`** changes the **context**: one call computes `both`,
rewrites with the hypothesis `hj : vis j = Tag.pub`, then applies the `↔` lemma. In the exercise:
`simp only [pcOk, Lbl.join, hy, flows_low] at hc` with `hy : Γ x = Lbl.low`. At `pc = low` it leaves
`hc : e.label Γ = Lbl.low`. At `pc = high` it leaves `hc : Lbl.high = Lbl.low`, which R5 closes.
Placeholders: `(vis : Nat → Tag) (j : Nat) (a : Tag)`.

| Before | After |
|---|---|
| `hj : vis j = Tag.pub, h : (Tag.pub.both a).leq (vis j) = true ⊢ Q` | `h : a = Tag.pub ⊢ Q` |

**R15 · `exact hs i hi`** closes the **goal** with a hypothesis fed its arguments. `hs : agree vis σ τ`
unfolds to `∀ i, vis i = Tag.pub → σ i = τ i`. An IH is fed the same way, in the order of its binders:
`ihd s hc₂` in `confine` (memory, then premise), and `ihd hc₂ s₁ s₂ hs` in `pc_sound` (premise, then
what `NI` quantifies). Placeholders: `(vis : Nat → Tag) (σ τ : Store) (i : Nat)`.

| Before | After |
|---|---|
| `hs : agree vis σ τ, hi : vis i = Tag.pub ⊢ σ i = τ i` | ∅ |

W2 in the guide does a `both` step with R11, R12 and R13. Its IHs are given as hypotheses:

| Before | After R11 and R12 |
|---|---|
| `h : Cmd.avoids k (c.both d) = true ⊢ (c.both d).exec σ k = σ k` | `h₁ : Cmd.avoids k c = true, h₂ : Cmd.avoids k d = true ⊢ (c.both d).exec σ k = σ k` |

---

## Part 3 · `pc_sound`

Statement: `pcOk Γ .low c = true → NI Γ c`, for every labelling `Γ` and command `c`. The pc checker is
sound: every command it accepts at a public context is noninterferent.

The structure: induction on `c` (R10 without `generalizing`). In `assign`, split `hc` with R14 and use
`expr_ni`. In `seq`, compose the two IHs (R15). In `ite`, split on the label of the guard:

**R16 · `cases hb : t with | pub => … | sec => …`** changes the **goal list**: one goal per value of `t`,
and each records which value it is as `hb : t = …`. A plain `cases` on `b.label Γ` would not keep that
equation, and `by_cases hb : t = Tag.pub` would give `¬ (t = Tag.pub)` instead of `t = Tag.sec`.
Placeholders: `(vis : Nat → Tag) (i : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `hb : vis i = Tag.pub ⊢ G` |
| | `hb : vis i = Tag.sec ⊢ G` |

**Low guard.** `expr_ni` gives `hbe : b.eval s₁ = b.eval s₂` (R8), so both runs take the same branch.

**R17 · `simp only [Cmd.exec, hg]`** changes the **goal**: it unfolds the command, then rewrites with the
equation `hg : σ i = τ i`. Both `if`s now test the same condition, so one `by_cases` and R6/R7 (with no
definition) pick the branch on both sides at once. In the exercise: `simp only [Com.run, hbe]`. Placeholders:
`(vis : Nat → Tag) (σ τ : Store) (i : Nat) (c d : Cmd)`.

| Before | After |
|---|---|
| `hg : σ i = τ i ⊢ agree vis ((Cmd.pick i c d).exec σ) ((Cmd.pick i c d).exec τ)` | `⊢ agree vis (if τ i = 0 then d.exec σ else c.exec σ) (if τ i = 0 then d.exec τ else c.exec τ)` |

W3 in the guide finishes such a `pick` step with R3, R6/R7 and R15:

| Before | After `by_cases h : τ i = 0` |
|---|---|
| `⊢ agree vis (if τ i = 0 then d.exec σ else c.exec σ) (if τ i = 0 then d.exec τ else c.exec τ)` | `h : τ i = 0 ⊢ agree vis (if τ i = 0 then d.exec σ else c.exec σ) (if τ i = 0 then d.exec τ else c.exec τ)` |

**High guard.** The two runs may take different branches, and the IHs do not apply (Traps). Apply
`confine` to the whole `ite`, once per run. It needs `pcOk Γ .high (.ite b c d) = true`, which is `hc`
once both are computed with `hb`:

**R18 · `simp only [Tag.both, hb] at h ⊢`** changes the **context and the goal** at once (`⊢` names the
goal). Here both compute to the same thing, so `exact h` finishes. (`exact` would also see through the
goal's definitions on its own; computing both sides makes the match visible.) Placeholders: `(a : Tag) (Q : Tag → Prop)`.

| Before | After |
|---|---|
| `hb : a = Tag.sec, h : Q (Tag.pub.both a) ⊢ Q (Tag.sec.both a)` | `h : Q Tag.sec ⊢ Q Tag.sec` |

With `h₁ : lowEq Γ s₁ (…run s₁)` and `h₂ : lowEq Γ s₂ (…run s₂)` from `confine` (R8), one variable `y`
needs the chain `run s₁ y = s₁ y = s₂ y = run s₂ y`. Its first link is `h₁` backwards:

**R19 · `h.symm`** turns `h : a = b` into `b = a` (`Eq.symm`). On a `lowEq` hypothesis, feed it first:
`(h₁ y hy).symm`. Placeholders: `(a b : Nat)`.

| Before | After |
|---|---|
| `h : a = b ⊢ b = a` | ∅ |

W4 in the guide chains R2, R19 and R13 for four stores:

| Before | After `intro i hi` |
|---|---|
| `h₁ : agree vis σ σ', hs : agree vis σ τ, h₂ : agree vis τ τ' ⊢ agree vis σ' τ'` | `i : Nat, hi : vis i = Tag.pub ⊢ σ' i = τ' i` |

## Traps

- **`rfl` does not prove `lowEq`.** In the skip case, `rfl` on `lowEq Γ s (Com.skip.run s)` fails with
  "No `[refl]` lemma registered for relation lowEq Γ". Open it first (`intro y hy`, R2), then `rfl`.
- **Generalize the memory in `confine`.** Without `generalizing s`, the IHs read
  `ihd : pcOk Γ Lbl.high d = true → lowEq Γ s (d.run s)`: they hold only at the starting memory `s`.
  The seq case needs `ihd` at `c.run s`, and the chain fails with "Application type mismatch".
- **Split the `&&` before `obtain`.** `obtain ⟨hc₁, hc₂⟩ := hc` on the raw `hc : pcOk Γ Lbl.high (c.seq d) = true`
  fails with "Dependent elimination failed". Compute `pcOk` and apply `Bool.and_eq_true` first (R11).
- **Put `hy` in the R14 call.** `simp only [pcOk, Lbl.join, flows_low] at hc` stops at
  `hc : Lbl.high.flows (Γ x) = true`, and Lean warns that `flows_low` is unused: it needs `Lbl.low` in the
  second argument, which `hy` supplies.
- **`symm` needs an equation.** `h.symm` on `h : lowEq Γ s t` fails with "Invalid field `symm`":
  `h` is a `∀`. Use `(h y hy).symm` (R19).
- **Unfold before picking a branch.** `simp only [if_pos h]` on `(Com.ite b c d).run s` makes no progress
  ("`simp` made no progress"). The `if` appears only after `Com.run` is unfolded. Likewise
  `simp only [upd, if_neg h]` on `s y = (Com.assign x e).run s y` makes no progress: `upd` appears only
  after `Com.run` is unfolded, so write `simp only [Com.run, upd, if_neg h]`.
- **Rewrite the guard before splitting.** With `h : b.eval s₁ = 0`, `simp only [if_pos h]` turns only the
  first run into `d.run s₁`. The second stays `if b.eval s₂ = 0 then …`. Rewrite with `hbe` first (R17), then
  split on `b.eval s₂ = 0`.
- **High guard: the IHs do not apply.** There `hc` computes to
  `pcOk Γ Lbl.high c = true ∧ pcOk Γ Lbl.high d = true`, while `ihc` wants `pcOk Γ Lbl.low c = true`.
  That is what `confine` is for.
- **Use plain `simp` on the counterexample.** `simp only [Com.run, leak, upd, Expr.eval] at hl` leaves
  `if True then …` and the string tests in `hl`. `simp [Com.run, leak, upd, Expr.eval] at hl` decides them (R9).
- `decide` cannot prove `leak_not_NI` ("failed to synthesize Decidable ¬NI Γ₀ leak"), because `NI`
  quantifies over all memories. It does check the two given facts `naive_accepts` and `pc_rejects`, which
  are about one concrete program.
- **Banned:** `grind`, `try?` and `simp_all`, the rule for every information-flow problem in this topic.
  `try?` closes `confine` here by calling `fun_induction Com.run` followed by `grind`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| refute a `¬ …` | `intro hni` | R1 |
| open `lowEq` / `NI` | `intro y hy` / `intro s₁ s₂ hs` | R2 |
| case split on a proposition | `by_cases h : …` | R3 |
| move a hypothesis from `y` to `x` | `rw [h] at …` | R4 |
| close the goal from an impossible equation | `cases …` | R5 |
| an `if` hidden in `upd` or `run`, condition known | `simp only [defs…, if_pos h]` / `if_neg h`, naming EVERY definition between you and the `if` (`upd`; `Com.run` and `upd` for an assignment's run) | R6, R7 |
| feed a hypothesis or theorem its arguments | `have … := thm …`, `rfl` for computed premises | R8 |
| compute a concrete run down to `False` | `simp [defs…] at …` | R9 |
| IHs usable at every memory | `induction … generalizing … with` | R10 |
| split a checked `&&` | `simp only [checker, Bool.and_eq_true] at …`, then `obtain` | R11, R12 |
| chain equations | `….trans …`, `….symm` | R13, R19 |
| a flow check with a known target label | `simp only [checker, Lbl.join, h, flows_low] at …` | R14 |
| close with a hypothesis or IH | `exact … …` | R15 |
| case on a label, keeping its equation | `cases hb : … with \| low => … \| high => …` | R16 |
| rewrite a guard in the goal | `simp only [Com.run, h]` | R17 |
| compute a hypothesis and the goal together | `simp only [defs…, hb] at h` and at the goal, then `exact h` | R18 |
| see the state | infoview | |
