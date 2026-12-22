# M211 · Directory MSI keeps a single writer: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `inductive`, `induction` and `cases`. E134 (a
memory model as a step relation) is the warm-up for `Relation.ReflTransGen`; what you need is repeated here.
**New here:** a cache-coherence protocol as a state machine for any number `n` of caches, a property that is
true but not inductive, and the stronger invariant that repairs it.

**The model.** Each request is a function on states, and the step relation says when it may happen.

| Request | Guard | New state of the caches | New directory |
|---|---|---|---|
| `getS i` (read) | `s.st i = .I` | `i` and the old owner go to `S` | no owner; `i` and the old owner join the sharers |
| `getM i` (write) | `s.st i ≠ .M` | `i` goes to `M`; recorded sharers and the old owner go to `I` | owner `i`; no sharers |
| `evict i` | none | `i` goes to `I` | `i` is removed from the record |

The caches that a row does not name keep their state, even when the directory's record is wrong about them.
"Recorded" is the important word: no request ever checks what the other caches really hold.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`.
- "no goals" means the tactic closes the goal.
- Entries that need a state machine use the guide's toy, a panel of lamps. `Panel n` has
  `lamp : Fin n → Lamp` (each lamp is `on`, `dim` or `dead`) and `note : Option (Fin n)`, a notepad with room
  for one lamp number. An `Event` is `burn k` or `fade k` (lamp `k` goes dead or dim, and the note says `k`; the
  guard is that there is no note), or `repair` (replaces the lamp in the note, and clears the note).
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

| Toy | Exercise |
|---|---|
| `Panel n`, `lamp`, `note` | `Sys n`, `st`, the directory (`owner` and `sharers`) |
| `burn k`, `fade k`, `repair` | `getS i`, `getM i`, `evict i` |
| `Event`, `fresh n` | `DStep`, `init n` |
| `Wanted` (without a note, every lamp is on) | `SWMR` |
| `Sound` (every bad lamp is in the note) | `Inv` |

## Reading the goals

| You see | It means |
|---|---|
| `Fin n` | the numbers `0, …, n - 1`: here, the caches |
| `s.st i = MSI.M` | cache `i` is in state `M`. You may write `.M` when Lean knows the type |
| `s.owner = some j`, `s.owner = none` | the directory's owner is cache `j`; it has no owner |
| `s.sharers j = true` | cache `j` is on the directory's record as a sharer |
| `getM i s` | the state after `getM i` in the state `s`, not evaluated yet |
| `(getM i s).st j` | the state of cache `j` after that request (R6 evaluates it) |
| `if c then a else b` | `a` when `c` holds, otherwise `b` |
| `i✝`, `h✝` | the requesting cache and the guard, after a plain `cases hstep`. `✝` marks a name you did not choose |
| `b✝`, `c✝` | in the `tail` case: the states before and after the last request |
| `case getM.refine_2` | request `getM`, second clause of `Inv` |

---

## Part 1 · `swmr_not_inductive`

Statement: there are a state `s` of two caches with `SWMR s` and one request from `s` to some `s'` such that
`SWMR s'` is false.

A property is *inductive* when it holds at the start and every step keeps it. `SWMR` is true in every reachable
state, but it is not inductive: an induction only knows what the property says about the state before the step,
and `SWMR s` says nothing about the directory. So you may pick a state that no run reaches. Such a pair `s`, `s'`
is called a *counterexample to induction*.

**R1 · `refine ⟨w, _, ?_, .burn 1 ?_, ?_⟩`** changes the **goal list**: `w` is the first state, written out. The
`_` is the second state, which Lean reads off the step `.burn 1`. The three `?_` are what is left: the property
of `w`, the guard of the step, and the property of the new state. In the exercise the step is one of `.getS i ?_`,
`.getM i ?_` and `.evict i` (no guard, so no `?_`). Placeholders: `(A B : Panel 2 → Prop)`, with
`w = { lamp := fun _ => .dim, note := none }`.

| Before | After |
|---|---|
| `⊢ ∃ p p', A p ∧ Event p p' ∧ B p'` | `⊢ A { lamp := fun x => Lamp.dim, note := none }` |
| | `⊢ { lamp := fun x => Lamp.dim, note := none }.note = none` |
| | `⊢ B (burn 1 { lamp := fun x => Lamp.dim, note := none })` |

To give different caches different states, write a function with an `if`:
`fun j => if j = 1 then .dead else .on`.

**R2 · `simp [D, f]`** **closes** a goal about a state that is written out. It unfolds the property `D` and the
step `f`, checks every index of `Fin 2`, and evaluates each `if`.

| Before | After |
|---|---|
| `⊢ ¬Wanted (repair { lamp := fun j => if j = 1 then Lamp.dead else Lamp.on, note := some 0 })` | no goals |

**W1: the toy's counterexample.** The note says 0, but lamp 1 is dead. `Wanted` holds, because there is a note.
After the repair of lamp 0 there is no note, and lamp 1 is still dead. After R1 two goals are left (`repair` has
no guard), and R2 closes both:

```lean-goal
⊢ Wanted { lamp := fun j => if j = 1 then Lamp.dead else Lamp.on, note := some 0 }
⊢ ¬Wanted (repair { lamp := fun j => if j = 1 then Lamp.dead else Lamp.on, note := some 0 })
```

---

## Part 2 · `inv_step`

Statement: if `Inv s` holds and one request leads from `s` to `s'`, then `Inv s'` holds. `Inv` has three clauses:

1. the owner is exactly the cache in `M`: `∀ j, s.st j = .M ↔ s.owner = some j`;
2. every cache in `S` is recorded as a sharer: `∀ j, s.st j = .S → s.sharers j = true`;
3. while there is an owner, no cache is in `S`: `∀ o, s.owner = some o → ∀ j, s.st j ≠ .S`.

Clauses 1 and 2 rule out your state from Part 1. They are also the reason why `getM` reaches every old copy.

**R3 · `cases hstep`** changes the **goal list**: one goal per request. The next state is replaced by the state
the request builds, and the guard enters the context. With `cases hstep with | burn k h => ?_ | …` you choose the
names; plain `cases hstep` gives names with `✝`, which is enough for R5. Placeholders:
`(p p' : Panel n) (P : Panel n → Prop) (hstep : Event p p')`.

| Before | After |
|---|---|
| `hstep : Event p p' ⊢ P p'` | `k : Fin n, h : p.note = none ⊢ P (burn k p)` |
| | `k : Fin n, h : p.note = none ⊢ P (fade k p)` |
| | `⊢ P (repair p)` |

**R4 · `refine ⟨?_, ?_⟩`** changes the **goal list**: one goal per conjunct. It looks through the name of the
invariant, so no `unfold` is needed. `Inv` has three clauses, so there you need three `?_`. Placeholders:
`(p : Panel n)`.

| Before | After |
|---|---|
| `⊢ Sound p` | `⊢ ∀ (j : Fin n), p.lamp j = Lamp.dead → p.note = some j` |
| | `⊢ ∀ (j : Fin n), p.lamp j = Lamp.dim → p.note = some j` |

**R5 · `grind [D, f]`** **closes** a goal that follows from the hypotheses. It unfolds the names in the brackets,
takes conjunctions apart, applies hypotheses that start with `∀`, and splits each `if`. It knows that
`some a = some b` means `a = b`, that `some a` is not `none`, and that different constructors are different. Name
the invariant and every step function that occurs. Placeholders: `(p : Panel n)`.

| Before | After |
|---|---|
| `hinv : Sound p ⊢ ∀ (j : Fin n), (repair p).lamp j = Lamp.dead → (repair p).note = some j` | no goals |

To do the same on every goal at once, chain them with `<;>`: `t <;> u` runs `u` on every goal that `t` leaves
(TACTIC_STATES).

### Doing one goal by hand

You do not need R6 and R7 for the short proof. Use them to see why a goal holds, or to read a goal where `grind`
fails.

**R6 · `dsimp only [f]`** changes the **goal**: it unfolds the step function `f` and evaluates the field that the
goal asks for. Placeholders: `(p : Panel n) (k j : Fin n) (P : Lamp → Prop)`.

| Before | After |
|---|---|
| `⊢ P ((burn k p).lamp j)` | `⊢ P (if j = k then Lamp.dead else p.lamp j)` |

**R7 · `split`** changes the **goal list**: an `if` in the goal becomes one goal where the condition holds and one
where it does not. `getM` has an `if` inside an `if`, so there you use it twice. The new hypothesis is called `h✝`;
write `· next h => …` to name it. Placeholders: `(c : Prop) (a b : Lamp) (P : Lamp → Prop)`.

| Before | After |
|---|---|
| `⊢ P (if c then a else b)` | `h✝ : c ⊢ P a`, `h✝ : ¬c ⊢ P b` |

**W2** proves one goal by hand: after `burn k`, every dead lamp is in the note. Its goals after `intro j`, after
R6, and the two after R7:

```lean-goal
⊢ (burn k p).lamp j = Lamp.dead → (burn k p).note = some j
⊢ (if j = k then Lamp.dead else p.lamp j) = Lamp.dead → some k = some j
⊢ Lamp.dead = Lamp.dead → some k = some j
⊢ p.lamp j = Lamp.dead → some k = some j
```

The third holds because `j = k`. In the last one, `Sound p` says that a lamp that was already dead is in the note,
but the guard says that there was no note.

**W3** proves `Sound p → Event p p' → Sound p'` in one line: R3, R4 and R5, chained with `<;>`.

---

## Part 3 · `swmr`

Statement: every state that a run from `init n` reaches satisfies `SWMR`. First prove `Inv s` by induction on the
run. Then derive `SWMR s` from `Inv s`.

**R8 · `induction hr with | refl => ?_ | tail _ hstep ih => ?_`** changes the **goal list**: one goal per rule
of `Relation.ReflTransGen r a b`. `refl` is the run of zero steps, so its goal is about the start `a`. `tail` is a
run to some `b✝` followed by one step `hstep : r b✝ c✝`; its goal is about `c✝`, and `ih` is the same goal for
`b✝`. The `_` skips the run to `b✝`, which you do not need. You can also write each case's proof in place of its
`?_`. Placeholders: `{α : Type} (r : α → α → Prop) (P : α → Prop) (a b : α)`.

| Before | After |
|---|---|
| `hr : Relation.ReflTransGen r a b ⊢ P b` | `⊢ P a` |
| | `hstep : r b✝ c✝, ih : P b✝ ⊢ P c✝` |

**R9 · `simp [D, d₀]`** **closes** the invariant at the start: it unfolds the invariant `D` and the start state
`d₀`, and evaluates. Placeholders: `(n : Nat)`.

| Before | After |
|---|---|
| `⊢ Sound (fresh n)` | no goals |

**R10 · `cases hj : f j`** changes the **goal list**: one goal per value that `f j` can have. In the goal, `f j`
becomes that value. The hypotheses still say `f j`, and the new `hj` connects the two. `grind` does not try the
values of `f j` by itself, so do this first when the invariant treats the values differently. Placeholders:
`(f : Fin n → Lamp) (j : Fin n) (P : Lamp → Prop)`.

| Before | After |
|---|---|
| `⊢ P (f j)` | `hj : f j = Lamp.on ⊢ P Lamp.on` |
| | `hj : f j = Lamp.dim ⊢ P Lamp.dim` |
| | `hj : f j = Lamp.dead ⊢ P Lamp.dead` |

**W4** proves `Wanted p` for every reachable `p`: `Sound p` by R8 with R9 and W3, then `intro`, R10, and R5. Its
goals after `intro` and after R10 (`dim` and `dead` contradict `Sound p`, because there is no note):

```lean-goal
⊢ p.lamp j = Lamp.on
⊢ Lamp.on = Lamp.on
⊢ Lamp.dim = Lamp.on
⊢ Lamp.dead = Lamp.on
```

## Traps

- In Part 1, a directory that is right about both caches gives no counterexample. `simp` then leaves the goal
  `⊢ False` in `case refine_3`: your request did not break `SWMR`. `⊢ False` in `case refine_1` means that `SWMR`
  already fails in your `w`, and in `case refine_2` that the guard fails.
- `decide` does not work on `SWMR w`: "failed to synthesize Decidable (SWMR …)". Lean does not look through the
  definition. Use `simp [SWMR, …]`. The guard alone does close by `decide`.
- `simp [SWMR]` without the name of the request stops at a long goal that contains `(getM 1 …).st 0`. Name the
  request too.
- `cases hstep <;> grind [Inv, getS, getM, evict]` fails for all three requests. Split `Inv` into its clauses
  first (R4).
- `grind [Inv]` without the names of the requests fails on all nine goals: it does not unfold your definitions
  unless you name them.
- `DStep (s : Sys n)` has `s` as a parameter, so a pattern names only what follows: `| getS i h`. Writing
  `| getS s i h` fails with "Too many variable names provided at alternative `getS`".
- Induction with the goal `SWMR s` gets stuck in two requests, `getS` and `getM`. In both, some other cache may
  hold a copy that the directory has not recorded, and `ih` cannot exclude it. That is Part 1 again. State
  `have hinv : Inv s := by` first, and do the induction inside.
- In Part 3, `cases s.st j` without `hj :` loses the connection to `Inv s`. The cases `M` and `S` then fail, with
  no hypothesis left about cache `j`.
- After R8 the context still shows the statement's `s`. It is a leftover name: the goal is about `init n` or `c✝`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| give a state and a step from it | `refine ⟨w, _, ?_, .getM 1 ?_, ?_⟩` | R1 |
| a state with different caches | `{ st := fun j => if j = 0 then … else …, owner := …, sharers := fun _ => … }` | R1 |
| compute with a state that is written out | `simp [SWMR, getM]` | R2 |
| one goal per request | `cases hstep` | R3 |
| one goal per clause | `refine ⟨?_, ?_, ?_⟩` | R4 |
| close a goal from the invariant | `grind [D, f]` | R5 |
| the same tactic on every goal | `t <;> u` | TACTIC_STATES |
| evaluate a field of the new state | `dsimp only [getM]` | R6 |
| split an `if` | `split`, then `· next h => …` | R7 |
| induct over the run | `induction hr with \| refl => ?_ \| tail _ hstep ih => ?_` | R8 |
| the invariant at the start | `simp [D, d₀]` | R9 |
| use the step lemma | `exact inv_step _ _ ih hstep` | TACTIC_STATES |
| split on the state of one cache | `cases hj : s.st j` | R10 |
| see the state | infoview | |
