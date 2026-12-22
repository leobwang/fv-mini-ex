# M366 · RCU: one update, two readers, one grace period: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** a system written as a *step relation*, Mathlib's
`Relation.ReflTransGen`, which chains steps into a run, and the *inductive invariant*: a property of single states that
holds at the start and is kept by every action, so it holds in every reachable state. In RCU (read-copy-update), a
*grace period* is the time from publishing a new object until every reader that was inside its critical section at that
moment has left. After it, nobody can still hold the old object.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` and `Q` are "the rest of your goal". The step changes only the part inside `P (…)`.
- `{α : Type} (r : α → α → Prop)` is any relation; read `r a b` as "one step takes `a` to `b`". In the exercise `α` is
  `St` and `r` is `Step` or `BugStep`.
- `Pool` is the guide's own state, a swimming pool with three guests: `wet : Fin 3 → Bool` (who is in the water),
  `bands : Finset (Fin 3)` (who wears a wristband) and `shut : Bool` (closed for the day). `Act p q` is one action:
  `pay g` (needs `shut = false`; `g` gets a band), `dive g` (needs `g ∈ bands`), `leave g` (needs `wet g ≠ false`; `g`
  gets out and hands the band back), `close` (needs `bands = ∅`). `LaxAct` allows the same actions, wrapped in `usual`,
  and also `sneak g`: dive without a band.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Step s t`, `BugStep s t` | one action of the correct system, or of the one with the buggy writer, takes `s` to `t` |
| `Relation.ReflTransGen Step init s` | zero or more actions take `init` to `s`: `s` is reachable |
| `Rd.idle` | the reader is outside its critical section |
| `Rd.cs none` | the reader is inside, but has not read the shared pointer yet |
| `Rd.cs (some Obj.old)` | the reader is inside and holds a reference to `old` |
| `Function.update s.rd r v` | the function `s.rd`, except that its value at `r` is `v` |
| `{ s with gp := .new }` | the state `s`, except that `gp` is `new`. Lean prints all four fields |
| `S.erase r`, `insert o S` | the finite set `S` without `r`, and `S` together with `o` |
| `Finset.univ.filter (fun r => p r)`, printed `{r \| p r}` | the finite set of all `r` with `p r` |
| `r✝`, `h✝` | names Lean made up. You cannot write them, but `grind` uses them |

---

## Part 1 · `early_free_breaks`

Statement: `∃ t, Relation.ReflTransGen BugStep init t ∧ t.rd 0 = .cs (some .old) ∧ .old ∈ t.freed`. With the writer that
does not wait, some run ends with reader 0 still using `old`, although its memory has been given back. The proof is the
run itself, so find it on paper first.

**R1 · `have h1 : … := h0.tail hbc`** changes the **context**: it adds the run `h0` made longer by the step `hbc`. The
lemma is `Relation.ReflTransGen.tail : ReflTransGen r a b → r b c → ReflTransGen r a c`. Start with
`h0 : Relation.ReflTransGen r a a := .refl`, the run of zero steps. Placeholders:
`{α : Type} (r : α → α → Prop) (a b c : α) (G : Prop) (hbc : r b c)`.

| Before | After |
|---|---|
| `h0 : Relation.ReflTransGen r a b ⊢ G` | `h0 : Relation.ReflTransGen r a b, h1 : Relation.ReflTransGen r a c ⊢ G` |

**R2 · `.pay 0 rfl`** **closes** a goal that says "one action takes this state to that one". `.pay` names the action, `0`
is its guest, and `rfl` proves its condition `h`. Lean computes the state after the action and compares it with yours.
An action that sits inside another relation is wrapped once more. The guide closes these two goals, the first by
`exact .pay 0 rfl`, the second by `exact .usual (.pay 0 rfl)`:

| Before |
|---|
| `⊢ Act { wet := fun x => false, bands := ∅, shut := false } { wet := fun x => false, bands := {0}, shut := false }` |
| `⊢ LaxAct { wet := fun x => false, bands := ∅, shut := false } { wet := fun x => false, bands := {0}, shut := false }` |

**R3 · `Function.update_self`** changes the **goal**: a function changed at `a` and read at `a` gives the new value. The
lemma is `Function.update f a v a = v`. `simp` applies it by itself, so `(by simp)` proves a condition with `≠` where
`rfl` cannot. Placeholders: `(f : Fin 3 → Bool) (a : Fin 3) (v : Bool) (P : Bool → Prop)`.

| Before | After `rw [Function.update_self]` |
|---|---|
| `⊢ P (Function.update f a v a)` | `⊢ P v` |

`simp` alone closes this one:

```lean-goal
⊢ Function.update f a true a ≠ false
```

**R4 · `exact ⟨_, h, by simp⟩`** **closes** a goal `∃ x, R x ∧ Q x`. Lean reads the witness `_` off `h : R …`, and `by simp`
proves what is claimed about it. Write one `by simp` per remaining claim. Placeholders: `(R : Pool → Prop)`.

| Before |
|---|
| `h : R { wet := fun x => false, bands := {1}, shut := true } ⊢ ∃ x, R x ∧ 1 ∈ x.bands` |

**W1: a run in the lax pool.** Guest 0 sneaks in and the pool closes: nobody wears a band, so nothing stops it. Each
`have` states the new state in full. After the last one, the state is:

| State |
|---|
| `h2 : Relation.ReflTransGen LaxAct morning { wet := Function.update morning.wet 0 true, bands := ∅, shut := true } ⊢ ∃ q, Relation.ReflTransGen LaxAct morning q ∧ q.wet 0 = true ∧ q.shut = true` |

---

## Part 2 · `Inv` and `inv_step` (milestones)

Statement: `Inv s → Step s t → Inv t`, for the `Inv` that you write. This is where the work is. A good way to find `Inv`:

1. Start with the claim and try to prove that every action keeps it.
2. An action fails. Read off the state before it. If no run leads there, find out why, and say that in a new clause.
3. Repeat until every action keeps the whole conjunction.

**R5 · `cases hs`** changes the **goal list and the context**: one goal per action that `hs : Act p q` may be. Each goal
gains that action's condition, and `q` is replaced by the state that the action produces. To work on one goal with names
of your own, write `case dive g h => …`. Placeholders: `(p q : Pool) (Q : Pool → Prop)`.

| Goal | State |
|---|---|
| before | `hs : Act p q ⊢ Q q` |
| `pay` | `g✝ : Fin 3, h✝ : p.shut = false ⊢ Q { wet := p.wet, bands := insert g✝ p.bands, shut := p.shut }` |
| `dive` | `g✝ : Fin 3, h✝ : g✝ ∈ p.bands ⊢ Q { wet := Function.update p.wet g✝ true, bands := p.bands, shut := p.shut }` |
| `leave` | `g✝ : Fin 3, h✝ : p.wet g✝ ≠ false ⊢ Q { wet := Function.update p.wet g✝ false, bands := p.bands.erase g✝, shut := p.shut }` |
| `close` | `h✝ : p.bands = ∅ ⊢ Q { wet := p.wet, bands := p.bands, shut := true }` |

R6, R7 and R8 are what `grind` (R9) does for you. Use them by hand to see why a goal is left.

**R6 · `simp only [Function.update_apply]`** changes the **goal**: a read at `b` of a function changed at `a` becomes an
`if`. Placeholders: `(f : Fin 3 → Bool) (a b : Fin 3) (v : Bool) (P : Bool → Prop)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a v b)` | `⊢ P (if b = a then v else f b)` |

**R7 · `simp only [Finset.mem_filter, Finset.mem_univ, true_and]`** changes the **goal**: membership in "all `g` with …"
becomes the condition. The lemma is `a ∈ S.filter p ↔ a ∈ S ∧ p a`; the other two remove `g ∈ Finset.univ`, which is
always true. Unfold the name of the set first. Placeholders: `(p : Pool) (g : Fin 3)`; `swimmers p` is
`Finset.univ.filter (fun g => p.wet g = true)`.

| Before | After `unfold swimmers` | After `simp only […]` |
|---|---|---|
| `⊢ g ∈ swimmers p` | `⊢ g ∈ {g \| p.wet g = true}` | `⊢ p.wet g = true` |

**R8 · `rw [Finset.mem_erase]`** changes the **goal**: `b` is in `S` without `a` when `b` is not `a` and is in `S`.
Placeholders: `(S : Finset (Fin 3)) (a b : Fin 3)`.

| Before | After |
|---|---|
| `⊢ b ∈ S.erase a` | `⊢ b ≠ a ∧ b ∈ S` |

**R9 · `grind [D]`** **closes** a goal that follows from the hypotheses by unfolding `D`, using `∀` facts and splitting
cases. It knows `Function.update`, `filter`, `erase` and `insert`, but it unfolds your definitions only if you name them:
`grind [D, E]`. It closes the goal or fails; it never leaves a simpler goal. Placeholders: `(p : Pool) (g b : Fin 3)`; the
example closes this goal by `grind [swimmers]`:

| Before |
|---|
| `h : b ∈ swimmers p ⊢ b ∈ swimmers { wet := Function.update p.wet g true, bands := p.bands, shut := p.shut }` |

**W2: an invariant for the proper pool.** Claim: when the pool is shut, nobody is in the water. `dive` does not keep this
claim: in a shut pool, a guest with a band could dive. No such guest exists, because the pool closes only when no band is
out. So `Linked p` says two things: everybody in the water wears a band, and when the pool is shut, no band is out.
Together they imply the claim, and every action keeps them. `cases hs <;> grind [Linked]` closes:

| State |
|---|
| `hI : Linked p, hs : Act p q ⊢ Linked q` |

---

## Part 3 · `grace_period_safe`

Statement: if `Relation.ReflTransGen Step init s`, then `s.rd r = .cs (some o) → o ∉ s.freed` for each reader `r` and
object `o`. With the grace period, no reader ever holds a reference to a freed object.

**R10 · `induction h with | refl => … | tail _ hs ih => …`** changes the **goal list and the context**. A run has zero
steps (`refl`), or it is a shorter run followed by one last step `hs` (`tail`); `ih` says that the property held before
that step. Placeholders: `{α : Type} (r : α → α → Prop) (a c : α) (Q : α → Prop)`. In the second goal the guide names the
two states `b` and `d`; in your proof they are `b✝` and `c✝`.

| Before | After, `refl` | After, `tail` |
|---|---|---|
| `h : Relation.ReflTransGen r a c ⊢ Q c` | `⊢ Q a` | `hs : r b d, ih : Q b ⊢ Q d` |

**R11 · `cases o`** changes the **goal list**: one goal per constructor of the type of `o`. Placeholders:
`(Q : Lane → Prop) (o : Lane)`, where `Lane` has the constructors `slow` and `fast`.

| Before | After |
|---|---|
| `o : Lane ⊢ Q o` | `⊢ Q Lane.slow`, `⊢ Q Lane.fast` |

**W3: from the invariant to the claim.** First `have hI : Linked p` by R10: `simp [Linked, morning]` computes the start,
and `linked_act ih hs` does the step. Then the state is as below, and `grind [Linked]` closes it:

| State |
|---|
| `hI : Linked p ⊢ p.shut = true → p.wet g = false` |

---

## Traps

- In a run, write the reader states as nested updates, one per action:
  `Function.update (Function.update init.rd 0 …) 0 …`. A single update with the last value is the same function, but Lean
  does not see that by computing, and the step fails.
- `rfl` does not prove `s.rd 0 ≠ .idle`, because `≠` is not an equation. Use `(by simp)`.
- A wrong state after an action fails at the action: "Application type mismatch: The argument `Step.publish ?m` has type
  `Step ?m { gp := Obj.new, …, waitset := inCS ?m, … }` but is expected to have type …". Compute the state again; `publish`
  also fills the waitset.
- `case dive g h => …` names what `cases` made. A plain `cases hs` leaves `g✝` and `h✝`, which you cannot write.
- `grind [Inv]` fails on the `publish` case even when `Inv` is right: the new waitset is `inCS s`, and `grind` does not
  unfold a definition that you did not name. The message then shows `… → w ∈ inCS s`. Add `inCS` to the list before you
  change `Inv`.
- When `grind` still fails with every definition named, read the first lines and the list "True propositions": they
  describe a state, before the action, in which your `Inv` holds. If that state cannot be reached, `Inv` needs a clause
  that excludes it.
- `grind [Inv]` does not split on `o : Obj` by itself. Do R11 first.
- Freeing `old` does not change `gp` or `waitset`, so `free` may happen twice. That is harmless here: `freed` is a set.
- The theorem does not say that `old` is ever freed. A reader that never leaves blocks the writer for ever. It also does
  not say that a reader sees the newest object: a reader may use `old` long after `publish`.
- A reader that enters after `publish` is not in the waitset, and need not be: it can only read `new`. If the waitset
  recorded only the readers that already hold a reference, the theorem would still be true here, because `deref` is one
  atomic action. A real reader loads the pointer and uses it in several instructions, so RCU waits for everyone inside.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| make a run one step longer | `have h1 : Relation.ReflTransGen r a { … } := h0.tail (…)` | R1 |
| name an action and prove its condition | `.pay 0 rfl`, or wrapped: `.usual (.pay 0 rfl)` | R2 |
| a condition with `≠` | `(by simp)` | R3 |
| `∃ t, run ∧ facts` | `exact ⟨_, h, by simp, by simp⟩` | R4 |
| which action was it? | `cases hs` | R5 |
| read a changed function | `simp only [Function.update_apply]` | R6 |
| membership in a `filter` | `simp only [Finset.mem_filter, Finset.mem_univ, true_and]` | R7 |
| membership in an `erase` | `rw [Finset.mem_erase]` | R8 |
| finish every action | `<;> grind [D]` | R9 |
| a fact about every reachable state | `induction h with \| refl => … \| tail _ hs ih => …` | R10 |
| one goal per object | `cases o` | R11 |
