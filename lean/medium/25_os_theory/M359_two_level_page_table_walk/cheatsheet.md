# M359 · A two-level page table implements its map: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's `Function.update`, `Option.bind`, and a
*page table*: the tree of small tables in which an operating system stores its map from virtual pages to
physical frames. Pages and frames are blocks of memory of one fixed size, named by number. A full address also has
an offset inside its page, which translation does not change; the exercise leaves it out, so its "address" `va` is a
page number. A tree with two levels needs a level-2 table only
for the parts of the address space in use. The theorems say that this saving is invisible: seen through `walk`, the
tree is a plain function, and `map` and `unmap` each change it at one address.

## How to read an entry

Each entry is one tactic or one lemma used with `rw` or `simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Nat → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `(p G : Prop)` are any two statements.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `t (hi va)` | the level-1 entry for `va`: `some l2` (a level-2 table) or `none` |
| `l2 (lo va)` | the entry for `va` in the level-2 table `l2`: `some f` (frame `f`) or `none` |
| `o.bind g`, `o.bind fun l2 => …` | `none` if `o` is `none`; `g a` if `o` is `some a` |
| `Function.update f a v` | the function `f`, except that it returns `v` at `a` |
| `fun x => none` | the empty level-2 table (`fun _ => none` in the spec) |
| `match o with \| some l2 => … \| none => …` | the first branch if `o` is `some l2`, the second if it is `none` |
| `↑x` | the number inside `x : Fin 16`; also written `x.val` |
| `val✝` | a name Lean made up, here for the level-2 table after `cases`. `\| some l2 =>` gives it a name you can use |

---

## Part 1 · `va_eq_iff`

Statement: `x = y ↔ hi x = hi y ∧ lo x = lo y`. Two addresses are equal exactly when both of their indices are. This
milestone is a helper for the two theorems, which compare addresses while `walk` compares indices.

**R1 · `simp only [Fin.ext_iff]`** changes the **goal**. The lemma is `i = j ↔ ↑i = ↑j`: elements of `Fin n` are
equal when their numbers are. `simp only` rewrites every such equation in the goal, `rw` only one of them.
Placeholders: `(n : Nat) (i j : Fin n) (P : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ P (i = j)` | `⊢ P (↑i = ↑j)` |

**R2 · `simp only [f]`** changes the **goal**: a defined name becomes its body, and `↑⟨m, _⟩` becomes `m`.
Several names go in one list, `simp only [f, g]`. Placeholders: `(i : Fin 8)`, and `back` defined in the guide by
`back i = ⟨7 - i, _⟩`, the index counted from the other end.

| Before | After |
|---|---|
| `⊢ P ↑(back i)` | `⊢ P (7 - ↑i)` |

**R3 · `omega`** **closes** facts about `Nat` and `Int` built from `+`, `-`, `<`, `=`, `∧`, `↔`, and `*`, `/`, `%` by
numerals. It also knows `↑i < n` for `i : Fin n`. Placeholders: `(a b : Nat)`; the example closes this goal:

| Before |
|---|
| `h : a / 10 = b, k : a % 10 = 3 ⊢ a = 10 * b + 3` |

**W1: an equation in `Fin 8` as arithmetic.** The claim is `back i = j ↔ ↑i + ↑j = 7`. R1 and R2 in one call give

```lean-goal
⊢ 7 - ↑i = ↑j ↔ ↑i + ↑j = 7
```

and `omega` closes it.

---

## Part 2 · `walk_map`

Statement: `walk (map t va f) = Function.update (walk t) va (some f)`. After mapping `va` to `f`, the walk gives
`some f` at `va` and is unchanged at every other address, whether or not a new level-2 table was needed.

### Functions and updates

**R4 · `funext x`** changes the **goal and the context**: two functions are equal when they agree at every `x`.
Placeholders: `(f g : Nat → Nat)`.

| Before | After |
|---|---|
| `⊢ f = g` | `x : Nat ⊢ f x = g x` |

**R5 · `simp only [Function.update_apply]`** changes the **goal**: reading an updated function at `x` becomes an `if`
that asks whether `x` is the updated place. Placeholders: `(f : Nat → Nat) (a v x : Nat)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a v x)` | `⊢ P (if x = a then v else f x)` |

**R6 · `simp only [e]`** for `e : p ↔ q` changes the **goal**: the condition of an `if` is replaced by an equivalent
one. `rw [e]` can fail here with "motive is not type correct" (see Traps). `e` may be a theorem of yours; Lean fills in
its arguments. Placeholders: `(p q : Prop) [Decidable p] [Decidable q] (x y : Nat)`; `Decidable p` is what every
`if p` needs.

| Before | After |
|---|---|
| `e : p ↔ q ⊢ P (if p then x else y)` | `⊢ P (if q then x else y)` |

### Definitions and case splits

`visits` and `visit` below are the guide's own example, a visit counter per user. `c u` is `none` for a user never seen;
`visits c u` is the count, 0 for `none`. `visit c u` adds one visit, and has a `match` on `c u` in its body.

**R7 · `unfold f`** changes the **goal**: a defined name becomes its body. Several names: `unfold f g`.
Placeholders: `(c : Nat → Option Nat) (u : Nat)`.

| Before | After |
|---|---|
| `⊢ P (visits c u)` | `⊢ P ((c u).getD 0)` |

**R8 · `cases h : e`** changes the **goal list and the context**: one goal per
constructor. `e` is replaced in the goal, and `h` records what it was. To name the value yourself, write
`cases h : e with | none => … | some n => …`. Placeholders: `(g : Nat → Option Nat) (a : Nat) (P : Option Nat → Prop)`;
here `e` is `g a`.

| Before | After, `none` | After, `some …` |
|---|---|---|
| `⊢ P (g a)` | `h : g a = none ⊢ P none` | `val✝ : Nat, h : g a = some val✝ ⊢ P (some val✝)` |

**R9 · `by_cases h : p`** changes the **goal list**: the same goal twice, first with `h : p`, then with
`h : ¬p`. Placeholders: `(p G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : p ⊢ G`, `h : ¬p ⊢ G` |

### What `simp` does with the facts of a case

`simp` applies R10 and R11 by itself. R12 needs the hypothesis in the list.

**R10 · `simp only`** changes the **goal**: a `match` on a known constructor becomes its branch. Placeholders:
`(n : Nat)`.

| Before | After |
|---|---|
| `⊢ P (match some n with \| some m => m + 1 \| none => 0)` | `⊢ P (n + 1)` |

**R11 · `Option.bind_some`, `Option.bind_none`** change the **goal**: `bind` on a known option is computed.
Placeholders: `(a : Nat) (g : Nat → Option Nat) (P : Option Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P ((some a).bind g)` | `⊢ P (g a)` |
| `⊢ P (none.bind g)` | `⊢ P none` |

**R12 · `simp [h]`** for `h : ¬x = a` changes the **goal**: a read at `x` passes an update at `a`, and an `if` that needs
`x = a` takes its `else` part. Placeholders: `(f : Nat → Nat) (a v x y z : Nat) (q : Prop) [Decidable q]`.

| Before | After |
|---|---|
| `h : ¬x = a ⊢ P (Function.update f a v x)` | `⊢ P (f x)` |
| `h : ¬x = a ⊢ P (if x = a ∧ q then y else z)` | `⊢ P z` |

With `h : x = a`, `simp [h]` replaces `x` by `a` instead. Several facts go in one list: `simp [h₁, h₂, lemma]`.

**W2: recording a visit.** The claim is `visits (visit c u) = Function.update (visits c) u (visits c u + 1)`. R4 and
R5 lead to

```lean-goal
⊢ visits (visit c u) x = if x = u then visits c u + 1 else visits c x
```

Then unfold (R7), split on `h : c u` (R8) and on `hx : x = u` (R9). `simp` with the facts of the case closes each of
the four goals.

---

## Part 3 · `walk_unmap`

Statement: `walk (unmap t va) = Function.update (walk t) va none`. After unmapping `va`, the walk gives `none` at
`va` and is unchanged elsewhere. The entries are those of Part 2.

**W3: why `cases` needs `h :`.** The claim is `visits (visit c u) x = visits c x + 1`, given `hx : x = u`. The split on
`c u` replaces `c u` in the goal, but the right side says `c x` at that moment. In the case `none`, using `hx`
brings `c u` back:

```lean-goal
⊢ (some 1).getD 0 = (c u).getD 0 + 1
```

`simp [h]`, with `h : c u = none`, closes it. Without `h` nothing would be known about `c u`.

---

## Traps

- `rw [va_eq_iff]` on the condition of the `if` fails with "motive is not type correct": the `if` also contains a
  proof that `x = va` can be decided, and `rw` does not adapt it. `simp only` does (R6).
- Before `omega`, use `simp only [hi, lo]`, not `unfold hi lo`. `omega` does not see through `hi x`, nor through
  `↑⟨↑x / 4, _⟩`.
- The last `simp` needs the bodies of `walk` and `map`: unfold them (R7), before or after the splits, or put
  both names in its list. Otherwise it stops at `walk (map t va f) x = …`.
- `cases t (hi va)` without `h :` leaves goals about `t (hi va)` that nothing can close (W3).
- A fresh level-2 table maps `lo va` only. If `map` copied a neighbouring table instead, three more addresses
  could become mapped, and `walk_map` would be false.
- `unmap` never returns a level-1 entry to `none`. The table `unmap (map t va f) va` can differ from `t` as a tree even
  when `va` was not mapped in `t`. That is why the theorems compare walks, not tables.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| equations in `Fin n` → in `Nat` | `simp only [Fin.ext_iff]` | R1 |
| definitions → arithmetic, then close | `simp only [f, g]`, then `omega` | R2, R3 |
| equal functions | `funext x` | R4 |
| an update that is read → `if` | `simp only [Function.update_apply]` | R5 |
| replace the condition of an `if` | `simp only [e]` with `e : p ↔ q` | R6 |
| replace a name by its body | `unfold f` | R7 |
| `none` or `some`? | `cases h : e` | R8 |
| true or false? | `by_cases h : p` | R9 |
| compute `match` and `bind` on a known option | `simp` | R10, R11 |
| read past an update, decide an `if` | `simp [h]` with `h : ¬x = a` | R12 |
