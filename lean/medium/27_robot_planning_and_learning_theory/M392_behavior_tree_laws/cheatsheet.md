# M392 · Behavior-tree algebra: flattening, De Morgan, and a fallback that cannot fail: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular `inductive`, `match` and induction. E189 runs
the same trees on concrete worlds; it helps, but you do not need it. **New here:** laws about *every*
behavior tree, proved by induction on the list of children, and case splits on a computed status.

**The model.** `W` is the type of worlds (what the robot senses). One tick of a node in a world `w : W`
reports one `Status`:

| Node | Reports |
|---|---|
| `cond p` | `success` if `p w` is true, else `failure`; never `running` |
| `act f` | `f w`, any of the three |
| `seq l` | the first child status that is not `success`; `success` if all succeed or `l = []` |
| `fb l` | the first child status that is not `failure`; `failure` if all fail or `l = []` |
| `inv t` | the status of `t` with `success` and `failure` swapped; `running` stays |

Nothing is remembered between ticks, and an action only reports a status: its effect on the world is not
modeled. `tickSeq` and `tickFb` are the parts of `tick` that walk through a list of children.

## How to read an entry

Each entry is one tactic, or one lemma used with `simp only`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (for example `P : Bool → Prop`). The step changes only the part inside `P (…)`.
- The entries use the guide's own objects, not the exercise's trees:
  - An alarm rule is `sensor i`, `all rs` or `any rs`. `holds a r : Bool` says whether rule `a` holds for the
    readings `r : Nat → Bool`. `holdsAll` and `holdsAny` go through the list `rs`.
  - `Light` has three constructors, `red`, `amber`, `green`. `Light.next` gives the colour that comes after.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `BT.seq (l₁ ++ l₂)` | a sequence whose children are those of `l₁`, then those of `l₂` |
| `(BT.seq l).inv` | `BT.inv (BT.seq l)`, the tree written `.inv (.seq l)` in the statement |
| `List.map BT.inv l` | the list `l` with every child inverted, written `l.map .inv` in the statement |
| `t :: l₁ ++ l₂` | `(t :: l₁) ++ l₂` (R3) |
| `match x with \| Status.success => a \| s => s` | `a` if `x` is `success`; otherwise `x` itself, under the name `s` |
| `(match x with …).invert` | first the `match`, then `Status.invert` of its result |
| `x ≠ Status.failure` | `x = Status.failure → False` |
| `case cons.success` | the `cons` goal of the induction, in the case where the status is `success` |

---

## Part 1 · `seq_append`

Statement: `tick (.seq (l₁ ++ l₂)) w = tick (.seq [.seq l₁, .seq l₂]) w`. A sequence can be cut into two nested
sequences at any point, or, read right to left, nested sequences can be flattened. The proof goes along `l₁`.

### Induction on a list

**R1 · `induction l with | nil => … | cons a l ih => …`** changes the **goal list**: one goal for the empty
list, one for `a :: l`. The second gains `ih`, the statement for the shorter list. Variables other than `l`
stay fixed. Each `…` is that branch's proof; the guide
writes `?_` there to leave both goals open. Placeholders: `{α : Type} (P : List α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `l : List α ⊢ P l` | `⊢ P []`, `ih : P l ⊢ P (a :: l)` |

### Computing

`simp only [names]` uses exactly the names you give it, as often as it can. Give R2–R6 in one call, for
example `simp only [List.cons_append, f, g]`.

**R2 · `List.nil_append`** changes the **goal**. The lemma is `[] ++ m = m`. Placeholders:
`{α : Type} (m : List α)`.

| Before | After |
|---|---|
| `⊢ P ([] ++ m)` | `⊢ P m` |

**R3 · `List.cons_append`** changes the **goal**. The lemma is `a :: l ++ m = a :: (l ++ m)`. The list now
starts with `a ::`, so a function defined by cases on the list can compute (R6). Placeholders:
`{α : Type} (a : α) (l m : List α)`.

| Before | After |
|---|---|
| `⊢ P (a :: l ++ m)` | `⊢ P (a :: (l ++ m))` |

**R5 · `simp only [holds]`** changes the **goal**: a call of a function on a known constructor becomes the
right side of the defining equation that matches it. Placeholders: `(rs : List Rule) (r : Nat → Bool)`. In
the exercise the function is `tick`.

| Before | After |
|---|---|
| `⊢ P (holds (Rule.all rs) r)` | `⊢ P (holdsAll rs r)` |

**R6 · `simp only [holdsAll]`** changes the **goal**: on `a :: rs` the list function becomes a `match` on the
value of the first element. On `[]` it becomes the value for the empty list. Placeholders:
`(a : Rule) (rs : List Rule) (r : Nat → Bool)`. In the exercise the functions are `tickSeq` and `tickFb`.

| Before | After |
|---|---|
| `⊢ P (holdsAll (a :: rs) r)` | `⊢ P (match holds a r with \| true => holdsAll rs r \| false => false)` |

**R7 · `simp only [f] at ih ⊢`** changes the **context and the goal**: the same computation runs in `ih` and in
the goal. The `ih` part is optional when you finish with `exact ih`, which computes by itself (R11); it lets
you see that the goal and `ih` match. Type `⊢` as `|-`. Placeholders:
`(rs qs : List Rule) (r : Nat → Bool) (P Q : Bool → Prop)`.

| Before | After |
|---|---|
| `ih : P (holds (Rule.all rs) r) ⊢ Q (holds (Rule.any qs) r)` | `ih : P (holdsAll rs r) ⊢ Q (holdsAny qs r)` |

### Splitting on a computed value

**R8 · `cases h : e with …`** changes the **goal list and the context**: one goal per constructor of the type
of `e`. In the goal, `e` is replaced by that constructor. The equation `h` records which case you are in.
`e` can be any term, such as a function call. Without `h :`, the split is the same but no equation is added.
Placeholders: `(e : Nat → Light) (n : Nat) (P : Light → Prop)`.

| Before | After |
|---|---|
| `⊢ P (e n)` | `h : e n = Light.red ⊢ P Light.red`, `h : e n = Light.amber ⊢ P Light.amber`, `h : e n = Light.green ⊢ P Light.green` |

**R9 · `rfl`** **closes** `a = b` when both sides compute to the same value. A `match` on a constructor
computes, so nothing has to be simplified first. Placeholders: `(x : Light)`.

| Before | After |
|---|---|
| `⊢ (match Light.red.next with \| Light.red => x \| s => s) = Light.green` | no goals |

**R11 · `exact ih`** **closes** a goal that *computes to* the statement of `ih`; the two need not look the same.
To see what the goal computes to, run `dsimp only` first: it decides each `match` on a constructor. Name the
functions it should compute, as in `dsimp only [Light.next]`. Placeholders: `(x y : Light) (ih : x = y)`.

| Before | After `dsimp only [Light.next]` | After `exact ih` |
|---|---|---|
| `⊢ (match Light.green with \| Light.green => x \| s => s) = match Light.red.next with \| Light.green => y \| s => s` | `⊢ x = y` | no goals |

### Worked combinations (W1–W2, on objects that are not the exercise's)

**W1.** `twice rs` repeats every rule in `rs`. The law `holdsAll (twice rs) r = holdsAll rs r` goes by induction
(R1). In the `cons` case, `simp only [twice, holdsAll]` (R5, R6) gives a `match` on `holds a r` on both sides, and
`cases h : holds a r` (R8) splits them together. For `true`, the goal computes to `ih` (R11). For `false`, both
sides are `false` (R9). The goal at the start:

```lean-goal
⊢ holdsAll (twice rs) r = holdsAll rs r
```

**W2.** A `match` that gives back what it matched is equal to the matched value, but `rfl` alone does not see
it: `e n` is not a constructor, so the `match` cannot compute. Split first, then `rfl` closes every case:
`cases e n <;> rfl`.

---

## Part 2 · `inv_seq`

Statement: `tick (.inv (.seq l)) w = tick (.fb (l.map .inv)) w`. This is De Morgan's law,
¬(A ∧ B) = ¬A ∨ ¬B, for nodes with three statuses. It holds because `inv` leaves `running` alone: a running
child stops both the `seq` and the `fb`. Use R1, R5–R9 and R11 as in Part 1, plus one lemma for `map`.

**R4 · `List.map_cons`** changes the **goal**. The lemma is `List.map f (a :: l) = f a :: List.map f l`.
Placeholders: `{α β : Type} (f : α → β) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.map f (a :: l))` | `⊢ P (f a :: List.map f l)` |

---

## Part 3 · `fb_never_fails`

Statement: if `∀ w, tick t w ≠ .failure`, then `tick (.fb (l ++ [t])) w ≠ .failure`. A fallback whose last child
is a recovery that never fails (for example "stop and wait", which only reports `running`) never fails itself,
whatever children come before. Use R1–R3, R5–R8 and R11 as in Part 1; the goal is now a `≠`.

**R10 · `simp`** **closes** `c ≠ d` for two different constructors. It decides a `match` on a constructor
first. Placeholders: `(x : Light)`.

| Before | After |
|---|---|
| `⊢ (match Light.red with \| Light.green => x \| s => s) ≠ Light.green` | no goals |

**R12 · `exact absurd h hn`** **closes** any goal, from `h : A` and `hn : ¬A`. A hypothesis `e n ≠ c` is
`¬(e n = c)`. A hypothesis for all values is applied to the one you need: `hall n`. Placeholders:
`(e : Nat → Light) (n : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `h : e n = Light.red, hall : ∀ (k : Nat), e k ≠ Light.red ⊢ G` | no goals |

**W3.** Two rules `a`, `b`, where `a` never evaluates to `false`. Compute (R5, R6), split with
`cases h : holds a r` (R8). The `false` case is impossible: `exact absurd h (ha r)` (R12). The `true` case is
R10:

```lean-goal
⊢ holds (Rule.any [a, b]) r ≠ false
```

---

## Traps

- Write `cases h : tick t w` when a later step needs the equation. With plain `cases tick t w`, the case
  `failure` of Part 3 has no `h` that could contradict `ht`.
- Compute in the goal first (R5, R6), then split. If you split while the goal is still about `tick (BT.seq …)`, the case has
  not been put into the goal, and `exact ih` fails with *Type mismatch*.
- Split on the status `tick t w`, not on the tree `t`. `cases t` gives five kinds of node and no progress.
- `running` stops a `seq` **and** a `fb`. Only `success` lets a `seq` go on, and only `failure` lets a `fb` go on.
- `rfl` does not close the empty list of `seq_append`: the right side is a `match` on `tickSeq l₂ w`, which is
  not a constructor (W2).
- `decide` fails on the stopped cases of `fb_never_fails` with *Expected type must not contain free variables*:
  the other branch of the `match` still mentions `l` and `t`. Use `simp` (R10).
- `aesop`, `grind` and `try?` are banned: after the induction, `aesop` or `grind` with the tick equations does
  the case splits of `seq_append` and `fb_never_fails` by itself, and those splits are what this problem is
  about. In `inv_seq` neither one finishes the `cons` case.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a list | `induction l with \| nil => … \| cons a l ih => …` | R1 |
| compute on `[] ++ m` / `a :: l ++ m` | `simp only [List.nil_append, …]` / `simp only [List.cons_append, …]` | R2, R3 |
| `map` over `a :: l` | `simp only [List.map_cons, …]` | R4 |
| unfold a function on a known constructor or list | `simp only [f, g]` | R5, R6 |
| the same in `ih` and the goal (optional before `exact ih`) | `simp only [f, g] at ih \|-` | R7 |
| split on a computed value, keep the equation | `cases h : e with …` | R8 |
| both sides compute to the same value | `rfl` | R9 |
| two different constructors, `c ≠ d` | `simp` | R10 |
| the goal computes to `ih` | `exact ih` (look first: `dsimp only`) | R11 |
| a contradiction with `∀ w, … ≠ c` | `exact absurd h (hall w)` | R12 |
| a `match` that returns what it matched | `cases e <;> rfl` | W2 |
| see the state | infoview | |
