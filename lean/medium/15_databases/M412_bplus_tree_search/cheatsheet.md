# M412 · B+-tree search agrees with the flattened leaves: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), and functions defined by mutual recursion (E080).
**New here:** an inductive type that contains a list of itself, a pair of theorems that use each other, and the
ordering part of the B+-tree invariant (equal depth and minimum fill are not needed for a correct search).
The exercise uses core Lean only, without Mathlib.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `{α : Type}` is any type.
- "no goals" means that the tactic closed the goal.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Some entries use toy objects, defined at the top of the guide:

| Toy object | It is | Its role in the exercise |
|---|---|---|
| `Box` = `item w`, `crate parts` | an item of weight `w`, or a crate holding a list of boxes | `Node V` |
| `weight b`, `weightL bs` | total weight of a box, of a list of boxes | `flat`, `flatL` |
| `pieces b`, `piecesL bs` | number of items | `search`, `searchL` |
| `Solid b`, `SolidL bs` | every item weighs at least 1 | `Bounded`, `BoundedL` |
| `Below l m` | two lists of equal length, each number of `l` below its partner in `m` | the two-list `match` of `BoundedL` |

## Reading the goals

| You see | It means |
|---|---|
| `Node.inner seps kids` | the long form of `.inner seps kids` |
| `flat t`, `flatL ts` | all pairs of one node, of a list of children |
| `Bounded t lo hi` | one node is ordered, and all its keys are in [lo, hi) |
| `BoundedL ts ss lo hi` | the same for the children `ts`, with the separators `ss` between them |
| `List.lookup k kvs` | `kvs.lookup k`: the value of the first pair with key `k`, as an `Option V` |
| `p.fst`, `(k, v).fst` | `p.1`: the key of a pair; `(k, v).fst` is `k` |
| `¬(k, v) ∈ flat t` | `(k, v) ∉ flat t` |
| `h✝` | a hypothesis you did not name, such as the condition that `split` adds; `omega` still uses it |
| `ts✝` | an older variable, hidden because a pattern used the name `ts` again |

---

## Part 1 · `search_iff`

Statement: if `Bounded t lo hi`, then `search t k = some v ↔ (k, v) ∈ flat t`. The search enters one child per
level, so the point is that the children it skips cannot contain k. It is proved together with its
twin in Part 2, which handles the step from one child to the next.

### Two theorems that use each other

**R1 · `mutual theorem … theorem … end`** lets each of the two proofs use **both** theorems as facts. `Box`
contains a `List Box`, so one theorem speaks about a box, the other about a list of boxes:

```lean
mutual
theorem solid_le (b : Box) (h : Solid b) : pieces b ≤ weight b := by …          -- may use solidL_le
theorem solidL_le (bs : List Box) (h : SolidL bs) : piecesL bs ≤ weightL bs := by …  -- may use both
end
```

A call plays the part of an induction hypothesis. Lean accepts it when its argument is a piece of the current
one: `parts` inside `.crate parts`, `b` or `bs` inside `b :: bs`. The other arguments may be anything.

**R2 · `cases b with | item w => … | crate parts => …`** changes the **goal list**: one goal per constructor.
It gives no induction hypothesis; R1 does that job. In the guide the arms are `?_` so that both goals stay open.
Placeholders: `(b : Box) (P : Box → Prop)`.

| Before | After |
|---|---|
| `b : Box ⊢ P b` | `w : Nat ⊢ P (Box.item w)`, `parts : List Box ⊢ P (Box.crate parts)` |

**R3 · `simp only [f]`** changes the **goal**: `f` applied to a constructor becomes the right side of its
equation. Placeholders: `(parts : List Box) (P : Nat → Nat → Prop)`.

| Before | After `simp only [pieces, weight]` |
|---|---|
| `⊢ P (pieces (Box.crate parts)) (weight (Box.crate parts))` | `⊢ P (piecesL parts) (weightL parts)` |

**R4 · `simp only [f] at h`** changes the **context**: the same step in the hypothesis `h`. Placeholders:
`(b : Box) (bs : List Box) (G : Prop)`.

| Before | After `simp only [SolidL] at h` |
|---|---|
| `h : SolidL (b :: bs) ⊢ G` | `h : Solid b ∧ SolidL bs ⊢ G` |

---

## Part 2 · `searchL_iff`

Statement: if `BoundedL ts ss lo hi`, then `searchL ts ss k = some v ↔ (k, v) ∈ flatL ts`. This is `search_iff` for
a list of children. The proof goes one child at a time: k < s means "enter this child", otherwise move on. It also
uses R1, R3 and R4.

### Two lists at once

**R5 · `match l, m with | [], [] => … | a :: l, b :: m => …`** changes the **goal list and the context**: one
goal per arm. The patterns replace `l` and `m` everywhere, in `h` too. Choose the arms that the definition of
your function uses. Placeholders: `(l m : List Nat) (P : List Nat → List Nat → Prop)`.

| Before | After |
|---|---|
| `h : Below l m ⊢ P l m` | `h : Below [] [] ⊢ P [] []`, `h : Below [] (b :: m) ⊢ P [] (b :: m)`, `h : Below (a :: l) [] ⊢ P (a :: l) []`, `h : Below (a :: l) (b :: m) ⊢ P (a :: l) (b :: m)` |

**R6 · `simp [f] at h`** **closes** the goal, whatever it is, when `h` computes to `False`. Use it for shapes that
the definition of `f` sends to `False`. Placeholders: `(a : Nat) (l : List Nat) (G : Prop)`.

| Before | After |
|---|---|
| `h : Below (a :: l) [] ⊢ G` | no goals |

**R7 · `obtain ⟨h1, h2, h3⟩ := h`** changes the **context**: a chain of `∧` becomes one hypothesis per part.
Placeholders: `(A B C G : Prop)`.

| Before | After |
|---|---|
| `h : A ∧ B ∧ C ⊢ G` | `h1 : A, h2 : B, h3 : C ⊢ G` |

### The equivalence at one step of the search

**R8 · `simp only [List.mem_append]`** changes the **goal**. The lemma is `a ∈ l ++ m ↔ a ∈ l ∨ a ∈ m`.
Placeholders: `{α : Type} (a : α) (l m : List α) (P : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ P (a ∈ l ++ m)` | `⊢ P (a ∈ l ∨ a ∈ m)` |

**R9 · `split`** changes the **goal list and the context**: one goal per branch of an `if` in the goal. The
condition joins the context without a name. Placeholders: `(m n : Nat) (x y : Option Nat) (P : Option Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ P (if m < n then x else y)` | `h✝ : m < n ⊢ P x`, `h✝ : ¬m < n ⊢ P y` |

**R10 · `rw [e]`** with `e : A ↔ B` changes the **goal**: `rw` accepts `↔` as it accepts `=`. `e` may be a theorem
applied to its arguments. Placeholders: `(A B : Prop) (P : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ P A` | `⊢ P B` |

**R11 · `constructor`** on `↔` changes the **goal list**: one goal per direction. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

**R12 · `refine h.resolve_right fun hb => ?_`** changes the **goal and the context**. The lemma is
`Or.resolve_right : A ∨ B → ¬B → A`: to get `A`, refute `B`. Its mirror image is
`Or.resolve_left : A ∨ B → ¬A → B`. Placeholders: `(A B : Prop)`.

| Tactic | Before | After |
|---|---|---|
| `refine h.resolve_right fun hb => ?_` | `h : A ∨ B ⊢ A` | `h : A ∨ B, hb : B ⊢ False` |
| `refine h.resolve_left fun ha => ?_` | `h : A ∨ B ⊢ B` | `h : A ∨ B, ha : A ⊢ False` |

**R13 · `have := H _ hx`, then `omega`** changes the **context**, then **closes** the goal. `∀ p ∈ l, Q p` is
short for `∀ p, p ∈ l → Q p`, so `H` takes the element first (`_`: Lean reads it off `hx`) and the membership
proof second. `omega` finds a contradiction between linear facts on `Nat`; it splits `∧` and reads `(n, c).fst`
as `n`. Placeholders: `(l : List (Nat × Char)) (lo hi n : Nat) (c : Char)`.

| Before | After `have := H _ hx` | After `omega` |
|---|---|---|
| `hx : (n, c) ∈ l, hn : n < lo ⊢ False` | `hx : (n, c) ∈ l, hn : n < lo, this : lo ≤ (n, c).fst ∧ (n, c).fst < hi ⊢ False` | no goals |

### Worked combinations (W1, W2, on objects that are not the exercise's)

**W1: ruling out one half of `l ++ m`.** All of `m` is at least 10, `n < 10` and `n ∈ l ++ m`, so `n ∈ l`:
R8 in `h`, then R12 and R13.

| After | The state is |
|---|---|
| `rw [List.mem_append] at h` | `h : n ∈ l ∨ n ∈ m ⊢ n ∈ l` |
| `refine h.resolve_right fun hr => ?_` | `hr : n ∈ m ⊢ False` |
| `have := hm _ hr` | `this : 10 ≤ n ⊢ False` |
| `omega` | no goals |

**W2: recursion on two lists.** `Below l m → l.length = m.length`: R5, R6 for the two impossible shapes, then R4
and R7. The theorem calls itself on `l m`, pieces of `a :: l` and `b :: m`.

---

## Part 3 · `search_none`

Statement: if `Bounded t lo hi`, then `search t k = none ↔ ∀ v, (k, v) ∉ flat t`. It follows from `search_iff`
alone; the tree is not needed any more.

**R14 · `rw [Option.eq_none_iff_forall_ne_some]`** changes the **goal**. The lemma is
`o = none ↔ ∀ a, o ≠ some a`. Placeholders: `{α : Type} (o : Option α) (P : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ P (o = none)` | `⊢ P (∀ (a : α), o ≠ some a)` |

**R15 · `simp only [← e _]`** changes the **goal**: it uses `e : ∀ a, A a ↔ B a` from right to left, also under a
`∀`, where `rw` cannot go. Write `_` for the argument that the `∀` binds. If the two sides of an `↔` become the
same, it also closes the goal. Placeholders: `{α : Type} (A B : α → Prop) (P : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ P (∀ (a : α), ¬B a)` | `⊢ P (∀ (a : α), ¬A a)` |

### Worked combination (W3)

**W3: "no answer" from "which answer".** From `f n = some a ↔ R n a` for all `n`, `a`, get
`f n = none ↔ ∀ a, ¬R n a`: R14, then R15.

---

## Part 4 · `needs_bounds`

Statement: there are a tree `t : Node Nat`, a key `k` and a value `v` with `(k, v) ∈ flat t` and
`search t k = none`. By `search_iff`, such a tree is not `Bounded t lo hi` for any
`lo` and `hi`. So that hypothesis cannot be dropped from Part 1.

**R16 · `refine ⟨x, y, ?_, ?_⟩`, then `decide`** changes the **goal**, then **closes** it. `x` and `y` are your
witnesses for `∃ a b, … ∧ …`; each `?_` is one half of the `∧`. `decide` evaluates a goal without variables;
membership in a concrete list counts.

| Before | After `refine ⟨.crate [.item 0, .item 0], 2, ?_, ?_⟩` | After `decide` in each |
|---|---|---|
| `⊢ ∃ b n, n ∈ [pieces b, 7] ∧ weight b = 0` | `⊢ 2 ∈ [pieces (Box.crate [Box.item 0, Box.item 0]), 7]`, `⊢ weight (Box.crate [Box.item 0, Box.item 0]) = 0` | no goals |

---

## Traps

- `induction t` fails: "The `induction` tactic does not support the type `M412.Node` because it is a nested
  inductive type". `fun_induction search t k` fails too: "No functional induction theorem for `search`, or function
  is mutually recursive". Use R1 with R2.
- Leave both theorems between the given `mutual` and `end`. Do not write a second `mutual … end` in the file. Lean
  accepts it, but `./check` takes its `end` for the end of the namespace and prints FAIL; only `./check -v` shows
  the reason, "Unknown constant" for the theorems after it.
- Each child has its own range. `search_iff t lo hi k v h3` fails with "Application type mismatch": `h3` is
  `Bounded t lo s`, so the call is `search_iff t lo s k v h3`. The same holds for `keysL_in`: its range is s, hi.
- `keysL_in ts ss s hi h4 hr` fails with "Application type mismatch", because the element comes before the
  membership proof. Write `keysL_in ts ss s hi h4 _ hr` (R13).
- `omega` before that `have` fails with "omega could not prove the goal": `omega` does not know what `Bounded` or
  `flatL` mean.
- In the arm `[t], []`, unfolding `flatL` leaves `flat t ++ []`. Add `List.append_nil` to the `simp only`.
- `rw [← search_iff t lo hi k _ h]` in `search_none` fails with "Did not find an occurrence of the pattern": the
  value is bound by `∀` (R15).
- `decide` on `needs_bounds` as it stands fails with "failed to synthesize Decidable": Lean cannot try all trees.
  Give the witnesses first. If `decide` "proved that the proposition … is false", your tree is not a
  counterexample.
- B+-trees: a key equal to a separator belongs to the child on the right, since the test is `k < s`. A separator
  need not be a key of the table.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| two proofs that use each other | `mutual theorem … theorem … end` | R1 |
| one goal per constructor | `cases t with \| leaf kvs => … \| inner seps kids => …` | R2 |
| unfold in the goal / in `h` | `simp only [f]` / `simp only [f] at h` | R3, R4 |
| split two lists | `match ts, ss with \| [], _ => … \| t :: ts, s :: ss => …` | R5 |
| an impossible shape | `simp [f] at h` | R6 |
| open a chain of `∧` | `obtain ⟨h1, h2, h3, h4⟩ := h` | R7 |
| `a ∈ l ++ m` → `∨` | `simp only [List.mem_append]` | R8 |
| an `if` in the goal | `split` | R9 |
| replace `A` by `B`, given `A ↔ B` | `rw [e]` | R10 |
| prove `A ↔ B` | `constructor` | R11 |
| `A` from `h : A ∨ B` | `refine h.resolve_right fun hb => ?_` | R12 |
| `B` from `h : A ∨ B` | `refine h.resolve_left fun ha => ?_` | R12 |
| a member that is out of range | `have := H _ hx`, `omega` | R13 |
| `o = none` → `∀ a, o ≠ some a` | `rw [Option.eq_none_iff_forall_ne_some]` | R14 |
| rewrite under `∀` | `simp only [← e _]` | R15 |
| a concrete example | `refine ⟨x, y, ?_, ?_⟩`, then `decide` | R16 |
| see the state | infoview | |
