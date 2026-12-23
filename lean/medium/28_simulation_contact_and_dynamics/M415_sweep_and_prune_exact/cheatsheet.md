# M415 · Sweep-and-prune finds exactly the overlapping pairs: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), including induction on lists. **New here:** ordered lists as
`List.Pairwise`, induction when the list comes with hypotheses, `if` inside a recursive function, and finite
sets of pairs (`Finset (ℕ × ℕ)`).

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists the
placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`.
- `G` is any goal: the step changes the context and leaves the goal alone.
- `{α : Type}` is any type, for example `Box × ℕ`.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

Each `sorry` in the exercise is replaced by `by` and your tactics. Your own lemmas go above the theorem that uses them.

## Reading the goals

| You see | It means |
|---|---|
| `a.1`, `a.2` | for a labelled box `a : Box × ℕ`: the box, and its label. `a.1.maxx` is the right edge of the box |
| `bs.zipIdx` | `bs` with each element paired with its position: `[p, q]` becomes `[(p, 0), (q, 1)]` |
| `scan a ps` | the row of `a`: the pairs reported while going through `ps`, up to the first box that starts beyond the right edge of `a` |
| `sweep ps` | the rows of all boxes of `ps`, each against the boxes after it, joined with `++` |
| `sap bs` | `sweep bs.zipIdx`, a list of pairs of labels |
| `allPairs bs` | the finite set of all pairs `(i, j)` with `i < j` whose boxes overlap |
| `List.Pairwise R l` | `R p q` holds whenever `p` comes before `q` in `l` (you may write `l.Pairwise R`) |
| `l.Nodup` | no element occurs twice in `l` |
| `l.toFinset` | the finite set of the elements of `l`; order and repetitions are forgotten |
| `∃ b ∈ l, Q b` | short for `∃ b, b ∈ l ∧ Q b` |
| `ih✝` | an older hypothesis whose name was reused; you cannot refer to it |

The three theorems marked GIVEN in the spec are already proved. Use them, and skip their proofs.

The model covers the broad phase in two dimensions, with integer coordinates. It does not check how the list gets
sorted, how many pairs are tested, or whether the objects inside two overlapping boxes really touch (the narrow phase).

---

## Part 1 · `sap_exact`

Statement: if the boxes are sorted by left edge and well-formed, then `sap bs` contains no pair twice, and its pairs
are exactly the overlapping pairs `(i, j)` with `i < j`. You prove it through two lemmas of your own: one about
`scan`, one about `sweep`. Neither function mentions `bs`, so state both lemmas for any list `ps`.

### Induction on a list with hypotheses about it

**R1 · `induction l with`** changes the **goal list**: one goal for `[]` and one for `c :: l`. A hypothesis about `l`
becomes a premise of the induction hypothesis `ih`. Placeholders: `{α : Type} (Q P : List α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `hl : Q l ⊢ P l` | `hl : Q [] ⊢ P []`, `ih : Q l → P l, hl : Q (c :: l) ⊢ P (c :: l)` |

**R2 · `simp [D]`** **closes** a goal about the empty list or a concrete list, with the definitions `D` opened.
`simp at hx` closes any goal when `hx` says `x ∈ []`, which is false. Placeholders: `Small z`, defined as `z ≤ 9`;
`(x : ℕ) (G : Prop)`.

| Tactic | Closes |
|---|---|
| `simp [Small]` | `⊢ ∀ z ∈ [3, 5], Small z` |
| `simp at hx` | `hx : x ∈ [] ⊢ G` |

**R3 · `rw [List.pairwise_cons] at hs`** changes the **context**: `hs.1` compares the head `c` with every later
element, `hs.2` is the order of the tail. Placeholders: `{α : Type} (R : α → α → Prop) (c : α) (l : List α)`.

| Before | After |
|---|---|
| `hs : List.Pairwise R (c :: l) ⊢ G` | `hs : (∀ a' ∈ l, R c a') ∧ List.Pairwise R l ⊢ G` |

**R4 · `rw [List.forall_mem_cons]`** changes the **goal**, or the **context** with `at hq`: a fact about all elements
of `c :: l` becomes a fact about `c` and one about the elements of `l`. Placeholders:
`{α : Type} (Q : α → Prop) (c : α) (l : List α)`.

| Before | After |
|---|---|
| `hq : ∀ q ∈ c :: l, Q q ⊢ G` | `hq : Q c ∧ ∀ x ∈ l, Q x ⊢ G` |
| `⊢ ∀ q ∈ c :: l, Q q` | `⊢ Q c ∧ ∀ x ∈ l, Q x` |

**R5 · `have ih := ih h1 h2`** changes the **context**: it supplies the premises of `ih` and keeps the conclusion.
You need this before `rw [ih]`, or `rw` asks for the premises as extra goals. Placeholders: `(A B C : Prop)`.

| Before | After |
|---|---|
| `ih : A → B → C, h1 : A, h2 : B ⊢ G` | `ih : C ⊢ G` |

**R6 · `rw [f]`** changes the **goal**: it opens one step of a recursive function applied to `c :: l`, or the body of a
plain definition. Placeholders: `(m : ℤ) (c : ℤ × ℕ) (l : List (ℤ × ℕ))`, and `big m l`, which lists the labels of the
entries of `l` whose number is larger than `m`.

| Before | After |
|---|---|
| `⊢ P (big m (c :: l))` | `⊢ P (if m < c.1 then c.2 :: big m l else big m l)` |

### Cases and order

**R7 · `split`, then `next h =>`** changes the **goal list**: one goal per branch of the outermost `if`. `next h =>`
names the condition of that branch (`split <;> rename_i h` names it in both). A nested `if` needs a second `split`.
Placeholders: `{α : Type} (A : Prop) [Decidable A] (u v : α)` (`Decidable`: Lean can compute whether `A` holds).

| Before | After |
|---|---|
| `⊢ P (if A then u else v)` | `h : A ⊢ P u`, `h : ¬A ⊢ P v` |

**R8 · `lt_of_lt_of_le h1 h2`, `le_trans h1 h2`** change the **context**, used as `have e := …`: they chain two
comparisons. Placeholders: `(r s t : ℤ)`.

| Before | After |
|---|---|
| `h1 : r < s, h2 : s ≤ t ⊢ G` | `e : r < t ⊢ G` |
| `h1 : r ≤ s, h2 : s ≤ t ⊢ G` | `e : r ≤ t ⊢ G` |

**R9 · `rintro ⟨-, b, hb, hq⟩`** changes the **goal and the context**: it assumes the left side of `→` and takes it
apart. `-` throws a part away. Placeholders: `(A : Prop) (l : List α) (Q : α → Prop)`.

| Before | After |
|---|---|
| `⊢ (A ∧ ∃ b ∈ l, Q b) → G` | `b : α, hb : b ∈ l, hq : Q b ⊢ G` |

**R10 · `exact absurd h (not_le.mpr h')`** **closes** any goal from two facts that contradict each other.
`not_le.mpr` turns `r < s` into `¬s ≤ r`. Placeholders: `(r s : ℤ) (G : Prop)`.

| Closes |
|---|
| `h : s ≤ r, h' : r < s ⊢ G` |

### Membership

**R11 · `rw [List.mem_cons]`, `rw [List.mem_append]`** change the **goal**: membership in `c :: l` or in `l ++ m`
becomes `∨`. Placeholders: `{α : Type} (x c : α) (l m : List α)`.

| Before | After |
|---|---|
| `⊢ P (x ∈ c :: l)` | `⊢ P (x = c ∨ x ∈ l)` |
| `⊢ P (x ∈ l ++ m)` | `⊢ P (x ∈ l ∨ x ∈ m)` |

**R12 · `grind`** **closes** a goal that follows from the context by case splits, equalities, membership in `c :: l`
and linear order. It takes pairs apart and finds the witness of an `∃` among the terms at hand. It does not do the
induction. Placeholders: `(Q : ℤ → Prop) (c : ℤ × ℕ) (l : List (ℤ × ℕ)) (y : ℕ)`.

| Closes |
|---|
| `hc : Q c.1 ⊢ (y = c.2 ∨ ∃ z, (z, y) ∈ l ∧ Q z) ↔ ∃ z, (z, y) ∈ c :: l ∧ Q z` |

### From the lemmas to the theorem

**R13 · `hs.imp (fun h => h.2)`** changes the **context**, used in `have e : … := …`: from a `Pairwise` of a relation
to a `Pairwise` of a weaker one. The function proves "relation implies weaker relation" for one pair. Placeholders:
`{α : Type} (R T : α → α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `hs : List.Pairwise (fun p q => R p q ∧ T p q) l ⊢ G` | `e : List.Pairwise T l ⊢ G` |

**R14 · `ext ⟨x, y⟩`, then `rw [List.mem_toFinset]`** change the **goal and the context**: two finite sets are equal
when they have the same members, and a member of `l.toFinset` is a member of `l`. Placeholders:
`(l : List (ℕ × ℕ)) (T : Finset (ℕ × ℕ))`.

| Before | After `ext ⟨x, y⟩` | After `rw [List.mem_toFinset]` |
|---|---|---|
| `⊢ l.toFinset = T` | `x y : ℕ ⊢ (x, y) ∈ l.toFinset ↔ (x, y) ∈ T` | `⊢ (x, y) ∈ l ↔ (x, y) ∈ T` |

**R15 · `List.fst_mem_of_mem_zipIdx hq`** changes the **context**, used as `have e := …` or inside a term: the first
part of a labelled element is an element of the original list. Placeholders: `{α : Type} (l : List α) (q : α × ℕ)`.

| Before | After |
|---|---|
| `hq : q ∈ l.zipIdx ⊢ G` | `e : q.1 ∈ l ⊢ G` |

### Worked combinations (W1–W2, on numbers with labels)

**W1: what a recursive function with an `if` returns.** `y ∈ big m l ↔ ∃ z, (z, y) ∈ l ∧ m < z`. Induction, open
`big`, one case per branch. In the first branch, `rw [List.mem_cons, ih]` leaves a goal of the shape in R12, and
`grind` closes it.

`big` visits the whole list, so it needs no hypothesis about the order. A function that stops early does.

**W2: the head of an ordered list is its smallest element.** R3 on the hypothesis, R4 on the goal:

```lean-goal
⊢ ∀ q ∈ c :: l, c ≤ q
⊢ c ≤ c ∧ ∀ x ∈ l, c ≤ x
```

---

## Part 2 · `unsorted_misses`

Statement: there are well-formed boxes, in some unsorted order, and a pair of labels that is in `allPairs` but not in
`sap`. It needs no new entry: name the data with `refine ⟨list, ?_, pair, ?_, ?_⟩`, prove `WF` with R2, and let
`decide` compute the two membership goals.

**W3: a counterexample is data plus computed checks.** For "some list of numbers up to 9 has a number below its
label", `refine ⟨[4, 0], ?_, (0, 1), ?_, ?_⟩` leaves three goals:

```lean-goal
⊢ ∀ z ∈ [4, 0], z ≤ 9
⊢ (0, 1) ∈ [4, 0].zipIdx
⊢ (0, 1).1 < (0, 1).2
```

---

## Traps

- Do not start with induction on `bs` in `sap_exact`. The labels of the tail of `bs` start at 0 again, so the
  induction hypothesis talks about other pairs. Labels are fixed once you work with `ps : List (Box × ℕ)`.
- In the stopping case, `h` is only about `c`. The boxes after `c` are never looked at, and one of them could overlap
  `a`. Sortedness rules that out, and this is the only place where completeness needs it.
- `scan` tests one of the two x comparisons. The other one, `a.1.minx ≤ c.1.maxx`, needs both the order and `WF`.
  Without it, plain `grind` fails in the case where the row reports `c`.
- `WF` is a `def`, so `linarith`, `omega` and plain `grind` do not look inside. `hw.1` still works for `hw : WF b` and
  gives `b.minx ≤ b.maxx`.
- `Overlap` and `OverlapY` are `abbrev`s: `omega`, `grind` and `decide` open them by themselves. `linarith` and plain
  `simp` do not. For `h : Overlap a b`, write `simp [Overlap] at h`, or give `linarith` the comparison it needs:
  `linarith [h.2.2.2]` uses `b.miny ≤ a.maxy`.
- After `induction`, `ih` still has premises (R1). Pay them with the tails of your hypotheses (R5).
- `decide` cannot find a witness: on `∃ bs, …` it fails. Name the list and the pair first.
- An unsorted list can also make `sap` report a pair that does not overlap. That does not prove `unsorted_misses`,
  which asks for a missed pair.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a list | `induction ps with \| nil => … \| cons c ps ih => …` | R1 |
| empty or concrete list | `simp [names]`; `simp at hx` for `hx : x ∈ []` | R2 |
| order of `c :: l` → head and tail | `rw [List.pairwise_cons] at hs` | R3 |
| `∀ q ∈ c :: l, …` → head and tail | `rw [List.forall_mem_cons]` (`at h`) | R4 |
| pay the premises of `ih` | `have ih := ih h1 h2` | R5 |
| open one step of a function | `rw [f]` | R6 |
| one goal per `if` branch | `split`, then `· next h => …` | R7 |
| chain `<` and `≤` | `lt_of_lt_of_le h1 h2`, `le_trans h1 h2` | R8 |
| take apart `A ∧ ∃ b, …` | `rintro ⟨-, b, hb, hq⟩` | R9 |
| contradiction of `≤` and `<` | `exact absurd h (not_le.mpr h')` | R10 |
| membership in `c :: l`, `l ++ m` | `rw [List.mem_cons]`, `rw [List.mem_append]` | R11 |
| membership bookkeeping | `grind` | R12 |
| weaken a `Pairwise` | `hs.imp (fun h => h.2)` | R13 |
| equality of finite sets of pairs | `ext ⟨x, y⟩; rw [List.mem_toFinset]` | R14 |
| labelled element → element | `List.fst_mem_of_mem_zipIdx hq` | R15 |
| computed membership | `decide` | W3 |
