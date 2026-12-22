# M206 · Carry-lookahead closed form: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** the core library's machine words `BitVec w`,
their bits (`getLsbD`), the arithmetic carry `BitVec.carry`, and proofs about a witness and a range of indices
(`∃ j < i`, `∀ k` between `j` and `i`). Nothing is imported.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- `Q : Nat → Prop` is any property of a bit index.
- Placeholders are written as Lean binders. `{w : Nat}` is any word width.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `BitVec w` | a word of `w` bits |
| `x.getLsbD i` | bit `i` of `x`, a `Bool`. Bit 0 is the least significant ("Lsb"); the default ("D") is `false` when `i ≥ w` |
| `BitVec.carry i x y c` | the library's carry into bit `i` of `x + y + c`, a `Bool`. Defined by arithmetic: `decide (x.toNat % 2 ^ i + y.toNat % 2 ^ i + c.toNat ≥ 2 ^ i)`, that is, the low `i` bits of `x` and `y` plus `c` overflow `i` bits (`x.toNat` is the value of `x`; `c.toNat` is 0 or 1). For `i > w` it is `false`. The exercise has carry in `c = false`; you never unfold the formula, R2 and R3 are enough |
| `a ^^ b` | xor of two Bools: true when exactly one is |
| `a \|\| b && c` | `&&` binds tighter than `\|\|`: `a \|\| (b && c)`. In the same way `A ∨ B ∧ C` is `A ∨ (B ∧ C)` |
| `a.atLeastTwo b c` | `Bool.atLeastTwo a b c`: true when at least two of the three are; defined as `a && b \|\| a && c \|\| b && c` |
| `b = true` | the proposition that the Bool `b` is true. `g x y i` is a Bool, `g x y i = true` a proposition |
| `claCarry x y i` | a proposition, not a Bool: `∃ j, j < i ∧ g x y j = true ∧ ∀ (k : Nat), j < k → k < i → p x y k = true` |

---

## Part 1 · `cla_iff`

Statement: `claCarry x y i ↔ BitVec.carry i x y false = true`. There is a carry into bit `i` exactly when some
lower bit generates one and every bit in between passes it on.

### Induction and the library carry

**R1 · `induction i with`** changes the **goal list**: one goal becomes two, and the second gains the
induction hypothesis `ih`. Write the cases as `| zero => …` and `| succ i ih => …`. Placeholders:
`(P : Nat → Prop) (i : Nat)`.

| Before | After |
|---|---|
| `i : Nat ⊢ P i` | `⊢ P 0`, `i : Nat, ih : P i ⊢ P (i + 1)` |

**R2 · `rw [BitVec.carry_zero]`** changes the **goal**. The lemma is `BitVec.carry 0 x y c = c`: the carry into
bit 0 is the carry in. Placeholders: `(x y : BitVec w) (c : Bool)`.

| Before | After |
|---|---|
| `⊢ P (BitVec.carry 0 x y c)` | `⊢ P c` |

**R3 · `rw [BitVec.carry_succ]`** changes the **goal**: the carry into bit `i + 1` becomes the majority of the
two bits at `i` and the carry into bit `i`. Placeholders: `(x y : BitVec w) (c : Bool) (i : Nat)`.

| Before | After |
|---|---|
| `⊢ P (BitVec.carry (i + 1) x y c)` | `⊢ P ((x.getLsbD i).atLeastTwo (y.getLsbD i) (BitVec.carry i x y c))` |

**R4 · `rw [f]`** changes the **goal**: a defined name with its arguments becomes its body. Placeholders:
`(x : BitVec w) (i : Nat)`, and `pair` defined in the guide by `pair x i := x.getLsbD i && x.getLsbD (i + 1)`.

| Before | After |
|---|---|
| `⊢ P (pair x i)` | `⊢ P (x.getLsbD i && x.getLsbD (i + 1))` |

### Facts about Bools

**R5 · `cases b`** changes the **goal list**: `b` may be any term of type `Bool`, not only a variable. Every
copy of it in the goal becomes `false` in the first goal and `true` in the second. Placeholders:
`(x : BitVec w) (i : Nat)`. To split on two terms at once: `cases a <;> cases b`.

| Before | After |
|---|---|
| `⊢ P (x.getLsbD i)` | `⊢ P false`, `⊢ P true` |

**R6 · `simp`** **closes** a Bool equation once enough of its inputs are `true` or `false`, for example
`true.atLeastTwo false k = (k && (false || true))` with `(k : Bool)` unknown.

**R7 · `rw [Bool.or_eq_true]`** changes the **goal**: a Bool "or" that is true becomes an `∨` of two
propositions. Placeholders: `(a b : Bool)`.

| Before | After |
|---|---|
| `⊢ P ((a \|\| b) = true)` | `⊢ P (a = true ∨ b = true)` |

**R8 · `rw [Bool.and_eq_true]`** changes the **goal**: the same for "and". Placeholders: `(a b : Bool)`.

| Before | After |
|---|---|
| `⊢ P ((a && b) = true)` | `⊢ P (a = true ∧ b = true)` |

### Statements with `↔`

**R9 · `rw [← ih]`** with `ih : A ↔ B` changes the **goal**: `B` becomes `A`. `rw` accepts an `↔` just as it
accepts an `=`; without the arrow it turns `A` into `B`. Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `ih : A ↔ B ⊢ P B` | `⊢ P A` |

**R10 · `constructor`** on an `↔` changes the **goal list**: one goal per direction, left to right first.
Placeholders: `(A B : Prop)`.

| Before | After |
|---|---|
| `⊢ A ↔ B` | `⊢ A → B`, `⊢ B → A` |

### Using what you have: `∃`, `∨` and `∀`

**R11 · `rintro ⟨j, hj, hQ⟩`** changes the **goal and the context**: it is `intro` and "take apart" in one step,
with one name per part. If the `∃` has three facts, write four names. It also opens a definition whose body is an
`∃`; you do not have to unfold it. Placeholders: `(Q : Nat → Prop) (i : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `⊢ (∃ j, j < i ∧ Q j) → G` | `j : Nat, hj : j < i, hQ : Q j ⊢ G` |

**R12 · `rintro (ha | hb)`** changes the **goal list**: one goal per side of the `∨`. Patterns nest:
`rintro (ha | ⟨hb, hc⟩)` is for `A ∨ B ∧ C → G`. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `⊢ A ∨ B → G` | `ha : A ⊢ G`, `hb : B ⊢ G` |

**R13 · `rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h`** changes the **goal list**. The lemma is
`j < i + 1 ↔ j < i ∨ j = i`; `.mp hj` uses it from left to right on `hj`, and `rcases` splits the `∨`.
Placeholders: `(j i : Nat) (hj : j < i + 1) (G : Prop)`.

| Before | After |
|---|---|
| `hj : j < i + 1 ⊢ G` | `h : j < i ⊢ G`, `h : j = i ⊢ G` |

**R14 · `have hm := hp m h1 h2`** changes the **context**: a `∀` over a range, used at one index `m`. It wants a
proof of each bound; `(by omega)` can stand in the place of `h1` or `h2` (R19). When `hp m h1 h2` is exactly your
goal, write `exact hp m h1 h2`. Placeholders: `(Q : Nat → Prop) (j n m : Nat) (h1 : j < m) (h2 : m < n)`.

| Before | After |
|---|---|
| `hp : ∀ (k : Nat), j < k → k < n → Q k ⊢ G` | `hm : Q m ⊢ G` |

**R15 · `rw [h] at hg`** changes the **context**: with `h : j = i`, every `j` in `hg` becomes `i`. The goal stays
the same. Placeholders: `(Q : Nat → Prop) (j i : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `h : j = i, hg : Q j ⊢ G` | `hg : Q i ⊢ G` |

### Proving `∨`, `∃` and `∀`

**R16 · `left`, `right`** change the **goal**: you choose which side of an `∨` to prove. Placeholders:
`(A B : Prop)`.

| Before | After `left` | After `right` |
|---|---|---|
| `⊢ A ∨ B` | `⊢ A` | `⊢ B` |

**R17 · `refine ⟨m, ?_, ?_⟩`** changes the **goal list**: you name the witness `m`, and there is one goal per fact
about it. Put a proof in place of a `?_` when you have one; if you have them all, `exact ⟨m, h1, h2⟩` closes the
goal. Like R11, it sees through a definition whose body is an `∃`. Placeholders: `(Q : Nat → Prop) (i m : Nat)`.

| Before | After |
|---|---|
| `⊢ ∃ j, j < i ∧ Q j` | `⊢ m < i`, `⊢ Q m` |

When the goal is an `∧` whose right side is such an `∃`, `constructor` splits the `∧` first, and the witness comes in
the second goal. Placeholders: also `(A : Prop)`.

| Before | After `constructor` |
|---|---|
| `⊢ A ∧ ∃ j, j < i ∧ Q j` | `⊢ A`, `⊢ ∃ j, j < i ∧ Q j` |

The brackets `⟨…⟩` nest to the right, so with `ha : A` the single line `exact ⟨ha, m, h1, h2⟩` means
`⟨ha, ⟨m, h1, h2⟩⟩` and proves both parts at once, also when the `∃` is hidden behind a definition.

**R18 · `intro k h1 h2`** changes the **goal and the context**: a `∀` over a range becomes its body, for one
unknown `k` with its two bounds. Inside `⟨…⟩` you can write the same thing as a term, `fun k h1 h2 => …`.
Placeholders: `(Q : Nat → Prop) (j n : Nat)`.

| Before | After |
|---|---|
| `⊢ ∀ (k : Nat), j < k → k < n → Q k` | `k : Nat, h1 : j < k, h2 : k < n ⊢ Q k` |

### Impossible cases

**R19 · `omega`** **closes** any goal when the numeric facts in the context contradict each other, even if the goal
is not about numbers. Two cases to recognise: `hj : j < 0`, and `h1 : i < k, h2 : k < i + 1` (no `k` lies strictly
between `i` and `i + 1`). It also proves bounds such as `k < i + 1` from `h : k < i`.

**R20 · `cases h`** with `h : false = true` **closes** any goal: `false` and `true` are different constructors.

### Worked combinations

**W1: an `∃ j < i` against a recursive Bool.** The guide's objects say "some bit of `x` below `i` is set", once as
a proposition and once as a chain of or gates. They play the roles of the exercise's objects, without a range:

| Guide | Exercise |
|---|---|
| `anySet x i := ∃ j, j < i ∧ x.getLsbD j = true` | `claCarry x y i`, which also asks that the bits in between propagate |
| `orBelow x i`, with `orBelow x (i + 1) = x.getLsbD i \|\| orBelow x i` by definition | `BitVec.carry i x y false`. Its one-step equation is not a definition: you prove it, as `hc` |

The states of the `i + 1` case, up to R9:

```lean-goal
⊢ anySet x (i + 1) ↔ orBelow x (i + 1) = true
⊢ anySet x (i + 1) ↔ (x.getLsbD i || orBelow x i) = true
⊢ anySet x (i + 1) ↔ x.getLsbD i = true ∨ orBelow x i = true
⊢ anySet x (i + 1) ↔ x.getLsbD i = true ∨ anySet x i
```

From there: R10, then R11 and R13 for one direction, R12 and R17 for the other.

**W2: a range that grows by one index.** You know `Q` strictly between `j` and `i`, and `Q i`. To get `Q` strictly
between `j` and `i + 1`: R18, then R13 on `h2 : k < i + 1`. The two goals after R13:

| Case | State |
|---|---|
| `k` is an old index | `h : k < i ⊢ Q k` |
| `k` is the new one | `h : k = i ⊢ Q k` |

**W3: a range that shrinks by one index.** The other way round there is nothing to split. After R18 the bound
`h2 : k < i` is stronger than the one `hp` wants, so R14 with `(by omega)` finishes.

---

## Traps

- Splitting on one input bit is not enough for `hc`: after `cases x.getLsbD i <;> simp` one goal is left,
  `(y.getLsbD i || BitVec.carry i x y false) = (y.getLsbD i || !y.getLsbD i && BitVec.carry i x y false)`.
  Split on both bits.
- For `hc`, unfold `g` and `p` before you split. `cases x.getLsbD i` replaces only the copies it can see, and the
  ones inside `g x y i` are hidden. Then `simp` leaves all four cases open.
- `rw [← ih]` must come after R7 and R8. Before them the goal has `(… || … && BitVec.carry i x y false) = true`,
  and `rw` reports `Did not find an occurrence of the pattern BitVec.carry i x y false = true`.
- `rw [ih]`, without the arrow, looks for `claCarry x y i`. The goal has `claCarry x y (i + 1)`, so `rw` fails with
  the same message about `claCarry x y i`.
- Going from `i` to `i + 1`, the old range condition `hp` does not fit: `Application type mismatch`, with
  `k < i` where `k < i + 1` is expected. Writing `hp k h1 (by omega)` does not help: `omega could not prove the
  goal`, because `k` may be `i`. That is the bit you know propagates (W2).
- When the witness is `i` itself, do not look for a proof that bits propagate. The range between `i` and `i + 1`
  is empty, so the two bounds on `k` contradict each other (R19).
- `omega` ignores `hp` and every fact about `g` or `p`. It only does the bounds.
- `rw [h]` with `h : j = i` rewrites `j` in the **goal**. If `j` is only in `hg`, it fails with
  `Did not find an occurrence of the pattern j`; write `rw [h] at hg` (R15).
- `rcases … with h | rfl` also works in R13, but it keeps the name `j` and removes `i`, so the goal is then
  about `j`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induct on the bit index | `induction i with \| zero => … \| succ i ih => …` | R1 |
| library carry at `0` / at `i + 1` | `rw [BitVec.carry_zero]` / `rw [BitVec.carry_succ]` | R2, R3 |
| unfold a definition | `rw [f]` | R4 |
| Bool equation | `cases a <;> cases b <;> simp` | R5, R6 |
| `(a \|\| b) = true` / `(a && b) = true` → `∨` / `∧` | `rw [Bool.or_eq_true]` / `rw [Bool.and_eq_true]` | R7, R8 |
| use `ih : A ↔ B` to turn `B` into `A` | `rw [← ih]` | R9 |
| split `A ↔ B` | `constructor` | R10 |
| take a hypothesis `∃ …` / `… ∨ …` apart | `rintro ⟨j, hj, hQ⟩` / `rintro (ha \| hb)` | R11, R12 |
| `j < i + 1`: old index or the new one? | `rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h \| h` | R13 |
| use a `∀` over a range at `m` | `hp m h1 h2`, with `(by omega)` for a bound | R14 |
| replace `j` by `i` in `hg` | `rw [h] at hg` | R15 |
| choose a side of `∨` | `left` / `right` | R16 |
| prove `A ∧ ∃ …` | `constructor`, or `exact ⟨ha, m, h1, h2⟩` | R17 |
| give a witness | `refine ⟨m, ?_, ?_⟩` / `exact ⟨m, h1, h2⟩` | R17 |
| prove a `∀` over a range | `intro k h1 h2` / `fun k h1 h2 => …` | R18 |
| bounds contradict each other | `omega` | R19 |
| `h : false = true` | `cases h` | R20 |
