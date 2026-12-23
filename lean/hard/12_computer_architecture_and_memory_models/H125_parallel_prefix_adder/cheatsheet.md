# H125 · Parallel-prefix (Sklansky) carry network: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033), in particular induction on numbers and on lists. M205
(ripple-carry adder) and M206 (generate and propagate) are good preparation; the parts you need are repeated here.
**New here:** a scan (all prefixes of a list), an algorithm that recurses on two halves and the induction principle
that goes with it, `l[i]?` and `getLast?` with their `Option`s, and the library's carry `BitVec.carry`.

**The network on four elements.** `[a, b, c, d]`, with `·` for `op`:

| Stage | Value |
|---|---|
| cut in the middle | `[a, b]` and `[c, d]` |
| both halves solved | `[a, a·b]` and `[c, c·d]` |
| joined | `[a, a·b, (a·b)·c, (a·b)·(c·d)]` |
| sequential scan | `[a, a·b, a·(b·c), a·(b·(c·d))]` |

The last two rows are equal for all inputs only if `op` is associative.

**Why hardware does this (background, not proved here).** An adder needs the carry into every bit. A ripple adder
computes them one after the other. The two halves of the Sklansky network work at the same time, so `w` bits need only
about log2 `w` rows of cells. In an adder, the elements are pairs, one per bit: `g`, the bit *generates* a carry (both
input bits are 1), and `p`, it *propagates* the carry it receives (exactly one is 1). `gpOp` combines the pairs of two
neighbouring blocks of bits. The theorems say that the network's results are right; none of them is about its depth.

**What is banned, and why.** `BitVec.adc x y c` is the library's own ripple-carry adder: it returns the carry out and the
sum. `BitVec.adc_spec` says that both are right, and `BitVec.add_eq_adc` says that `x + y` is its sum. You build and
prove another adder, so these three are not allowed. `grind`, `try?` and `bv_decide` are automation; `grind` would do
most of the list steps that this exercise is about.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : α → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal. `G : Prop` is a goal that the step does not touch.
- Placeholders are written as Lean binders. `{α β : Type}` are any types; `{w : Nat}` is any word width.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide works on its own objects:

| Guide | What it is | Plays the role of |
|---|---|---|
| `nest f l` | element `i` is `f` applied `i` times to element `i` of `l`; `nest f (b :: bs) = b :: (nest f bs).map f` | `iscan`: a list function with a `map` inside |
| `rounds n` | how often `n` can be halved until it is at most 1; recursive call at `n / 2` | `sk`: a recursion that is not on the tail |
| `lastOr d l` | the last element of `l`, or `d`; a `match` on `l.getLast?` | `joinHalves` |

## Reading the goals

| You see | It means |
|---|---|
| `List.map f l` | `l.map f`: `f` applied to every element |
| `op a` | a function: `fun x => op a x`. So `l.map (op a)` puts `a` in front of every element, with `op` |
| `f ∘ f'` | the function "first `f'`, then `f`": `(f ∘ f') x` is `f (f' x)` |
| `l.getLast?` | `some` last element, or `none` if `l` is empty |
| `l[i]?` | `some` element `i` (counted from 0), or `none` past the end |
| `Option.map f o` | `f` applied to the value in `o`; `none` stays `none` |
| `o.getD d`, `l.getD i d` | the value in `o`, or `d` if there is none; element `i` of `l`, or `d` past the end |
| `if _h : c then … else …` | an `if` whose branches may use the proof `_h` of `c` or of `¬c` |
| `List.take n l`, `List.drop n l` | the first `n` elements; the others |
| `q.1`, `q.fst` | the first component of a pair, here the generate bit; `q.2`, `q.snd` is the propagate bit |
| `x.getLsbD i` | bit `i` of the word `x`, a `Bool`. Bit 0 is the least significant ("Lsb"); the default ("D") is `false` when `i ≥ w` |
| `a ^^ b` | xor of two Bools. `a ^^ b ^^ c` is grouped to the left: `(a ^^ b) ^^ c` |
| `a \|\| b && c` | `&&` binds tighter than `\|\|`: `a \|\| (b && c)` |
| `a.atLeastTwo b c` | `Bool.atLeastTwo a b c`: true when at least two of the three are |
| `BitVec.carry i x y c` | the library's carry into bit `i` of `x + y + c`, a `Bool`. The exercise has carry in `c = false` |
| `↑⟨i, hi⟩` | the number `i`, packed into `Fin w` with its bound `hi : i < w` and cast back to `Nat`. It equals `i` by `rfl` |

---

## Part 1 · `joinHalves_iscan` (milestone 1)

Statement: `joinHalves op (iscan op l) (iscan op r) = iscan op (l ++ r)`. One row of cells joins the scans of two
neighbouring lists into the scan of both.

### Induction on a list

**R1 · `induction l with`** changes the **goal list**: one goal becomes two, and the second gains the induction
hypothesis `ih`. Write the cases as `| nil => …` and `| cons a as ih => …`. Placeholders:
`{α : Type} (P : List α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `l : List α ⊢ P l` | `⊢ P []`, `a : α, as : List α, ih : P as ⊢ P (a :: as)` |

**R2 · `rw [List.cons_append]`** changes the **goal**: the `++` moves behind the first element. Placeholders:
`{α : Type} (a : α) (as r : List α)`.

| Before | After |
|---|---|
| `⊢ P (a :: as ++ r)` | `⊢ P (a :: (as ++ r))` |

**R3 · `rw [f]`** changes the **goal**: a call of a definition `f` becomes its body, or the clause that matches, one
step only. If `f` is recursive, the recursive call stays. One `rw [f]` unfolds one call (and its copies); write it twice for two calls with different arguments.
`rw [f] at h ⊢` works in the hypothesis `h` and in the goal. Placeholders: `(f : α → α) (a : α) (as : List α)`,
and `nest` from the guide.

| Before | After |
|---|---|
| `⊢ P (nest f (a :: as))` | `⊢ P (a :: List.map f (nest f as))` |

### The last element

**R4 · `cases h : o with`** for `o : Option α` changes the **goal list**: every copy of `o` in the goal becomes
`none` in the first goal and `some t` in the second. The name `h :` keeps the equation; without it you lose the
link between `t` and `o`. Write the cases as `| none => …` and `| some t => …`. Placeholders:
`{α : Type} (l : List α) (P : Option α → Prop)`, with `o` the term `l.getLast?`.

| Before | After |
|---|---|
| `⊢ P l.getLast?` | `h : l.getLast? = none ⊢ P none`, `t : α, h : l.getLast? = some t ⊢ P (some t)` |

**R5 · `rw [List.getLast?_eq_none_iff] at h`** changes the **context**: only `[]` has no last element.
Placeholders: `{α : Type} (l : List α)`.

| Before | After |
|---|---|
| `h : l.getLast? = none ⊢ G` | `h : l = [] ⊢ G` |

**R6 · `List.getLast?_cons`, then `List.getLast?_map`** change the **goal**: the last element of `a :: l.map f`
is `f` of the last element of `l`, or `a` if there is none. When `h` says what `l.getLast?` is, `rw [h]` puts it in
and `rfl` computes the rest. Placeholders: `{α : Type} (a t : α) (l : List α) (f : α → α)`.

| Before | After `rw [List.getLast?_cons]` | After `rw [List.getLast?_map]` | After `rw [h]` |
|---|---|---|---|
| `⊢ (a :: List.map f l).getLast? = some (f t)` | `⊢ some ((List.map f l).getLast?.getD a) = some (f t)` | `⊢ some ((Option.map f l.getLast?).getD a) = some (f t)` | `⊢ some ((Option.map f (some t)).getD a) = some (f t)` |

**R7 · `rw [f, h]`, then `dsimp only`** changes the **goal**. `rw [f]` unfolds a definition whose body is a
`match`, `rw [h]` puts in what the `match` looks at, and `dsimp only` takes the branch. Placeholders:
`{α : Type} (d t : α) (l : List α) (h : l.getLast? = some t)`, and `lastOr` from the guide.

| Before | After `rw [lastOr]` | After `rw [h]` | After `dsimp only` |
|---|---|---|---|
| `⊢ P (lastOr d l)` | `⊢ P (match l.getLast? with \| none => d \| some t => t)` | `⊢ P (match some t with \| none => d \| some t => t)` | `⊢ P t` |

### Lists with `map`

**R8 · `List.map_append`, then `List.map_map`** change the **goal**: `map` goes into both sides of a `++`, and two
`map`s in a row become one. Placeholders: `{α : Type} (f f' : α → α) (l r : List α)`.

| Before | After `rw [List.map_append]` | After `rw [List.map_map]` |
|---|---|---|
| `⊢ P (List.map f (l ++ List.map f' r))` | `⊢ P (List.map f l ++ List.map f (List.map f' r))` | `⊢ P (List.map f l ++ List.map (f ∘ f') r)` |

**R9 · `funext x`** changes the **goal and the context**: two functions are equal when their values at every `x`
are. `exact` sees through `∘`: a proof of `u x = f (f' x)` closes the goal below. Placeholders:
`{α : Type} (u f f' : α → α)`.

| Before | After |
|---|---|
| `⊢ u = f ∘ f'` | `x : α ⊢ u x = (f ∘ f') x` |

### Worked combination

**W1: a list function with a `map` inside.** If `f` and `f'` can be swapped, then
`nest f (l.map f') = (nest f l).map f'`. In the `cons` case, after R3 on both sides, `rw [ih]` and R8 twice:

```lean-goal
⊢ f' a :: List.map f (nest f (List.map f' as)) = f' a :: List.map f' (List.map f (nest f as))
⊢ f' a :: List.map f (List.map f' (nest f as)) = f' a :: List.map f' (List.map f (nest f as))
⊢ f' a :: List.map (f ∘ f') (nest f as) = f' a :: List.map (f' ∘ f) (nest f as)
```

Prove `hf : f ∘ f' = f' ∘ f` with R9 and finish with `rw [hf]`.

---

## Part 2 · `sk_eq_iscan`

Statement: `sk op xs = iscan op xs` for every associative `op`. The network, which works on two halves at the same
time, computes the same prefixes as the sequential scan.

**R10 · `induction n using f.induct with`** changes the **goal list**: one goal per branch of the definition `f`.
Lean makes `f.induct` for every recursive definition `f`. A branch gains its condition and one induction hypothesis
per recursive call, at the argument of that call. The cases are called `case1`, `case2`, …: write
`| case1 n h => …` and `| case2 n h ih => …`. With two recursive calls, name two hypotheses:
`| case2 xs h ih1 ih2 => …`. Placeholders: `(P : Nat → Prop) (n : Nat)`, and `rounds` from the guide.

| Before | After |
|---|---|
| `⊢ P n` | `n : Nat, h : n ≤ 1 ⊢ P n`, `n : Nat, h : ¬n ≤ 1, ih : P (n / 2) ⊢ P n` |

**R11 · `rw [dif_pos h]`, `rw [dif_neg h]`** change the **goal**: an `if` with a named condition becomes its `then`
part (from `h : c`) or its `else` part (from `h : ¬c`). Placeholders: `(n : Nat)`, and
`(f : Fin w → Bool) (i : Nat) (hi : i < w)` in the last row.

| Before | After `rw [rounds]` | After `rw [dif_… h]` |
|---|---|---|
| `h : n ≤ 1 ⊢ P (rounds n)` | `⊢ P (if _h : n ≤ 1 then 0 else rounds (n / 2) + 1)` | `⊢ P 0` |
| `h : ¬n ≤ 1 ⊢ P (rounds n)` | `⊢ P (if _h : n ≤ 1 then 0 else rounds (n / 2) + 1)` | `⊢ P (rounds (n / 2) + 1)` |
| `hi : i < w ⊢ P (if h : i < w then f ⟨i, h⟩ else false)` | | `⊢ P (f ⟨i, hi⟩)` |

**R12 · `cases xs with`** changes the **goal list**: `[]` first, then `a :: as`. No `ih`. Placeholders:
`{α : Type} (P : List α → Prop) (xs : List α)`. If a case has too many elements for a hypothesis `h` about the
length, `rw [List.length_cons] at h` twice and `omega` close it.

| Before | After |
|---|---|
| `xs : List α ⊢ P xs` | `⊢ P []`, `a : α, as : List α ⊢ P (a :: as)` |
| `h : (a :: b :: bs).length ≤ 1 ⊢ G` | `h : bs.length + 1 + 1 ≤ 1 ⊢ G` |

**R13 · `rw [List.take_append_drop]`** changes the **goal**: the first `n` elements followed by the others are the
whole list. Placeholders: `{α : Type} (n : Nat) (xs : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.take n xs ++ List.drop n xs)` | `⊢ P xs` |

### Worked combination

**W2: a proof that follows `n / 2`.** The claim is `n < 2 * 2 ^ rounds n`: that many halvings are enough. R10 gives
the two cases. The second one, after R11 and after `rw [Nat.pow_succ]`:

```lean-goal
⊢ n < 2 * 2 ^ (rounds (n / 2) + 1)
⊢ n < 2 * (2 ^ rounds (n / 2) * 2)
```

`omega` finishes it with `ih : n / 2 < 2 * 2 ^ rounds (n / 2)`.

---

## Part 3 · `gpOp_assoc`

Statement: `gpOp (gpOp a b) c = gpOp a (gpOp b c)`. It does not matter in which order three neighbouring blocks of
bits are joined. This is why the network may regroup the pairs, and it is the premise `assoc` of `sk_eq_iscan` for
`op = gpOp`. The statement is part of the frozen spec, so keep it; only the proof is yours.

**R14 · `obtain ⟨a1, a2⟩ := a`** changes the **context and the goal**: a pair is replaced by its two components.
Placeholders: `(P : Bool × Bool → Prop) (a : Bool × Bool)`.

| Before | After |
|---|---|
| `a : Bool × Bool ⊢ P a` | `a1 a2 : Bool ⊢ P (a1, a2)` |

**R15 · `decide +revert`** **closes** a goal about finitely many `Bool` variables by trying all their values, for
example `(a && b, a || b) = (b && a, b || a)`. `+revert` turns the variables of the context into a `∀` first.

---

## Part 4 · `iscan_succ` (milestone 2)

Statement: if element `i` of the scan is `a` and element `i + 1` of the input is `b`, then element `i + 1` of the
scan is `op a b`. This is the scan as a sequential circuit sees it: one more input, one more cell.

**R16 · `induction xs generalizing i with`** changes the **goal list**, like R1, but `ih` holds for every `i`, not
only for the one in your goal. Hypotheses that mention `i` move into `ih` by themselves, before an `→`. Several
variables: `generalizing i a`. Placeholders: `{α : Type} (P : List α → Nat → Prop) (xs : List α) (i : Nat)`.

| Before | After |
|---|---|
| `⊢ P xs i` | `⊢ P [] i`, `c : α, cs : List α, ih : ∀ (i : Nat), P cs i ⊢ P (c :: cs) i` |

**R17 · `cases h`** for an equation between `Option`s. With `h : some c = some a` it changes the **context and the
goal**: `h` disappears and one variable replaces the other. The variable that was introduced *later* goes away. With
`h : [][i]? = some b` it **closes** any goal: the empty list has no elements. Placeholders: `{α : Type} (c a : α)`.

| Before | After |
|---|---|
| `h : some c = some a ⊢ P a` | `⊢ P c` |

**R18 · `rw [List.getElem?_cons_zero]`, `rw [List.getElem?_cons_succ]`** change the **goal**: element 0 of `c :: cs`
is `c`, and element `i + 1` is element `i` of `cs`. Both also work `at h`. Placeholders:
`{α : Type} (c : α) (cs : List α) (i : Nat)`.

| Before | After |
|---|---|
| `⊢ P (c :: cs)[0]?` | `⊢ P (some c)` |
| `⊢ P (c :: cs)[i + 1]?` | `⊢ P cs[i]?` |

**R19 · `rw [List.getElem?_map]`** changes the **goal**: element `i` of a `map` is `f` of element `i`, if there is
one. Placeholders: `{α β : Type} (f : α → β) (l : List α) (i : Nat)`.

| Before | After |
|---|---|
| `⊢ P (List.map f l)[i]?` | `⊢ P (Option.map f l[i]?)` |

**R20 · `rw [Option.map_eq_some_iff] at h`, then `obtain ⟨a, h1, h2⟩ := h`** change the **context**: if `f` of the
value in `o` is `b`, then `o` has a value `a`, and `f a = b`. Placeholders: `{α β : Type} (f : α → β) (o : Option α) (b : β)`.

| Before | After `rw [Option.map_eq_some_iff] at h` | After `obtain ⟨a, h1, h2⟩ := h` |
|---|---|---|
| `h : Option.map f o = some b ⊢ G` | `h : ∃ a, o = some a ∧ f a = b ⊢ G` | `a : α, h1 : o = some a, h2 : f a = b ⊢ G` |

**R21 · `rw [Option.map_some]`** changes the **goal**: `Option.map` of a known value. Placeholders:
`{α β : Type} (f : α → β) (a : α)`.

| Before | After |
|---|---|
| `⊢ P (Option.map f (some a))` | `⊢ P (some (f a))` |

### Worked combination

**W3: element `i` of a list function.** If `f` keeps a property `Q` and input element `i` has it, output element `i`
has it. After R16, R3 and `cases i`, the `succ` case goes through R18 (in `hb` and in the goal), R19, R28 on `ih i hb`,
then `rw [h1]` with R21:

```lean-goal
⊢ ∃ a, (c :: List.map f (nest f cs))[i + 1]? = some a ∧ Q a
⊢ ∃ a, (List.map f (nest f cs))[i]? = some a ∧ Q a
⊢ ∃ a, Option.map f (nest f cs)[i]? = some a ∧ Q a
⊢ ∃ a_1, some (f a) = some a_1 ∧ Q a_1
```

---

## Part 5 · `gpList_get` (milestone 3)

Statement: for `i < w`, element `i` of the network's input is the pair (`g x y i`, `p x y i`). Uses R3 (for a
definition without recursion), R19 and:

**R22 · `rw [List.getElem?_range h]`** changes the **goal**: element `i` of `[0, 1, …, n - 1]` is `i`. Placeholders:
`(n i : Nat) (h : i < n)`.

| Before | After |
|---|---|
| `⊢ P (List.range n)[i]?` | `⊢ P (some i)` |

---

## Part 6 · `iscan_gp_carry` (milestone 4)

Statement: for `i < w`, element `i` of the scan of the pairs is `(BitVec.carry (i + 1) x y false, q)` for some `q`.
The block of the bits `0..i` generates a carry exactly when the addition has a carry into bit `i + 1`.
Uses R3 (for `g` and `p`) and:

### The library's carry

**R23 · `rw [BitVec.carry_succ]`** changes the **goal**: the carry into bit `i + 1` becomes the majority of the
two bits at `i` and the carry into bit `i`. Placeholders: `(x y : BitVec w) (c : Bool) (i : Nat)`.

| Before | After |
|---|---|
| `⊢ P (BitVec.carry (i + 1) x y c)` | `⊢ P ((x.getLsbD i).atLeastTwo (y.getLsbD i) (BitVec.carry i x y c))` |

**R24 · `cases b`, then `simp`.** `cases b` changes the **goal list**: `b` may be any term of type `Bool`, and every
copy of it becomes `false` in the first goal and `true` in the second. `simp` **closes** a Bool equation once enough
of its inputs are known, for example `true.atLeastTwo false c = (c && (false || true))`. For two terms:
`cases a <;> cases b <;> simp`. Placeholders: `(x : BitVec w) (i : Nat)`.

| Before | After |
|---|---|
| `⊢ P (x.getLsbD i)` | `⊢ P false`, `⊢ P true` |

**R25 · `cases e <;> rfl`** **closes** a fact about a list term `e` that holds by computation for `[]` and for every
`a :: as`. `e` need not be a variable: in the guide it is `l ++ r`, and the fact is
`(nest f (l ++ r)).head? = (l ++ r).head?`.

**R26 · `BitVec.carry_zero`, then `Bool.and_false`, `Bool.or_false`** change the **goal**: the carry into bit 0 is
the carry in, here `false`, and the `&&` and `||` disappear. Placeholders: `(x y : BitVec w) (a b : Bool)`.

| Before | After `rw [BitVec.carry_zero]` | After `rw [Bool.and_false]` | After `rw [Bool.or_false]` |
|---|---|---|---|
| `⊢ P (a \|\| b && BitVec.carry 0 x y false)` | `⊢ P (a \|\| b && false)` | `⊢ P (a \|\| false)` | `⊢ P a` |

### Statements with `∃`

**R27 · `exact ⟨v, rfl⟩`** **closes** a goal `∃ q, …` when, with the value `v` for `q`, both sides compute to the same
thing. If the equation decides the value, `exact ⟨_, rfl⟩` lets Lean find it. Example: `∃ q, some (a, b) = some (a, q)`,
with `v` = `b`.

**R28 · `obtain ⟨q, hq⟩ := h`** changes the **context**: you get a value and what holds for it. In the place of `h` you
can write a call: `obtain ⟨q, hq⟩ := ih (by omega)`, where `(by omega)` proves the bound that `ih` asks for.
Placeholders: `{α : Type} (o : Option α)`.

| Before | After |
|---|---|
| `h : ∃ q, o = some q ⊢ G` | `q : α, hq : o = some q ⊢ G` |

---

## Part 7 · `skCarry_eq`

Statement: `skCarry x y i = BitVec.carry i x y false` for `i ≤ w`. Every carry that the network delivers is the
library's carry; `i = w` is the carry out. Uses R3, R26, R28 and:

**R29 · `rw [List.getD_eq_getElem?_getD]`** changes the **goal**: "element `i`, or `d`" is written with `l[i]?`, so
that an equation about `l[i]?` can be used. Placeholders: `{α : Type} (l : List α) (i : Nat) (d : α)`.

| Before | After |
|---|---|
| `⊢ P (l.getD i d)` | `⊢ P (l[i]?.getD d)` |

---

## Part 8 · `skSum_eq_add`

Statement: `skSum x y = x + y`. The word built from the propagate bits and the network's carries is the library's sum.
Uses R3 (for `skSum` and `p`), R11 and:

**R30 · `apply BitVec.eq_of_getLsbD_eq`, then `intro i hi`** changes the **goal and the context**: words are equal when
their bits below `w` are. Placeholders: `(x y : BitVec w)`.

| Before | After `apply BitVec.eq_of_getLsbD_eq` | After `intro i hi` |
|---|---|---|
| `⊢ x = y` | `⊢ ∀ (i : Nat), i < w → x.getLsbD i = y.getLsbD i` | `i : Nat, hi : i < w ⊢ x.getLsbD i = y.getLsbD i` |

**R31 · `rw [BitVec.getLsbD_ofFnLE]`** changes the **goal**: bit `i` of `ofFnLE f` becomes `f` at `i`, inside an `if`
because `f` only accepts indices below `w`. Drop the `if` with R11. Placeholders: `(f : Fin w → Bool) (i : Nat)`.

| Before | After |
|---|---|
| `⊢ P ((BitVec.ofFnLE f).getLsbD i)` | `⊢ P (if h : i < w then f ⟨i, h⟩ else false)` |

**R32 · `rw [BitVec.getLsbD_add hi]`** changes the **goal**: bit `i` of a sum is a xor of two bits and the library's
carry, grouped to the right. Placeholders: `(x y : BitVec w) (i : Nat) (hi : i < w)`.

| Before | After |
|---|---|
| `⊢ P ((x + y).getLsbD i)` | `⊢ P (x.getLsbD i ^^ (y.getLsbD i ^^ BitVec.carry i x y false))` |

**R33 · `rw [Bool.xor_assoc]`** changes the **goal**. The lemma is `(a ^^ b ^^ c) = (a ^^ (b ^^ c))`.
Placeholders: `(a b c : Bool)`.

| Before | After |
|---|---|
| `⊢ P (a ^^ b ^^ c)` | `⊢ P (a ^^ (b ^^ c))` |

### Worked combination

**W4: a word given by `ofFnLE`, compared bit by bit.** The word whose bits are `!x.getLsbD i` is `~~~x` (bitwise
not). The states after R30, R31 and R11:

```lean-goal
⊢ (BitVec.ofFnLE fun i => !x.getLsbD ↑i).getLsbD i = (~~~x).getLsbD i
⊢ (if h : i < w then !x.getLsbD ↑⟨i, h⟩ else false) = (~~~x).getLsbD i
⊢ (!x.getLsbD ↑⟨i, hi⟩) = (~~~x).getLsbD i
```

---

## Traps

- **`induction xs` on `sk` leads nowhere.** Its hypothesis is `ih : sk op as = iscan op as`, about the tail, but `sk`
  never calls itself on the tail. Use R10.
- **`rw [assoc]` inside a `map`.** In `List.map (op (op a t)) l` the function `op (op a t)` still waits for its second
  argument, so Lean says "Did not find an occurrence of the pattern `op (op ?a ?b) ?c`". Go to values with R9 first.
- **`rw [if_pos h]` on `sk`.** The `if` has a named condition (`if _h : …`), and `if_pos` is for an `if` without one:
  "Did not find an occurrence of the pattern". Use `dif_pos`, `dif_neg` (R11).
- **`simp [sk]`** unfolds `sk` again and again, inside its own recursive calls: "maximum recursion depth has been
  reached". `rw [sk]` unfolds it once (R3).
- **`decide` without `+revert`** says "Expected type must not contain free variables". With `+revert` but without R14
  it says "failed to synthesize `Decidable (∀ (a b c : Bool × Bool), …)`": the core library can try all Bools, not
  all pairs.
- **No `generalizing` in milestone 2.** Then `ih` speaks about the same `i` and `a` as the goal. In the `succ` case
  you need it at a smaller index, and for the prefix `a'` of the shorter list.
- **Milestone 4 speaks about the scan, not about the network.** In `skCarry_eq`, `rw [hq]` fails while the goal still
  contains `(sk gpOp (gpList x y))[i]?`. Rewrite with `sk_eq_iscan` first.
- **`rw [hq]` in `skCarry_eq` is not the end.** It leaves `((some (c, q)).getD (false, false)).fst = c`, with `c` the
  carry. `rw` tries `rfl`, but only a weak form that does not compute `getD` and `.fst`. Write `rfl` on the next line.
- **`obtain ⟨q, hq⟩ := ih`** without the bound fails: "is not an inductive datatype". `ih` is an implication until you
  give it a proof of `i < w` (R28).
- **`skCarry_eq` asks for `i ≤ w`, and in `skSum_eq_add` you have `hi : i < w`.** Passing `hi` is a type mismatch. Write
  `Nat.le_of_lt hi`, or `(by omega)`.
- **`cases h` with `h : some c = some a`** may remove the name you wanted to keep (R17). Look at the infoview before
  you write the next line.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induct on a list | `induction l with \| nil => … \| cons a as ih => …` | R1 |
| the same, for every index | `induction xs generalizing i a with …` | R16 |
| follow the recursion of `f` | `induction n using f.induct with \| case1 … => … \| case2 … => …` | R10 |
| unfold a definition one step | `rw [f]`, `rw [f] at h` | R3 |
| take a branch of `if _h : c` | `rw [dif_pos h]` / `rw [dif_neg h]` | R11 |
| take a branch of a `match` | `rw [f, h]`, then `dsimp only` | R7 |
| split on an `Option`, keep the equation | `cases h : o with \| none => … \| some t => …` | R4 |
| split on a list | `cases xs with \| nil => … \| cons a as => …` | R12, R25 |
| no last element → empty | `rw [List.getLast?_eq_none_iff] at h` | R5 |
| last element of `a :: l.map f` | `rw [List.getLast?_cons, List.getLast?_map]` | R6 |
| `(a :: as) ++ r` | `rw [List.cons_append]` | R2 |
| `map` over `++` / two `map`s | `rw [List.map_append]` / `rw [List.map_map]` | R8 |
| two functions are equal | `funext x` | R9 |
| `take n xs ++ drop n xs` | `rw [List.take_append_drop]` | R13 |
| all cases of a few Bools | `obtain ⟨a1, a2⟩ := a`, then `decide +revert` | R14, R15 |
| `(c :: cs)[0]?` / `(c :: cs)[i + 1]?` | `rw [List.getElem?_cons_zero]` / `rw [List.getElem?_cons_succ]` | R18 |
| `[i]?` of a `map` / of a range | `rw [List.getElem?_map]` / `rw [List.getElem?_range h]` | R19, R22 |
| use `Option.map f o = some b` | `rw [Option.map_eq_some_iff] at h`, then `obtain` | R20 |
| `Option.map f (some a)` | `rw [Option.map_some]` | R21 |
| use `some c = some a`, or refute `[][i]? = some b` | `cases h` | R17 |
| library carry at `0` / at `i + 1` | `rw [BitVec.carry_zero]` / `rw [BitVec.carry_succ]` | R26, R23 |
| Bool fact | `cases a <;> cases b <;> simp` | R24 |
| prove / use `∃ q, …` | `exact ⟨v, rfl⟩` / `obtain ⟨q, hq⟩ := h` | R27, R28 |
| `getD` → `[·]?` | `rw [List.getD_eq_getElem?_getD]` | R29 |
| words → bits | `apply BitVec.eq_of_getLsbD_eq; intro i hi` | R30 |
| bit `i` of `ofFnLE f` | `rw [BitVec.getLsbD_ofFnLE, dif_pos hi]` | R31, R11 |
| bit `i` of `x + y` | `rw [BitVec.getLsbD_add hi]` | R32 |
| regroup a xor to the right | `rw [Bool.xor_assoc]` | R33 |
