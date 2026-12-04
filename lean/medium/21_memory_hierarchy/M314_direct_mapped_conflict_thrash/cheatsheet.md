# M314 · A cache-sized stride thrashes a direct-mapped cache: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033); M313's layout (address `x` lies in line `x / B`); the
LRU step `lruStep` of E168's guide (W2). **New here:** set-indexed caches (`% S` for the set, `/ S`
for the tag), cache states as functions changed with `Function.update`, `Option` (`none`/`some t`),
and induction over a simulator whose state changes, which forces you to generalize the state.

**The model (topic 21's memory layout).** Addresses are ℕ word addresses; a line holds `B > 0` words
and address `x` lies in line `x / B`. A cache with `S > 0` sets sends line `ℓ` to set `ℓ % S` and
remembers it there by its tag `ℓ / S` (set and tag together give back `ℓ = tag * S + set`). The
**direct-mapped** cache holds at most one tag per set: its state is `c : ℕ → Option ℕ`, where
`c s = none` means set `s` is empty and `c s = some t` means it holds tag `t`. A request hits when
its set holds its tag; either way the set then holds the request's tag (`dmStep`). The **2-way LRU**
cache holds at most 2 tags per set, most recent first: its state is `c : ℕ → List ℕ`, a request hits
when its tag is in its set's list, and the set's list then takes one LRU step with `k = 2`
(`lruStep 2`: move the tag to the front, keep the first two). A miss costs 1, a hit 0; nothing else is
counted. Both caches start empty (`fun _ => none`, `fun _ => []`).

**What the stride is, and what is compared.** The stride `S * B` is the size of the direct-mapped
cache (`S` sets of one `B`-word line). With `S = 2^s` and `B = 2^b` it is the power of two `2^(s+b)`:
a classic case is two arrays whose distance is a multiple of the cache size. The theorems are about
this one stride. A smaller power of two, such as `B`, sends `a` and `a + B` to different sets (for
`S > 1`) and does not thrash. The 2-way cache has the same `S` sets with two lines each, so it is
twice as large: `S * B` is the size of one of its ways, not of the whole cache. Part 3 therefore
compares caches of different sizes; it shows that a second line per set removes the misses, not that
associativity is free. For `S > 1` the direct-mapped cache has room for both lines in other sets, so
its misses are conflict misses; for `S = 1` it holds one line in all, and the same misses are
capacity misses.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**,
**context**, or **goal list**), lists the placeholders with their types, then shows the proof state
before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : ℕ → Prop`, or `P : β → Prop` for another type). The step changes
  only the part inside `P (…)`, wherever it sits in a larger goal.
- `G` with `g : … → G` is an arbitrary goal that the step leaves alone.
- `I` and `Q` in R6 are placeholders for "the invariant on the state" and "the claim about `m` and the
  state".
- Placeholders are written as Lean binders. `{β : Type}` is any type. `[Decidable p]` says that the
  statement `p` can be computed to true or false, which every `=`, `∈` and `<` on `ℕ` meets.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `a / B % S` | `(a / B) % S`: the set of `a`'s line. `/` and `%` bind left to right |
| `a / B / S` | `(a / B) / S`: the tag of `a`'s line |
| `Option ℕ` | a natural number or nothing: `some t` or `none` |
| `ℕ → Option ℕ` | a direct-mapped state: set ↦ the tag it holds, if any |
| `ℕ → List ℕ` | a 2-way state: set ↦ its tags, most recent first |
| `fun x => none`, `fun x => []` | the empty caches (Lean prints `fun _ =>` as `fun x =>`) |
| `Function.update c s v` | the state `c` with set `s` changed to `v`; every other set is unchanged |
| `c (setIdx S B a)` | what the set of address `a` holds in state `c` |
| `[t + 1, t]` | the list with `t + 1` first (most recent), then `t` |
| `l.erase x` | `l` with its first `x` removed |
| `List.take 2 l` | the first two entries of `l` (all of `l` if it is shorter) |
| `x ∈ l` | `x` is an entry of the list `l` |
| `if p then 0 else 1` | the cost of one request: 0 on a hit (`p` true), 1 on a miss |
| `c ≠ d` | `¬(c = d)` |
| `case zero`, `case succ` | the `m = 0` and `m + 1` goals of an induction |
| `ih` | the induction hypothesis: the claim for `m` |

---

## Part 1 · `stride_conflict`

Statement: for `S, B > 0`, the address `a + S * B` lies in the same set as `a`, and its tag is one
more. After R1 the goal is `(a + S * B) / B % S = a / B % S ∧ (a + S * B) / B / S = a / B / S + 1`.
`a + S * B` lies exactly `S` lines after `a` (R2); adding `S` does not change a remainder mod `S` (R3)
and adds 1 to a quotient by `S` (R4).

**R1 · `unfold d`** changes the **goal**: every application of the definition `d` is replaced by its
body. `unfold setIdx tagOf` unfolds both names at once. Placeholders: `pairOf` defined by
`def pairOf (x : ℕ) : ℕ := x / 2`.

| Before | After `unfold pairOf` |
|---|---|
| `⊢ P (pairOf x)` | `⊢ P (x / 2)` |

**R2 · `Nat.add_mul_div_right`** changes the **goal**: `0 < z → (x + y * z) / z = x / z + y`. The `y`
whole blocks of size `z` come out of the quotient. The product must read `y * z`, as `S * B` does
(for `z * y` the lemma is `Nat.add_mul_div_left`). Write `rw [Nat.add_mul_div_right x y hz]`; one
`rw` rewrites every copy of the same quotient. Placeholders: `(x y z : ℕ) (hz : 0 < z)`.

| Before | After |
|---|---|
| `⊢ P ((x + y * z) / z)` | `⊢ P (x / z + y)` |

Then split the `∧` with `constructor` (TACTIC_STATES, "Structure").

**R3 · `Nat.add_mod_right`** changes the **goal**: `(x + z) % z = x % z`. No `0 < z` needed.
Placeholders: `(x z : ℕ)`.

| Before | After `rw [Nat.add_mod_right]` |
|---|---|
| `⊢ P ((x + z) % z)` | `⊢ P (x % z)` |

**R4 · `Nat.add_div_right`** changes the **goal**: `0 < z → (x + z) / z = x / z + 1`. Write
`rw [Nat.add_div_right _ hz]`. Placeholders: `(x z : ℕ) (hz : 0 < z)`.

| Before | After |
|---|---|
| `⊢ P ((x + z) / z)` | `⊢ P (x / z + 1)` |

After R3 and R4 each goal reads `x = x`, and `rw` closes it by itself.

---

## Part 2 · `dm_thrash`

Statement: from the empty direct-mapped cache, the trace `alt S B a n` (`n` pairs `a, a + S * B`)
misses `2 * n` times: every access. By Part 1 both addresses use the same set `s` with tags `t` and
`t + 1`, so each access evicts the other's tag. The cache state changes at every access, so an
induction on `n` with the empty cache fixed fails: its `ih` speaks of the empty cache, and after one
pair the cache is not empty. State a claim `key` for every state `c` that satisfies an invariant on
`c s` (the SKELETON's table shows which), prove it by induction, then apply it to the empty cache.

**R5 · `obtain ⟨h1, h2⟩ := t`** changes the **context**: `t : A ∧ B` is replaced by its halves. `t`
can be a theorem applied to its arguments, such as Part 1: `obtain ⟨hs, ht⟩ := stride_conflict S B a hS hB`.
Placeholders: `(A B G : Prop) (t : A ∧ B)`.

| Before | After |
|---|---|
| `t : A ∧ B ⊢ G` | `h1 : A, h2 : B ⊢ G` |

**R6 · `induction m with`** on a goal `∀ c, I c → Q m c` changes the **goal list**: one goal for `0`,
one for `m + 1`. Because `∀ c` is still part of the goal when you induct, `ih` holds for every state
`c`, so you can use it at the state the first pair leaves behind. So write `intro m` and then
`induction m`, never `intro m c hc` first. Placeholders: `(I : (ℕ → ℕ) → Prop)`, the invariant, and
`(Q : ℕ → (ℕ → ℕ) → Prop)`, the claim.

| Before | After |
|---|---|
| `m : ℕ ⊢ ∀ (c : ℕ → ℕ), I c → Q m c` | `⊢ ∀ (c : ℕ → ℕ), I c → Q 0 c`, `m : ℕ, ih : ∀ (c : ℕ → ℕ), I c → Q m c ⊢ ∀ (c : ℕ → ℕ), I c → Q (m + 1) c` |

Write it as `induction m with`, then `| zero => …` and `| succ m ih => …` on the next lines. The
`zero` goal is closed by `intro c _; rfl`: both sides compute to `0`.

**R7 · `simp only [f, g]`** on recursive definitions changes the **goal**: each call whose argument
matches a line of the definition is replaced by that line. `alt S B a (m + 1)` matches the `n + 1`
line, then `dmMisses S B c (a :: σ)` matches the `::` line, twice. Placeholders: `twice` and `count`
in the guide, a trace and a counter of the same shapes.

| Before | After `simp only [twice, count]` |
|---|---|
| `⊢ P (count (twice x (m + 1)))` | `⊢ P ((if x = 0 then 1 else 0) + ((if x = 0 then 1 else 0) + count (twice x m)))` |

**R8 · `if_neg`** changes the **goal**: `¬p → (if p then x else y) = y` (and `if_pos : p → (if p then
x else y) = x`). `hc : c s ≠ some t` is `¬(c s = some t)`, so `rw [if_neg hc]` fits. Placeholders:
`(p : Prop) [Decidable p] (x y : ℕ) (hp : ¬p)`.

| Before | After `rw [if_neg hp]` |
|---|---|
| `⊢ P (if p then x else y)` | `⊢ P y` |

**R9 · `Function.update_self`** changes the **goal**: `Function.update f k v k = v`. The updated
function, read at the key that was updated, gives the new value. After `simp only [dmStep, hs, ht]`
the second access reads `Function.update c s (some t)` at `s`, and R9 evaluates that. Placeholders:
`{β : Type} (f : ℕ → β) (k : ℕ) (v : β)`.

| Before | After `rw [Function.update_self]` |
|---|---|
| `⊢ P (Function.update f k v k)` | `⊢ P v` |

**R10 · `rw [ih _ (by simp)]`** changes the **goal**: it uses `ih : ∀ c, I c → Q c = r` at the state
that appears in the goal. `_` lets `rw` find that state; `(by simp)` proves the invariant for it on
the spot. Placeholders: `(Q : (ℕ → Option ℕ) → ℕ) (f : ℕ → Option ℕ) (k t : ℕ)`.

| Before | After |
|---|---|
| `ih : ∀ (c : ℕ → Option ℕ), c k ≠ some t → Q c = 0 ⊢ P (Q (Function.update f k (some (t + 1))))` | `⊢ P 0` |

**R11 · `simp` on `Option`** changes the **goal**: it knows `some x = some y ↔ x = y`, `none ≠ some y`
and `x + 1 ≠ x`, and drops an `if` whose condition it decides. It also closes
`(fun _ => none) k ≠ some t`, the premise of `key` at the empty cache. Placeholders: `(x a b : ℕ)`.

| Before | After `simp` |
|---|---|
| `⊢ P (if some x = some (x + 1) then a else b)` | `⊢ P b` |

**R12 · `omega`** **closes** linear arithmetic over `ℕ` and `ℤ` (`+`, `-`, `≤`, `<`, `=`,
multiplication by a numeral) from the hypotheses in the context. It also closes any goal when a
hypothesis such as `h : 0 < 0` is false. Example: `1 + (1 + 2 * m) = 2 * (m + 1)`.

### Worked combinations (W1–W3)

**W1.** `decide` evaluates a simulator on fixed numbers: `total 0 (twice 3 2) = 12`. Use it to test
a claim on a small case (with `S`, `B`, `a`, `n` fixed) before you prove it.

**W2: generalize the state, then induct (R6, R7, R10, R12).** `total acc σ` adds the requests to a
running total `acc`, a state that changes at every request. To prove `total 0 (twice 1 m) = 2 * m`,
first prove `key : ∀ m acc, total acc (twice 1 m) = acc + 2 * m` by `intro m`, `induction m`, and in
the `succ` case `intro acc`, `simp only [twice, total]`, `rw [ih _]`, `omega`. Then use `key` at
`acc = 0`:

```lean-goal
⊢ total 0 (twice 1 m) = 2 * m
⊢ 0 + 2 * m = 2 * m
```

**W3: two updates at the same key (R9, then R11).** The second update wins:

```lean-goal
⊢ Function.update (Function.update f k (some t)) k (some (t + 1)) k ≠ some t
⊢ some (t + 1) ≠ some t
```

---

## Part 3 · `two_way_no_thrash`

Statement: for `n ≥ 1`, the 2-way LRU cache misses exactly twice on `alt S B a n`: the first `a` and
the first `a + S * B`. Afterwards the set holds both tags, so every access hits. The same plan as Part
2: a `key` for every state whose set `s` holds the list the SKELETON's table shows after a pair,
proved by induction, now with `0` misses. Then split `n` (R13), run the first pair from the empty
cache by hand and use `key` for the rest. `simp [lruStep]` unfolds `lruStep` and evaluates it on the
literal lists that appear (R14, R15).

**R13 · `rcases n with _ | m`** changes the **goal list and the context**: `n : ℕ` is replaced by `0`
in one goal and by `m + 1` in the other. In the `0` goal, `hn : 0 < 0` is false, so `omega` (R12)
closes it. Placeholders: `(n : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `n : ℕ ⊢ P n` | `⊢ P 0`, `m : ℕ ⊢ P (m + 1)` |

**R14 · `simp` decides `∈` in a literal list** and changes the **goal**: it compares the entries one by
one, knows `x + 2 ≠ x`, and drops each `if`. Placeholders: `(x a b c d : ℕ) (P : ℕ → ℕ → Prop)`.

| Before | After `simp` |
|---|---|
| `⊢ P (if x ∈ [x + 2, x] then a else b) (if x + 2 ∈ [x] then c else d)` | `⊢ P a d` |

**R15 · `simp` runs `List.erase` and `List.take`** on a literal list and changes the **goal**: one
LRU step on a concrete list, done by hand. `[x + 2, x].erase x` skips `x + 2` and drops `x`; `take 2`
keeps two entries. Placeholders: `(x : ℕ) (P : List ℕ → Prop)`.

| Before | After `simp` |
|---|---|
| `⊢ P (List.take 2 (x :: [x + 2, x].erase x))` | `⊢ P [x, x + 2]` |

---

## Traps

- **Induction on the theorem as stated fails.** Its `ih` is about the empty cache, but the cache after
  a pair is not empty. State `key` for every state with the invariant, and keep `∀ c` in the goal when
  you call `induction` (R6): `intro m` only, then `induction m`.
- **The invariant must survive a whole pair.** Direct-mapped: before each pair set `s` holds `none` or
  `some (t + 1)`, never `some t`. `c s = some (t + 1)` does not hold for the empty start;
  `≠ some t` covers both. 2-way: the list after a pair is `[t + 1, t]`, not `[t, t + 1]`: the most
  recent tag comes first.
- **`a + S * B`, not `a + B * S`.** R2 needs the product as `y * z` with `z = B`. If you restate the
  stride as `B * S` in a helper, the `rw` finds no match.
- **Part 1 first.** Without `hs` the second address's set is `setIdx S B (a + S * B)`, which `simp`
  cannot match with `setIdx S B a`, and `Function.update_self` does not fire.
- **`rw [if_neg hc]` needs `hc` with the same condition as the `if`.** It does after `intro c hc`,
  because `key` states the invariant with `setIdx S B a` and `tagOf S B a`.
- **`n ≥ 1` in Part 3.** For `n = 0` the trace is empty and there are 0 misses, not 2; that is what
  `hn` excludes (R13, then `omega`).
- **`decide` cannot do Parts 2 and 3**: `S`, `B`, `a` and `n` are variables. Use it only to test a
  small instance (W1).

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold `setIdx`, `tagOf` | `unfold setIdx tagOf` | R1 |
| `(x + y * z) / z` → `x / z + y` | `rw [Nat.add_mul_div_right x y hz]` | R2 |
| `(x + z) % z` → `x % z` | `rw [Nat.add_mod_right]` | R3 |
| `(x + z) / z` → `x / z + 1` | `rw [Nat.add_div_right _ hz]` | R4 |
| use both halves of Part 1 | `obtain ⟨hs, ht⟩ := stride_conflict S B a hS hB` | R5 |
| claim for every state, by induction | `have key : ∀ m c, I c → … := by intro m; induction m with …` | R6 |
| run one pair of the trace | `simp only [alt, dmMisses]` | R7 |
| the access misses, by `hc` | `rw [if_neg hc]` | R8 |
| read the set just written | `Function.update_self` (in `simp only`) | R9 |
| `ih` at the new state | `rw [ih _ (by simp)]` | R10 |
| `some x = some (x + 1)` is false; empty-cache premise | `simp` | R11 |
| linear arithmetic, false `0 < 0` | `omega` | R12 |
| case `n = 0` / `n = m + 1` | `rcases n with _ \| m` | R13 |
| hit test and LRU step on a literal list | `simp [lruStep]` | R14, R15 |
| test a small case | `decide` | W1 |
| see the state | infoview | |
