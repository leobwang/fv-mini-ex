# M210 · A write-back cache refines flat memory: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). **New here:** Mathlib's `Function.update`, line numbers in
`Fin 4`, and a *refinement* proof. Flat memory is a plain function from addresses to values. The cache refines
it when each cache step, seen through the function `view`, is a step of that memory: a read changes nothing, a write is
one `Function.update`. `view` is called the *abstraction function*. The proof needs an *invariant*, `Clean`: a property
of the state that holds at the start and that every step preserves.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : Nat → Prop`). The step changes only the part inside `P (…)`, wherever it
  sits in a larger goal.
- Placeholders are written as Lean binders. `(p G : Prop)` are any two statements.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `s.c i` | line `i` of the cache, a `Line` with fields `valid`, `dirty`, `tag`, `data` |
| `s.m a` | the word at address `a` in the memory behind the cache, which may be out of date |
| `idx a`, `tag a` | the line that `a` maps to (`a % 4`, a `Fin 4`), and `a / 4` |
| `(s.c i).tag` | the field `tag` of line `i`. Not the function `tag`, which takes an address |
| `addr t i` | the address `t * 4 + i`: the word that line `i` holds when its tag is `t` |
| `Hit s a` | `a` is in the cache: its line is valid **and** has the tag of `a`. So `hit.1`, `hit.2` are these two facts |
| `view s a` | the value the CPU should see at `a` |
| `↑i` | the number inside `i : Fin 4`; also written `i.val` |
| `Function.update f a v` | the function `f`, except that it returns `v` at `a` |
| `(if p then f else g) a` | an `if` that chooses a function, which is then applied to `a` |
| `{ c := …, m := … }.c i` | the field `c` of a state written out in full, at line `i`. `simp` reduces it |
| `{ valid := true, dirty := false, tag := …, data := … }` | a line written out in full; `⟨true, false, …, …⟩` in the spec |

---

## Part 1 · `eq_addr_iff`

Statement: `a = addr t i ↔ tag a = t ∧ idx a = i`. An address is the same thing as a pair (tag, line). The
problem file then gives you four consequences, already proved:

| Given lemma | It says |
|---|---|
| `addr_tag_idx a` | `addr (tag a) (idx a) = a` |
| `idx_addr t i` | `idx (addr t i) = i` |
| `eq_of_tag_idx ht hi` | `a = b`, from `ht : tag a = tag b` and `hi : idx a = idx b` |
| `evict_other s i a hi` | `evict s i a = s.m a`, from `hi : idx a ≠ i` |

**R1 · `rw [Fin.ext_iff]`** changes the **goal**. The lemma is `i = j ↔ ↑i = ↑j`: two elements of `Fin n` are
equal when their numbers are. Placeholders: `(n : Nat) (i j : Fin n) (P : Prop → Prop)`.

| Before | After |
|---|---|
| `⊢ P (i = j)` | `⊢ P (↑i = ↑j)` |

**R2 · `simp only [f]`** changes the **goal**: a defined name becomes its body, and `↑⟨m, _⟩` becomes `m`.
Several names go in one list, `simp only [f, g]`. Placeholders: `(i : Fin 3)`, and `mir` defined in the guide by
`mir i = ⟨2 - i, _⟩`, the index counted from the other end.

| Before | After |
|---|---|
| `⊢ P ↑(mir i)` | `⊢ P (2 - ↑i)` |

**R3 · `omega`** **closes** facts about `Nat` and `Int` built from `+`, `-`, `<`, `=`, `∧`, `↔`, and `*`, `/`, `%` by
numerals. For `i : Fin n` it knows `↑i < n` without being told. Placeholders: `(a t : Nat)`; for example
`a = t * 10 + a % 10 ↔ a / 10 = t`.

**W1: an equation in `Fin 3` as arithmetic.** The claim is `mir i = j ↔ ↑i + ↑j = 2`. After R1 and R2 the goal
is

```lean-goal
⊢ 2 - ↑i = ↑j ↔ ↑i + ↑j = 2
```

and `omega` closes it, using `↑i < 3`.

---

## Part 2 · `evict_same`

Statement: `Clean s → evict s (idx a) a = view s a`. Once the line of `a` has been evicted, memory alone holds the
value the CPU should see at `a`. This is where `Clean` is needed: a line that is not dirty is dropped without
a write-back, so memory must have its data already.

### Definitions and `if`

`Buf`, `look` and `sync` below are the guide's own example, a one-word write buffer in front of a disk. `look b l`
is `b.val` if the buffer is full and holds location `l`, else `b.disk l`. `sync b` is the disk after the
buffered word is written out.

**R4 · `unfold f`** changes the **goal**: a defined name becomes its body. Several names: `unfold f g`.
Placeholders: `(b : Buf) (l : Nat)`.

| Before | After |
|---|---|
| `⊢ P (look b l)` | `⊢ P (if b.full = true ∧ b.loc = l then b.val else b.disk l)` |

**R5 · `by_cases h : p`** changes the **goal list**: the same goal twice, first with `h : p`, then with
`h : ¬p`. Placeholders: `(p G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : p ⊢ G`, `h : ¬p ⊢ G` |

**R6 · `rw [if_pos h]`, `rw [if_neg h]`** change the **goal**: an `if` whose condition you know becomes its `then`
part (`h : p`) or its `else` part (`h : ¬p`). Placeholders: `(p : Prop) [Decidable p] (x y : Nat)`;
`Decidable p` is what every `if p` needs.

| Before | After |
|---|---|
| `h : p ⊢ P (if p then x else y)` | `⊢ P x` |
| `h : ¬p ⊢ P (if p then x else y)` | `⊢ P y` |

**R7 · `split`, then `next h => …`** changes the **goal list**: one goal per branch of an `if` in the goal.
`next h =>` starts the next goal and names its condition. Placeholders: as in R6.

| Before | After |
|---|---|
| `⊢ P (if p then x else y)` | `h : p ⊢ P x`, `h : ¬p ⊢ P y` |

**R8 · `rw [h.2]`** changes the **goal**, for a hypothesis `h` that is an `∧` whose second part is an equation.
`h.1` is the first part. Placeholders: `(p : Prop) (a b : Nat)`.

| Before | After |
|---|---|
| `h : p ∧ a = b ⊢ P a` | `⊢ P b` |

### Reading an updated function

**R9 · `rw [Function.update_self]`** changes the **goal**: reading at the updated place gives the new value.
Placeholders: `(f : Nat → Nat) (a v : Nat)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a v a)` | `⊢ P v` |

**R10 · `rw [Function.update_of_ne]`** changes the **goal list**: reading at another place gives the old value, and a
side goal says that the place read is not the place written. With `h : b ≠ a` (or `h : ¬b = a`) at hand, write
`rw [Function.update_of_ne h]` and there is no side goal. Placeholders: `(f : Nat → Nat) (a b v : Nat)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a v b)` | `⊢ P (f b)`, `⊢ b ≠ a` |

When the first goal is `x = x`, `rw` closes it and only the side goal is left.

### Facts from facts

**R11 · `intro e`** on `a ≠ b` changes the **goal and the context**: assume the equality, derive `False`.
Placeholders: `(a b : Nat)`.

| Before | After |
|---|---|
| `⊢ a ≠ b` | `e : a = b ⊢ False` |

Finish with `exact h proof`, where `h : ¬q` and `proof : q`.

**R12 · `h.mp`, `h.mpr`** turn a proof of one side of `h : p ↔ q` into a proof of the other. `have hq := h.mp hp`
changes the **context**. Placeholders: `(p q G : Prop) (hp : p)`.

| Before | After |
|---|---|
| `h : p ↔ q, hp : p ⊢ G` | `hq : q ⊢ G` |

For a lemma with arguments, Lean can fill them in: `((lemma _ _ _).mp hp).1` is the first part of the result.

**R13 · `simpa [h] using k`** **closes** the goal if it and `k` become the same statement after both are simplified
with `h`. It works between `Bool` facts, where `¬(b = true)` becomes `b = false`. Placeholders: `(x y : Bool)`; the
example closes this goal:

| Before |
|---|
| `h : x = true, k : ¬(x = true ∧ y = true) ⊢ y = false` |

**W2: writing the buffer out.** The claim is `sync b l = look b l`. Unfold both (R4), split on
`h : b.full = true ∧ b.loc = l` (R5). In the first case (`sync_hit`) R6, twice, and R8 lead to

```lean-goal
⊢ Function.update b.disk l b.val l = b.val
```

which R9 closes. In the second case R6 and R7 leave two goals. In the one where the buffer is full (`sync_other`), R10 leaves

```lean-goal
⊢ l ≠ b.loc
```

and R11 turns it into a contradiction with `h`. In the other one both sides are `b.disk l`: `rfl`.

---

## Part 3 · `read_ok`

Statement: under `Clean s`, `(read s a).1 = view s a`, `view (read s a).2 = view s` and `Clean (read s a).2`. The
value returned is the right one, the CPU sees no change, and the invariant holds again.

The problem file gives you the work of loading a line, already proved: under `Clean s`, `fill_ok s a h` says
`Hit (fill s a) a ∧ view (fill s a) = view s ∧ Clean (fill s a)`.

**R14 · `obtain ⟨x, y, z⟩ := e`** changes the **context**: one hypothesis per part of `e : A ∧ B ∧ C`. `e` can be a
theorem applied to its arguments. Placeholders: `(A B C G : Prop)`.

| Before | After |
|---|---|
| `e : A ∧ B ∧ C ⊢ G` | `x : A, y : B, z : C ⊢ G` |

Then use R4 and R6 as in Part 2.

---

## Part 4 · `write_ok`

Statement: under `Clean s`, `view (write s a v) = Function.update (view s) a v` and `Clean (write s a v)`. The write
is visible at `a` and nowhere else, although memory itself may not have changed at `a`. It also uses
`fill_ok`, R4, R5, R10 and R14.

**R15 · `funext b`** changes the **goal and the context**: two functions are equal when they agree at every `b`.
Placeholders: `(f g : Nat → Nat)`.

| Before | After |
|---|---|
| `⊢ f = g` | `b : Nat ⊢ f b = g b` |

**R16 · `intro i hv`** changes the **goal and the context**, also when the goal is the *name* of a `∀` statement:
`intro` unfolds it by itself. Placeholders: `(f : Nat → Nat)`, and `Small` defined in the guide by
`Small f = ∀ i, i < 8 → f i < 100`.

| Before | After |
|---|---|
| `⊢ Small f` | `i : Nat, hv : i < 8 ⊢ f i < 100` |

**R17 · `subst h`** changes the **goal and the context**: for `h : i = e` with `i` a variable, `i` becomes `e`
everywhere, and `i` and `h` are gone. If both sides are variables, `h : b = a`, it is the right one, `a`, that
goes. Placeholders: `(e i : Nat)`.

| Before | After |
|---|---|
| `h : i = e + 1 ⊢ P i` | `⊢ P (e + 1)` |

**R18 · `simp [h] at k ⊢`** changes the **goal and the context**: it simplifies the hypothesis `k` and the goal
(`⊢`). List several hypotheses if you need to: `at k₁ k₂ ⊢`. A fact `h : ¬i = a` makes it read past an update at `a`.
Placeholders: `(f : Nat → Nat) (a v i : Nat)`.

| Before | After |
|---|---|
| `h : ¬i = a, k : Function.update f a v i < 5 ⊢ Function.update f a v i < 9` | `k : f i < 5 ⊢ f i < 9` |

`simp at k` alone closes the goal when `k` simplifies to `False`, for example `true = false`.

**W3: a new word enters the buffer.** `post b l v` writes the old word out and then buffers `v` for location `l`.
The claim is `look (post b l v) = Function.update (sync b) l v`. After `funext x` (R15) and
`by_cases hx : x = l` (R5), the first case is R17 and `simp [look, post]`. In the second (`look_post_other`), R10 with `hx` gives

```lean-goal
⊢ look (post b l v) x = sync b x
```

The `if` inside `look` asks `l = x`, while `hx` is about `x = l`. State the turned-round fact first,
`have hn : ¬l = x := fun e => hx e.symm`; then `simp [look, post, hn]` closes the goal.

---

## Traps

- `rw [Function.update_of_ne h]` wants `h` with the place **read** first: `h : b ≠ a` for
  `Function.update f a v b`. The same holds for `eq_of_tag_idx`: use `h.symm` to turn an equation round.
- `simp [ht]` uses `ht : ¬tag a = tag b` only where the goal has `tag a = tag b`, not `tag b = tag a` (W3).
- `omega` does not see through `addr`, `tag` and `idx`, and not through `↑⟨a % 4, _⟩` either. Use
  `simp only` (R2), not `unfold`, before it.
- `Clean` is not decoration. Take a state where every line is valid, not dirty, with tag 0 and data 7, but every
  memory word is 5. The CPU sees 7 at address 0. A read of address 4 replaces line 0 without a write-back, and
  now the CPU sees 5 at address 0: `view` changed on a read.
- A write breaks "every valid line equals memory". That is why `Clean` speaks only of lines that are not dirty.
- Do not unfold `fill` in `read_ok` or `write_ok`. The three facts of `fill_ok` are enough, and the goals stay
  small.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| equation in `Fin n` → in `Nat` | `rw [Fin.ext_iff]` | R1 |
| definitions → arithmetic, then close | `simp only [f, g]`, then `omega` | R2, R3 |
| replace a name by its body | `unfold f` | R4 |
| true or false? | `by_cases h : p` | R5 |
| resolve an `if` you know | `rw [if_pos h]` / `rw [if_neg h]` | R6 |
| split on an `if` in the goal | `split`, then `next h => …` | R7 |
| use a part of an `∧` | `h.1`, `rw [h.2]` | R8 |
| read at the updated place / at another | `rw [Function.update_self]` / `rw [Function.update_of_ne h]` | R9, R10 |
| prove `a ≠ b` | `intro e`, then a contradiction | R11 |
| use an `↔` | `h.mp hp`, `h.mpr hq` | R12 |
| `¬(b = true)` → `b = false` | `simpa [h] using k` | R13 |
| take a theorem's `∧` apart | `obtain ⟨x, y, z⟩ := thm args` | R14 |
| equal functions | `funext b` | R15 |
| start on an invariant | `intro i hv hd` | R16 |
| replace a variable | `subst h` | R17 |
| simplify hypotheses and goal | `simp`, written as in the heading of R18 | R18 |
