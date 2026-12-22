# M214 · Store-to-load forwarding is invisible to one thread: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics up to E033, in particular `structure`, `{ s with … }`, `inductive` and
`induction … with`. **New here:** a store buffer with forwarding, an abstraction function between two
machines, induction over a run (`Relation.ReflTransGen`), and the lemmas for `List.foldl` and `List.find?`.
E134 and M212 run two threads on machines like these.

**The two machines.** A *store buffer* is a queue of stores that have run but are not in memory yet, the oldest
at the head. `view s` turns a state of the machine with the buffer into one of the machine without it: write the
buffer out, and forget it.

| Step of the machine with the buffer | What it changes | Steps of the machine without it |
|---|---|---|
| `st l v` | `(l, v)` enters `buf` at the back | one: `st l v` |
| `ld r l` | register `r` gets `rd mem buf l` | one: `ld r l` |
| `drain l v rest` | the head `(l, v)` of `buf` goes to `mem` | none (called *stuttering*) |

For example, let `mem` be 0 everywhere and `buf = [(3, 1), (3, 2)]`. Location 3 was set to 1 and then to 2.
A load of 3 must return 2, the newest entry. Writing the buffer out, oldest first, also leaves 2 at location 3.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that matter.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`.
- "closes" means the tactic leaves no goal.
- Some entries use the guide's toys. `total a xs` adds the numbers of `xs` to `a`, one after the other (a
  `foldl`). `lastEven d xs` is the last even number in `xs`, or `d` if there is none. `Crank` is a hand crank
  with the fields `turns` and `down`; its steps `Turn` are `push` and `pull`, and `pull` completes a turn.
  `Count` is a counter with one step, `Inc.one`, and `shown c` is the counter that the crank `c` stands for.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `e.fst`, `e.snd` | the same as `e.1`, `e.2`: the location and the value of the entry `e` |
| `Function.update m l v` | the memory `m`, except that location `l` now holds `v` |
| `List.foldl f b xs` | the same as `xs.foldl f b`: start at `b`, and apply `f` with each element of `xs`, from left to right |
| `List.find? p xs` | the same as `xs.find? p`: `some` of the first element that passes the test `p`, or `none` |
| `e.fst == l` | the test "are they equal?", with the answer `true` or `false` |
| `o.or o'` | `o` if it is `some …`, otherwise `o'` |
| `match o with \| some e => e.snd \| none => mem l` | the value of the entry that was found, or else memory |
| `b✝`, `c✝`, `a✝` | names Lean made up; you cannot type them. `b✝` is the state before the last step |
| `{ pc := …, mem := …, regs := … }` | a state, written out field by field |
| `prog[k]?` | the element of the list `prog` at position `k`, counted from 0: `some op`, or `none` past the end |
| `h : prog[b✝.pc]? = some (Op.st l v)` | the guard of the rule `st`: the next instruction is `st l v`. Past the end of the program it cannot hold, so only `drain` steps are left |
| `Relation.ReflTransGen r a c` | zero or more `r`-steps lead from `a` to `c` |

---

## Part 1 · `forward_sound`

Statement: for every memory, buffer and location, a load through the buffer returns what memory would hold if the
whole buffer were written out first.

### Induction on the buffer

**R1 · `induction xs generalizing a with | nil => … | cons x xs ih => …`** changes the **goal list**: one goal
for the empty list and one for `x :: xs`. Because of `generalizing a`, `ih` starts with `∀ a`, so you may use it
for another `a` than the one in the goal. Placeholders: `{α β : Type} (Q : α → List β → Prop) (a : α) (xs : List β)`.

| Before | After |
|---|---|
| `⊢ Q a xs` | `⊢ Q a []` (case `nil`) |
| | `ih : ∀ (a : α), Q a xs ⊢ Q a (x :: xs)` (case `cons`) |

In the exercise the value that changes is `mem`: after the oldest entry is written out, the rest of the buffer
stands in front of another memory.

**R2 · `change T`** changes the **goal** to `T`. Lean accepts any `T` that equals the goal by computation. A
`foldl` over `x :: xs` is one: it takes `x` in first and goes on with `xs`. Placeholders:
`(a x : Nat) (xs : List Nat)`, with `total` from the toys.

| Before | After |
|---|---|
| `⊢ P (total a (x :: xs))` | `⊢ P (total (a + x) xs)` |

`applyBuf` is a `foldl` too, so the same works there.

**R3 · `rw [← ih]`** changes the **goal**: the right side of `ih` becomes its left side. `ih` holds for every
`a`, and Lean finds out from the goal which one to use. Placeholders: `{α β : Type} (f k : α → β) (b : α)`.

| Before | After |
|---|---|
| `ih : ∀ (a : α), f a = k a ⊢ P (k b)` | `ih : ∀ (a : α), f a = k a ⊢ P (f b)` |

### The search for the newest entry

**R4 · `unfold f`** changes the **goal**: every `f …` is replaced by its body. Placeholders:
`(d : Nat) (xs : List Nat)`, with `lastEven` from the toys.

| Before | After |
|---|---|
| `⊢ P (lastEven d xs)` | `⊢ P (match List.find? (fun n => n % 2 == 0) xs.reverse with \| some n => n \| none => d)` |

**R5 · `rw [List.reverse_cons]`** changes the **goal**. The lemma is `(x :: xs).reverse = xs.reverse ++ [x]`: the
first element comes last. Placeholders: `{α : Type} (x : α) (xs : List α)`.

| Before | After |
|---|---|
| `⊢ P (x :: xs).reverse` | `⊢ P (xs.reverse ++ [x])` |

**R6 · `rw [List.find?_append]`** changes the **goal**. The lemma says: to search in `xs ++ ys`, search in `xs`,
and only if nothing is found, in `ys`. Placeholders: `{α : Type} (p : α → Bool) (xs ys : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.find? p (xs ++ ys))` | `⊢ P ((List.find? p xs).or (List.find? p ys))` |

**R7 · `cases t with | some x => … | none => …`** changes the **goal list**, for any term `t : Option α`. Every
copy of `t` in the goal is replaced, by `some x` in the first goal and by `none` in the second. Write `t` as it
stands in the goal. Placeholders: `{α : Type} (p : α → Bool) (xs : List α)`, with `t = xs.find? p`.

| Before | After |
|---|---|
| `⊢ P (List.find? p xs)` | `⊢ P (some x)`, `⊢ P none` |

**R8 · `rfl`** **closes** `a = b` when both sides compute to the same thing. `(some x).or o` computes to
`some x`, whatever `o` is, and a `match` on `some x` takes its `some` line. Placeholders:
`(x a b : Nat) (o : Option Nat)`.

| Before | After |
|---|---|
| `⊢ (match (some x).or o with \| some n => n \| none => a) = match some x with \| some n => n \| none => b` | closed |

### The entry that is left

**R9 · `by_cases h : p`** changes the **goal list**: the same goal twice, once with `h : p` and once with
`h : ¬p`. Placeholders: `(p G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `h : p ⊢ G`, `h : ¬p ⊢ G` |

**R10 · `simp [h]`** changes the **goal**: a search in a one-element list becomes `some x` or `none`, once `h`
says whether `x` passes the test. It also evaluates `none.or …` and a `match` on the result. Placeholders:
`(x k : Nat)`.

| Before | After |
|---|---|
| `h : x = k ⊢ P (List.find? (fun n => n == k) [x])` | `⊢ P (some k)` |
| `h : ¬x = k ⊢ P (List.find? (fun n => n == k) [x])` | `⊢ P none` |

**R11 · `simp [Ne.symm h]`** changes the **goal**: it reads an updated function. At the updated place `a` you get
the new value, and plain `simp` knows that. At another place `b` you get the old value `f b`, and `simp` needs the
fact in the direction `b ≠ a` (place read ≠ place written). `Ne.symm h` turns `h : ¬a = b` around. Placeholders:
`(f : Nat → Nat) (a b v : Nat)`.

| Before | After |
|---|---|
| `⊢ P (Function.update f a v a)` | `⊢ P v` |
| `h : ¬a = b ⊢ P (Function.update f a v b)` | `⊢ P (f b)` |

In the exercise one `simp` does R10 and R11 together. In the case `¬e.1 = l` give it both facts:
`simp [hl, Ne.symm hl]`.

### Worked combinations (W1 and W2, not the exercise's buffer)

**W1** proves that a running total is the start plus the sum. `a` changes when the first number is added, so the
induction is `generalizing a` (R1). In case `cons`, `ih` is `∀ (a : Nat), a + xs.sum = total a xs`. The goal before
R2, after R2, and after R3:

```lean-goal
⊢ a + (x :: xs).sum = total a (x :: xs)
⊢ a + (x :: xs).sum = total (a + x) xs
⊢ a + (x :: xs).sum = a + x + xs.sum
```

**W2** proves that the first number of a list matters for `lastEven` only if no later number is even:

```lean-goal
⊢ lastEven d (x :: xs) = lastEven (if x % 2 = 0 then x else d) xs
```

- R4, R5, R6 split the search on the left: first the later numbers, then `x`.
- R7 splits on the search in the later numbers. If it finds `y`, both sides are `y` (R8).
- If it finds nothing, this is left, and R9 with R10 closes both cases:

```lean-goal
⊢ (match none.or (List.find? (fun n => n % 2 == 0) [x]) with | some n => n | none => d) = match none with | some n => n | none => if x % 2 = 0 then x else d
```

---

## Part 2 · `tso1_is_sc`

Statement: take a program, a start memory `m`, and any state `s` that the machine with the buffer can reach. Then
the machine without a buffer can reach `view s`. The registers of `view s` are those of `s`, so every value the
thread ever loads is one it could have loaded without a buffer. This kind of proof is a *simulation*: each step of
the one machine is matched by steps of the other.

**R12 · `induction hrun with | refl => … | tail _ hs ih => …`** changes the **goal list**: one goal per rule of
`Relation.ReflTransGen r a c`. `refl` is the run of zero steps, so its goal is about the start `a`. `tail` is a
run to some `b✝` and then one step `hs : r b✝ c✝`. Its goal is about `c✝`, and `ih` is the same statement for
`b✝`. The `_` skips the run to `b✝`, which you do not need. Placeholders:
`{α : Type} (r : α → α → Prop) (Q : α → Prop) (a c : α)`.

| Before | After |
|---|---|
| `hrun : Relation.ReflTransGen r a c ⊢ Q c` | `⊢ Q a` (case `refl`) |
| | `hs : r b✝ c✝, ih : Q b✝ ⊢ Q c✝` (case `tail`) |

**R13 · `exact .refl`** **closes** a run from a state to itself: zero steps. The two states only have to be equal
by computation. Placeholders: none; the states are those of the toy counter.

| Before | After |
|---|---|
| `⊢ Relation.ReflTransGen Inc { n := 0 } (shown { turns := 0, down := false })` | closed |

**R14 · `cases hs with | push h => … | pull h => …`** changes the **goal list**: one goal per rule of the step
relation. The new state is replaced by the state that the rule builds, and the guard `h` enters the context. Name
the rule's own arguments before `h`. In the exercise the cases are `st l v h`, `ld r l h` and `drain l v rest h`.
Placeholders: `(Q : Crank → Prop) (c c' : Crank)`.

| Before | After |
|---|---|
| `hs : Turn c c' ⊢ Q c'` | `h : c.down = false ⊢ Q { turns := c.turns, down := true }` |
| | `h : c.down = true ⊢ Q { turns := c.turns + 1, down := false }` |

**R15 · `refine ih.tail ?_`** changes the **goal**: `ih` is a run from `a` to `b`, so one step from `b` to `c` is
all that is missing. The lemma is
`Relation.ReflTransGen.tail : ReflTransGen r a b → r b c → ReflTransGen r a c`. Placeholders:
`{α : Type} (r : α → α → Prop) (a b c : α)`.

| Before | After |
|---|---|
| `ih : Relation.ReflTransGen r a b ⊢ Relation.ReflTransGen r a c` | `⊢ r b c` |

**R16 · `dsimp only [d]`** changes the **goal**: it unfolds `d` and evaluates the fields of written-out states.
The second form, `dsimp only [d] at ih ⊢`, does so in `ih` and in the goal. Placeholders: `(P Q : Count → Prop) (t : Nat) (c : Crank)`,
with `shown` from the toys.

| Before | After |
|---|---|
| `⊢ P (shown { turns := t, down := true })` | `⊢ P { n := t }` |
| `ih : P (shown c) ⊢ Q (shown c)` | `ih : P { n := c.turns } ⊢ Q { n := c.turns }` (second form) |

In the exercise unfold `view`. In `st` unfold `applyBuf` too, because the next step needs to see its `foldl`.
In `ld` this step only makes the goal easier to read: `rw [forward_sound]` also works without it.

### Case `st`: a new entry at the back

**R17 · `rw [List.foldl_append]`** changes the **goal**. The lemma says: `foldl` over `xs ++ ys` goes over `xs`
first and then, from the result, over `ys`. Placeholders: `{α β : Type} (f : β → α → β) (b : β) (xs ys : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f b (xs ++ ys))` | `⊢ P (List.foldl f (List.foldl f b xs) ys)` |

**R18 · `rw [List.foldl_cons]`, then `rw [List.foldl_nil]`** change the **goal**. A list `[x]` is `x :: []`, so it
needs both. Placeholders: `{α β : Type} (f : β → α → β) (b : β) (x : α)`.

| Before | After `rw [List.foldl_cons]` | After `rw [List.foldl_nil]` |
|---|---|---|
| `⊢ P (List.foldl f b [x])` | `⊢ P (List.foldl f (f b x) [])` | `⊢ P (f b x)` |

In the exercise the result shows `(l, v).fst` and `(l, v).snd`. They are `l` and `v` by computation, so R19 works
on it as it is. R18 is itself only computation: R19 would also work directly after R17, but the goal is easier to
read with R18.

**R19 · `exact .pull h`** **closes** a step: name the rule, give its arguments in order, and then its guard. In the
exercise that is `.st l v h` or `.ld r l h`. Lean knows from the goal that the rule of `SCStep` is meant, not the
one of `TStep`. Placeholders: `(c : Crank)`.

| Before | After |
|---|---|
| `h : c.down = true ⊢ Turn c { turns := c.turns + 1, down := false }` | closed |

### Case `drain`: the other machine does nothing

**R20 · `rw [h] at ih`** changes the **context**: the left side of `h` is replaced inside `ih`. The goal stays.
Placeholders: `{α : Type} (xs ys : List α)`.

| Before | After |
|---|---|
| `h : xs = ys, ih : P xs ⊢ G` | `h : xs = ys, ih : P ys ⊢ G` |

The guard says what the buffer was *before* the drain. `ih` is about that state, the goal about the one after it.
So the guard belongs in `ih`. Then `ih` and the goal differ only by the computation of R2, and `exact ih` accepts
that.

### Worked combination

**W3** proves that every run of the crank is a run of the counter: R12, R13, R14, then one case per step. `b` is the crank
before the step (Lean prints `b✝` inside the induction).

- `push` changes nothing that the counter shows. Here is the goal before and after the second form of R16. After
  it, `ih` is the same statement:

```lean-goal
⊢ Relation.ReflTransGen Inc { n := 0 } (shown { turns := b.turns, down := true })
⊢ Relation.ReflTransGen Inc { n := 0 } { n := b.turns }
```

- `pull` needs one step of the counter. After R15, and after R16:

```lean-goal
⊢ Inc (shown b) (shown { turns := b.turns + 1, down := false })
⊢ Inc { n := b.turns } { n := b.turns + 1 }
```

## Traps

- Forwarding must take the NEWEST entry. If `rd` searched `buf` instead of `buf.reverse`, it would return 1 for
  location 3 with the buffer `[(3, 1), (3, 2)]`, and `forward_sound` would be false.
- Without `generalizing mem`, `ih` is only about the old memory. `rw [← ih]` then fails with "Did not find an
  occurrence of the pattern `applyBuf mem rest l`": the goal has `applyBuf (Function.update mem e.fst e.snd) rest l`.
- `rw [← ih]` before R2 fails with "Did not find an occurrence of the pattern `applyBuf ?mem rest l`": the goal
  still has the buffer `e :: rest`.
- `rw [List.find?_append]` before R5 fails with "Did not find an occurrence of the pattern": there is no `++` yet,
  only `(e :: rest).reverse`.
- In the case `none`, both facts are needed when `¬e.1 = l`:
  - `simp [hl]` stops at `mem l = Function.update mem e.fst e.snd l`;
  - `simp [Ne.symm hl]` leaves an `if e.fst = l` that it cannot decide.
- In `st` and `ld`, `exact .st l v h` or `exact .ld r l h` may fail with "Application type mismatch: The argument
  `h`" and "is expected to have type `?m[SC.pc ?m]? = some …`". The guard `h` is fine. The new states do not match:
  - in `st`, R17 is missing;
  - in `ld`, `rw [forward_sound]` is missing.
- `exact .st l v h` without R15 fails with "Unknown constant `Relation.ReflTransGen.st`": the goal is still a whole
  run, not one step.
- `rw [List.foldl_append]` fails with "Did not find an occurrence of the pattern" if `applyBuf` is not unfolded
  (R16 with `[view, applyBuf]`).
- In `drain`, do not start with `ih.tail`. You would have to prove an SC step that leaves `pc` as it is, and there
  is none: both SC rules add 1 to `pc`.
- In `drain`, `rw [h] at ih` before R16 fails with "Did not find an occurrence of the pattern `b✝.buf`": the buffer
  is hidden inside `view b✝`. `rw [h]` without `at ih` fails with the same message, because the goal no longer
  mentions the old buffer.
- `grind` with only the definitions fails in the `cons` case of the first theorem, and in `st` and `ld` of the
  second. In `drain`, `grind [view, applyBuf]` does close the goal.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a list while another value changes | `induction buf generalizing mem with \| nil => … \| cons e rest ih => …` | R1 |
| restate the goal | `change rd mem (e :: rest) l = …` | R2 |
| `ih` from right to left | `rw [← ih]` | R3 |
| see the body of a definition | `unfold rd` | R4 |
| `(x :: xs).reverse` | `rw [List.reverse_cons]` | R5 |
| search in `xs ++ ys` | `rw [List.find?_append]` | R6 |
| was something found? | `cases rest.reverse.find? (fun e => e.1 == l) with \| some x => … \| none => …` | R7 |
| both sides compute to the same | `rfl` | R8 |
| is it an entry for `l`? | `by_cases hl : e.1 = l` | R9 |
| search in `[e]`, read an updated memory | `simp [hl]`, `simp [hl, Ne.symm hl]` | R10, R11 |
| a fact about every run | `induction hrun with \| refl => … \| tail _ hs ih => …` | R12 |
| zero steps | `exact .refl` | R13 |
| one goal per kind of step | `cases hs with \| st l v h => … \| ld r l h => … \| drain l v rest h => …` | R14 |
| one more step after `ih` | `refine ih.tail ?_` | R15 |
| evaluate `view` | `dsimp only [view]`, `dsimp only [view, applyBuf]`; for `ih` too, the second form | R16 |
| `foldl` over `buf ++ [(l, v)]` | `rw [List.foldl_append, List.foldl_cons, List.foldl_nil]` | R17, R18 |
| give the step | `exact .st l v h`, `exact .ld r l h` | R19 |
| use a guard in the induction hypothesis | `rw [h] at ih` | R20 |
| see the state | infoview | |
