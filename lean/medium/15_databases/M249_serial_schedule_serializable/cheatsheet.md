# M249 · A serial schedule is serializable in its own order: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): `intro`, `exact`, `have`, `obtain`, lists, `induction`. E147 (a
serialization order rules out 2-cycles) is a good warm-up; it uses the same `Op`, `Conflict`, `Edge` and
`SerializableBy`.
**New here:** serial schedules, lists built with `flatMap`, positions in a list (`List.idxOf`), lists without
repetition (`List.Nodup`), and stating your own helper lemma about a recursive definition.

- **A serial schedule** runs whole transactions, one after another. Example: `ord = [T2, T1]` with
  `ops T1 = [(x, true)]` (write `x`) and `ops T2 = [(x, false), (y, true)]` (read `x`, write `y`) gives the
  schedule "T2 reads x, T2 writes y, T1 writes x". Its only edge is `T2 → T1`, because of `x`.
- **The rank** is the position in `ord`: here T2 has rank 0 and T1 has rank 1, and the edge goes from 0 to 1.
- **Why it is true:** an edge inside one block would need two different transactions in that block. So every edge
  goes from a block to a later block, and a later block has a larger position.

## How to read an entry

Each entry is one tactic, or one lemma used in a tactic. It says what changes (**goal**, **context**, or
**goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal". The step changes only the part inside `P (…)`. `G` alone is any goal, used when
  a step changes only the context.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[DecidableEq α]` says that equality on `α`
  can be decided by a program; `List.idxOf` needs it to compare elements. `ℕ`, `ℤ` and `String` qualify.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The entries use five toy definitions from the top of the guide:

| Toy object | It is | It plays the part of |
|---|---|---|
| `Big c l` | some entry of `l` is larger than `c`, computed by recursion: `Big c [] = False`, `Big c (x :: l) = (c < x ∨ Big c l)` | `Edge s Ti Tj` |
| `runs l` | each `n` in `l`, written `n` times; the body is `l.flatMap (fun n => List.replicate n n)` | `serial ord ops` |
| `doubled l` | the body is `l.map (fun x => 2 * x)` | `block t l` |
| `Near x y` | the body is `x ≠ y ∧ x ≤ 2 * y ∧ y ≤ 2 * x` | `Conflict a b` |
| `Shrinks size R` | the body is `∀ x y, R x y → size y < size x` | `SerializableBy rank s` |

## Reading the goals

| You see | It means |
|---|---|
| `Op T X` | one read or write by a transaction in `T` on an item in `X` |
| `a.txn`, `a.item`, `a.isWrite` | the transaction, the item, and `true` for a write or `false` for a read |
| `Conflict a b` | different transactions, same item, at least one write |
| `Edge s Ti Tj` | the precedence graph of schedule `s` has an edge `Ti → Tj` |
| `block t (ops t)` | the operations of transaction `t`, in a row |
| `serial ord ops` | the blocks of all transactions in `ord`, in that order |
| `l₁ ++ l₂`, `x :: l` | first `l₁`, then `l₂`; the list with head `x` and rest `l` |
| `List.idxOf Ti ord` | the position of `Ti` in `ord`, from 0. You write `ord.idxOf Ti`. If `Ti` is not in `ord`, it is the length of `ord` |
| `ord.Nodup` | no element occurs twice in `ord` |
| `(fun t => List.idxOf t ord) Ti` | the rank function applied to `Ti`. It computes to `List.idxOf Ti ord` |
| `fun t_1 => …` | Lean renamed the bound variable because `t` is already in use |
| `n.succ` | `n + 1` |
| `∃ a ∈ s, A` | `∃ a, a ∈ s ∧ A`, so the pattern `⟨a, ha, h⟩` takes it apart |
| `inst✝ : DecidableEq T` | the unnamed `[DecidableEq T]` from the statement |

---

## Part 1 · `serial_serializable`

Statement: if `ord` lists no transaction twice, then along every edge of the precedence graph of `serial ord ops`, the
position in `ord` goes up. The proof peels the first block off the serial schedule, by induction on `ord`.

### The helper: induction on a list

`edge_append` is about how `Edge` is computed, which is by recursion on the schedule. `edge_mem` is given in the problem:
it turns `h : Edge s Ti Tj` into the two operations behind the edge. Take it apart with R11.

**R1 · `induction l with | nil => … | cons x l ih => …`** changes the **goal list**: one goal for the empty list, one
for a list with a head. A hypothesis about `l`, such as `hl`, is restated in each case and becomes a premise of `ih`.
Placeholders: `(P Q : List ℤ → Prop) (l : List ℤ)`.

| Case | State |
|---|---|
| before | `hl : Q l ⊢ P l` |
| `nil` | `hl : Q [] ⊢ P []` |
| `cons x l ih` | `ih : Q l → P l, hl : Q (x :: l) ⊢ P (x :: l)` |

**R2 · `simp only [List.cons_append, Big, ih]`** changes the **goal**. `List.cons_append : x :: l ++ l₂ = x :: (l ++ l₂)`
brings the `::` to the front. Then `Big` is computed one step, and the left side of `ih` is replaced by its right side.
On a hypothesis, write `simp only [Big] at h`. Placeholders: `(c x : ℤ) (l l₂ : List ℤ)`.

| Before | After |
|---|---|
| `ih : Big c (l ++ l₂) ↔ Big c l ∨ Big c l₂ ⊢ Big c (x :: l ++ l₂) ↔ Big c (x :: l) ∨ Big c l₂` | `⊢ c < x ∨ Big c l ∨ Big c l₂ ↔ (c < x ∨ Big c l) ∨ Big c l₂` |

**R3 · `aesop`** **closes** a goal made of `∧`, `∨`, `∃` and list membership when the pieces it needs are all in the
context. It takes hypotheses apart, tries the witnesses it finds, and knows `x ∈ l₁ ++ l₂` and `x ∈ a :: l`. It does not
unfold your definitions, so use R2 first. Placeholders: `(l₁ l₂ : List ℤ) (P Q : ℤ → Prop)`.

| Goal | Closed by |
|---|---|
| `h : (∃ x ∈ l₁, P x) ∨ ∃ x ∈ l₂, P x ∧ Q x ⊢ ∃ x ∈ l₁ ++ l₂, P x` | `aesop` |

**R4 · `exact h.elim`** **closes** any goal when `h` computes to `False`. Placeholders: `(c : ℤ) (G : Prop)`.

| Goal | Closed by |
|---|---|
| `h : Big c [] ⊢ G` | `exact h.elim` |

### Which transaction an operation belongs to

**R5 · `obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h`** changes the **context and the goal**. The lemma is
`List.mem_map : y ∈ l.map f ↔ ∃ x ∈ l, f x = y`, and it looks through the name `doubled`. The pattern `rfl` uses the
equation at once: it replaces `y` by `f x` everywhere. Placeholders: `(l : List ℕ) (y : ℕ) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : y ∈ doubled l ⊢ P y` | `x : ℕ, hx : x ∈ l ⊢ P (2 * x)` |

**R6 · `obtain ⟨ha, hl⟩ := List.nodup_cons.mp h`** changes the **context**. The lemma is
`List.nodup_cons : (a :: l).Nodup ↔ a ∉ l ∧ l.Nodup`. Placeholders: `{α : Type} (a : α) (l : List α)`.

| Before | After |
|---|---|
| `h : (a :: l).Nodup ⊢ G` | `ha : a ∉ l, hl : l.Nodup ⊢ G` |

**R7 · `obtain ⟨n, hn, hy⟩ := List.mem_flatMap.mp h`** changes the **context**. The lemma is
`List.mem_flatMap : y ∈ l.flatMap f ↔ ∃ n ∈ l, y ∈ f n`: it says which element `n` of `l` produced `y`. It looks through
the name `runs`. Placeholders: `(l : List ℕ) (y : ℕ)`.

| Before | After |
|---|---|
| `h : y ∈ runs l ⊢ G` | `n : ℕ, hn : n ∈ l, hy : y ∈ List.replicate n n ⊢ G` |

**R8 · `intro e`, then `rw [e, h] at ha`** changes the **goal**, then the **context**. `a ≠ b` means `a = b → False`, so
`intro` assumes the equation. `rw` then rewrites `ha` with `e` and with `h`, left to right. The last state contains both
`b ∉ l` and `b ∈ l`; `exact ha hb` closes it. Placeholders:
`{α β : Type} (f : β → α) (l : List α) (a b : α) (y : β)`.

| Before | After `intro e` | After `rw [e, h] at ha` |
|---|---|---|
| `ha : a ∉ l, h : f y = b, hb : b ∈ l ⊢ a ≠ f y` | `ha : a ∉ l, e : a = f y ⊢ False` | `ha : b ∉ l, hb : b ∈ l ⊢ False` |

### The goal and the edge

**R9 · `change f a < f b`** changes the **goal** to the text you write, which must be the same up to computation. Applying
a `fun` to its argument is computation. Placeholders: `(f : ℕ → ℕ) (a b : ℕ)`.

| Before | After |
|---|---|
| `⊢ (fun x => f x) a < (fun x => f x) b` | `⊢ f a < f b` |

**R10 · `have e : … := rfl`, then `rw [e] at h`** changes the **context**. One step of a list function is true by
computation, so `rfl` proves the equation, and you choose how its right side is written. Placeholders:
`(n : ℕ) (l : List ℕ) (P : List ℕ → Prop)`.

| Before | After the `have` | After the `rw` |
|---|---|---|
| `h : P (runs (n :: l)) ⊢ G` | `e : runs (n :: l) = List.replicate n n ++ runs l ⊢ G` | `h : P (List.replicate n n ++ runs l) ⊢ G` |

**R11 · `rcases h with h | ⟨x, hx, rfl, hq⟩`** changes the **goal list and the context**: one goal per side of `∨`. In the
second goal, `rfl` stands where the equation `f x = n` is, and replaces `n` by `f x`. For a hypothesis without `∨`,
`obtain ⟨x, hx, rfl, hq⟩ := h` does the same. Three alternatives are written `h | h | ⟨…⟩`. Placeholders:
`(l : List ℕ) (f : ℕ → ℕ) (A : Prop) (Q P : ℕ → Prop) (n : ℕ)`.

| Before | After |
|---|---|
| `h : A ∨ ∃ x ∈ l, f x = n ∧ Q x ⊢ P n` | `h : A ⊢ P n`, `x : ℕ, hx : x ∈ l, hq : Q x ⊢ P (f x)` |

**R12 · `have e : a = b := h₁.trans h₂.symm`** changes the **context**. `h₂.symm : c = b` turns the second equation around,
and `.trans` chains the two. Placeholders: `{α : Type} (a b c : α)`.

| Before | After |
|---|---|
| `h₁ : a = c, h₂ : b = c ⊢ G` | `e : a = b ⊢ G` |

**R13 · `exact absurd e h.1`** **closes** any goal when `e` and `h.1` contradict each other. `h.1` is the first part of
`Near x y`, which is `x ≠ y`. Placeholders: `(x y : ℕ) (G : Prop)`.

| Goal | Closed by |
|---|---|
| `e : x = y, h : Near x y ⊢ G` | `exact absurd e h.1` |

**R14 · `have h₁ : f y < f x := h x y hxy`** changes the **context**: a `∀` behind a name, used like a function. The type
you write after the colon is kept, so it is the place to get rid of `fun`. Placeholders:
`{α : Type} (f : α → ℕ) (R : α → α → Prop) (x y : α)`.

| Before | After |
|---|---|
| `h : Shrinks (fun x => f x) R, hxy : R x y ⊢ G` | `h₁ : f y < f x ⊢ G` |

### Positions in a list

**R15 · `rw [List.idxOf_cons_ne l h]`, with `h : b ≠ a`** changes the **goal**: the head `b` is not `a`, so the position of
`a` is one more than in the rest of the list. In `h`, the head comes first. Placeholders:
`{α : Type} [DecidableEq α] (a b : α) (l : List α) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `h : b ≠ a ⊢ P (List.idxOf a (b :: l))` | `⊢ P (List.idxOf a l).succ` |

**R16 · `omega`** **closes** linear facts over `ℕ` and `ℤ`, using the linear hypotheses in the context. It reads `n.succ` as
`n + 1`, and anything else, such as `f x`, as one unknown number. Placeholders: `(f : ℕ → ℕ) (x y : ℕ)`.

| Goal | Closed by |
|---|---|
| `h : f x ≤ f y ⊢ (f x).succ < (f y).succ.succ` | `omega` |

**R17 · `rw [List.idxOf_cons_self]`** changes the **goal**: the head of a list is at position 0. Placeholders:
`{α : Type} [DecidableEq α] (a : α) (l : List α) (P : ℕ → Prop)`.

| Before | After |
|---|---|
| `⊢ P (List.idxOf a (a :: l))` | `⊢ P 0` |

### Worked combinations (on objects that are not the exercise's)

**W1: a `Big` list has a witness.** `Big c l` gives `∃ x ∈ l, c < x`. Induction on `l` (R1); the empty list is impossible
(R4); for `x :: l`, compute `Big` in `h` (R2) and let `aesop` find the witness (R3).

**W2: what stands in `runs l` stands in `l`.** R7 names the element `n` that produced `y`. All entries of
`List.replicate n n` are `n` (`List.eq_of_mem_replicate`), so `y` is `n`.

| Before | After R7 | After `rw [List.eq_of_mem_replicate hy]` |
|---|---|---|
| `h : y ∈ runs l ⊢ y ∈ l` | `hn : n ∈ l, hy : y ∈ List.replicate n n ⊢ y ∈ l` | `hn : n ∈ l ⊢ n ∈ l` |

**W3: swapping two heads does not move the other elements.** R15 twice on the left side, then twice on the right side, with
the rest of the list written out each time (`b :: l`, then `l`). The second `rw` closes the goal.

| Before | After the first `rw` |
|---|---|
| `ha : a ≠ x, hb : b ≠ x ⊢ List.idxOf x (a :: b :: l) = List.idxOf x (b :: a :: l)` | `⊢ (List.idxOf x l).succ.succ = List.idxOf x (b :: a :: l)` |

---

## Part 2 · `serial_conflict_serializable`

Statement: if `ord` lists every transaction exactly once, the serial schedule is conflict-serializable: some injective rank
goes up along every edge. The rank is the position in `ord` again, and Part 1 is half of the proof.

**R18 · `refine ⟨f, ?_, h⟩`** changes the **goal**. `f` is the witness, `h` proves the second part, and `?_` leaves the first
part as the new goal. It looks through a name whose body is such an `∃`. Placeholders:
`(f : ℕ → ℕ) (A B : (ℕ → ℕ) → Prop)`.

| Before | After |
|---|---|
| `h : B f ⊢ ∃ r, A r ∧ B r` | `⊢ A f` |

**R19 · `intro x y h`** changes the **goal and the context**. `Function.Injective f` is a name for
`∀ x y, f x = f y → x = y` (with `x`, `y` implicit), and `intro` looks through it. Placeholders:
`{α β : Type} (f : α → β)`.

| Before | After |
|---|---|
| `⊢ Function.Injective f` | `x y : α, h : f x = f y ⊢ x = y` |

**R20 · `exact (List.idxOf_inj ha).mp h`** **closes** `a = b`. The lemma is
`List.idxOf_inj : a ∈ l → (l.idxOf a = l.idxOf b ↔ a = b)`: only the first element has to be in the list. It accepts
an `h` that still shows `fun`. Placeholders: `{α : Type} [DecidableEq α] (a b : α) (l : List α)`.

| Goal | Closed by |
|---|---|
| `ha : a ∈ l, h : List.idxOf a l = List.idxOf b l ⊢ a = b` | `exact (List.idxOf_inj ha).mp h` |

---

## Traps

- `grind` and `try?` are banned, because finding where an edge can lie is the point. Once `edge_append` is there,
  `induction ord <;> grind [serial, block, Edge, Conflict, SerializableBy, edge_append, edge_mem]` closes the first
  theorem. Without `edge_append` it fails.
- Induct on `l₁` in `edge_append`, not on `l₂`. `l₁ ++ (c :: l)` does not start with a known head, so `Edge` cannot
  compute.
- `tauto` instead of `aesop` fails in the `cons` case: "Tactic `tauto` failed".
- `rw [edge_append] at h` fails with "Did not find an occurrence of the pattern" while `h` says `serial (t :: ord) ops`:
  there is no `++` in it yet. State the first step yourself (R10).
- `rw [List.idxOf_cons_ne …]` fails with the same message while the goal shows `(fun t_1 => …) a.txn`. Use `change` first (R9).
- In the last case, `rw [List.idxOf_cons_self]` also fails with that message while the goal shows
  `List.idxOf a.txn (t :: ord)`: Lean does not know yet that `a.txn` is the head. Rewrite with `hblock t a ha` first, then
  use R17.
- With `have hlt := ih hnd' Ti Tj h`, without the type, the final `omega` fails: "omega could not prove the goal". It sees
  `(fun t => List.idxOf t ord) a.txn` and `List.idxOf a.txn ord` as different unknowns. Write the type (R14).
- `ih hnd …` is an "Application type mismatch": `hnd` is about `t :: ord`, and `ih` wants `ord.Nodup` (R6).
- `exact hc.1 e` is a "Type mismatch": it proves `False`, and the goal is `… < …`. `absurd` goes from the contradiction to
  any goal (R13).
- The first case is a contradiction, not arithmetic: both ends have position 0, so the goal `0 < 0` is false.
- `ord.Nodup` is needed. With `ord = [0, 1, 0]`, where every transaction writes the same item, there is an edge `1 → 0`,
  but the position of `0` is 0.
- `hall` is needed for injectivity: every transaction that is not in `ord` has the same "position", the length of `ord`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about all lists | `induction l with \| nil => … \| cons x l ih => …` | R1 |
| compute a recursive definition one step | `simp only [List.cons_append, Big, ih]`, `simp only [Big] at h` | R2 |
| sort out `∧`, `∨`, `∃`, `∈` | `aesop` | R3 |
| a hypothesis that computes to `False` | `exact h.elim` | R4 |
| `y ∈ l.map f` → `y` is `f x` | `obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h` | R5 |
| `(a :: l).Nodup` → `a ∉ l`, `l.Nodup` | `obtain ⟨ha, hl⟩ := List.nodup_cons.mp h` | R6 |
| `y ∈ l.flatMap f` → where it came from | `obtain ⟨n, hn, hy⟩ := List.mem_flatMap.mp h` | R7 |
| prove `a ≠ b` | `intro e`, then rewrite with `e` until two facts clash | R8 |
| get rid of `(fun x => …) a` in the goal | `change …` | R9 |
| one step of `runs (n :: l)` in `h` | `have e : … := rfl`, `rw [e] at h` | R10 |
| split `∨`, open `∃`, use an equation at once | `rcases h with h \| ⟨x, hx, rfl, hq⟩` | R11 |
| `a = c`, `b = c` → `a = b` | `h₁.trans h₂.symm` | R12 |
| close any goal from `x = y` and `x ≠ y` | `exact absurd e h.1` | R13 |
| use a `∀` behind a name, in the form you want | `have h₁ : T := h x y hxy` | R14 |
| position of an element that is not the head | `rw [List.idxOf_cons_ne l h]`, `h : b ≠ a` | R15 |
| linear facts with `succ` | `omega` | R16 |
| position of the head | `rw [List.idxOf_cons_self]` | R17 |
| `∃ r, A r ∧ B r` with `B f` known | `refine ⟨f, ?_, h⟩` | R18 |
| prove that a function is injective | `intro x y h` | R19 |
| equal positions → equal elements | `(List.idxOf_inj ha).mp h` | R20 |
| see the state | infoview | |
