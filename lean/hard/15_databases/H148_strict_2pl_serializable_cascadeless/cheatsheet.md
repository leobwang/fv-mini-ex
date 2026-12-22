# H148 · Strict two-phase locking: serializable and cascadeless: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). `Op` and `Conflict` are those of E147. `Edge` and
`SerializableBy` say the same thing as there, but for a log with positions.
**New here:**

- **A log with positions.** The schedule is a list of events, and time is the position in the list. `s[i]?`
  reads position `i`. "Between" and "since" become inequalities between numbers, which `omega` handles.
- **Exclusive locks.** `Holds s t x i` is not stored anywhere; it is computed from the log: `t` got the lock
  at some `p ≤ i`, and there is no commit of `t` in `p, …, i`.
- **Strict two-phase locking** (strict 2PL). Locks are taken as the transaction goes along (phase one) and
  released only by the commit (phase two, in one step). "Strict" is this last part.
- **Dirty read, cascading abort.** Reading a value whose writer has not committed is a dirty read. If the
  writer then had to abort, the reader would have to abort too. A *cascadeless* log has no dirty reads.
- **`Nat.find`**, the least number with a property, to define the position of a transaction's commit.

Example: `lock A x, write A x, commit A, lock B x, read B x`. The lock on `x` changes hands at position 3, and
the commit at position 2 made that possible. `B` has not committed; that is allowed. There is one edge,
`A → B`, and the ranks of the exercise are 2 for `A` and at least 5 (the length of the log) for `B`.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal", and `G` is a goal that the step does not touch.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[Decidable A]` says that Lean can
  compute whether `A` holds, `[DecidablePred Q]` the same for every `Q n`, and `[Fintype α]` that `α` has
  finitely many elements.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

The guide works on other objects. This is what they stand for:

| Guide | Exercise |
|---|---|
| `Lit f i`: a lamp was switched on at some `p ≤ i` and not off since | `Holds s t x i` |
| `Booking busy`: a structure with the rules for a meeting room, `opened` and `single` | `Strict2PL s` and its three rules |
| `Msg`, with constructors `ping n` and `text w` | the events `Ev T X` |
| `Before r x y`: a longer `∃` behind a name | `Edge s Ti Tj` |

## Reading the goals

| You see | It means |
|---|---|
| `s[i]?` | event number `i` of the log, counted from 0: `some e`, or `none` past the end |
| `s[i]? = some (Ev.op a)` | event number `i` exists and is the operation `a` |
| `s[c]? ≠ some (Ev.commit t)` | event number `c` is not a commit of `t` (or there is no such event) |
| `Ev.lock t x`, `Ev.op o`, `Ev.commit t` | the three kinds of events; you may type `.lock t x` |
| `a.txn`, `a.item`, `a.isWrite` | the transaction and the item of the operation `a`; `true` for a write |
| `Holds s t x i` | `∃ p ≤ i, s[p]? = some (.lock t x) ∧ ∀ c, p ≤ c → c ≤ i → s[c]? ≠ some (.commit t)` |
| `h.op_locked`, `h.lock_free`, `h.op_before_commit` | the three rules in `h : Strict2PL s` |
| `∃ p ≤ i, A` | short for `∃ p, p ≤ i ∧ A` |
| `Function.Injective rank` | `∀ t u, rank t = rank u → t = u` |
| `if ht : A then u else v` | `u` when `A` holds, `v` when not; `u` may use the proof `ht : A` |
| `Nat.find ht` | for `ht : ∃ n, Q n`: the least `n` with `Q n` |
| `Nat.find ⋯` | the same; `⋯` is a proof that Lean does not print |
| `↑((Fintype.equivFin T) t)` | the number of `t` in a fixed numbering of `T` from 0 (`↑` turns it into a natural number) |
| `∀ j < n, A` | short for `∀ j, j < n → A`; give `j`, then the proof |

---

## Part 1 · `commit_at_handover` (milestone 1)

Statement: if `t` holds the lock on `x` at `i`, and another transaction `t'` holds it at `j ≥ i`, then `t`
commits at some `c` with `i < c ≤ j`.

### Taking facts apart and comparing positions

**R1 · `obtain ⟨p, hpi, hp, hnc⟩ := h`** changes the **context**: `h` becomes the witness `p` and its facts.
`h` is stated with a defined name, and `obtain` looks through it. `∃ p ≤ i, …` hides one fact, `p ≤ i`, right
after the witness. Placeholders: `(f : ℕ → ℕ) (i : ℕ)`. The same step takes the result of a lemma apart:
`obtain ⟨c, h₁, h₂, h₃⟩ := my_lemma h₄ h₅`.

| Before | After |
|---|---|
| `h : Lit f i ⊢ G` | `p : ℕ, hpi : p ≤ i, hp : f p = 1, hnc : ∀ (c : ℕ), p ≤ c → c ≤ i → f c ≠ 0 ⊢ G` |

**R2 · `rcases lt_trichotomy p q with h | h | h`** changes the **goal list**: three goals. The lemma is
`p < q ∨ p = q ∨ q < p`. Placeholders: `(p q : ℕ)`; any linear order works.

| Before | After |
|---|---|
| `p q : ℕ ⊢ G` | `h : p < q ⊢ G`, `h : p = q ⊢ G`, `h : q < p ⊢ G` |

**R3 · `by_contra hno`** changes the **goal and the context**: assume that the goal is false, and derive
`False`. Placeholders: `(A : Prop)`.

| Before | After |
|---|---|
| `⊢ A` | `hno : ¬A ⊢ False` |

**R4 · `push Not at hno`** changes the **context**: it moves the `¬` through `∃`, `∀`, `∧` and `→` to the end.
Then `hno` can be used like a function. Placeholders: `(P : ℕ → Prop) (i j : ℕ)`. When `P c` is an equation,
the end reads `≠`.

| Before | After |
|---|---|
| `hno : ¬∃ c, i < c ∧ c ≤ j ∧ P c ⊢ G` | `hno : ∀ (c : ℕ), i < c → c ≤ j → ¬P c ⊢ G` |

**R5 · `apply h.single i a b ha hne`** changes the **goal**. `h : Booking busy` is a structure of rules, and
`h.single` is the rule `∀ (i a b : ℕ), busy i a → b ≠ a → ¬ busy i b`. `¬ B` means `B → False`, so for the goal
`False` Lean asks for `B`. Placeholders: `(busy : ℕ → ℕ → Prop) (i a b : ℕ) (ha : busy i a) (hne : b ≠ a)`.

| Before | After |
|---|---|
| `ha : busy i a, hne : b ≠ a ⊢ False` | `⊢ busy i b` |

**R6 · `refine ⟨p, by omega, hp, ?_⟩`** changes the **goal**: it gives the witness and the parts you have, and
leaves the part marked `?_`. It looks through the defined name. Placeholders: `(f : ℕ → ℕ) (p i : ℕ)`.

| Before | After |
|---|---|
| `hpi : p < i, hp : f p = 1 ⊢ Lit f i` | `⊢ ∀ (c : ℕ), p ≤ c → c ≤ i → f c ≠ 0` |

**R7 · `rcases le_or_gt c i with h | h`** changes the **goal list**: two goals. The lemma is `c ≤ i ∨ i < c`.
Placeholders: `(c i : ℕ)`.

| Before | After |
|---|---|
| `c i : ℕ ⊢ G` | `h : c ≤ i ⊢ G`, `h : i < c ⊢ G` |

**R8 · `omega`** **closes** a linear goal over `ℕ` or `ℤ` from the facts in the context. If those facts
contradict each other, it closes any goal. As an argument, write `(by omega)`. Placeholders:
`(c q j m n k : ℕ) {α : Type} (x y : α)`.

| Goal | Closed by |
|---|---|
| `h₁ : c < q, h₂ : q ≤ j ⊢ c ≤ j` | `omega` |
| `h₁ : m = n + k, h₂ : m < n ⊢ x = y` | `omega` |

### Two events at the same position

**R9 · `subst h`** changes the **context**: it uses up the equation and replaces the variable `q` by `p`
everywhere. Placeholders: `(P Q : ℕ → Prop) (p q : ℕ)`.

| Before | After |
|---|---|
| `hq : Q q, h : p = q ⊢ False` | `hq : Q p ⊢ False` |

**R10 · `rw [hp] at hq`, then `simp at hq`** changes the **context**: two statements about the same position
become one equation between events, and `simp` compares them. Equal constructors: the arguments are equal.
Different constructors: impossible, and `simp at hq` closes the goal. If the equation comes out the other way
round than the goal wants it, use `hq.symm`. Placeholders:
`(l : List Msg) (p m n : ℕ) (w : String)`.

| Before | After `rw [hp] at hq` | After `simp at hq` |
|---|---|---|
| `hp : l[p]? = some (Msg.ping m), hq : l[p]? = some (Msg.ping n) ⊢ G` | `hq : some (Msg.ping m) = some (Msg.ping n) ⊢ G` | `hq : m = n ⊢ G` |
| `hp : l[p]? = some (Msg.ping m), hq : l[p]? = some (Msg.text w) ⊢ G` | `hq : some (Msg.ping m) = some (Msg.text w) ⊢ G` | closed |

**R11 · `exact absurd h hn`** **closes** any goal from a fact and its negation. Placeholders:
`{α : Type} (x y : α)`.

| Goal | Closed by |
|---|---|
| `h : x = y, hn : x ≠ y ⊢ G` | `exact absurd h hn` |

**R12 · `exfalso`** changes the **goal** to `False`. Use it when the context is contradictory and the goal is
of no help. Placeholders: `(G : Prop)`.

| Before | After |
|---|---|
| `⊢ G` | `⊢ False` |

**W1 · a search between two points** (guide W1). The value 7 does not occur up to `i`, and it occurs up to
`j`, so it occurs in between. R3, then R4:

| Before | After R3 | After R4 |
|---|---|---|
| `⊢ ∃ c, i < c ∧ c ≤ j ∧ f c = 7` | `hno : ¬∃ c, i < c ∧ c ≤ j ∧ f c = 7 ⊢ False` | `hno : ∀ (c : ℕ), i < c → c ≤ j → f c ≠ 7 ⊢ False` |

Then R1 on `h₂`, and R7. In each case one of `h₁`, `hno` applies to `c`:

| Before | After R1 | After R7 |
|---|---|---|
| `h₂ : ∃ c ≤ j, f c = 7 ⊢ False` | `c : ℕ, hcj : c ≤ j, hc : f c = 7 ⊢ False` | `hc : f c = 7, hci : c ≤ i ⊢ False`, `hc : f c = 7, hci : i < c ⊢ False` |

---

## Part 2 · `commit_between` (milestone 2)

Statement: if two operations of different transactions touch the same item at positions `i < j`, then the
first transaction commits strictly between them.

**R13 · `have e := h.opened i a ha`** changes the **context**: it adds what a rule of the structure says for
these arguments. Here `h.opened` is `∀ (i a : ℕ), busy i a → 8 ≤ i`. Placeholders:
`(busy : ℕ → ℕ → Prop) (h : Booking busy) (i a : ℕ) (ha : busy i a)`.

| Before | After |
|---|---|
| `h : Booking busy, ha : busy i a ⊢ G` | `h : Booking busy, ha : busy i a, e : 8 ≤ i ⊢ G` |

**R14 · `refine lt_of_le_of_ne h ?_`** changes the **goal**: `<` is `≤` plus `≠`, and you have the `≤`. It also
fits inside `⟨…⟩`, as `⟨_, lt_of_le_of_ne h ?_, _⟩`. Placeholders: `(c j : ℕ)`.

| Before | After |
|---|---|
| `h : c ≤ j ⊢ c < j` | `h : c ≤ j ⊢ c ≠ j` |

**R15 · `rintro rfl`** changes the **goal and the context**. `c ≠ j` means `c = j → False`. The pattern `rfl`
takes the equation and uses it up at once, as in R9. Placeholders: `(P : ℕ → Prop) (c j : ℕ)`.

| Before | After |
|---|---|
| `hj : P j ⊢ c ≠ j` | `hj : P c ⊢ False` |

**W3 · a ping and a text cannot be at the same position** (guide W3). R15, then R10; the last `simp at hj`
closes the goal.

| Before | After R15 | After `rw [hi] at hj` |
|---|---|---|
| `hi : l[i]? = some (Msg.ping m), hj : l[j]? = some (Msg.text w) ⊢ i ≠ j` | `hi : l[i]? = some (Msg.ping m), hj : l[i]? = some (Msg.text w) ⊢ False` | `hj : some (Msg.ping m) = some (Msg.text w) ⊢ False` |

---

## Part 3 · `commit_rank` (milestone 3)

Statement: the transactions can be numbered injectively, such that `rank t` is at most every commit position
of `t`, and above every position `j` of the log that all commits of `t` are above. (If `t` has no commit, the
second part holds for every position of the log.) No lock appears here.

### Defining a number by cases

**R16 · `classical`, then `refine ⟨fun x => if h : _ then _ else _, ?_⟩`** changes the **goal**: it gives the
function whose existence is claimed. `classical` lets Lean decide any proposition; `if` and `Nat.find` need
that. With `if h : A then u else v`, the part `u` may use the proof `h : A`, and `Nat.find h` needs it.
Placeholders: `{α : Type} (Q : α → ℕ → Prop) (P : (α → ℕ) → Prop)`. A claim with three parts takes
`⟨_, ?_, ?_, ?_⟩`.

| Before | After |
|---|---|
| `⊢ ∃ r, P r` | `⊢ P fun x => if h : ∃ n, Q x n then Nat.find h else 0` |

**R17 · `intro x y hxy`, then `dsimp only at hxy`** changes the **goal and the context**. `intro` looks
through a name whose body is a `∀`; `Function.Injective r` is `∀ x y, r x = r y → x = y`. `dsimp only` then
computes `(fun x => …) x`. Without `at`, it works on the goal.

| Before | After `intro x y hxy` | After `dsimp only at hxy` |
|---|---|---|
| `⊢ Function.Injective fun x => x + 3` | `x y : ℕ, hxy : (fun x => x + 3) x = (fun x => x + 3) y ⊢ x = y` | `hxy : x + 3 = y + 3 ⊢ x = y` |

**R18 · `split_ifs with h`** changes the **goal list**: one goal per branch, each with its condition. For an
`if` in a hypothesis, write `split_ifs at hxy with …`; two `if`s in it give up to four goals. The names after
`with` are used up in order over all goals: `with ht hu hu` names the first condition `ht`, and the second one
`hu` in both of its cases. Placeholders: `(A : Prop) [Decidable A] (P : ℕ → Prop) (m n : ℕ)`.

| Before | After |
|---|---|
| `⊢ P (if A then m else n)` | `h : A ⊢ P m`, `h : ¬A ⊢ P n` |

**R19 · `have h₁ := Nat.find_spec h`** changes the **context**: the number `Nat.find h` has the property.
Placeholders: `(Q : ℕ → Prop) [DecidablePred Q] (h : ∃ n, Q n)`.

| Before | After |
|---|---|
| `h : ∃ n, Q n ⊢ G` | `h₁ : Q (Nat.find h) ⊢ G` |

**R20 · `obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp h`** changes the **context**: a position that holds
an event is inside the list. The lemma is `l[n]? = some a ↔ ∃ (h : n < l.length), l[n] = a`; `.mp` is its
left-to-right direction, and `-` throws the second part away. Placeholders:
`{α : Type} (l : List α) (n : ℕ) (a : α)`.

| Before | After |
|---|---|
| `h : l[n]? = some a ⊢ G` | `hlt : n < l.length ⊢ G` |

**R21 · `apply (Fintype.equivFin α).injective`, then `apply Fin.ext`** changes the **goal**: from an equation
in `α` to one between natural numbers. `Fintype.equivFin α` matches the elements of a finite type with
`Fin n`, the numbers below `n`; the first step uses that different elements get different numbers. The second
passes from `Fin n` to `ℕ`. Placeholders: `{α : Type} [Fintype α] (x y : α)`.

| Before | After the first `apply` | After `apply Fin.ext` |
|---|---|---|
| `⊢ x = y` | `⊢ (Fintype.equivFin α) x = (Fintype.equivFin α) y` | `⊢ ↑((Fintype.equivFin α) x) = ↑((Fintype.equivFin α) y)` |

**R22 · `rw [dif_pos ha]`** changes the **goal**: with a proof of the condition, the `if` becomes its first
branch. (`dif_neg` takes a proof of `¬A` and gives the second branch.) If the condition is an `∃`, build its
proof on the spot, for example `dif_pos ⟨n, hn⟩`. Placeholders:
`(A : Prop) [Decidable A] (u : A → ℕ) (v : ℕ) (P : ℕ → Prop) (ha : A)`.

| Before | After |
|---|---|
| `ha : A ⊢ P (if h : A then u h else v)` | `ha : A ⊢ P (u ha)` |

**R23 · `exact Nat.find_min' h hn`** **closes** the goal: `Nat.find h` is the least number with the property.
You may write `_` for `h`. Placeholders: `(Q : ℕ → Prop) [DecidablePred Q] (h : ∃ n, Q n) (n : ℕ)`.

| Goal | Closed by |
|---|---|
| `h : ∃ n, Q n, hn : Q n ⊢ Nat.find h ≤ n` | `exact Nat.find_min' h hn` |

**W2 · the least number with a property, or 100 if there is none** (guide W2). All `n` with `Q n` are below
50, so the answer tells the two cases apart. After R16, R18 gives:

| Case | Goal | Finished by |
|---|---|---|
| there is one | `h : ∃ n, Q n ⊢ (Nat.find h < 50 → Q (Nat.find h)) ∧ (50 ≤ Nat.find h → ∀ (n : ℕ), ¬Q n)` | R19, R8 |
| there is none | `h : ¬∃ n, Q n ⊢ (100 < 50 → Q 100) ∧ (50 ≤ 100 → ∀ (n : ℕ), ¬Q n)` | R4, R8 |

---

## Part 4 · `strict_2pl_serializable`

Statement: a log that follows strict 2PL is conflict-serializable. The rank of milestone 3 works: along an
edge `Ti → Tj` with operations at `i < j`, `Ti` commits before `j` (milestone 2), and `Tj` cannot have
committed by `j`, because it still runs an operation there.

**R24 · `rintro x y ⟨i, j, hij, ⟨hi, -⟩, rfl, rfl⟩`** changes the **goal and the context**: it introduces the
variables and takes the premise apart in the same step, through the defined name. Nested `⟨…⟩` opens a nested
`∧`. `-` throws a part away. `rfl` uses an equation up, here `r i = x`: the variable `x` disappears and the
goal speaks of `r i`. Placeholders: `(r : ℕ → ℕ) (P : ℕ → ℕ → Prop)`, and `Before r x y` stands for
`∃ i j, i < j ∧ (0 < i ∧ 0 < j) ∧ r i = x ∧ r j = y`.

| Before | After |
|---|---|
| `⊢ ∀ (x y : ℕ), Before r x y → P x y` | `i j : ℕ, hij : i < j, hi : 0 < i ⊢ P (r i) (r j)` |

**R25 · `apply hr x j hj`** changes the **goal**: `hr` proves the goal once its last premise is known, and that
premise becomes the new goal. Placeholders: `{α : Type} (Q : α → ℕ → Prop) (r : α → ℕ) (m : ℕ) (x : α) (j : ℕ)`.

| Before | After |
|---|---|
| `hr : ∀ (x : α), ∀ j < m, (∀ (c : ℕ), Q x c → j < c) → j < r x, hj : j < m ⊢ j < r x` | `⊢ ∀ (c : ℕ), Q x c → j < c` |

---

## Part 5 · `strict_2pl_cascadeless`

Statement: if `a` writes an item and an operation `b` of another transaction reads it later, then the writer
commits in between. This is a special case of milestone 2, which holds for any two operations on the item,
so nothing new is needed: `intro` through the name `Cascadeless` (R17), then `exact`.

---

## Traps

- The two spec theorems end in a bare `:=`, not in `:= by`. Replace `sorry` with `by` and indented tactics;
  tactics alone give errors like "Unknown identifier `obtain`" and "unexpected token ':='; expected command".
- `Invalid ⟨...⟩ notation: The expected type False has no constructors`: you built `Holds …` while the goal
  was still `False`. First apply the rule `lock_free` (R5).
- `h.lock_free p t t' x` is about the *new* owner `t` and any *other* `t'`. It wants a proof of `t' ≠ t`. If
  yours is `t ≠ t'`, Lean reports "Application type mismatch"; use `hne.symm`.
- With `hq : s[q]? = …` and `hp : s[p]? = …`, `rw [hp] at hq` says "Did not find an occurrence of the
  pattern" until `p` and `q` are the same variable (R9).
- `Holds s b.txn b.item j` and `Holds s b.txn a.item j` are different text. Rewrite with the equation of the
  items before you use milestone 1.
- Without `classical`, `Nat.find` and `if ht : ∃ c, …` give "failed to synthesize instance of type class
  `DecidablePred …`" and "`Decidable …`" (R16).
- `split_ifs` says "no if-then-else conditions to split", and `rw [dif_pos …]` finds no pattern, while the
  term is still `(fun t => if …) t`. Run `dsimp only` first (R17).
- `rw [dif_pos hc]` with `hc : s[c]? = …` fails: the condition is `∃ c, …`, so its proof is `⟨c, hc⟩`.
- Do not give the transactions without a commit small numbers. They still run, so everything they conflict with
  from before has committed; they must come last.
- `∃ rank, …` in milestone 3 hides how the rank is defined. After `obtain`, you know only the three facts, and
  they are enough.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a definition with body `∃ p ≤ i, _ ∧ _` → its parts | `obtain ⟨p, hpi, hp, hnc⟩ := h` | R1 |
| compare two positions | `rcases lt_trichotomy p q with h \| h \| h` | R2 |
| assume the opposite of the goal | `by_contra hno` | R3 |
| `¬∃` → `∀` | `push Not at hno` | R4 |
| goal `False`, and a rule that ends in `¬ B` | `apply h.rule args` | R5 |
| build a definition with body `∃ p ≤ i, _ ∧ _` | `refine ⟨p, by omega, hp, ?_⟩` | R6 |
| `c ≤ i` or `i < c`? | `rcases le_or_gt c i with h \| h` | R7 |
| linear arithmetic, or impossible numbers | `omega` | R8 |
| `h : p = q` → one variable | `subst h` | R9 |
| two events at one position | `rw [hp] at hq`, `simp at hq` | R10 |
| a fact and its negation | `exact absurd h hn` | R11 |
| the context is contradictory | `exfalso` | R12 |
| use a rule of a structure | `have e := h.rule args` | R13 |
| `c ≤ j` → `c < j` | `lt_of_le_of_ne h ?_` | R14 |
| prove `c ≠ j` | `rintro rfl` | R15 |
| define a function by cases, with the least such number | `classical`, `if h : ∃ n, _ then Nat.find h else _` | R16 |
| prove `Function.Injective r` | `intro x y hxy`, `dsimp only at hxy` | R17 |
| split an `if` | `split_ifs with h`, `split_ifs at hxy with …` | R18 |
| `Nat.find h` has the property / is the least | `Nat.find_spec h` / `Nat.find_min' h hn` | R19, R23 |
| `l[n]? = some a` → `n < l.length` | `(List.getElem?_eq_some_iff.mp h).1` or R20's `obtain` | R20 |
| different elements have different numbers | `(Fintype.equivFin α).injective`, `Fin.ext` | R21 |
| the condition of the `if` holds | `rw [dif_pos ha]` | R22 |
| introduce and take apart in one step | `rintro x y ⟨i, j, hij, ⟨hi, -⟩, rfl, rfl⟩` | R24 |
| use a fact whose last premise is missing | `apply hr x j hj` | R25 |
| see the state | infoview | |
