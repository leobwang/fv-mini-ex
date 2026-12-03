# M252 · Bell-LaPadula: no read up, no write down: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): inductive types, pattern-matching definitions, `induction`,
`cases`, `exact`, `rw`, `simp`, `constructor`. M250 is useful but not needed: `intro` through a definition,
`by_cases` with `if_pos`/`if_neg`. **New here:** the *Bell-LaPadula* (BLP) model of mandatory access control,
stated as a state machine with an inductive invariant. Technically: induction on a *derivation* (a proof of
an inductive predicate `Reach clr cls b`) rather than on data, case analysis on the request, membership in
`x :: l` and in `List.filter`, matching an equation between tuples with `cases`, and `le_trans` in a partial
order. The only import is `Mathlib.Order.Basic`, for `PartialOrder` (core Lean has none).

The objects, all frozen in the spec:

- `L` is the type of security levels with a *partial order* `≤` (`[PartialOrder L]`): `a ≤ b` reads "`a` is at
  most as secret as `b`". Two levels may be incomparable (different compartments). `[DecidableLE L]` says the
  reference monitor can compute whether `a ≤ b`, so `step` can use `if`.
- `S` subjects (users, processes) with *clearance* `clr : S → L`; `O` objects (files) with *classification*
  `cls : O → L`. `[DecidableEq S] [DecidableEq O]` let `release` compare triples.
- `Mode` is `read` or `write`. A state `b : List (S × O × Mode)` lists the open accesses: `(s, o, m) ∈ b` means
  subject `s` currently holds access `m` to object `o`.
- `granted clr cls s o m`: read is granted when `cls o ≤ clr s` (no read up), write when `clr s ≤ cls o` (no
  write down). `grantedDecidable` lets `if` test it.
- `step clr cls op b` runs one request `op : Op S O`: `get s o m` adds `(s, o, m)` if granted and otherwise leaves
  `b` alone; `release s o m` removes every copy of `(s, o, m)` with `List.filter`.
- `Reach clr cls b`: `b` is reachable. Rule `init`: `[]` is reachable. Rule `next op b`: if `b` is reachable, so
  is `step clr cls op b`.
- `SimpleSecurity clr cls b`: every open read is down or across, `∀ s o, (s, o, Mode.read) ∈ b → cls o ≤ clr s`.
  `StarProperty clr cls b` (the *-property): every open write is up or across,
  `∀ s o, (s, o, Mode.write) ∈ b → clr s ≤ cls o`.

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed.
- `P`, `Q` and `G` are "the rest of your goal". The step changes only the part shown.
- Entries use the guide's toy objects, **not** the exercise's. They play these roles:

  | Guide (toy) | Exercise |
  |---|---|
  | `Act` (`push n`, `purge n`) | `Op S O` (`get s o m`, `release s o m`) |
  | `Act.run cap a l` (push only if `n ≤ cap`) | `step clr cls op b` (get only if `granted`) |
  | `Built cap l` (rules `empty`, `act`) | `Reach clr cls b` (rules `init`, `next`) |
  | `AllBelow cap l` | `SimpleSecurity clr cls b`, `StarProperty clr cls b` |
  | `Dir` (`up`, `down`) and `allowed a b d` | `Mode` (`read`, `write`) and `granted clr cls s o m` |

- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `b✝ : List (S × O × Mode)` | the theorem's own `b`, shadowed after `induction hb` by the `b` of rule `next`. Ignore it |
| `ih : SimpleSecurity clr cls b ∧ StarProperty clr cls b` | the induction hypothesis: the invariant for the state `b` BEFORE the step (R1) |
| `step clr cls (Op.get s o m) b` | the state after the request `get s o m`; `simp only [step, …]` computes it (R6, R12, R13) |
| `SimpleSecurity clr cls ((s, o, m) :: b)` | the new state after a granted `get`: the triple put in front of `b` |
| `(s', o', Mode.read) ∈ b` | `s'` holds a read access to `o'` in state `b` |
| `(s', o', Mode.read) = (s, o, m) ∨ (s', o', Mode.read) ∈ b` | membership in a cons, opened by R7: the new triple, or an old one |
| `hg : granted clr cls s o Mode.read` | after `cases h` fixed `m` to `read`; it computes to `cls o ≤ clr s` (R10) |
| `List.filter (fun t => decide (t ≠ (s, o, m))) b` | `b` without the triple `(s, o, m)`. `decide p` is the `Bool` that is `true` iff `p` holds |
| `decide ((s', o', Mode.read) ≠ (s, o, m)) = true` | "this triple is not the released one", the second half after R14; you never need it |
| `case init`, `case next` | the goals for the two rules of `Reach` after `induction hb` |
| `case get`, `case release` | the goals for the two requests after `cases op` |
| `case pos`, `case neg` | after `by_cases hg : …`: the goal with `hg`, and with `hg : ¬…` |
| `case left`, `case right` | the two halves after `constructor` on `… ∧ …` |
| `inst✝³ : PartialOrder L` | an instance argument: the order on `L` that `≤` refers to. You never name it |
| `inst✝² : DecidableLE L`, `inst✝¹ : DecidableEq S`, `inst✝ : DecidableEq O` | the other instance arguments from the `variable` line. The superscript only numbers them (the last one is plain `inst✝`), so match on the type, not the name |

---

## Part 1 · `reach_secure`

Statement: if `hb : Reach clr cls b`, then `SimpleSecurity clr cls b ∧ StarProperty clr cls b`. Every state
the reference monitor can reach from "no accesses" has no open read-up and no open write-down. This is the
BLP *basic security theorem* for this rule set: an inductive invariant, checked once per request.

### Induction on the derivation

**R1 · `induction h with`** on `h : Built cap l` changes the **goal list**: one goal per rule of the inductive
predicate. A rule with a premise (`act a l h` needs `Built cap l`) gets an induction hypothesis about the
list BEFORE the step. Placeholders: `(cap : Nat) (Q : List Nat → Prop) (l : List Nat)`.

| Before | After |
|---|---|
| `h : Built cap l ⊢ Q l` | `⊢ Q []` |
| | `ih : Q l ⊢ Q (Act.run cap a l)` |

In the exercise, `induction hb with | init => … | next op b hb ih => …` gives `ih` for `b` and the goal for
`step clr cls op b`. Inducting on the list `b` instead does not work (Traps).

### The `init` case

Split the `∧` with `constructor` (TACTIC_STATES), then open each property.

**R2 · `intro n hn`** on `AllBelow cap l` changes the **goal and the context**: `intro` looks through the name
`AllBelow` to its `∀ n, n ∈ l → …`. The same works on `SimpleSecurity` and `StarProperty`. Placeholders:
`(cap : Nat) (l : List Nat)`.

| Before | After |
|---|---|
| `⊢ AllBelow cap l` | `hn : n ∈ l ⊢ n ≤ cap` |

**R3 · `cases h`** on `h : n ∈ []` closes the **goal**: no rule of `∈` builds a member of the empty list, so
there is no case left. Placeholders: `(n : Nat) (G : Prop)`.

| Before | After |
|---|---|
| `h : n ∈ [] ⊢ G` | ∅ |

### The `next` case: which request?

**R4 · `cases a with`** on `a : Act` changes the **goal list**: one goal per constructor. `Act` is not recursive,
so `cases` suffices and there is no IH. Placeholders: `(Q : Act → Prop) (a : Act)`. In the exercise:
`cases op with | get s o m => … | release s o m => …`.

| Before | After |
|---|---|
| `⊢ Q a` | `⊢ Q (Act.push n)` |
| | `⊢ Q (Act.purge n)` |

**R5 · `by_cases hg : p`** changes the **goal list**: the same goal twice, once with `hg : p` (`case pos`) and
once with `hg : ¬p` (`case neg`). Placeholders: `(n cap : Nat) (G : Prop)`. In the exercise `p` is
`granted clr cls s o m`.

| Before | After |
|---|---|
| `⊢ G` | `hg : n ≤ cap ⊢ G` |
| | `hg : ¬n ≤ cap ⊢ G` |

### A granted `get`

**R6 · `simp only [Act.run, if_pos hg]`** changes the **goal**: `Act.run` on the constructor `push n` computes
to its `if`, and `if_pos hg` (`hg : c` gives `(if c then t else e) = t`) takes the `then` branch.
Placeholders: `(cap n : Nat) (l : List Nat) (P : List Nat → Prop)`.

| Before | After |
|---|---|
| `hg : n ≤ cap ⊢ P (Act.run cap (Act.push n) l)` | `⊢ P (n :: l)` |

Then `constructor` and R2 for each half. Pick fresh names (`intro s' o' h`) so the request's `s o` stay readable.

**R7 · `rw [List.mem_cons] at h`** changes the **context**. The lemma is
`List.mem_cons : a ∈ x :: l ↔ a = x ∨ a ∈ l`. Placeholders: `{α : Type} (a x : α) (l : List α)`.

| Before | After |
|---|---|
| `h : a ∈ x :: l ⊢ Q` | `h : a = x ∨ a ∈ l ⊢ Q` |

**R8 · `rcases h with h | h`** changes the **goal list**: one goal per side of the `∨`, each with its side named
`h`. Placeholders: `(A B G : Prop)`.

| Before | After |
|---|---|
| `h : A ∨ B ⊢ G` | `h : A ⊢ G` |
| | `h : B ⊢ G` |

**R9 · `cases h`** on an equation between tuples changes the **context**: the components are matched one by
one, and each variable is replaced by its partner everywhere. `h : (a', b', Dir.up) = (a, b, d)` gives
`a' = a`, `b' = b` and `d = Dir.up`, so `hp : P a b d` becomes `hp : P a b Dir.up`. `subst h` does not work
here (Traps). Placeholders: `{α β : Type} (a a' : α) (b b' : β) (d : Dir) (P : α → β → Dir → Prop)`.

| Before | After |
|---|---|
| `h : (a', b', Dir.up) = (a, b, d), hp : P a b d ⊢ P a' b' Dir.up` | `hp : P a b Dir.up ⊢ P a b Dir.up` |

In the exercise the new triple's case becomes `hg : granted clr cls s o Mode.read ⊢ cls o ≤ clr s` (or the
`write` version).

**R10 · `exact hg`** closes the **goal** when `hg`'s type *computes* to the goal: `allowed a b Dir.up` is
defined by cases on the direction, and its `.up` arm is `a ≤ b`. Nothing needs unfolding first. In the
exercise, `granted clr cls s o Mode.read` computes to `cls o ≤ clr s`. Placeholders: `(a b : Nat)`.

| Before | After |
|---|---|
| `hg : allowed a b Dir.up ⊢ a ≤ b` | ∅ |

**R11 · `exact ih.1 k h.1`** closes the **goal**. `ih.1` is the left half of `ih : A ∧ B` and `ih.2` the right
half; a `∀ n, F n → G n` takes the point and then the membership proof. In the exercise, the left half of `ih`
answers `SimpleSecurity`, the right half `StarProperty`. Placeholders: `(F G : Nat → Prop) (Q R : Prop) (k : Nat)`.

| Before | After |
|---|---|
| `ih : (∀ (n : ℕ), F n → G n) ∧ Q, h : F k ∧ R ⊢ G k` | ∅ |

### A denied `get`

**R12 · `simp only [Act.run, if_neg hg]`** changes the **goal**: with `hg : ¬c`, `if_neg hg` takes the `else`
branch, so the state is unchanged and `exact ih` finishes. Placeholders as in R6.

| Before | After |
|---|---|
| `hg : ¬n ≤ cap ⊢ P (Act.run cap (Act.push n) l)` | `⊢ P l` |

### A `release`

**R13 · `simp only [Act.run]`** changes the **goal**: `Act.run` applied to the constructor `purge n` is replaced
by that arm of its definition. (TACTIC_STATES lists only `simp [d₁, l₁]`; this is the same move with
`simp only`, which uses nothing but the names given.) Placeholders: `(cap n : Nat) (l : List Nat)`.

| Before | After |
|---|---|
| `⊢ P (Act.run cap (Act.purge n) l)` | `⊢ P (List.filter (fun k => decide (k ≠ n)) l)` |

**R14 · `rw [List.mem_filter] at h`** changes the **context**. The lemma is
`List.mem_filter : a ∈ l.filter p ↔ a ∈ l ∧ p a = true`. Only the first half is needed: a member of the filtered
list is a member of the old list, so R11 with `h.1` finishes. Placeholders:
`{α : Type} (p : α → Bool) (a : α) (l : List α)`.

| Before | After |
|---|---|
| `h : a ∈ List.filter p l ⊢ Q` | `h : a ∈ l ∧ p a = true ⊢ Q` |

### Worked combinations (W1–W2, on the toy objects)

W1 chains R13, R2, R14 and R11 for a `purge`; W2 chains R6, R2, R7 → R8, R9 and the IH for an allowed `push`.
The toy invariant is a single property, so there is no `constructor` and no `.1`/`.2` on the IH:

| Before | After `rw [List.mem_cons] at hk` |
|---|---|
| `hk : k ∈ n :: l ⊢ k ≤ cap` | `hk : k = n ∨ k ∈ l ⊢ k ≤ cap` |

---

## Part 2 · `no_downward_flow`

Statement: in a reachable state, if subject `s` holds a read access to `o₁` and a write access to `o₂`, then
`cls o₁ ≤ cls o₂`. Information can only flow up: a Trojan horse running as `s` cannot copy `o₁` into a
less secret `o₂`. No induction: it is `reach_secure` plus transitivity, through the subject's clearance
`cls o₁ ≤ clr s ≤ cls o₂`.

**R15 · `obtain ⟨hq, hr⟩ := thm k`** changes the **context**: a proved theorem, applied to its arguments in
order, gives a proof of its conclusion, and the pattern splits the `∧` into two hypotheses. In the exercise:
`reach_secure` with its arguments `clr cls b hb`. Placeholders: `(Q R : Nat → Prop) (thm : ∀ n, Q n ∧ R n) (k : Nat)`.

| Before | After |
|---|---|
| `⊢ G` | `hq : Q k, hr : R k ⊢ G` |

**R16 · `le_trans`** closes the **goal**. The lemma is `le_trans : a ≤ b → b ≤ c → a ≤ c`, for any
`[Preorder α]` (a `PartialOrder` is one; so are `ℕ`, `ℤ`, `ℝ`). The first argument is the link that starts at
the goal's left side. Placeholders: `{α : Type} [PartialOrder α] (a b c : α)`.

| Before | After |
|---|---|
| `hab : a ≤ b, hbc : b ≤ c ⊢ a ≤ c` | ∅ |

## Traps

- **Induct on `hb`, not on `b`.** `induction b` gives the tail's IH a premise `ih : Reach clr cls b → …`, and
  `hb : Reach clr cls (t :: b)` does not supply it: a derivation of `Reach` says how the whole list was built,
  not that its tail is reachable.
- **Split `op` before computing `step`.** `simp only [step]` on `step clr cls op b` with `op` a variable leaves
  `match op, b with | Op.get s o m, b => … | Op.release s o m, b => …`. Do `cases op` (R4) first.
- **Pick the branch of the `if`.** `simp only [step]` alone in the `get` case leaves
  `… ∈ if granted clr cls s o m then (s, o, m) :: b else b`, and `rw [List.mem_cons] at h` then fails with
  "Did not find an occurrence of the pattern". Add `if_pos hg` (R6) or `if_neg hg` (R12).
- **Open the property first.** `rw [List.mem_cons]` on the goal `SimpleSecurity clr cls ((s, o, m) :: b)` fails
  with "Did not find an occurrence of the pattern": the `∈` is hidden inside the definition. `intro s' o' h`
  (R2), then rewrite `h`.
- **`subst` does not take a triple equation.** `subst h` on `h : (s', o', Mode.read) = (s, o, m)` fails with
  "invalid equality proof, it is not of the form (x = t) or (t = x)". Use `cases h` (R9).
- **`hg` fits only after `cases h`.** Before it, `exact hg` fails with "Type mismatch": `hg` has type
  `granted clr cls s o m` but the goal is `cls o' ≤ clr s'`.
- **`List.mem_filter` gives a pair.** `exact ih.1 s' o' h` right after R14 fails with "Application type
  mismatch": `h` is `… ∈ b ∧ decide (…) = true`. Use `h.1`.
- **`le_trans` order.** `le_trans (hstar s o₂ h₂) (hss s o₁ h₁)` fails with "Application type mismatch": the
  first argument must start at `cls o₁`.
- **Banned:** `grind`, `try?`, `simp_all` and `aesop`. After `induction hb` and `cases op`,
  `grind [step, granted, SimpleSecurity, StarProperty]` closes both requests; `simp_all […]` with the same names
  closes the `release` case; with `import Mathlib` added,
  `induction hb <;> aesop (add norm [step, granted, SimpleSecurity, StarProperty])` closes the whole theorem.
  The case analysis they do is the technique this problem teaches.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one goal per `Reach` rule, IH for the state before the step | `induction hb with \| init => … \| next … ih => …` | R1 |
| split the `∧` of the two properties | `constructor` | TACTIC_STATES |
| open a property | `intro s' o' h` | R2 |
| membership in `[]` | `cases h` | R3 |
| one goal per request | `cases op with \| get … => … \| release … => …` | R4 |
| granted or not? | `by_cases hg : …` | R5 |
| compute `step` on a `get` | `simp only [step, if_pos hg]` / `simp only [step, if_neg hg]` | R6, R12 |
| compute `step` on a `release` | `simp only [step]` | R13 |
| membership in a cons | `rw [List.mem_cons] at h`, then `rcases h with h \| h` | R7, R8 |
| an equation between triples | `cases h` | R9 |
| a hypothesis whose type computes to the goal | `exact hg` | R10 |
| a half of an `∧`, fed to a `∀` | `exact ih.1 …` / `ih.2 …` | R11 |
| membership in a filter | `rw [List.mem_filter] at h`, then `h.1` | R14 |
| use a proved theorem and split its `∧` | `obtain ⟨…, …⟩ := thm …` | R15 |
| chain `a ≤ b` and `b ≤ c` | `le_trans (left link) (right link)` | R16 |
| see the state | infoview | |
