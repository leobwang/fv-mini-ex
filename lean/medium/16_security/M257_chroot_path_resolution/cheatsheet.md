# M257 · Jailed path resolution cannot escape: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033): inductive types, pattern-matching definitions, `induction`,
`exact`, `rw`, `simp`, `rfl`, `decide`. **New here:** a path resolver that must stay inside a *jail*
(a root directory the process may not leave), as Linux's `openat2(…, RESOLVE_IN_ROOT)` does, here without
symlinks. Technically: a `List.foldl` proof by induction with a **generalized accumulator** (the IH must hold
for every start stack, not just the one the definition uses), list `reverse`/`++` lemmas, `List.IsPrefix`
(`<+:`), `omega` for length arithmetic, and a concrete counterexample checked by `decide`. Core Lean only,
no Mathlib.

The objects, all frozen in the spec:

- A path is a `List Comp`. `Comp` is `name s` (a directory or file name), `dot` (`.`, stay) or `dotdot`
  (`..`, go up). The path `../etc` is `[.dotdot, .name "etc"]`.
- A directory is a `List String` read from the top: `["srv", "jail"]` is `/srv/jail`.
- The resolvers keep a **reversed stack** of names, innermost first (`/srv/jail/a` is `["a", "jail", "srv"]`),
  so going down is `s :: st` and going up is `st.tail`. The result is the final stack reversed back.
- `stepJ k st c`: one jailed step. `..` pops only while `st` is longer than `k`, the root's length.
  `jailResolve root p` folds `stepJ root.length` over `p`, starting at `root.reverse`.
- `stepN st c`: one plain step. `..` pops whenever it can (`[].tail = []`: at `/`, `..` stays at `/`).
  `normalize p` folds `stepN` over `p`, starting at `[]` (that is, `/`).
- `l₁ <+: l₂` (`List.IsPrefix`): `l₂` starts with `l₁`. For directories: `l₂` is `l₁` or lies below it.
- Names are already-split components: parsing a string such as `"../etc"` into a `List Comp` is out of
  scope. The model does not check names, so `.name ".."` and a root `[".."]` are just ordinary names
  (`jailResolve ["jail"] [.name "..", .dotdot]` is `["jail"]`). Only `Comp.dotdot` means "go up".

## How to read an entry

Each entry is one tactic or one lemma used with `rw`/`simp`. It says what changes (**goal**, **context**,
or **goal list**), lists the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
  `∅` means the goal is closed.
- `P`, `Q` are "the rest of your goal". The step changes only the part shown.
- Entries use the guide's toy objects, **not** the exercise's: an operation type `Op` (`push n`, `nop`,
  `pop`) plays the role of `Comp`; plain lists of numbers play the role of the stacks; `dbl l`
  (`(l ++ l).reverse`) plays the role of `jailResolve` and `normalize` as "a definition to unfold"; a fold
  that pushes onto an accumulator (W1) plays the role of the two resolvers.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `List.foldl f b l` | start at `b`, then apply `f acc x` for each `x` of `l`, left to right |
| `List.foldl (stepJ root.length) root.reverse p` | the jailed stack after the whole path `p` |
| `Comp.name s`, `Comp.dot`, `Comp.dotdot` | the components `s`, `.`, `..` |
| `x :: xs` | the list with head `x` and tail `xs`; on a stack, `x` is the innermost name |
| `l.reverse`, `l.tail` | `List.reverse l` (backwards), `List.tail l` (drop the head; `[].tail = []`) |
| `if st.length > k then st.tail else st` | the jailed `..`: pop only above the root |
| `l₁ <+: l₂` | `l₁` is a prefix of `l₂` |
| `List.map Comp.name root` | the root's names turned into components: `["jail"]` becomes `[Comp.name "jail"]` |
| `case nil`, `case cons` | after `induction p` or `cases st`: the empty list, and `x :: xs` |
| `case name`, `case dot`, `case dotdot` | after `cases c`: one goal per component kind |
| `ih : ∀ (st : List String), …` | an IH that holds for every start stack, from `generalizing st` (R1) |

---

## Part 1 · `jail_eq`

Statement: for every root and path, `jailResolve root p = root ++ normalize p`. Jailed resolution is plain
normalization of `p` as if the root were `/`, glued below the root. The root stays at the bottom of the stack
because a jailed `..` never pops into it.

The proof goes through two helper lemmas that you write above `jail_eq`, outside the spec (SKELETON steps 1
and 2). Induction on `p` straight from `jailResolve` gets stuck (Traps), because after one step the stack is
no longer `root.reverse`.

### Step 1: one component

**R3 · `cases c with`** changes the **goal list**: one goal per constructor, with the constructor's
arguments named in the alternative (`| push n => …`). Placeholders: `(Q : Op → Prop) (o : Op)`.

| Before | After |
|---|---|
| `o : Op ⊢ Q o` | `n : Nat ⊢ Q (Op.push n)` |
| | `⊢ Q Op.nop` |
| | `⊢ Q Op.pop` |

For `name` and `dot` both sides compute to the same list (`(s :: st) ++ R` is `s :: (st ++ R)` by the
definition of `++`), so `rfl` (TACTIC_STATES) closes them. For `dotdot`, the `if` depends on whether `st` is
empty: split it.

**R4 · `cases l with`** changes the **goal list**: the empty list, and `x :: xs` with `x`, `xs` in the
context. Placeholders: `{α : Type} (Q : List α → Prop) (l : List α)`.

| Before | After |
|---|---|
| `l : List α ⊢ Q l` | `⊢ Q []` |
| | `x : α, xs : List α ⊢ Q (x :: xs)` |

**R5 · `simp`** changes the **goal**: it computes lengths. `List.length_cons`, `List.length_append` and
`List.length_reverse` are simp lemmas, so `length` of a list built with `::`, `++` and `reverse` becomes a sum
of the pieces' lengths. Given the definitions (`simp [f, g]`), it also unfolds them and simplifies the `if`.
Placeholders: `(x : Nat) (t r : List Nat)`.

| Before | After |
|---|---|
| `⊢ P (x :: t ++ r.reverse).length` | `⊢ P (t.length + r.length + 1)` |

**R6 · `omega`** **closes** a goal of linear arithmetic over `Nat` or `Int` (`+`, `-`, `<`, `≤`, `=`,
multiplication by numerals). Anything else, such as `t.length`, counts as an unknown number. It does not
unfold definitions or compute lengths: run R5 first. Placeholders: `(a b : Nat)`.

| Before | After |
|---|---|
| `⊢ a < b + a + 1` | ∅ |

**W2** chains R4, R5 and R6 on an `if` over a length, the shape of the `dotdot` goal. For `[]` the condition
is `r.length > r.length` and `simp` settles it alone. For `x :: t`, `simp` leaves the condition as
arithmetic:

| Before | After `simp` |
|---|---|
| `⊢ (if (x :: t ++ r.reverse).length > r.length then (x :: t).length else 0) = (x :: t).length` | `⊢ r.length < t.length + r.length + 1` |

and `omega` closes that.

### Step 2: the whole fold

**R1 · `induction l generalizing b with`** changes the **goal list**: a `nil` goal and a `cons` goal. Because
of `generalizing b`, the IH holds for **every** `b`, not just the `b` in the context, and `b` is
re-introduced in each goal. Placeholders: `{α β : Type} (P : List α → β → Prop) (l : List α) (b : β)`.

| Before | After |
|---|---|
| `l : List α, b : β ⊢ P l b` | `b : β ⊢ P [] b` |
| | `ih : ∀ (b : β), P xs b, b : β ⊢ P (x :: xs) b` |

Without `generalizing b`, the IH is about the one fixed `b`:

| Before | After `induction l with` |
|---|---|
| `l : List α, b : β ⊢ P l b` | `ih : P xs b ⊢ P (x :: xs) b` |

In a fold, `b` is the start value, and one step changes it (`f b x`). So the IH must accept any start value.
In the exercise, generalize the stack `st` of your helper.

**R2 · `simp only [List.foldl]`** changes the **goal**: a fold over `x :: xs` takes one step and continues
over `xs`. On `[]` it returns the start value. Placeholders: `{α β : Type} (f : β → α → β) (b : β) (x : α)
(xs : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.foldl f b (x :: xs))` | `⊢ P (List.foldl f (f b x) xs)` |

After R2 in the `cons` case, rewrite the one step with your step-1 lemma and then use the IH: `rw [h₁, ih]`
(TACTIC_STATES, `rw`). `rw` with `ih : ∀ st, …` picks the `st` that makes the left side match.

**W1** is the same pattern on a fold that pushes onto an accumulator, with a fixed list `base` underneath:

| Before | After `simp only [List.foldl]` |
|---|---|
| `⊢ List.foldl (fun acc x => x :: acc) (s ++ base) (x :: xs) = List.foldl (fun acc x => x :: acc) s (x :: xs) ++ base` | `⊢ List.foldl (fun acc x => x :: acc) (x :: (s ++ base)) xs = List.foldl (fun acc x => x :: acc) (x :: s) xs ++ base` |

There `x :: (s ++ base)` is `(x :: s) ++ base` by computation, so `exact ih (x :: s)` closes it. In the
exercise the step is a real `if` on `..`, which is why it needs its own lemma first.

### Step 3: `jail_eq` from the fold lemma

**R7 · `have h := hall a b`** changes the **context**: it adds the fact `hall` at the arguments you give.
Use it to put your fold lemma at `st = []` into the context. Placeholders:
`(Q : Nat → List Nat → Prop) (hall : ∀ n l, Q n l)`.

| Before | After |
|---|---|
| `⊢ Q 0 []` | `h : Q 0 [] ⊢ Q 0 []` |

**R8 · `simp only [List.nil_append] at h`** changes the **context**: `[] ++ l` becomes `l` inside `h`. The
lemma is `List.nil_append : [] ++ as = as`. Placeholders: `(l : List Nat)`.

| Before | After |
|---|---|
| `h : P ([] ++ l) ⊢ P l` | `h : P l ⊢ P l` |

**R9 · `simp only [dbl]`** changes the **goal**: a defined name is replaced by its body. `rw [h]` cannot look
inside `jailResolve root p`, so unfold `jailResolve` and `normalize` before rewriting with your fact.
Placeholders: `(l : List Nat)`, `dbl` from the guide.

| Before | After |
|---|---|
| `⊢ P (dbl l)` | `⊢ P (l ++ l).reverse` |

**R10 · `rw [List.reverse_append]`** changes the **goal**. The lemma is
`List.reverse_append : (as ++ bs).reverse = bs.reverse ++ as.reverse`. Placeholders: `(as bs : List Nat)`.

| Before | After |
|---|---|
| `⊢ P (as ++ bs).reverse` | `⊢ P (bs.reverse ++ as.reverse)` |

**R11 · `rw [List.reverse_reverse]`** changes the **goal**. The lemma is
`List.reverse_reverse : as.reverse.reverse = as`. Placeholders: `(as : List Nat)`.

| Before | After |
|---|---|
| `⊢ P as.reverse.reverse` | `⊢ P as` |

---

## Part 2 · `in_jail`

Statement: `root <+: jailResolve root p`. Whatever the path, the result is the root or lies below it. With
`jail_eq` this is one rewrite and one lemma.

`in_jail` is a corollary, and on its own it is the weaker statement. A resolver whose `..` never pops
(`| .dotdot => st`) also keeps the root as a prefix, but it resolves `a/..` under `["jail"]` to
`["jail", "a"]`, not `["jail"]`. `jail_eq` rules that out; `in_jail` does not.

**R12 · `exact List.prefix_append l₁ l₂`** **closes** the goal. The lemma is
`List.prefix_append (l₁ l₂ : List α) : l₁ <+: l₁ ++ l₂`. Placeholders: `(l₁ l₂ : List Nat)`.

| Before | After |
|---|---|
| `⊢ l₁ <+: l₁ ++ l₂` | ∅ |

---

## Part 3 · `naive_escapes`

Statement: there is a root and a path for which normalizing the joined path `root.map .name ++ p` gives a
result outside the root. This is the classic *path traversal* bug (CWE-22): a server that serves files from
`/srv/www` by joining the user's path onto it and normalizing lets `../../etc/passwd` out. `jail_eq` and
`in_jail` show that clamping `..` at the root, as `stepJ` does, prevents it.

**R13 · `refine ⟨a, b, ?_⟩`** changes the **goal**: it gives both witnesses of `∃ x y, …` at once and leaves
the property to prove. Placeholders: `(Q : Nat → List Nat → Prop)`.

| Before | After |
|---|---|
| `⊢ ∃ n l, Q n l` | `⊢ Q 3 [1]` |

**R14 · `decide`** **closes** a statement about concrete values. It evaluates every definition (`map`, `++`,
your folds), and `<+:` on lists of strings and `¬` are decidable. It fails on an `∃` and on goals with
variables. Placeholders: none.

| Before | After |
|---|---|
| `⊢ ¬["usr"] <+: ["bin", "usr"]` | ∅ |

**W3** chains them: after `refine ⟨["x"], [], ?_⟩`, the goal

```lean-goal
⊢ ¬["x"] <+: ([] ++ ["x"]).tail
```

is closed by `decide`.

## Traps

- **Generalize the stack.** `induction p` without `generalizing st` gives `ih` for the one `st` in the
  context. After `simp only [List.foldl]` and the step lemma the goal starts at `stepN st c ++ root.reverse`,
  and `rw [ih]` fails with "Tactic `rewrite` failed: Did not find an occurrence of the pattern".
- **Do not induct on `jail_eq` directly.** After unfolding, its fold starts at `root.reverse`, and after one
  step at `stepJ root.length root.reverse c`. The IH is about `root.reverse` only, so `rw [ih]` fails with the
  same "Did not find an occurrence of the pattern". That is why the helper talks about `st ++ root.reverse`.
- **`root.length`, not `root.reverse.length`.** `jailResolve` uses `stepJ root.length`. A helper stated with
  `stepJ root.reverse.length` is true, but `rw [h]` in `jail_eq` fails with "Did not find an occurrence of the
  pattern": the two are equal only by a lemma (`List.length_reverse`), not as text.
- **`omega` needs the lengths computed.** On the raw `dotdot` goal, `omega` fails with "omega could not prove
  the goal: No usable constraints found": the goal is an equation of lists with an `if`. Run
  `simp [stepJ, stepN]` first (R5).
- **`in_jail` needs `rw [jail_eq]` first.** `exact List.prefix_append root (normalize p)` alone fails with
  "Type mismatch": its type is `root <+: root ++ normalize p`, and Lean does not compute `jailResolve root p`
  into that form.
- **`decide` cannot pick witnesses.** On the `∃` itself it fails with "failed to synthesize Decidable".
  Give the witnesses first (R13). A path that never climbs, such as `[.name "etc"]`, gives "Tactic `decide`
  proved that the proposition … is false".
- **Banned:** `grind` and `try?`. Once you have `induction p generalizing st` and split `c` and `st`,
  `grind [stepJ, stepN]` closes the fold lemma in every case, which skips the step lemma and the length
  arithmetic. (`try?` can find such a `grind` call.)

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one goal per component kind | `cases c with \| name s => … \| dot => … \| dotdot => …` | R3 |
| empty vs nonempty stack | `cases st with \| nil => … \| cons s st => …` | R4 |
| both sides compute to the same list | `rfl` | TACTIC_STATES |
| compute lengths and the `if` | `simp [defs…]` | R5 |
| finish the length arithmetic | `omega` | R6 |
| induction on the path, IH for every stack | `induction p generalizing st with …` | R1 |
| one fold step | `simp only [List.foldl]` | R2 |
| use the step lemma, then the IH | `rw [step lemma, ih]` | TACTIC_STATES |
| the fold lemma at one stack | `have h := lemma …` | R7 |
| drop `[] ++` | `simp only [List.nil_append] at h` | R8 |
| unfold a definition | `simp only [defs…]` | R9 |
| reverse of an append, reverse of a reverse | `rw [List.reverse_append]`, `rw [List.reverse_reverse]` | R10, R11 |
| `l₁ <+: l₁ ++ l₂` | `exact List.prefix_append …` | R12 |
| give witnesses | `refine ⟨…, …, ?_⟩` | R13 |
| check concrete lists | `decide` | R14 |
| see the state | infoview | |
