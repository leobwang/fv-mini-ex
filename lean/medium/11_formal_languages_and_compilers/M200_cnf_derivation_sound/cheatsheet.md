# M200 · Chomsky-normal-form derivations are Mathlib derivations: cheatsheet

Exercise: [`problem.lean`](problem.lean).
Lean companion: [`guide.lean`](guide.lean). Entry **Rn** here is
example **Rn** there. Put the cursor after each tactic to see the same before and after states in the
infoview. Generic tactics are in [`TACTIC_STATES.md`](../../../TACTIC_STATES.md).

**Assumed:** Lean basics (easy tier E001–E033). E130, a two-step derivation, is a useful warm-up.
**New here:** induction on an inductive predicate with two recursive arguments, a grammar in Chomsky
normal form, and Mathlib's `ContextFreeGrammar` with derivations of many steps.

## How to read an entry

Each entry is one tactic or one lemma. It says what changes (**goal**, **context**, or **goal list**), lists
the placeholders with their types, then shows the proof state before and after.

- `Γ ⊢ G` is a proof state: hypotheses `Γ`, goal `G`. A cell shows only the hypotheses that change.
- `P` is "the rest of your goal" (`P : List β → Prop`). The step changes only the part inside `P (…)`.
- `T` is the type of terminals, `N` the type of nonterminals, `(G : ContextFreeGrammar T)` any Mathlib grammar.
  Its nonterminals have the type `G.NT`. Strings are `(u v w p : List (Symbol T G.NT))`.
- Placeholders are written as Lean binders. `{α : Type}` is any type. `[DecidableEq α]` means that equality on
  `α` can be tested by a program; natural numbers, integers, `Bool` and enumerations qualify.
- Every `⊢` cell is a state Lean reaches in the companion file; `tools/guide_sync.py` checks that.

## Reading the goals

| You see | It means |
|---|---|
| `Symbol.terminal a` | the letter `a`, as one symbol of a string |
| `Symbol.nonterminal A` | the nonterminal `A`, as one symbol of a string. `.nonterminal A` when you write it |
| `List.map Symbol.terminal w` | the word `w` (a list of letters) as a string of symbols; the same as `w.map .terminal` |
| `{ input := A, output := s }` | the rule `A → s`; you can write `⟨A, s⟩` |
| `r.Rewrites u v` | rule `r`, used at one place, turns the string `u` into `v` |
| `G.Produces u v` | one step: some rule of `G` turns `u` into `v` |
| `G.Derives u v` | zero or more steps lead from `u` to `v` |
| `Relation.ReflTransGen G.Produces u v` | the same as `G.Derives u v`, printed in full in some error messages |
| `(toCFG g).rules` | the finite set of rules of the translated grammar |
| `u ++ v` | the list `u` followed by the list `v` |
| `A✝`, `w` in a case where you chose the name `A` | the theorem's own `A` and `w`, left over by `induction h`. Your new `A` hides the old one, so Lean prints the old one as `A✝`. The case does not use them: ignore both |
| `B✝`, `hB_ih✝` | names Lean made because you gave none; you cannot write them (Traps) |
| `inst✝ : DecidableEq T` | the bracket `[DecidableEq T]` from the statement; you never need to name it |

---

## Part 1 · `gen_derives`

Statement: if `Gen g A w` holds, then the translated grammar `toCFG g` derives `w.map .terminal` from the
one-symbol string `[.nonterminal A]`. The proof follows how `Gen g A w` was built. With `A` the start symbol
`g.start`, the statement says that `w` is in the language of `toCFG g`.

### Induction on a proof

**R1 · `induction h`** changes the **goal list**: it gives one goal per constructor of the predicate. Each
argument of a constructor that is itself a proof of the predicate gives one induction hypothesis. Here the
predicate is the guide's `Pairs n w` ("`w` is made of `n` doubled letters"), with the constructors
`two x : Pairs 1 [x, x]` and `join m n s t hs ht : Pairs (m + n) (s ++ t)`, where `hs : Pairs m s` and
`ht : Pairs n t`. So the second goal has two hypotheses, `ihs` and `iht`. Placeholders:
`{α : Type} (Q : ℕ → List α → Prop) (n : ℕ) (w : List α)`.

| Before | After |
|---|---|
| `h : Pairs n w ⊢ Q n w` | `x : α ⊢ Q 1 [x, x]`, `ihs : Q m s, iht : Q n t ⊢ Q (m + n) (s ++ t)` |

You choose the names after each `|`: `induction h with | two x => … | join m n s t hs ht ihs iht => …`. The
constructor's arguments come first, in their order, then the induction hypotheses.

**R2 · `rw [List.map_append]`** changes the **goal**. The lemma is `(s ++ t).map f = s.map f ++ t.map f`.
Placeholders: `{α β : Type} (f : α → β) (s t : List α)`.

| Before | After |
|---|---|
| `⊢ P (List.map f (s ++ t))` | `⊢ P (List.map f s ++ List.map f t)` |

### A derivation of one step

**R3 · `refine ContextFreeGrammar.Produces.single ?_`** changes the **goal**: to show a derivation, show one
step. Placeholders: `(G : ContextFreeGrammar T) (u v : List (Symbol T G.NT))`.

| Before | After |
|---|---|
| `⊢ G.Derives u v` | `⊢ G.Produces u v` |

**R4 · `refine ⟨r, ?_, ?_⟩`** changes the **goal list**: you name the rule `r`, and two things are left to
prove. `G.Produces u v` is defined as `∃ r ∈ G.rules, r.Rewrites u v`. Placeholders:
`(r : ContextFreeRule T G.NT) (u v : List (Symbol T G.NT))`.

| Before | After |
|---|---|
| `⊢ G.Produces u v` | `⊢ r ∈ G.rules`, `⊢ r.Rewrites u v` |

**R5 · `exact ContextFreeRule.Rewrites.input_output`** **closes** the goal when the string is the left side of
the rule and nothing else. Placeholders: `(A : N) (s : List (Symbol T N))`.

| Before | After |
|---|---|
| `⊢ { input := A, output := s }.Rewrites [Symbol.nonterminal A] s` | closed |

In the case `term` the last string is printed as `List.map Symbol.terminal [a]`. Lean computes it to
`[Symbol.terminal a]`, so R5 applies as it is.

### The rule is in the grammar

`toCFG g` builds its rules from two lists: map each list, turn it into a finite set, take the union.

**R6 · `rw [Finset.mem_union]`** changes the **goal**: membership in a union becomes an `∨`. Placeholders:
`{α : Type} [DecidableEq α] (s t : Finset α) (x : α)`.

| Before | After |
|---|---|
| `⊢ x ∈ s ∪ t` | `⊢ x ∈ s ∨ x ∈ t` |

**R7 · `rw [List.mem_toFinset]`** changes the **goal**: `l.toFinset` is the finite set of the elements of the
list `l`. Placeholders: `{α : Type} [DecidableEq α] (l : List α) (x : α)`.

| Before | After |
|---|---|
| `⊢ x ∈ l.toFinset` | `⊢ x ∈ l` |

**R8 · `rw [List.mem_map]`** changes the **goal**: `y` is in the mapped list when some element of `l` is sent to
`y`. Placeholders: `{α β : Type} (f : α → β) (l : List α) (y : β)`.

| Before | After |
|---|---|
| `⊢ y ∈ List.map f l` | `⊢ ∃ a ∈ l, f a = y` |

**R9 · `simpa using h`** **closes** the goal: it runs `simp` on the goal and on `h`, and then the two must
match. `simp` knows R6–R8 and compares two rules part by part, so you need not write R6–R8 yourself. (By
hand it is R6, then `left` or `right`, then R7, R8 and `exact ⟨q, h, rfl⟩`, where `q` is the tuple that `h`
is about, such as `(A, a)`.) The table shows what `simp` alone does to the goal. The guide's grammar has rules `X → Y`, one for each pair in a
list. Placeholders: `(l : List (N × N)) (A B : N) (h : (A, B) ∈ l)`.

| Before | After `simp` |
|---|---|
| `⊢ { input := A, output := [Symbol.nonterminal B] } ∈ (List.map (fun x => match x with \| (X, Y) => { input := X, output := [Symbol.nonterminal Y] }) l).toFinset` | `⊢ (A, B) ∈ l` |

### Longer derivations

**R10 · `refine ContextFreeGrammar.Derives.trans (v := v) ?_ ?_`** changes the **goal list**: a derivation from
`u` to `w` is cut at the string `v`. Lean cannot guess `v`. If you already have `h₁ : G.Derives u v` and
`h₂ : G.Derives v w`, then `h₁.trans h₂` proves `G.Derives u w`. Placeholders:
`(u v w : List (Symbol T G.NT))`.

| Before | After |
|---|---|
| `⊢ G.Derives u w` | `⊢ G.Derives u v`, `⊢ G.Derives v w` |

**R11 · `have h' := h.append_right p`** changes the **context**: the same steps work with a string `p` to the
**right** of both sides. The lemma is `ContextFreeGrammar.Derives.append_right`. Placeholders:
`(p v w : List (Symbol T G.NT)) (Q : Prop)`.

| Before | After |
|---|---|
| `h : G.Derives v w ⊢ Q` | `h' : G.Derives (v ++ p) (w ++ p) ⊢ Q` |

**R12 · `have h' := h.append_left p`** changes the **context**: the same, with `p` to the **left** of both
sides. The lemma is `ContextFreeGrammar.Derives.append_left`. Placeholders: as in R11.

| Before | After |
|---|---|
| `h : G.Derives v w ⊢ Q` | `h' : G.Derives (p ++ v) (p ++ w) ⊢ Q` |

**R13 · `[x] ++ [y]` and `[x, y]`** are equal by computing, so `exact` and `.trans` take one for the other. No
tactic is needed. `change` changes the **goal** if you want to see the other form. Placeholders:
`(x y : Symbol T G.NT) (w : List (Symbol T G.NT))`.

| Before | After `change G.Derives ([x] ++ [y]) w` |
|---|---|
| `⊢ G.Derives [x, y] w` | `⊢ G.Derives ([x] ++ [y]) w` |

This works for lists that are written out. It does not work for `List.map f (s ++ t)` with variables `s` and
`t`: there you need R2.

### Worked combinations (on objects that are not the exercise's)

**W1: induction with two hypotheses.** Every `Pairs n w` has `w.length = 2 * n`. In the case `join` the goal is
about `s ++ t`, while `ihs` and `iht` are about `s` and `t`. A lemma about `++` splits the goal first
(`List.length_append`), and then both hypotheses can be used:

```lean-goal
⊢ (s ++ t).length = 2 * (m + n)
⊢ s.length + t.length = 2 * (m + n)
⊢ 2 * m + 2 * n = 2 * (m + n)
```

**W2: one step.** The grammar `k` has the rules `ruleLoop : S → true S` and `ruleStop : S → false`, with
`S` written `()`. The step `S ⇒ true S` uses R3, R4 and R5:

```lean-goal
⊢ k.Derives [Symbol.nonterminal ()] [Symbol.terminal true, Symbol.nonterminal ()]
⊢ k.Produces [Symbol.nonterminal ()] [Symbol.terminal true, Symbol.nonterminal ()]
⊢ ruleLoop.Rewrites [Symbol.nonterminal ()] [Symbol.terminal true, Symbol.nonterminal ()]
```

**W3: use a derivation inside a longer string.** W2 is `loop_once`, a derivation from `S` alone. To use it on
the `S` of `true S`, add `true` on the left of both sides (R12), then chain the two with `.trans` (R10). Lean
reads `[true] ++ [S]` as `[true, S]` (R13).

---

## Traps

- **Use `induction h`, not `induction w`.** `induction w` peels off one letter, but a rule `A → B C` cuts the
  word anywhere. The hypothesis you get, `ih : Gen g A w → …`, has the same `A` and a word that `A` need not
  generate, so you cannot use it.
- **Name the cases.** After a plain `induction h` all new names end in `✝` (`B✝`, `hB_ih✝`), and you cannot write
  them. Use `induction h with | term A a h => … | bin A B C u v h hB hC ihB ihC => …`. One `A✝` then remains:
  it is the theorem's old `A`. Ignore it, and the old `w` too.
- **`⟨r, ?_, ?_⟩` on a `Derives` goal** gives "Invalid `⟨...⟩` notation: The expected type …
  has more than one constructor". `Derives` allows any number of steps. Use R3 first.
- **`ihB` does not fit yet.** `ihB` starts from `[B]`, and the string is `[B, C]`. `exact ihB` gives "Type
  mismatch". Add `C` on both sides (R11).
- **The strings must meet.** In `h₁.trans h₂` the end of `h₁` is the start of `h₂`. You may rewrite `B` first and
  then `C`, or `C` first and then `B`: both work. But what you add changes with the order. If `B` is already
  `u`, then `u` stands to the left of `C`, not `B`; adding `[.nonterminal B]` there gives "Application type
  mismatch".
- **Without R2 the chain does not fit the goal,** and the error is again "Application type mismatch". The goal
  has `List.map Symbol.terminal (u ++ v)`, the chain ends in
  `List.map Symbol.terminal u ++ List.map Symbol.terminal v`.
- **`exact h` does not prove that the rule is in the grammar.** `h` is about a pair in a list, the goal about a
  rule in a finite set ("Type mismatch"). Use `simpa using h` (R9).
- **`rw [toCFG]` fails** with "Failed to rewrite using equation theorems for `toCFG`". You do not need it:
  `toCFG` is an `abbrev`, and `simp` looks through it.
- **Write the rule out.** With `_` in place of `r` in R4, Lean cannot find the rule from R5, and you get
  "Application type mismatch".
- **Leaving out `(v := …)` in R10** gives "don't know how to synthesize implicit argument `v`".

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a proof, with names | `induction h with \| two x => … \| join m n s t hs ht ihs iht => …` | R1 |
| `map` of `s ++ t` | `rw [List.map_append]` | R2 |
| a derivation of one step | `refine ContextFreeGrammar.Produces.single ?_` | R3 |
| name the rule | `refine ⟨⟨A, s⟩, ?_, ?_⟩` | R4 |
| the rule rewrites its left side, alone | `exact ContextFreeRule.Rewrites.input_output` | R5 |
| the rule is in the grammar | `simpa using h` | R9 (R6–R8) |
| cut a derivation at `v` | `refine ContextFreeGrammar.Derives.trans (v := v) ?_ ?_` | R10 |
| chain two derivations | `exact h₁.trans h₂` | R10 |
| add `p` on the right of both strings | `h.append_right p` | R11 |
| add `p` on the left of both strings | `h.append_left p` | R12 |
| see `[x, y]` as `[x] ++ [y]` | `change G.Derives ([x] ++ [y]) w` | R13 |
| see the state | infoview | |
