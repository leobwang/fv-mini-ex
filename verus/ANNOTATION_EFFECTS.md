# Verus annotations: what each one changes

Verus has no proof-state window. The verifier works out, at every point of a function, what it may
assume (the **context**) and what it must prove (the **goals**), and reports only the goals it could
not prove. This page says how each annotation changes the context, a goal, or the goal list. Each
problem's `cheatsheet.md` repeats the entries that problem needs, with experiments in its `guide.rs`.

## Seeing what the verifier knows

- **Probe with `assert(F);`** at a point. It verifies: `F` is known there. It fails: it is not (yet).
  This is the main way to look inside a proof. Delete the probe afterwards, or keep it as a step.
- A passing `assert(F);` adds `F` to the context for the lines after it. Probe one fact at a time.
- When a postcondition, an overflow check or an assertion built from a `spec fn` fails, `./check`
  (and the editor task) prints a ✔/✘ tree under `note: diagnostics via expansion`: the clause split
  into its parts, `✘` on the part not proved. In the tree `v.len()` is `spec_vec_len(v)`, `v[k]` is
  `v.view().index(k)`, and `old(v)` is `v` at the start of the function.
- `tools/guide_sync.py -v verus ID` runs every experiment in a problem's guide and prints the result.
- "Not satisfied" means the verifier found no proof with what it knows. The statement may well be
  true: look for the missing fact.

## Modes

| Kind | Runs? | Arithmetic |
|---|---|---|
| `fn` (exec) | yes, compiled | machine integers: every `+ - *` must stay in its type's range (an overflow goal) |
| `spec fn` | no, a mathematical definition | `int`/`nat`: unbounded, no overflow |
| `proof fn` | no, a lemma | `int`/`nat` |

`requires`, `ensures`, `invariant`, `assert` are spec code: `x + y` there is an `int`, never
overflowing. `x as int` and `x as u64` convert between them. A bare machine-integer variable stays
machine-typed in spec code, so a `Seq` index or `subrange` bound needs `i as int`, while `i + 1` is
already an `int`.

## Contracts

| Annotation | Changes the | Effect |
|---|---|---|
| `requires P` | context | `P` is known at the start of the function; every caller must prove `P` |
| `ensures Q` | goal list | `Q` must hold at every return; callers then know `Q` |
| `&mut v` parameter, `old(v)` | | `old(v)` is `v` at the start; `ensures` relate `v` to `old(v)` |

## Statements that add facts

| Annotation | Changes the | Effect |
|---|---|---|
| `assert(F);` | goal, then context | prove `F` here; afterwards `F` is known |
| `assert(F) by { … }` | goal | prove `F` using the block; the block's own facts stay inside it |
| `assert(F) by (nonlinear_arith) requires A, B;` | goal | prove `F` from `A, B` only, with nonlinear reasoning (`x * y`) that Verus otherwise does not do |
| `assert(F) by (bit_vector);` | goal | prove `F` about fixed-width integers as bit vectors |
| a lemma call `l(x);` (`proof fn`) | context | `l`'s `requires` at `x` become a goal; its `ensures` at `x` become known |
| `assert forall\|x\| R(x) implies Q(x) by { … }` | context | prove `Q(x)` for an arbitrary `x`, then `∀ x. R(x) ⟹ Q(x)` is known |
| `assert(s =~= t);` | context | compares two sequences (or sets, maps) element by element (extensionality); afterwards `s == t` is known |
| `broadcast use group;` | context | a group of library lemmas becomes known everywhere in the scope |
| `reveal(f);` | context | the body of an opaque `spec fn` `f` becomes known at this point |

## Loops

| Annotation | Changes the | Effect |
|---|---|---|
| `invariant J` | goal list | three goals replace the loop: `J` before the first pass, `J` kept by one pass (assuming `J` and the guard), and the code after the loop from `J` and the negated guard. Facts about variables the loop changes are forgotten unless they are in `J` |
| loop isolation | context | inside a loop the function's `requires` and earlier facts are **not** known: restate what the loop needs in `J` |
| `for i in lo..hi` | context | in the body `lo <= i < hi` is known; after the loop the invariants hold at `i = hi`; `i` exists only inside |
| `decreases e` | goal list | every pass of a `while` loop (or recursive call) must make `e` smaller and keep it `>= 0` |

## Reading the verifier output

| Verus says | It means |
|---|---|
| postcondition not satisfied | at that return, the context does not imply the `ensures` clause marked `failed this postcondition` |
| invariant not satisfied before loop | the invariant is false at the start |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again |
| possible arithmetic underflow/overflow | an exec `+ - *` (or a cast) may leave its type's range |
| assertion failed | the asserted fact is not known at that point |
| precondition not satisfied | the caller does not know the callee's `requires` (for `v[i]`: `i < v.len()`) |
| decreases not satisfied | the termination measure is not shown to shrink |
| Resource limit (rlimit) exceeded | the solver gave up: split the proof with `assert`s, or hide a definition |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error; only the `verification results::` line counts |

## Common moves

- **Unfold a recursive spec fn on a prefix** whose definition peels off the last element (`drop_last`):
  `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`.
- **Turn `v@.subrange(0, v.len() as int)` into `v@`:** `assert(v@.subrange(0, v.len() as int) =~= v@);`.
- **A running total cannot overflow:** keep a linear bound such as `acc <= i * K` in the invariant
  (a variable times a literal needs no `nonlinear_arith`).
- **Add a `u32` to a `u64`:** widen first, `acc + v[i] as u64`.
- **Facts that need induction** come from a `proof fn` that calls itself on a smaller argument.
