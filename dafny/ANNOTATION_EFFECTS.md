# Dafny annotations: what each one changes

Dafny has no proof-state window. The verifier works out, at every point of a method, what it may
assume (the **context**) and what it must prove (the **goals**), and reports only the goals it could
not prove. This page says how each annotation changes the context, a goal, or the goal list. Each
problem's `cheatsheet.md` repeats the entries that problem needs, with experiments in its `guide.dfy`.

## Seeing what the verifier knows

- **Probe with `assert F;`** at a point. It verifies: `F` is known there. It fails: it is not (yet).
  This is the main way to look inside a proof. Delete the probe afterwards, or keep it as a step.
- A passing `assert F;` adds `F` to the context for the lines after it. Probe one fact at a time,
  or one probe can pass only because an earlier one was assumed.
- `tools/guide_sync.py -v dafny ID` runs every experiment in a problem's guide and prints the result.
- "Could not be proved" means the verifier found no proof with what it knows. The statement may
  well be true: look for the missing fact.

## Contracts

| Annotation | Changes the | Effect |
|---|---|---|
| `requires P` | context | `P` is known at the start of the method; every caller must prove `P` |
| `ensures Q` | goal list | `Q` must hold at every `return` and at the end; callers then know `Q` |
| `modifies a` | goal list | the method may write `a`; every other existing object must stay unchanged |
| `reads a` (functions) | goal list | the function may depend only on the objects listed |
| `old(e)` | | the value of `e` when the method started (in `ensures` and in the body) |
| `fresh(b)` | | `b` was allocated during the method, so it differs from every older object |

## Statements that add facts

| Annotation | Changes the | Effect |
|---|---|---|
| `assert F;` | goal, then context | prove `F` here; afterwards `F` is known |
| `assert F by { … }` | goal | prove `F` using the block; the block's own facts stay inside it |
| a lemma call `L(x);` | context | `L`'s `requires` at `x` become a goal; its `ensures` at `x` become known |
| `forall x \| R(x) ensures Q(x) { … }` | context | prove `Q(x)` for an arbitrary `x` (the body may call a lemma at `x`), then `∀ x. R(x) ⟹ Q(x)` is known |
| `calc { e0; { hint } e1; … }` | goal | an equation becomes a chain of steps, each proved separately, with its own hint |
| `assert s == t;` on sequences | context | compares `s` and `t` element by element (extensionality); afterwards `s == t` is known, so functions of `s` can be rewritten as functions of `t` |
| `reveal f();` | context | the body of an `opaque` function `f` becomes known at this point |

## Loops

| Annotation | Changes the | Effect |
|---|---|---|
| `invariant J` | goal list | three goals replace the loop: `J` before the first pass, `J` kept by one pass (assuming `J` and the guard), and the code after the loop from `J` and the negated guard. Facts about variables the loop changes are forgotten unless they are in `J` |
| `for i := lo to hi` | context | in the body `lo <= i < hi` is known; after the loop the invariants hold at `i = hi`; `i` exists only inside |
| `decreases e` | goal list | every pass (or recursive call) must make `e` smaller and keep it bounded below. Dafny guesses it for most loops and recursions |
| a loop inside a method with `modifies a` | | the loop may write `a`; arrays allocated in the method may be written too |

## Reading the verifier output

| Dafny says | It means |
|---|---|
| a postcondition could not be proved on this return path | at that return, the context does not imply the `ensures` named in "Related location" |
| this loop invariant could not be proved on entry | the invariant is false before the first pass |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again |
| assertion might not hold | the asserted fact is not known at that point |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` |
| index out of range | an index is not known to be in bounds |
| decreases expression might not decrease | the termination measure is not shown to shrink |
| the calculation step between the previous line and this line could not be proved | one `calc` step needs a hint |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` |

## Common moves

- **Unfold a recursive function on a slice** whose definition peels off the last element:
  `assert s[..k + 1][..k] == s[..k];` lets `F(s[..k + 1])` unfold to `F(s[..k])` and `s[k]`.
- **Turn `a[..a.Length]` into `a[..]`:** `assert a[..a.Length] == a[..];`.
- **Facts that need induction** come from a lemma that calls itself on a smaller argument.
- **Writing one array cannot change another** only when the verifier knows they differ: from
  `new` (`fresh`), or `requires a != b`.
