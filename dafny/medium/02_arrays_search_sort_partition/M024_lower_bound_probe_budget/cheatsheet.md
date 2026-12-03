# M024 · Lower bound within a probe budget: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, loops with invariants, classes and
`modifies`; modules with export sets (E069); binary search with a half-open window and the
insertion-point spec (M023, E081). **New here:** a class used through an export set (an
*oracle*: hidden data, a hidden counter, only contracts visible), loops that call a method which
modifies an object, `old(e)` inside loop invariants, ghost snapshots, and moving a nonlinear step
into a helper lemma.

**The model.** An *oracle* is an object that answers questions about data you cannot see, and
counts the questions. Here the data is a sorted array: `o.Contents` is its contents (a ghost
sequence, for specs only), `o.Get(i)` returns `o.Contents[i]` and adds 1 to `o.Probes()`.
`Pow2(k)` is 2^k. The budget `Pow2(p) <= 2n + 1` for `p` probes on `n` elements allows
p ≤ ⌊log₂ n⌋ + 1 (p = 0 when n = 0): exactly what halving the window costs.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M024` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a precondition for this call could not be proved (+ related location: `requires Valid()`) | before the call, nothing says the object is still valid | `invariant o.Valid()` on the loop (R2), or `requires` on the method (R1) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | the invariant that carries the fact through the loop (R2, R3) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a lemma call in the body (R5), or a stronger invariant |
| Verification out of resource (Client.LowerBound) | the verifier gave up on the whole method: too much to search through, often products of unknowns | move the arithmetic into a lemma and call it (R5) |
| value does not satisfy the subset constraints of 'nat' | an argument of type `nat` (here: of `Pow2`) might be negative | an earlier invariant saying the difference is `>= 0` (R3) |
| member 'probes' has not been imported in this scope and cannot be accessed here | the export set hides this member from your module | use the exported methods and contracts only (R1) |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | a branch tests a ghost value (`var x := o.Contents[mid];` makes `x` ghost) | read the value with `o.Get(mid)` |

---

## Part 1 · `LowerBound`

Statement: given a valid oracle `o` over a sorted sequence, return `i` with every element before
`i` below `key` and every element from `i` on at least `key`, leaving `o` valid, with the probes
spent `p = o.Probes() - old(o.Probes())` satisfying `Pow2(p) <= 2 * |o.Contents| + 1`.

### Using the oracle

**R1 · `export provides C.m … reveals C` on a class** changes the **context** of every module
that imports it. That module knows the class, its constructor, and, for each provided member,
its signature and contract; no fields and no bodies. A method's `ensures` is known after a call,
but the bodies of `Valid()` and `Count()` are not, and unexported fields (`asked` in the guide,
`probes` and `data` in the exercise) cannot even be named. So the client cannot prove
`t.Valid()` by itself: it must come from a contract, here its own `requires` (for a fresh object,
the constructor's `ensures`). Placeholders: the guide's class `Tally` with
`Valid()`, `Count()` and `Ask()`; `t: Tally`.

| Experiment | Verifier |
|---|---|
| off R1 `requires t.Valid()` | ✗ precondition `requires Valid()` |
| probe `assert t in t.Repr;` | ✗ unknown |
| probe `assert t.Valid() && t.Count() > old(t.Count());` | ✓ known |

The first probe is true (it is `Valid()`'s body) but unknown outside the module: only `Ask`'s
`ensures` is visible.

**R2 · a loop that calls a method with `modifies t`** changes the **goal list**. The loop may
change `t`, so at the start of every pass the verifier knows about `t` only what the invariants
say. `invariant t.Valid()` lets each pass meet `Ask`'s `requires`, and hands `Valid()` to the
method's `ensures` after the loop. Placeholders: `t: Tally`, `n: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant t.Valid()` | ✗ postcondition `ensures t.Valid()` · ✗ precondition `requires Valid()` |

### Counting the probes

**R3 · `old(e)` in a loop invariant** changes the **goal list**: `old(e)` is the value of `e`
when the *method* started, in every pass. So `t.Count() == old(t.Count()) + i` ties the meter to
the pass number, and `t.Count() - old(t.Count())` is "asked so far by this method". When a later
invariant passes that difference to a function taking a `nat` (`Pow2` in the exercise; in W1,
`Pow3(k)` = 3^k), an invariant `t.Count() >= old(t.Count())` must come first: invariants are
checked well-formed in order.
Placeholders: `t: Tally`, `n: nat`, the loop index `i`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant t.Count() == old(t.Count()) + i` | ✗ postcondition `ensures t.Count() == old(t.Count()) + n` |
| probe `assert t.Count() == old(t.Count()) + i + 1;` | ✓ known |

**R4 · a ghost snapshot `ghost var c := e;`** changes the **context**: `c` keeps the value `e`
has at this point, while `old(e)` always means the start of the method. It costs nothing at run
time, and code cannot read it. Use it to state "since the snapshot" facts, or to hand "before"
values (the width, the probes used) to a lemma after the state has changed. Placeholders:
`t: Tally`, two calls of `Ask`.

| Experiment | Verifier |
|---|---|
| probe `assert t.Count() == c + 1;` | ✓ known |
| probe `assert c == old(t.Count()) + 1;` | ✓ known |
| probe `assert t.Count() == old(t.Count()) + 1;` | ✗ unknown |

The last probe is false: two asks happened since the method started.

### The arithmetic of the budget

**R5 · a helper lemma for a nonlinear step** changes the **context** where it is called: its
`ensures` becomes known (its `requires` becomes a goal there). Facts about products of unknowns
(`w * Pow3(s)`) are hard for the verifier. In a big method, among loop invariants and quantifiers,
it can run out of resources on them; inside a lemma that states only the arithmetic it proves the
same facts alone, here with an empty body. Lay the lemma out as "old values + the step's effect
⟹ new values". Placeholders: the old width `w`, the new width `w2` with `3 * w2 <= w`, the asks
`s`, the size `n`; `Pow3(k)` is 3^k (as in R3).

| Experiment | Verifier |
|---|---|
| probe `assert Pow3(s + 1) == 3 * Pow3(s);` | ✓ known |
| probe `assert w2 * Pow3(s + 1) <= w * Pow3(s);` | ✓ known |

### Worked combination

**W1 · R1–R5:** narrow a window `[lo, hi)` of width `n` by thirds: each pass asks the meter once
and keeps the lower or the upper third, so `Pow3(asks) <= 3n + 1`. Invariants: `t.Valid()` (R2),
asks never go down (R3, before the two that subtract), *width × Pow3(asks) ≤ n* (the window
shrinks as fast as the asks grow) and the final bound. In the body: snapshot the width and the
asks (R4), ask, move `lo` or `hi`, then the lemma call (R5).

| Experiment | Verifier |
|---|---|
| off W1 `invariant (hi - lo) * Pow3(t.Count() - old(t.Count())) <= n` | ✗ precondition `requires 1 <= w && 0 <= w2 && 3 * w2 <= w && w * Pow3(s) <= n` |
| off W1 `invariant Pow3(t.Count() - old(t.Count())) <= 3 * n + 1` | ✗ postcondition `ensures Pow3(t.Count() - old(t.Count())) <= 3 * n + 1` |
| off W1 `R5_third(w, hi - lo, s, n);` | ✗ out of resource `method W1_thirds(t: Tally, n: nat) returns (lo: int)` |

The final bound has to be an invariant: after the loop the width is 0, and `0 * Pow3(asks) <= n`
says nothing about the asks. The exercise is W1 with halves instead of thirds, plus M023's
insertion-point invariants for the search.

## Traps

- **Without the lemma call the method runs out of resource,** not "invariant not maintained". The
  message names the method, not a line: look for products of unknowns in the invariants (R5).
- **Order the invariants.** `o.Probes() >= old(o.Probes())` must come before any invariant that
  passes `o.Probes() - old(o.Probes())` to `Pow2`; otherwise "value does not satisfy the subset
  constraints of 'nat'".
- **Carry the final bound as an invariant.** `(hi - lo) * Pow2(s) <= n` is empty when the window
  is empty; `Pow2(s) <= 2n + 1` has to travel through the loop by itself.
- **`(hi - lo + 1) * Pow2(s) <= n + 1` is not an invariant:** it fails for even widths (a window
  of 2 can leave a window of 1). On the solution it gives "Verification out of resource".
- **The ghost `o.Contents` is for specs only.** `var x := o.Contents[mid];` makes `x` ghost, and
  the branch on it is rejected before verification. Read with `o.Get(mid)`; the window's length is
  `o.Len()`.
- **A linear scan meets every search postcondition** but not the budget: "a postcondition could
  not be proved on this return path" on the `Pow2` ensures.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a provided method of a class | call it; only its `requires`/`ensures` are known | R1 |
| a valid object in a client method | `requires o.Valid()`; you cannot prove `Valid()` yourself | R1 |
| keep an object usable across a loop that modifies it | `invariant o.Valid()` | R2 |
| "spent so far by this method" | `o.Probes() - old(o.Probes())`, after `invariant o.Probes() >= old(o.Probes())` | R3 |
| remember a value at this point | `ghost var c := e;` (several: `ghost var a, b := e1, e2;`) | R4 |
| a product fact the loop cannot prove | a lemma `requires (old values) ensures (new values) {}`, called after the step | R5 |
| a budget for a shrinking window | invariants `width * Pow3(asks) <= n` and `Pow3(asks) <= 3 * n + 1` (thirds) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
