# M068 · Fold with a caller-supplied invariant: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (**R1** is
**r1_next** with **r1_client**, **R2** is **call2** with **r2_client**), and **W1** is
**w1_evens_of_two**. Toggle its step, save, and watch the same errors appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `forall`, `proof fn`; M037: sequence extensionality (`=~=`) and the
`drop_last` step that unfolds a recursive spec fn on a prefix; E091 and M067: a closure literal
with `requires`/`ensures`, and `f.requires((x,))` / `f.ensures((x,), r)` for a one-argument
closure. **New here:** a ghost predicate parameter `Ghost(p): Ghost<spec_fn(…) -> bool>` chosen by
the caller; a two-argument closure (`g.requires((a, b))`); closure obligations quantified over
every step and value, with `#[trigger]`; restating them in a loop invariant next to the caller's
predicate; proving a quantified obligation with `assert forall … implies … by`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M068` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| Call to non-static function fails to satisfy `callee.requires(args)` (under a call `f(a, b)`) | `f.requires((a, b))` is not known at this call | inside a loop: restate the quantified `f.requires` obligation in the invariant (R4) |
| precondition not satisfied, pointing at a callee's `forall … ==> p(k + 1, c)` requires, with `✘ p(k + 1, c)` | the caller has not proved the step obligation for the closure and predicate it passes | `assert forall … implies p(k + 1, c) by { … }` before the call (R5, W1) |
| precondition not satisfied, with `✘ big(2)` (the spec closure applied) | a requires about the ghost predicate, read with your closure for `p`, is false or unknown | pass a value or a predicate for which it holds (R1) |
| assertion failed, pointing at the `implies` side of an `assert forall` | the block does not prove the conclusion for an arbitrary instance | the missing step inside the block, such as the `drop_last` assert (R5) |
| invariant not satisfied at end of loop body, on `p(x)` | one pass does not show the caller's predicate for the new value | restate the step obligation (the forall with `g.ensures`) in the invariant (R4) |
| postcondition not satisfied | what the verifier knows at the end does not imply that clause | an invariant, a closure `ensures` (R2), or the final `=~=` (W1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

---

## Part 1 · `fold`

Statement: `fold(v, init, f, Ghost(inv))` runs `acc = f(acc, v[i])` from `acc = init` over the
elements of `v` and returns the last `acc`. `inv: spec_fn(int, u64) -> bool` is chosen by the
caller and reads "`acc` is right after the first `i` elements". The caller proves `inv(0, init)`;
that for every `i` with `0 <= i < v.len()`, `f` may be called on `(acc, v[i])` whenever
`inv(i, acc)`; and that for every such `i`, every result `f` may return there, any `nx` with
`f.ensures((acc, v[i]), nx)`, satisfies `inv(i + 1, nx)`. Both foralls carry the guard
`0 <= i < v.len()`, so `v[i]` is in range. `fold` promises `inv(v.len(), r)`.

### The caller's predicate

**R1 · `Ghost(p): Ghost<spec_fn(int) -> bool>`** changes the **context** on both sides. Inside the
function `p` is an unknown predicate: the only facts about it are those in its `requires`, and no
property of the values themselves (`x > 3`) follows. At a call, the caller passes a spec closure,
`let ghost big = |z: int| z > 2;` and `Ghost(big)`: the callee's `requires` and `ensures` are read
with `p := big`, and `big(e)` unfolds to `e > 2` by itself. Placeholders: `r1_next(x, p)` requires
`x < 100` and `p(x)`, returns `x + 1` as its result `y`, and promises only `p(y - 1)`; the client
passes `big`.

| Experiment | Verifier |
|---|---|
| off R1 `p(x as int),` | ✗ postcondition `p(y - 1)` |
| probe `assert(x > 3);` | ✗ unknown |
| probe `assert(big(5));` | ✓ known |
| probe `let bad = r1_next(2, Ghost(big));` | ✗ precondition `let bad = r1_next(2, Ghost(big));` · ✘ `big(2)` |

In the exercise `inv` plays `p`: `fold` knows nothing about it, and `max_by_fold` passes its own.

### A closure on two arguments

**R2 · a closure `g: F` with `F: Fn(u32, u32) -> u32`** changes the **goal list** at a call
`g(a, b)`: the goal is `g.requires((a, b))`, a predicate on the argument *pair*, and afterwards
`g.ensures((a, b), c)` is known. A closure literal `|a: u32, b: u32| -> (c: u32) requires …
ensures … { … }` fills both in, as in E091. `call2(g, a, b)` has exactly the contract of a call
`g(a, b)`; R3, R4 and W1 call `g` through it so that a missing `g.requires` reads "precondition not
satisfied" (a direct call reports "Call to non-static function fails to satisfy
`callee.requires(args)`"). Placeholders: `add`, a closure that adds two numbers up to 10.

| Experiment | Verifier |
|---|---|
| probe `assert(g.requires((b, a)));` | ✗ unknown |
| off R2 `ensures c == a + b,` | ✗ postcondition `s == 7` |
| probe `let bad = call2(&add, 30, 4);` | ✗ precondition `let bad = call2(&add, 30, 4);` |

The first probe: `g` may be called on `(a, b)`, but nothing says it may be called on `(b, a)`.

### Obligations for every step

**R3 · quantified closure obligations** in `requires` change the **context**. With `p` indexed by
the step, "`x` is right after `k` steps":

- `forall|k: u32, a: u32| k < 2 && p(k as int, a) ==> #[trigger] g.requires((a, k))` gives the
  `requires` of a call `call2(g, x, k)` once `p(k, x)` is known: the call's goal is the trigger term;
- `forall|k: u32, a: u32, c: u32| k < 2 && p(k as int, a) && #[trigger] g.ensures((a, k), c) ==> p(k + 1, c)`
  turns the fact a call leaves behind, `g.ensures((x, k), y)`, into `p(k + 1, y)`.

The caller states each once, for every step and every value. `f.ensures` is a relation, so the
second one speaks of *every* result `c` the closure may return. Placeholders: `r3_two_steps` calls
`g` at steps 0 and 1 and promises `p(2, z)`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|k: u32, a: u32\| k < 2 && p(k as int, a) ==> #[trigger] g.requires((a, k)),` | ✗ precondition `let y = call2(g, x, 0);` · ✗ precondition `call2(g, y, 1)` |
| off R3 `forall\|k: u32, a: u32, c: u32\| k < 2 && p(k as int, a) && #[trigger] g.ensures((a, k), c) ==> p(k + 1, c),` | ✗ precondition `call2(g, y, 1)` · ✗ postcondition `p(2, z)` |
| probe `assert(p(1, y));` | ✓ known |
| probe `assert(g.requires((y, 5)));` | ✗ unknown |

Without the step obligation, `p(1, y)` is unknown after the first call, so the second call's
`requires` is unknown too. The last probe: the obligation covers steps 0 and 1 only.

### The loop

**R4 · a loop that calls the closure** changes the **goal list** as every loop does, and loop
isolation hides the `requires` inside it. The invariant therefore restates the two closure
obligations as they are, and carries the caller's predicate for the current value, `p(x)`. One
pass: the first restated forall gives the call's `requires`, the second turns its `ensures` into
`p` of the new value. After the loop, `p(x)` is the `ensures`. Placeholders: `r4_repeat` applies
`g` `n` times, with a predicate `p` on the value alone.

| Experiment | Verifier |
|---|---|
| off R4 `p(x),` | ✗ precondition `x = call2(g, x, k);` · ✗ postcondition `p(x)` |
| off R4 `forall\|a: u32, k: u32\| p(a) ==> #[trigger] g.requires((a, k)),` | ✗ precondition `x = call2(g, x, k);` |
| off R4 `forall\|a: u32, k: u32, c: u32\| p(a) && #[trigger] g.ensures((a, k), c) ==> p(c),` | ✗ invariant maintained `p(x),` |

`fold` combines R3 and R4: a loop whose predicate is indexed by the loop's position, so its
invariant names the position as well as the value.

## Part 2 · `max_by_fold`

Statement: return `maxs(v@)`, the largest element of `v` (`maxs` of an empty sequence is 0;
`maxs` peels off the last element), by one call to `fold`. You choose the closure and the
invariant.

### Proving an obligation for every instance

**R5 · `assert forall|k| A(k) implies B(k) by { … }`** changes the **context**: it proves `B(k)`
for an arbitrary `k`, with `A(k)` known inside the block, and afterwards `forall|k| A(k) ==> B(k)`
is known. A callee's quantified obligation is proved this way when each instance needs a step of
its own, here the `drop_last` step of M037 that unfolds `evens` one element. `evens(s)` is the
number of even elements of `s`, defined from `evens(s.drop_last())` plus 1 if `s.last()` is even.
Placeholders: `s: Seq<u32>`, every prefix of `s`.

| Experiment | Verifier |
|---|---|
| probe `assert(k < s.len());` | ✓ known |
| off R5 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ assertion `implies #[trigger] evens(s.subrange(0, k + 1)) <= evens(s.subrange(0, k)) + 1 by {` |

Write `implies`, not `==>`: with `==>` the left side is not known inside the block (Verus only
warns; see `ANNOTATION_EFFECTS.md`).

### Worked combination

**W1 · R1 + R2 + R3 + R5:** count the even elements of a two-element `Vec` with `r3_two_steps`.
Bind a closure `step` with `let` (it adds 1 to `a` when `s[k]` is even, R2) and the caller's
predicate with `let ghost` (`a` counts the evens of the first `k` elements, and `a <= k` against
overflow in `step`, R1). Prove `r3_two_steps`'s step obligation for them with `assert forall`,
unfolding `evens` one element inside (R5). Its other two `requires` come by themselves. After the
call, `=~=` turns the prefix of length 2 into `s@`.

| Experiment | Verifier |
|---|---|
| off W1 `assert(s@.subrange(0, k + 1).drop_last() =~= s@.subrange(0, k as int));` | ✗ assertion `implies p(k + 1, c) by {` |
| off W1 `assert(s@.subrange(0, 2) =~= s@);` | ✗ postcondition `n == evens(s@)` |

`max_by_fold` is W1 with `maxs` for `evens`, `v.len()` elements for two, and `fold` for
`r3_two_steps`. Deleting the whole `assert forall` gives "precondition not satisfied" at the call,
pointing at the step obligation.

## Traps

- **Inside `fold`, `inv` is a name and nothing more** (R1). Every fact about it comes from the
  three `requires`; do not look for a property of `acc` itself.
- **The loop does not see `requires`** (R4). Without the restated `f.requires` obligation the call
  `f(acc, v[i])` fails with "Call to non-static function fails to satisfy `callee.requires(args)`";
  without the restated step obligation the invariant on `inv` is not maintained.
- **The predicate is indexed by the position** (R3). The loop's invariant names the loop's `i`
  (as an `int`) and the current `acc`.
- **Bind the closure and the invariant with `let` before the call** (W1), so that the
  `assert forall` can name them (with the closure bound as `mx`: `mx.ensures(…)`, `inv(i, acc)`).
- **A closure with no `ensures`** says nothing about its result: the `assert forall` then fails on
  its `implies` side.
- **`maxs` does not unfold by itself** on `v@.subrange(0, i + 1)`: the `drop_last` assert goes
  inside the `assert forall` block (R5). Outside it there is no `i` to state it for.
- **`subrange(0, v.len() as int)` is not yet `v@`**: one more `=~=` after the call (W1).
- **The verifier cannot force the call to `fold`.** A plain loop in `max_by_fold` also verifies,
  and teaches nothing.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a predicate the caller chooses | parameter `Ghost(p): Ghost<spec_fn(int, u32) -> bool>` | R1 |
| pass one | `let ghost q = \|k: int, a: u32\| …;` then `f(…, Ghost(q))` | R1 |
| call a two-argument closure | `g(a, b)`: needs `g.requires((a, b))`, gives `g.ensures((a, b), c)` | R2 |
| "g may be called whenever p holds" | `forall\|k, a\| … p(k, a) ==> #[trigger] g.requires((a, k))` | R3 |
| "every result keeps p" | `forall\|k, a, c\| … p(k, a) && #[trigger] g.ensures((a, k), c) ==> p(k + 1, c)` | R3 |
| a loop that calls the closure | invariant: `p` at the current position and value, plus both obligations restated | R4 |
| prove a quantified obligation | `assert forall\|k\| A(k) implies B(k) by { … }` | R5 |
| unfold a last-element spec fn one step | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
