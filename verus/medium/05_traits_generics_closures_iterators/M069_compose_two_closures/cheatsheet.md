# M069 · Compose a fee and a tax closure: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (**R1** is
**r1_offset** with its caller **r1_use**). Toggle its step, save, and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u32`/`u64`,
`Vec`, `v@` and `push`, `proof fn`; and E091: a closure literal
`|x: u64| -> (y: u64) requires … ensures … { … }`, `f.requires((x,))` ("f may be called on x"),
`f.ensures((x,), r)` ("r is a result f may return on x"). **New here:** a fn that returns a
closure (`impl Fn`), a `move` closure that calls closures it captured, a requirement on every
result of a closure (a `forall` over results), an `exists` naming an intermediate result, and loop
invariants that carry what is known about a closure parameter.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M069` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing at an `ensures` about `h.ensures` of a fn returning `impl Fn` | the returned closure's own `ensures` does not give that clause | write the closure's `ensures` (R1, R4) |
| Call to non-static function fails to satisfy `callee.requires(args)` (under a direct call `f(x)`) | `f.requires((x,))` is not known at this call; the tree shows `ClosureReq(…)` | inside a closure: its `requires` (R2, R3); inside a loop: an invariant (R5) |
| precondition not satisfied, at `run(&f, a)` in the guide | the same failure, reported through the guide's `run` | the same fixes |
| precondition not satisfied at `apply_all(&h, prices)`, pointing at its `requires` about `h.requires` | some price is not one compose promised `h` accepts: usually a result of the first closure that the second does not accept | widen the second closure's `requires` (R3) |
| postcondition not satisfied on `forall … h.ensures((xs[i],), out[i])`, after a loop | the loop kept nothing about the entries it pushed; the tree shows `ClosureEns(…) ✘` | an invariant over the entries so far, with `h.ensures` (R6) |
| error[E0310]: the parameter type `F` may not live long enough | a returned closure borrows the fn's arguments | write `move` before the closure |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `h.requires((a,))` is `ClosureReq(h, (a))` and `f.ensures((a,), b)` is
`ClosureEns(f, (a), b)`. `old(f)` and `old(k)` are the arguments as passed, `w.view().index(k)` is
`w[k]`, and `clip(u32, k)` is `k as u32`. A failed `h.ensures`
clause also lists `ClosureReq(h, (a))` with a `✘`: read the line after it, the formula itself.

---

## Part 1 · `compose`

Statement: `compose(f, g)` returns `h`, a closure that runs `f`, then `g` on `f`'s result. Its two
`ensures` say: `h` may be called on `x` when `f` may be and `g` may be called on every result of
`f` on `x`; and every result `z` of `h` on `x` comes from `g` on some result `y` of `f` on `x`.
Write the closure.

### Returning a closure

**R1 · `-> (h: impl Fn(u32) -> u32)`** changes the **context** of the callers: `impl Fn` hides the
closure's type, so a caller knows `h.requires` and `h.ensures` only through the fn's `ensures`, not
through the closure's own contract. Inside the fn, the returned closure literal's `requires` and
`ensures` are what prove those `ensures`. Without the closure's `ensures`, nothing is known about
its result. `move` moves the captured values into the closure (a `u16` such as `k` is copied; closures such as
`f` and `g` in `compose` are moved, so the fn gives them up), and the closure, which owns them, can
outlive the fn.
Placeholders: `r1_offset(k: u16)` returns a closure adding `k`, callable on `a <= 1000` (the closure
itself accepts `a <= 2000`); `r1_use` calls it on 5.

| Experiment | Verifier |
|---|---|
| off R1 `ensures b == a + k,` | ✗ postcondition `forall\|a: u32, b: u32\| #[trigger] h.ensures((a,), b) ==> b == a + k` · ✘ `b == a + old(k)` |
| probe `assert(h.requires((1500u32,)));` | ✗ unknown |
| probe `assert(forall\|b: u32\| h.ensures((5u32,), b) ==> b == 12);` | ✓ known |

The first probe is true of the closure (`1500 <= 2000`), but `r1_use` sees only
`r1_offset`'s `ensures`, which promise `a <= 1000`. The second probe is the shape of a fact about
results: `forall|b| h.ensures((5,), b) ==> …`, never `h.ensures((5,), 12)`.

### A closure that calls a captured closure

**R2 · `requires f.requires((a,))` on a closure that calls a captured `f`** changes the **goal
list** of the closure's body: the call needs `f.requires((a,))`. The enclosing fn has no `requires`
about `f`, so nothing outside the closure gives it: the closure asks for it in its own `requires`.
That clause *is* `h.requires((a,))`, so the fn can promise `h.requires` exactly where `f.requires`
holds. Placeholders: `r2_clamp(f)` returns a closure that caps `f`'s result at 1000.

| Experiment | Verifier |
|---|---|
| off R2 `requires f.requires((a,)),` | ✗ precondition `let b = run(&f, a);` |

**R3 · `forall|b: u32| f.ensures((a,), b) ==> f.requires((b,))`** changes the **goal list**: it is
what makes a second call on the first call's result possible. After `let b = f(a);` the only fact
about `b` is `f.ensures((a,), b)`, so "the next closure accepts `b`" must hold for *every* result
`f` may return on `a`: a `forall` over results. Placeholders: `r3_twice(f, a)` calls `f` on `a`,
then on the result.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|b: u32\| f.ensures((a,), b) ==> f.requires((b,)),` | ✗ precondition `run(f, b)` |
| probe `assert(f.requires((b,)));` | ✓ known |

The probe sits after the first call: the `forall`, instantiated at the `b` just returned, gives it.

### An intermediate result in the ensures

**R4 · `exists|b: u32| f.ensures((a,), b) && …`** changes the **context** where it is known: the
verifier names the witness by itself (no `choose`), and every fact about `f`'s results applies to
it. Here "`c` came from `a` through some `b`" and "every result of `f` is twice its argument" give
`c == 4 * a`. As a **goal** (the `ensures` of `r3_twice`, or of a closure), the `exists` is proved
by itself when the witness is a variable already in the context, the `b` of `let b = f(a);`.
Placeholders: `r4_through(f, a, c)`, a `proof fn`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|x: u32, y: u32\| #[trigger] f.ensures((x,), y) ==> y == 2 * x,` | ✗ postcondition `c == 4 * a` |

`f.ensures` is a relation: without the fact about every result of `f`, the witness `b` is
anything `f` may return, and `c` is unknown.

### Worked combination

**W1 · R1 + R2 + R3 + R4:** `w1_then_add(f, k)` returns a closure that runs `f`, then adds `k`. Its
`requires` lets it call `f` (R2) and keeps every result of `f` plus `k` in range, a `forall` over
results (R3). Its `ensures` names the intermediate result with an `exists` (R4). Those two
clauses are the fn's two `ensures` at a single `a` (R1).

| Experiment | Verifier |
|---|---|
| off W1 `f.requires((a,)),` | ✗ precondition `let b = run(&f, a);` |
| off W1 `forall\|b: u32\| f.ensures((a,), b) ==> b + k <= 0xffff_ffff,` | ✗ overflow `b + k` · ✘ `b + k < 4294967296` |
| off W1 `ensures exists\|b: u32\| f.ensures((a,), b) && c == b + k,` | ✗ postcondition `#[trigger] h.ensures((a,), c) ==> exists\|b: u32\| f.ensures((a,), b) && c == b + k` · ✘ `(exists b ClosureEns(old(f), (a), b) && c == b + old(k))` |

`compose` is the same shape with a second closure `g` in place of `+ k`: the second `requires`
clause is about `g.requires` of `f`'s result, and the `exists` about `g.ensures` of it.

## Part 2 · `apply_all`

Statement: `apply_all(h, xs)` calls `h` on each element of `xs`, in order, and returns the results:
`out[i]` is a result of `h` on `xs[i]`. `h` is any closure (`H` is a type parameter), and the
`requires` says only that `h` may be called on every element.

### What a loop keeps about a closure parameter

**R5 · `invariant forall|k: int| 0 <= k < v.len() ==> f.requires((v[k],))`** changes the **context**
inside the loop. `f` is any closure, so `f.requires` of an element is known only from the fn's
`requires`, and loop isolation forgets it in the loop unless the invariant restates it.
Placeholders: `r5_each(f, v)` calls `f` on every element of `v: &Vec<u32>` and returns the last
result.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|k: int\| 0 <= k < v.len() ==> f.requires((v[k],)),` | ✗ precondition `last = run(f, v[i]);` |

**R6 · `invariant forall|k: int| 0 <= k < i ==> f.ensures((k as u32,), w[k])`** changes the
**context** the same way, for what the closure returned. After `let b = f(a);` the only fact about
`b` is `f.ensures((a,), b)`: `f` is opaque, so no formula for `b` exists. The invariant over the
entries pushed so far is written with `f.ensures`, one per entry, and at `i == n` it is the fn's
`ensures`. Placeholders: `r6_table(f, n)` builds `w` with `w[k]` a result of `f` on the index `k`,
for `k < n`.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|k: int\| 0 <= k < i ==> f.ensures((k as u32,), #[trigger] w[k]),` | ✗ postcondition `forall\|k: int\| 0 <= k < n ==> f.ensures((k as u32,), #[trigger] w[k]),` · ✘ `ClosureEns(old(f), (clip(u32, k)), w.view().index(k))` |
| probe `assert(f.ensures((i,), b));` | ✓ known |
| probe `assert(b == i);` | ✗ unknown |

The first probe is what the call gave by itself; the second shows that nothing more is known about
`b`. In `apply_all` the entries are results on the elements `xs[k]`, not on the indices.

## Part 3 · `fee_then_tax`

Statement: prices are integer cents, each at most `1_000_000`. Return `out` with
`out[i] == (prices[i] + 50) + (prices[i] + 50) / 10`: a 50-cent fee, then 10% tax on that, rounded
down. Write closures `fee` and `tax`, then return `apply_all(&compose(fee, tax), prices)`.

### Worked combination

**W2 · R1 + R3 + R4 at a call site:** a table of `2 * a + 7` for `a < n`. `dbl` is a closure literal
with a contract, `h = w1_then_add(dbl, 7)`, and `r6_table(&h, n)` does the loop. At the call the
verifier proves `r6_table`'s `requires` by itself from `w1_then_add`'s first `ensures` and `dbl`'s
contract: `dbl` accepts every `a < n`, and every result of `dbl` plus 7 stays in range (R3). After
it, each `h.ensures((k,), w[k])` meets `w1_then_add`'s second `ensures`, and its `exists` is
eliminated with `dbl`'s `ensures` (R4). No loop and no assert in the client.

| Experiment | Verifier |
|---|---|
| probe `assert(forall\|a: u32, c: u32\| a <= 1000 && h.ensures((a,), c) ==> c == 2 * a + 7);` | ✓ known |
| off W2 `n <= 1000,` | ✗ precondition `r6_table(&h, n)` |
| off W2 `ensures b == 2 * a,` | ✗ precondition `r6_table(&h, n)` · ✗ postcondition `forall\|k: int\| 0 <= k < n ==> w[k] == 2 * k + 7,` |

The probe is the collapsed fact: the `exists` from `w1_then_add` is gone. Without `n <= 1000`,
some index is outside what `dbl` accepts. Without `dbl`'s `ensures`, its results are unknown, so
neither "plus 7 stays in range" nor the table's formula can be proved. In `fee_then_tax` the
collapsed fact combines fee's formula with tax's, and tax's `requires` must accept every fee
result.

## Traps

- **A closure without `ensures` promises nothing** about its result (R1); one without `requires`
  must be safe on every input, so its arithmetic overflows. The closure in `compose` needs both.
- **A `requires` or `ensures` keyword left with no clause** (after deleting the only line under it)
  gives "type annotations needed", not a verification error.
- **`move` is required** on the closure that `compose` returns. Without it, rustc stops with E0310,
  "the parameter type `F` may not live long enough" (and E0597 on `f`, `g`).
- **The second closure must accept every result of the first** (R3). With tax requiring
  `x <= 1_000_000`, a fee result can be `1_000_050`, and `apply_all(&h, prices)` gives
  "precondition not satisfied".
- **Facts about a closure parameter are forgotten in the loop** (R5, R6), like any `requires`.
  Restate `h.requires` on the elements, and keep the entries so far with `h.ensures`: an opaque
  closure has no formula for its result.
- **A direct call reports its missing requirement differently.** `f(x)` without `f.requires((x,))`
  gives "Call to non-static function fails to satisfy `callee.requires(args)`", not "precondition
  not satisfied".
- **No `choose` and no ghost copies are needed.** The `exists` in `compose`'s `ensures` is
  eliminated by itself after the call to `apply_all` (R4), with fee's and tax's `ensures`, which
  stay known after `fee` and `tax` were moved into `compose`.
- **A fact about results is a `forall`:** `forall|z| h.ensures((x,), z) ==> z == …`, never
  `h.ensures((x,), v)` for a value `v` you computed.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| return a closure | `fn mk(…) -> (h: impl Fn(u64) -> u64) ensures … { move \|x: u64\| -> (z: u64) requires … ensures … { … } }` | R1 |
| what a caller knows about a returned closure | only the fn's `ensures` about `h.requires((x,))` and `h.ensures((x,), z)` | R1 |
| call a captured closure inside a closure | put `f.requires((x,))` in the closure's `requires` | R2 |
| call a second closure on the first's result | `requires forall\|y: u64\| f.ensures((x,), y) ==> g.requires((y,))` | R3 |
| name an intermediate result | `ensures exists\|y: u64\| f.ensures((x,), y) && g.ensures((y,), z)`; the body's `y` is the witness | R4 |
| use such an `exists` | nothing: the witness is named by itself, facts about results apply | R4 |
| call a closure parameter `h` in a loop | restate the `requires`: `invariant forall\|k: int\| 0 <= k < xs.len() ==> h.requires((xs[k],))` | R5 |
| keep what `h` returned in a loop | `invariant forall\|k: int\| 0 <= k < i ==> h.ensures((…,), out[k])`, one `h.ensures` per entry | R6 |
| use a composed closure | `let h = compose(f, g);` then pass `&h`; the callee's `requires` and the `exists` are handled by themselves | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
