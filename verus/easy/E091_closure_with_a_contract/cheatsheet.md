# E091 · Closure with a contract: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u32`/`u64`, `assert`, `forall`, and the
overflow goal on every exec `+` and `*`. **New here:** a closure literal with its own `requires`
and `ensures`, and how a function generic over `F: Fn(A) -> B` speaks about its closure argument:
`f.requires((x,))` and `f.ensures((x,), r)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E091` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (under the caller's `ensures`, "at the end of the function body" at the call) | the closure's contract says nothing that gives the caller's postcondition | an `ensures` on the closure that names its result (R1) |
| possible arithmetic underflow/overflow (inside the closure's body) | the body is checked assuming only the closure's own `requires`, which do not bound the argument enough | a `requires` on the closure (R2) |
| precondition not satisfied, with `failed precondition` under `f.requires((x,))` | at this call the argument is not known to meet the closure's `requires` (tree: `ClosureReq(…)`) | a `requires` on the calling function, or a weaker closure `requires` (R2) |
| unable to prove post-condition of closure | the closure's body does not prove its own `ensures` | fix the body or the `ensures` |
| type annotations needed (at a closure's `requires` or `ensures` keyword) | the keyword is followed by no clause, so Verus cannot type the empty list | delete the keyword too, or write a clause after it |

In the trees Verus writes a parameter `p` as `old(p)`, and a closure's requirement at an argument
as `ClosureReq(f, (x))`.

---

## Part 1 · `add_tax`

Statement: `p` is a price in integer cents, at most `1_000_000`. Return `p + p / 10`, the price
plus 10% tax rounded down, by passing a closure literal to the given `apply(f, x)`. `apply` calls
`f` once on `x`. Its contract mentions `f` only through `f.requires((x,))` ("`f` may be called on
`x`") and `f.ensures((x,), r)` ("`r` is a result `f` may return on `x`"). `(x,)` is the tuple of
arguments: one element, and the comma makes it a tuple.

### What the caller learns: the closure's `ensures`

**R1 · a closure literal's `ensures`** changes the **context** of the code that uses the closure.
For `let g = |y: T| -> (z: U) ensures Q { … };`, the fact "every result of `g` on `y` satisfies
`Q`" is known: `g.ensures((y,), z)` implies `Q`. So after `run(g, a)` (the guide's `apply`), `Q`
holds of the result at `y = a`. Verus also proves `Q` of the closure's body, like a function's
postcondition. Without `ensures`, `g.ensures` says nothing, and nothing is known about the result.
The result needs a name for `ensures` to talk about: `-> (z: U)`. Placeholders: a quantity
`a: u32` with `a <= 1000`, the closure `dbl` that doubles it.

| Experiment | Verifier |
|---|---|
| off R1 `ensures z == 2 * y,` | ✗ postcondition `b == 2 * a,` |
| probe `assert(forall\|z: u32\| dbl.ensures((a,), z) ==> z == 2 * a);` | ✓ known |

Without the `ensures`, `run` still returns a result `f` may return on `a`, but nothing says which.
The probe is the fact that R1's `ensures` puts in the context. It is a `forall` over results, not
`dbl.ensures((a,), 2 * a)`: `f.ensures` is a relation, and a spec never assumes a closure has only
one possible result.

### What the closure may assume, and what each call must show: the closure's `requires`

**R2 · a closure literal's `requires`** changes the **goal list** twice. Inside the closure's body
it is known, so `3 * y` has no overflow when `y <= 1000`. At every use it becomes a goal:
`g.requires((y,))` is exactly that clause, so `run(g, a)` must show it at `y = a`, here from the
calling function's own `requires`. Without a `requires` on the closure, `g.requires` holds for every
argument, and the body must be safe for every `y`. Placeholders: `a: u32` with `a <= 1000`, the
closure `tri` that triples it.

| Experiment | Verifier |
|---|---|
| off R2 `a <= 1000,` | ✗ precondition `run(tri, a)` |
| off R2 `requires y <= 1000,` | ✗ overflow `3 * y` · ✘ `3 * y < 4294967296` |
| probe `assert(tri.requires((a,)));` | ✓ known |
| probe `assert(tri.requires((5000u32,)));` | ✗ unknown |
| probe `let bad = run(tri, 5000);` | ✗ precondition `let bad = run(tri, 5000);` |

The first step is the caller's side: without its own bound, the call cannot show `tri.requires((a,))`
(the error also points at `run`'s `requires f.requires((a,))`). The second is the closure's side:
without its `requires`, the body is checked for every `u32` and `3 * y` may overflow. The probes
show that `tri.requires` is the clause itself: true at `a`, not true at 5000, so a call on 5000
fails at the call, not inside the closure.

### Worked combinations

**W1 · R2 + R1, in the skeleton's order:** a flat fee of 50 cents on a price `a: u32` of at most
`1_000_000` cents, with the closure literal written straight into `run`'s argument list. Its
`requires` keeps `y + 50` in range and is what the call must show (R2); its `ensures` names the
result in the words of the caller's own `ensures`, with `y` for `a` (R1).

| Experiment | Verifier |
|---|---|
| off W1 `requires y <= 1_000_000,` | ✗ overflow `y + 50` · ✘ `y + 50 < 4294967296` |
| off W1 `ensures z == y + 50,` | ✗ postcondition `b == a + 50,` |

The exercise is the same shape on `u64` and `apply`, with the tax `x + x / 10` in place of the fee.
Writing the closure inline or binding it with `let` first makes no difference to the verifier.

## Traps

- **A closure without `ensures` tells the caller nothing.** `apply(|x: u64| x + x / 10, p)` gives
  "postcondition not satisfied" on `add_tax` even though the body is right (R1), plus an overflow
  error, since there is no `requires` either (R2).
- **The closure's `requires` is all its body knows.** `add_tax`'s `requires p <= 1_000_000` is not
  visible inside the closure (it is about `p`, the closure is about `x`): restate the bound on `x`.
- **Not too tight.** The closure's `requires` must follow from what the caller knows at the call:
  `requires x <= 1000` makes `apply(tax, p)` fail its precondition.
- **Name the result to use it:** `|x: u64| -> (y: u64) ensures y == …`. The name can differ from
  the enclosing function's result name, and should, to keep the two apart.
- **An empty `requires` or `ensures` keyword** (its only clause commented out) is "type
  annotations needed", not a verification error: delete the keyword with the clause.
- **`(x,)` is a tuple; `(x)` is just `x`.** `f.requires((x,))` and `f.ensures((x,), r)` take the
  argument tuple.
- **`p + p / 10` directly also verifies**, and the verifier cannot force the call to `apply`. The
  point of the exercise is the closure's contract.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a closure whose result callers can use | `\|x: u64\| -> (y: u64) ensures y == … { … }` | R1 |
| what callers know after `apply(g, a)` | `forall\|z\| g.ensures((a,), z) ==> Q(a, z)` | R1 |
| a closure whose body may assume a bound | `\|x: u64\| -> (y: u64) requires x <= N, ensures … { … }` | R2 |
| what a call must show | `g.requires((a,))`, i.e. the closure's `requires` at `a` | R2 |
| a higher-order fn's contract | `requires f.requires((x,)), ensures f.ensures((x,), r),` | R1, R2 |
| a closure as an argument | `apply(\|x: u64\| -> (y: u64) requires … ensures … { … }, p)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
