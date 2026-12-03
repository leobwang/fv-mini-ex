# M067 · Higher-order all-satisfy: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants and loop
isolation, `u64`, `Vec` and its view `v@`, `forall`/`exists`. M037 (*Prefix sums*): `Vec::new`/`push`
and the invariant "every entry pushed so far is right". **New here:** exec closure parameters
(`F: Fn(u64) -> bool`), the spec predicates `f.requires((x,))` and `f.ensures((x,), r)`, restating a
quantified closure requirement in a loop invariant, and closure literals with their own
`requires`/`ensures`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M067` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| Call to non-static function fails to satisfy `callee.requires(args)` (under a call `f(x)`) | the verifier does not know `f.requires((x,))` at this call; the tree shows `ClosureReq(…)` | restate `forall\|x: u64\| #[trigger] f.requires((x,))` in the loop invariant (R3) |
| precondition not satisfied, `failed precondition` under a `requires … f.requires(…)` | the same, for a function whose `requires` mentions a closure (the guide's `apply`, or `all_satisfy` called with a closure that has a `requires`) | restate the fact (R3), or drop the closure's `requires` (R4) |
| postcondition not satisfied, `✘` on `ClosureEns(old(f), …)` | a clause about `f.ensures` is not known: the tree writes `f.ensures((x,), r)` as `ClosureEns(old(f), (x), r)` | an invariant that carries the `f.ensures` facts (R2, W1) |
| postcondition not satisfied in a client of a higher-order function | the closure you passed promises too little about its result | an `ensures` on the closure literal (R4) |
| possible arithmetic underflow/overflow inside a closure body | the closure's body is checked against its own `requires` only | a `requires` on the closure (R4), or arithmetic that cannot overflow |
| postcondition not satisfied … `at this exit` | the clause fails at that `return`, not at the end of the body | check what that early return promises |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#[trigger]` on the term silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function.

---

## Part 1 · `all_satisfy`

Statement: `all_satisfy(v, f)` calls the predicate `f` on the elements of `v` and returns whether
all of them gave `true`. The caller promises that `f` may be called on every `u64`. The result
talks about `f` only through what a call may return: `true` promises that `f` may return `true` on
every element, `false` that there is an element on which `f` may return `false`.

### Calling a closure

**R1 · a closure parameter `f: F` with `F: Fn(u64) -> u64`** changes the **goal list**: every call
`f(x)` adds the goal `f.requires((x,))`, "f may be called on `x`". `f.requires` is a spec predicate
on the argument *tuple* `(x,)`; a one-element tuple needs the comma. For an unknown `f` the verifier
knows nothing about `f.requires`, so the fact must come from the function's own `requires`. The
guide calls `f` through `apply(f, x)`, whose contract is exactly that of a call `f(x)` (`requires
f.requires((x,))`, `ensures f.ensures((x,), r)`): its failure reads "precondition not satisfied",
where a direct `f(x)` reports "Call to non-static function fails to satisfy
`callee.requires(args)`". Placeholders: `f: &F`, `x: u64`.

| Experiment | Verifier |
|---|---|
| off R1 `f.requires((x,)),` | ✗ precondition `let a = apply(f, x);` · ✗ precondition `let b = apply(f, x);` |
| probe `assert(f.requires((0u64,)));` | ✗ unknown |
| probe `assert(a == b);` | ✗ unknown |

The second probe shows that two calls on the same `x` need not return the same value: see R2.

**R2 · `let r = f(x);`** changes the **context**: afterwards `f.ensures((x,), r)` is known, "`r` is
a result `f` may return on `x`", and nothing more. `f.ensures` is a *relation*: it says about `r`
only what the caller knows about `f.ensures`. In the guide that is the requirement
`forall|y: u64, z: u64| #[trigger] f.ensures((y,), z) ==> z > y`. In the exercise nothing is known
about `f.ensures`, so the call's fact is passed on as it is: into the loop invariant, and as the
witness of the `exists` when `f` returns `false`. Placeholders: `f: F`, `x: u64`, every result
greater than its argument.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|y: u64, z: u64\| #[trigger] f.ensures((y,), z) ==> z > y,` | ✗ postcondition `r > x` |
| probe `assert(f.ensures((x,), r));` | ✓ known |

### The loop

**R3 · restating `forall|y: u64| #[trigger] f.requires((y,))` in the invariant** changes the
**context** inside the loop. Loop isolation hides the function's `requires` there, so a call in the
body would have no `f.requires` fact. Restated, the `forall` is instantiated at each call's argument
(`f.requires((i,))`, `f.requires((v[i],))`); `#[trigger] f.requires((y,))` names the term that
makes that happen. Placeholders: `f: &F`, `n: u64`, the result of the last call `last: u64`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|y: u64\| #[trigger] f.requires((y,)),` | ✗ precondition `last = apply(f, i);` |

### Worked combination: a loop that calls a closure

**W1 · R1 + R2 + R3:** map a closure over a `Vec`, `w[k] = f(v[k])`. The invariant restates `f`'s
requirement (R3) and says that every entry pushed so far is a result `f` may return on its input,
`forall|k: int| 0 <= k < i ==> f.ensures((v[k],), w[k])` (R2). The call in the body needs
`f.requires((v[i],))` (R1).

| Experiment | Verifier |
|---|---|
| off W1 `forall\|y: u64\| #[trigger] f.requires((y,)),` | ✗ precondition `let r = apply(f, v[i]);` |
| off W1 `forall\|k: int\| 0 <= k < i ==> f.ensures((v[k],), #[trigger] w[k]),` | ✗ postcondition `forall\|k: int\| 0 <= k < v.len() ==> f.ensures((v[k],), w[k])` · ✘ `ClosureEns(old(f), (old(v).view().index(k)), w.view().index(k))` |

`all_satisfy` keeps an invariant of the same kind, "f said `true` on every earlier element", and
returns early instead of pushing.

## Part 2 · `all_small`

Statement: `all_small(v)` returns whether every element of `v` is below 10, by calling
`all_satisfy` with a closure.

### Closures with a contract

**R4 · a closure literal `|y: u64| -> (z: u64) requires P ensures Q { body }`** changes the
**context** where it is used: for this closure `g`, `g.requires((y,))` is `P` (no `requires` means
it holds for every `y`) and `g.ensures((y,), z)` gives `Q`. The body is checked once, against `P`
and `Q`. Without an `ensures`, nothing is known about what `g` returns. Write the parameter type when
the closure is bound with `let` (Rust cannot infer it there; passed straight to a function with
`F: Fn(u64) -> …` it is inferred); write the named result `-> (z: T)` whenever `ensures` mentions
the result. Placeholders: the closure `g` "add one" with
`requires y < 100`, `x < 100`.

| Experiment | Verifier |
|---|---|
| off R4 `requires y < 100,` | ✗ overflow `y + 1` · ✘ `y + 1 < 18446744073709551616` |
| off R4 `ensures z == y + 1,` | ✗ postcondition `r == x + 1` |
| probe `assert(g.requires((x,)));` | ✓ known |
| probe `assert(g.requires((200u64,)));` | ✗ unknown |

### Worked combination: passing a closure

**W2 · R4 on W1:** halve every entry by passing `w1_map` a closure. It has no `requires`, so
`w1_map`'s "every `y`" requirement holds. Its `ensures` turns `f.ensures((v[k],), w[k])` into
`w[k] == v[k] / 2`. The probe passes a closure with a `requires` instead, and the call is rejected.

| Experiment | Verifier |
|---|---|
| off W2 `ensures z == y / 2,` | ✗ postcondition `forall\|k: int\| 0 <= k < v.len() ==> w[k] == v[k] / 2` · ✘ `w.view().index(k) == old(v).view().index(k) / 2` |
| probe `let bad = w1_map(v, &\|y: u64\| -> (z: u64) requires y < 100 ensures z == y / 2 { y / 2 });` | ✗ precondition `forall\|y: u64\| #[trigger] f.requires((y,)),` |

## Traps

- **`f.ensures` is a relation, not a function.** Knowing `f.ensures((x,), false)` does not rule out
  `f.ensures((x,), true)` in general (two calls on the same `x` need not agree: R1's second probe).
  That is why the spec has a separate witness clause for `false` instead of `b <==> forall …`.
- **`requires` are forgotten inside loops** (R3). Restate `forall|x: u64| #[trigger]
  f.requires((x,))` in the invariant, or the call `f(v[i])` fails.
- **A direct call reports its missing requirement differently.** `f(v[i])` without `f.requires`
  gives "Call to non-static function fails to satisfy `callee.requires(args)`", not "precondition
  not satisfied".
- **Tuples:** the argument of `f.requires` and `f.ensures` is a tuple, `(x,)` with the comma.
- **The closure for `all_small` must have no `requires`:** `all_satisfy` asks that `f` may be
  called on every `u64`. A closure with `requires x < 100` is rejected at the call (W2's probe).
- **A closure without an `ensures` promises nothing** about its result (R4), so `all_small`'s
  postcondition fails even though the closure computes `x < 10`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a closure parameter | `fn g<F: Fn(u64) -> bool>(f: F)` | R1 |
| "f may be called on x" / "f(x) may return r" | `f.requires((x,))` / `f.ensures((x,), r)` | R1, R2 |
| call f | `let r = f(x);` (needs `f.requires((x,))`, gives `f.ensures((x,), r)`) | R1, R2 |
| f may be called on everything | `requires forall\|x: u64\| #[trigger] f.requires((x,))` | R3 |
| that fact inside a loop | restate it in the invariant | R3 |
| what f returned on the scanned part | `invariant forall\|k: int\| 0 <= k < i ==> f.ensures((v[k],), …)` | W1 |
| a closure that promises its result | `\|x: u64\| -> (r: bool) ensures r == (…) { … }` | R4 |
| a closure callable on every input | no `requires` on the closure literal | R4, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
