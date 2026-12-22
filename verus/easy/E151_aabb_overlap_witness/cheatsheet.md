# E151 · AABB overlap needs a witness: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `if`, `bool`, `i32`, `spec fn`,
`proof fn`, `assert`, and reading an `exists`. **New here:** proving a `bool` result equal to an
`exists` (`r <==> exists…`), a two-variable witness given by an `assert`, and computing that witness
in a `proof` block, on the box overlap test of a physics engine.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E151` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `r <==> exists…` | one direction of `<==>` is not proved; the tree marks it `✘` | `r ==>` marked: assert a witness where `r` is known (R1, R2) |
| postcondition not satisfied, on `r == overlaps(a, b)` | the computed test is not the formula | compare the four comparisons one by one, `<=` included |
| assertion failed | the asserted fact is not known there | for a witness: another point (R3), or put the assert where `r` is known (R2) |
| cannot call function `…` with mode spec | exec code called a `spec fn` | write the comparisons out in exec code |
| The Verus types 'nat' and 'int' can only be used in ghost code | `x as int` in exec code | move the line into `proof { … }` (R3) |
| error E0308, expected `int`, found `i32` | a spec fn that takes `int` got an `i32` | `x as int` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes the parameter `a` as `old(a)`, and splits a chain `lo <= x <= hi` into two
comparisons over `tmp%%` names, in that order.

---

## Part 1 · `overlap`

Statement: an **AABB** (axis-aligned bounding box) is a rectangle with sides parallel to the axes. A
physics engine tests the boxes of two objects before anything more expensive.

| Name | Meaning |
|---|---|
| `Aabb { min_x, min_y, max_x, max_y }` | a box, given by its left, bottom, right and top edge |
| `wf(b)` | well-formed: `min_x <= max_x` and `min_y <= max_y`, so the box contains at least one point |
| `contains(b, x, y)` | the integer point `(x, y)` is in `b`, edges included |
| `overlaps(a, b)` | the formula: on each axis, neither box ends before the other starts |
| `r <==> exists\|x: int, y: int\| …` | `r` is true exactly when the two boxes have a common point |

The first `ensures` says what to compute, the second what it **means**. Together they show that the
formula is exact: no false alarm (`r` true, so a common point exists) and no miss (a common point
exists, so `r` is true). Later problems can then use the formula alone.

### Proving that something exists

**R1 · a witness for `exists|i: int, j: int| P(i, j)`** changes the **context**. The verifier never
invents values for `i` and `j`: it tries only values for which a term `P(_, _)` already appears in the
proof. `assert(P(c, d));` proves `P` at the concrete pair and puts that term in. Then the `exists`
follows, with `i = c` and `j = d`. One assert names both values. Placeholders:
`seat(rows, cols, i, j)`, a hall with rows `1 .. rows` and columns `1 .. cols`.

| Experiment | Verifier |
|---|---|
| probe `assert(exists\|i: int, j: int\| seat(rows, cols, i, j));` | ✗ unknown |
| off R1 `assert(seat(rows, cols, 1, 1));` | ✗ postcondition `exists\|i: int, j: int\| seat(rows, cols, i, j)` |

### A `bool` result that equals an `exists`

**R2 · `ensures r <==> E`** changes the **goal list**: it is two goals, `r ==> E` and `E ==> r`. When
`E` is an `exists`, only one of them needs help. In `E ==> r` the `exists` is known, so the verifier
has a value to work with. In `r ==> E` the `exists` is the goal and needs a witness (R1). The witness
is right only when `r` holds, so its assert goes inside `if r { … }`, where `r` is known.
Placeholders: `is_open(from, close, t)`, open from time `from` to time `close`, both included.

| Experiment | Verifier |
|---|---|
| probe `assert((exists\|t: int\| is_open(from, close, t)) ==> r);` | ✓ known |
| probe `assert(r ==> exists\|t: int\| is_open(from, close, t));` | ✗ unknown |
| probe `assert(is_open(from, close, from as int));` | ✗ unknown |
| off R2 `assert(is_open(from, close, from as int));` | ✗ postcondition `r <==> exists\|t: int\| is_open(from, close, t)` · ✘ `(exists t is_open(old(from), old(close), t))` |

The last two rows are the same assert. Before the `if` it fails, because `from <= close` may be
false there; inside the `if` it verifies.

### Computing the witness

**R3 · `proof { … }` with `let` and `if c { e1 } else { e2 }`** changes the **context**. The block is
ghost code inside a `fn`: it is not compiled, and it may use `int`. After `let m = if c { e1 } else
{ e2 };`, `m == e1` is known if `c` holds, and `m == e2` if not. When `c` compares the two values, `m`
is the larger (or the smaller) one. A spec fn that takes `int` needs the cast `p as int` of an `i32`.
Placeholders: `p, q: i32`, their larger value `m: int`.

| Experiment | Verifier |
|---|---|
| off R3 `if q > p { q as int } else` | ✗ assertion `assert(p <= m && q <= m);` · ✘ `q <= m` |
| probe `assert(m == p \|\| m == q);` | ✓ known |
| probe `assert(m == q);` | ✗ unknown |

### Worked combination

**W1 · R1 + R2 + R3:** a meeting. One person is free from time `p`, another from time `q`, and the
building closes at `close`. `r` says whether some time suits both. The first time that suits both is
the later of the two starts: compute it in a proof block (R3) where `r` is known (R2), then assert
that it suits both (R1).

| Experiment | Verifier |
|---|---|
| probe `assert(is_open(q, close, p as int));` | ✗ unknown |
| off W1 `if q > p { q as int } else` | ✗ assertion `assert(is_open(p, close, t) && is_open(q, close, t));` · ✘ `is_open(q, close, t)` |
| probe `assert(p <= t <= close && q <= t <= close);` | ✓ known |
| probe `assert(exists\|t: int\| is_open(p, close, t) && is_open(q, close, t));` | ✗ unknown |
| off W1 `assert(is_open(p, close, t) && is_open(q, close, t));` | ✗ postcondition `r <==> exists\|t: int\| is_open(p, close, t) && is_open(q, close, t)` |

The first probe shows why the choice is needed: one person's start alone may be too early for the
other. The next two probes sit after `t` is computed. The verifier knows every comparison that makes
`t` a good time, and still does not see the `exists`: it must meet a term `is_open(…, t)`.

The exercise has two axes, so its witness is a pair of such values, one per axis. The two boxes also
have separate right and top edges, where W1 has one common closing time.

## Traps

- **The correct test alone does not verify.** Four right comparisons still give the postcondition
  error on `r <==> exists…`, because `r ==> exists…` needs a witness (R1). Do not change the test;
  add the assert.
- **Assert `contains`, not its comparisons.** `assert(a.min_x <= x <= a.max_x && …)` with all eight
  comparisons verifies, but the postcondition still fails: no term `contains(_, x, y)` appears (W1).
- **Touching boxes overlap.** With `<` instead of `<=` in the test, both postconditions fail: a point
  on the shared edge lies in both boxes, but `r` is false.
- **A corner of `a` is not the witness.** `assert(contains(b, a.min_x as int, a.min_y as int))` fails:
  `a` may start to the left of `b` or below it. Choose each coordinate separately (R3).
- **The witness needs `wf`.** The larger of the two left edges is at most both right edges only
  because each box has `min_x <= max_x`. Without the `requires`, the assert of the witness fails.
- **`overlaps` is a `spec fn`:** exec code cannot call it ("cannot call function … with mode spec").
  Write its comparisons out.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists\|x: int, y: int\| P(x, y)` | `assert(P(c, d));` at a concrete pair | R1 |
| prove `r <==> exists…` | compute `r`, then `if r { … assert(P(witness)); }`, then return `r` | R2 |
| the direction `(exists…) ==> r` | nothing, when `r`'s test follows from `P` at any point | R2 |
| compute with `int` inside a `fn` | `proof { let m = p as int; … }` | R3 |
| the larger of two values, as an `int` | `let m = if p >= q { p as int } else { q as int };` | R3 |
| a point common to several ranges | the largest of their lower ends, under the test that it is not past any upper end | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
