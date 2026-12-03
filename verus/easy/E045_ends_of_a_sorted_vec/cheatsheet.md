# E045 · Ends of a sorted Vec: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `Vec` and its view `v@`, the exec index
`v[i]` and `usize` subtraction (E012), `forall`, `exists` and its witness (E014), `spec fn`,
`proof fn`. **New here:** a spec predicate in `requires` (a `forall` over pairs of indices),
`Seq::contains`, tuples with fields `r.0`, `r.1`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E045` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return, what the verifier knows does not imply the clause | return the right values; for a `contains` clause, a witness in sight (R2) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a fact in `requires`, often through a predicate (R1) |
| assertion failed | the asserted fact is not known there; for `contains`, often no witness in sight | an `assert` that mentions an element (R2) |
| precondition not satisfied (at `v[i]`) | the read `v[i]` needs `i < v.len()` | read an index the `requires` makes safe |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function. A `contains` clause stays `….contains(x)` in the tree,
with its `exists` printed below it.

---

## Part 1 · `ends`

Statement: `v` is non-empty and sorted (`sorted(v@)`: `s[i] <= s[j]` whenever
`0 <= i <= j < s.len()`). Return a pair `r` whose fields are elements of `v`, with `r.0` at most
every element and `r.1` at least every element: the minimum and the maximum, in O(1).

### What `requires` gives

**R1 · a spec predicate in `requires`** changes the **context**. A predicate is a `spec fn`
returning `bool`, a name for its body. The verifier unfolds it by itself, so in the function the
body's `forall` is known. It instantiates that `forall` at the elements in sight. A `forall` over a
pair `i, j` gives one fact for each pair of mentioned elements, in each order: here `(0, 1)` and
`(1, 0)` bound `v[0] - v[1]` from both sides, so the `i64` subtraction cannot overflow. A predicate
keeps the contract short and readable. Placeholders: `v: &Vec<i64>` with at least 2 elements, the
guide's predicate `within(s, d)` ("any two elements differ by at most `d`").

| Experiment | Verifier |
|---|---|
| off R1 `within(v@, 100),` | ✗ overflow `v[0] - v[1]` · ✗ postcondition `-100 <= g <= 100` |
| probe `assert(v[1] - v[0] <= 100);` | ✓ known |

The probe is the pair `(1, 0)`: the order the verifier needed for the lower bound.

### Elements of the sequence

**R2 · `s.contains(x)`** changes the **goal**. It is vstd's name for
`exists|k: int| 0 <= k < s.len() && s[k] == x`, so proving it needs a witness: an element `s[w]` in
sight with `s[w] == x`. A value read from the sequence (`v[0]` in exec code) brings its own
witness. A value known only through a `forall` does not, until an `assert` mentions an element.
Placeholders: `s: Seq<u64>`, non-empty, every element `7`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.contains(7));` | ✗ unknown |
| off R2 `assert(s[0] == 7);` | ✗ postcondition `s.contains(7)` |
| probe `assert(exists\|k: int\| 0 <= k < s.len() && s[k] == 7);` | ✓ known |

The first probe sits before the step: no element is in sight yet. The last sits after it, and
shows that `contains` is that `exists`.

### Two results at once

**R3 · a tuple result `-> (r: (u64, u64))`** changes the **goal**: a function returns two values as
one tuple, named in its signature, and an `ensures` on `r.0` / `r.1` becomes a goal on the returned
pair's fields, one per field. The verifier knows `(x, y).0 == x` and `(x, y).1 == y`, so a pair built
in the wrong order fails exactly those goals. Placeholders: `a b: u64`, the result `r`, which must be
`(a, b)`; the body starts from `(b, a)` and the step swaps the fields back.

| Experiment | Verifier |
|---|---|
| probe `assert(r.0 == b && r.1 == a);` | ✓ known |
| off R3 `r = (r.1, r.0);` | ✗ postcondition `r.0 == a,` · ✗ postcondition `r.1 == b,` |

The probe sits before the step: the fields are known one by one. With the step off, each field's
goal fails on its own line, the field mix-up the exercise must avoid (r.0 the smallest, r.1 the
largest).

The exercise uses all three, with no step of its own: R1's predicate unfolds, R3's tuple holds the
two values, and since both are read from `v` the `contains` goals of R2 have their witnesses.

## Traps

- **`v.len() - 1` is `usize` subtraction.** It is safe only because `requires v.len() > 0`; the
  same holds for reading `v[0]`.
- **The order of the fields matters.** `r.0` is the smallest, `r.1` the largest; swapped, both
  bounds of the `forall` clause fail.
- **A constant is not an element.** Returning `0` (or any value not read from `v`) fails the
  `contains` clause, even when `0` happens to be below every element.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name a property in a contract | `spec fn p(s: Seq<u64>) -> bool { forall\|i: int, j: int\| … }`, then `requires p(v@)` | R1 |
| use a predicate's body | nothing: it unfolds by itself, at the elements you mention | R1 |
| "x is an element of s" | `s.contains(x)` | R2 |
| prove `s.contains(x)` | read `x` from `s`, or `assert(s[w] == x);` for a witness `w` | R2 |
| return two values | `-> (r: (u64, u64))`, body `(x, y)`, ensures on `r.0`, `r.1` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
