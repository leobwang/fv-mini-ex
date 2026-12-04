# E092 · Generic min through Ord::cmp: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `Copy`. E006 (*Sign*): `match`. E033
(*Generic swap*): a generic parameter `<T: Copy>`. E063 (*Exec equality on enums*): an exec `==` on
an enum means nothing to the verifier unless the type derives `Structural`. **New here:** vstd's
spec for std's `Ord` (`use vstd::std_specs::cmp::OrdSpec;`, `T::obeys_cmp_spec()`,
`a.cmp_spec(&b)`), and testing the `core::cmp::Ordering` that `a.cmp(&b)` returns with `match`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E092` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, ✘ `… is Less` / `… is Equal` / `… is Greater` | the value returned is not tied to `cmp_spec`: it came from a comparison whose result the verifier knows nothing about | compare with `a.cmp(&b)` under `T::obeys_cmp_spec()` (R1) and test the result with `match` (R2) |
| postcondition not satisfied, ✘ `r == old(b)` | a case returns the wrong input: here the `Greater` case returns `a` | add the arm for that variant (R2) |
| assertion failed | the asserted fact is not known at that point | the step that would supply it; for a generic `T`, a law of the order is never known (R1) |
| error[E0599]: no method named `cmp_spec` found for type parameter `T` (or no associated function `obeys_cmp_spec`) | the trait that declares them is not in scope | `use vstd::std_specs::cmp::OrdSpec;` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `a.cmp_spec(&b)` as `a.cmp_spec(b)`, the variant test `o == Ordering::Less`
as `o is Less`, and `old(a)` for the value `a` had when the function was called.

---

## Part 1 · `min2`

Statement: for any `T: Ord + Copy`, `min2(a, b)` returns `b` when `a.cmp_spec(&b) == Greater` and
`a` otherwise (`a` on a tie). `Ordering` is `core::cmp::Ordering`, with the three variants `Less`,
`Equal`, `Greater`. `a.cmp_spec(&b)` is the spec (mathematical) result of comparing `a` with `b`,
and `T::obeys_cmp_spec()`, given by the `requires`, says that T's exec `a.cmp(&b)` returns that
value. The frozen `client` calls `min2(3u64, 5u64)` and needs the result to be `3`: for `u64` vstd
defines `obeys_cmp_spec()` as `true` and `cmp_spec` by `<` and `>`, so the contract is usable there.

### The comparison

**R1 · `requires T::obeys_cmp_spec()` with `x.cmp(&y)`** changes the **context**. vstd's contract
for `cmp` is `T::obeys_cmp_spec() ==> r == x.cmp_spec(&y)`. With the `requires`, the result of the
exec call is the spec value `x.cmp_spec(&y)`; without it, the result is an unknown `Ordering`.
Nothing else is known about `cmp_spec` for a generic `T`: no law such as "`Less` one way is
`Greater` the other way". For `u64` and the other integer types both `obeys_cmp_spec()` and
`cmp_spec` have bodies, so they are computed. The names resolve only with
`use vstd::std_specs::cmp::OrdSpec;`. Placeholders: `x, y: T`, the result `o: Ordering`.

| Experiment | Verifier |
|---|---|
| off R1 `T::obeys_cmp_spec(),` | ✗ postcondition `o == x.cmp_spec(&y),` · ✘ `old(x).cmp_spec(old(y)) is Less` |
| probe `assert(x.cmp_spec(&y) == Ordering::Less ==> y.cmp_spec(&x) == Ordering::Greater);` | ✗ unknown |
| probe `assert(u64::obeys_cmp_spec() && 3u64.cmp_spec(&5u64) == Ordering::Less);` | ✓ known |

### Testing the result

**R2 · `match x.cmp(&y) { Ordering::Less => …, _ => … }`** changes the **context**: each arm knows
the variant it matched, and a `_` arm knows that no earlier arm matched. Together with R1 that is a
fact about `x.cmp_spec(&y)`. The other ways to test give nothing: `Ordering`'s exec `==` has no spec
(it does not derive `Structural`, E063), and `x < y` is tied by vstd to `partial_cmp_spec` (and only
under `obeys_partial_cmp_spec()`), not to `cmp_spec`. Placeholders: `x, y: T`, the result
`b: bool`, true exactly when `x.cmp_spec(&y)` is `Less`.

| Experiment | Verifier |
|---|---|
| probe `if x.cmp(&y) == Ordering::Less { return true; }` | ✗ postcondition `b == (x.cmp_spec(&y) == Ordering::Less),` · ✘ `old(x).cmp_spec(old(y)) == Less` |
| probe `if x < y { return true; }` | ✗ postcondition `b == (x.cmp_spec(&y) == Ordering::Less),` · ✘ `old(x).cmp_spec(old(y)) == Less` |
| off R2 `Ordering::Less => true,` | ✗ postcondition `b == (x.cmp_spec(&y) == Ordering::Less),` · ✘ `old(x).cmp_spec(old(y)) == Less` |
| probe `assert(x.cmp_spec(&y) != Ordering::Less);` | ✓ known |

The last probe sits in the `_` arm: there the verifier knows the `Less` arm did not match.

The exercise combines the two: one call `a.cmp(&b)`, whose result is `a.cmp_spec(&b)` (R1), matched
with an arm for the variant where the answer is `b` and a `_` arm for the rest (R2).

## Traps

- **`if a <= b { a } else { b }` fails** for a generic `T`: `<=` is `PartialOrd::le`, whose vstd
  spec speaks of `partial_cmp_spec` and needs `T::obeys_partial_cmp_spec()`, which the `requires`
  does not give. The postcondition fails with ✘ `old(a).cmp_spec(old(b)) == Greater`.
- **`a.cmp(&b) == Ordering::Greater` fails** too: the comparison runs, but `==` on `Ordering` has no
  spec, so the verifier does not know which branch matches which variant (R2).
- **`a.min(b)` fails.** Its vstd spec is stated through `b.cmp_spec(&a)`, the comparison the other
  way round, and for a generic `T` nothing links it to `a.cmp_spec(&b)` (the R1 probe). The laws
  exist in `vstd::laws_cmp` (`obeys_cmp`, opaque), but reasoning with them generically is
  impractical at this version, which is why later problems in this topic declare their own
  total-order trait with `proof fn` laws.
- **Forgetting `use vstd::std_specs::cmp::OrdSpec;`** is a compile error, "no method named
  `cmp_spec` found for type parameter `T`", not a verification failure.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the spec names of std's `Ord` | `use vstd::std_specs::cmp::OrdSpec;` and `use core::cmp::Ordering;` | R1 |
| exec `cmp` returns the spec comparison | `requires T::obeys_cmp_spec()`, then `a.cmp(&b)` is `a.cmp_spec(&b)` | R1 |
| branch on a comparison | `match a.cmp(&b) { Ordering::Greater => …, _ => … }` | R2 |
| a fact the `_` arm knows | the earlier arms did not match: `a.cmp_spec(&b) != Ordering::Greater` | R2 |
| compare two `u64` in spec code | `3u64.cmp_spec(&5u64) == Ordering::Less` (computed) | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
