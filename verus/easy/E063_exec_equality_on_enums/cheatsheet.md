# E063 · Exec equality on enums: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `Vec` and its view `v@`, `v[i]`, `==`
in spec code. E023 (*Accumulator commands*): `enum`, `struct` and `match`. **New here:**
`#[derive(Structural)]`, which makes exec `==` and `!=` on an enum or struct mean spec `==` and
`!=`, and reading a `Copy` enum or struct out of a `Vec` with `v[i]`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E063` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, with `✘` on both directions of an `<==>` about a `==`/`!=` | the exec comparison ran the type's `PartialEq` code, and the verifier knows nothing about the bool it returned | `#[derive(Structural)]` on the type (R1) |
| error: structural impl for non-structural type `T` | `Structural` was derived without `PartialEq` and `Eq` | derive all three (R1) |
| error[E0277]: the trait bound `Vec<u8>: Structural` is not satisfied | a field's type is not `Structural`, so the struct cannot be either | compare field by field, or keep only `Structural` fields |
| error[E0369]: binary operation `!=` cannot be applied to type `T` | a Rust error: the type has no `PartialEq` | `#[derive(PartialEq, Eq)]` |
| error: cannot test variant in exec mode | `x is V` is spec code only | `==` with Structural (R1), `match`, or `matches!(x, T::V)` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes a variant without its enum name (`North` for `Dir::North`), `v[k]` as
`v.view().index(k)`, and `old(x)` for a parameter `x` as it was passed in. `!(d is East)` is
"`d` is not the variant `East`".

---

## Part 1 · `must_stop`

Statement: `Light` is an enum with the three variants `Red`, `Yellow`, `Green`. `must_stop(v, i)`,
for a `Vec<Light>` `v` and an index `i < v.len()`, returns `true` exactly when `v[i]` is not
`Green`, computed with an exec `!=`.

### Exec equality that the verifier understands

**R1 · `#[derive(Structural)]`** changes the **context** after an exec `a == b` or `a != b` on the
type. Exec `==` calls the type's `PartialEq::eq`, ordinary code whose result the verifier does not
know: without `Structural`, the bool it returns could be anything. With `Structural`, exec `a == b`
is known to equal spec `a == b`: the same variant, with equal fields. Verus accepts the derive only
when the type also derives `PartialEq` and `Eq` and every field's type is `Structural` (integers,
`bool`, `char`, and other Structural types; not `Vec`). The derive may be a line of its own: attribute
lines stack, so `#[derive(Clone, Copy, PartialEq, Eq)]` followed by `#[derive(Structural)]` is the
same as one combined line. Placeholders: `Dir`, an enum `North | East | South | West`.

| Experiment | Verifier |
|---|---|
| off R1 `#[derive(Structural)]` | ✗ postcondition `r <==> d == Dir::North,` · ✘ `old(d) == North` |
| probe `assert(r == (d == Dir::North));` | ✓ known |
| probe `assert(r ==> d is North);` | ✓ known |

The second probe shows the fact in the other spec spelling: `d is North` (spec only) is the same
as `d == Dir::North` for a variant without fields.

### Worked combinations

**W1 · R1 on a struct in a Vec:** `Cell { row: u8, col: u8 }` derives `Copy`, so `v[i]` copies
entry `i` out of the `Vec`; with `Structural`, exec `v[i] == v[j]` means `v@[i] == v@[j]`, which
for a struct is "every field equal".

| Experiment | Verifier |
|---|---|
| off W1 `#[derive(Structural)]` | ✗ postcondition `r <==> v@[i as int] == v@[j as int],` · ✘ `old(v).view().index(old(i)).row == old(v).view().index(old(j)).row` |
| probe `assert(same ==> v@[i as int].col == v@[j as int].col);` | ✓ known |
| probe `assert(v@[i as int].row == v@[j as int].row ==> same);` | ✗ unknown |

The last probe fails because equal `row`s alone do not make two cells equal: `col` must match too.
The exercise is R1 on an enum read out of a Vec, as in W1.

## Traps

- **The comparison compiles without `Structural`, and still fails to verify.** `PartialEq` is
  enough for Rust; the verifier needs `Structural` to know what `==` returned (R1).
- **The frozen derive line cannot change, but a line above `// BEGIN SPEC` can.** Attributes stack:
  `#[derive(Structural)]` there applies to `Light` together with the frozen derive.
- **`match`, `matches!`, `if` and `else` are banned here.** `match v[i] { Light::Green => false, _ => true }`
  and `!matches!(v[i], Light::Green)` also verify, with no `Structural` at all, so they would skip the
  point: exec equality, which topic problems use to compare states and tags.
- **`v[i] is Green` is not allowed in exec code** ("cannot test variant in exec mode"); `is` is
  spec only.
- **`Structural` needs every field to be `Structural`.** A struct holding a `Vec` cannot derive it
  (E0277); compare such values field by field.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| exec `==`/`!=` that means spec `==`/`!=` | `#[derive(PartialEq, Eq, Structural)]` on the type | R1 |
| add Structural next to a fixed derive line | `#[derive(Structural)]` on its own line above it | R1 |
| test one variant in exec code | `x == T::V` (with Structural); elsewhere also `match` or `matches!(x, T::V)` | R1 |
| test one variant in spec code | `x is V` or `x == T::V` | R1 |
| read a Copy enum or struct out of a Vec | `v[i]` (a copy); in spec `v@[i as int]` | W1 |
| exec equality of two structs | `a == b` with Structural: every field equal | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
