# M057 · Row-major matrix: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and **W1**
is `w1_table`. Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs, `Vec` and `v@`, `spec fn`,
`proof fn`, `proof { }` blocks, `&mut self` with `old(self)`/`final(self)`, `assert forall … by`;
Rust modules (`mod m { pub … }`, private fields); `impl View` and `self@` (E088);
`use_type_invariant` on `&self` and on `&mut self` (E089). **New here:** `vec![x; n]` in a struct
literal, a nested `Seq<Seq<…>>` view, deep extensionality `=~~=`, `by (nonlinear_arith)` for a
bound on a product and for the uniqueness of a split, an IndexMut write on a field under a
type invariant, and an `assert forall` over two indices.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M057` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the `assert` or helper call that supplies the missing fact |
| `s =~= t` or `s =~~= t` with ✘, followed by `datatype is opaque here` | only that Verus could not expand this equality further: either it compared one level deep, or the entries themselves are not known yet | if the operator is `=~=`, the entries are already known (an `assert forall` over them verifies) and `s`, `t` are nested: `assert(s =~~= t);` (R2). Otherwise (an `=~~=` fails, or no `assert forall` yet): first prove the entries with an `assert forall` (W1, R3, R6) |
| assertion failed (on an `assert forall`) | the body did not prove the statement for an arbitrary index | the fact the body is missing, often a product bound (R3) or a uniqueness fact (R6) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range (Verus checks each operator on its own) | a bound, here `i * cols + j < data.len()` from the invariant and R3 |
| precondition not satisfied (on `v[k]`) | the index is not known to be below `v.len()` | `use_type_invariant` (R4, R5) and a product bound (R3) |
| constructed value may fail to meet its declared type invariant | a struct literal whose fields are not known to satisfy `inv` | fields that satisfy it: a `Vec` of the right length (R1) |
| value may fail to meet its declared type invariant after mutation (type invariant is checked at end of call to `vstd::std_specs::vec::vec_index_mut`) | an IndexMut write on a field, and `inv` of the value is not known right after it | `use_type_invariant(&*self)` before the write (R5) |
| this function call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus, this function should be marked no_unwind | a `&mut` method call on a field (`self.data.set(k, x)`, `push`) of a type-invariant struct; Verus stops before verifying | an IndexMut write `self.data[k] = x;` (R5) |
| this type is not a datatype | `use_type_invariant(self)` with `self: &mut S` | `use_type_invariant(&*self)` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes the value of `self` at the start of a `&mut self` method as
`mut_ref_current(old(self))` and at the end as `mut_ref_future(old(self))`, a parameter `n` as
`old(n)`, and `Seq::new(n, f)` as `new(n, f)`.

---

## Part 1 · `zeros`

Statement: `Matrix` holds `rows`, `cols` and `data: Vec<i64>` in private fields of `mod matrix`.
The entry in row `i`, column `j` sits at `data[i * cols + j]` (row-major order). The type invariant
`inv` is given: `data.len() == rows * cols`. The view `m@` is `Seq::new(rows, |i| Seq::new(cols,
|j| data[i * cols + j]))`, a `Seq` of rows, each a `Seq` of `cols` entries. `zeros(rows, cols)`,
for `rows * cols <= usize::MAX`, returns the sizes asked for and a view whose entries are all 0,
stated as one equality between two `Seq<Seq<i64>>`. The given `lemma_shape` (empty body: the
`Seq::new` axioms prove it inside the module) tells clients that `m@` has `nrows()` rows of
`ncols()` entries.

### Building the value

**R1 · `vec![x; n]`** changes the **context**: afterwards the `Vec` has length `n` and every entry
is `x`. A struct literal adds one **goal**, `inv` of its own fields (E089). With the length of
`vec![0i64; rows * cols]` that goal holds for the exercise's literal. Placeholders: `Lot` with
private fields `n: usize` (spaces) and `cars: Vec<u32>` (the plate parked in each space, 0 for a
free space), `inv`: `cars.len() == n`, view `cars@`, `size()` = `n`.

| Experiment | Verifier |
|---|---|
| off R1 `cars = vec![0u32; n];` | ✗ postcondition `l.size() == n` · ✗ postcondition `l@ == Seq::new(n as nat, \|k: int\| 0u32)` · ✘ `l.size() == old(n)` |
| probe `let bad = Lot { n, cars: Vec::new() };` | ✗ unknown: constructed value may fail to meet its declared type invariant |

`r1_empty` builds its literal with `n: cars.len()`, so the literal always satisfies `inv`, and the
step shows what `vec!` adds: the length and the entries. The probe builds a `Lot` whose `Vec` is
empty while `n` may not be 0.

### Comparing nested sequences

**R2 · `assert(s =~~= t);`** (deep extensionality) changes the **context**: it compares two
nested sequences element by element at both levels, and afterwards `s == t` is known. A plain
`==` between two sequences written in an `ensures` or an `assert`, like `=~=`, compares only the
outer level: the lengths, and each `s[w] == t[w]` as values. For a `Seq<Seq<…>>` that last part is
an equality of two inner sequences, which the solver does not prove element by element. So it
fails even when every entry is known to agree. Placeholders: a planner `s` of `n` weeks of 7 days,
every entry 0.

| Experiment | Verifier |
|---|---|
| probe `assert(s =~= Seq::new(n, \|w: int\| Seq::new(7, \|d: int\| 0u8)));` | ✗ unknown |
| off R2 `assert(s =~~= Seq::new(n, \|w: int\| Seq::new(7, \|d: int\| 0u8)));` | ✗ postcondition `s == Seq::new(n, \|w: int\| Seq::new(7, \|d: int\| 0u8))` |

`=~~=` needs the entries to be known first: in `r2_planner` they come from the `requires`. In the
exercise they come from an `assert forall` over the two indices (W1's shape).

### Facts about products

**R3 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal list**, then the
**context**: each `A` is first a goal at that point, then `F` is proved from `A` alone with
reasoning about products `x * y` that Verus otherwise does not do, and afterwards `F` is known.
The function's own `requires` and earlier facts are not visible inside, so restate what `F`
needs after `requires`. In the exercise the fact is a bound: from `i < rows` and `j < cols`,
`i * cols + j < rows * cols`. It is needed in all three methods, so put it in a helper `proof fn`
whose `ensures` is the bound and whose body is one such assert. Placeholders: `p` pallets of `q`
boxes fit in a truck for `a` pallets of `b` boxes, `p * q <= a * b`.

| Experiment | Verifier |
|---|---|
| probe `assert(p * q <= a * b);` | ✗ unknown |
| probe `assert(p * q <= a * b) by (nonlinear_arith);` | ✗ unknown |
| off R3 `assert(p * q <= a * b) by (nonlinear_arith) requires 0 <= p <= a, 0 <= q <= b;` | ✗ postcondition `p * q <= a * b` |

The first probe asks the ordinary solver. The second asks `nonlinear_arith` with no `requires`:
inside, the bounds on `p` and `q` are not known, and without them `F` is false.

### Worked combination

**W1 · `assert forall` over two indices + R3:** every entry of a times table `times(n, m)`
(line `a` holds `a * 0, …, a * (m - 1)`) is below `n * m`. The trigger is the nested read
`times(n, m)[a][b]`, the term the `ensures` reads; in the exercise it is `m@[i][j]`, the term that
`=~~=` reads. Inside the body the entry is known to be `a * b` without a step: `times` is an open
spec fn, and vstd's axioms for `Seq::new` give the length and the entries of a `Seq::new(n, f)`.
The bound on that product is R3's job.

| Experiment | Verifier |
|---|---|
| probe `assert(times(n, m)[a][b] == a * b);` | ✓ known |
| off W1 `assert(a * b < n * m) by (nonlinear_arith) requires 0 <= a < n, 0 <= b < m;` | ✗ assertion `implies #[trigger] times(n, m)[a][b] < n * m` |

In `zeros` the body has one more link: `m@[i][j]` is `data[i * cols + j]` (inside the module the
view's body is known), and `vec!` says that entry is 0 only for an index below `rows * cols`.
That is R3's bound, called in the `assert forall`'s body; then R2's `=~~=` closes the `ensures`.

## Part 2 · `get`

Statement: `get(&self, i, j)`, for `i < nrows()` and `j < ncols()`, returns `self@[i][j]`.

### Using the invariant of `&self`

**R4 · `proof { use_type_invariant(self); }`** changes the **context** (E089): from that line on,
`inv` of `self` is known. In the exercise it gives `data.len() == rows * cols`; with R3's bound,
the index `i * cols + j` is below `data.len()`. That one fact pays for three goals on the line
`self.data[i * self.cols + j]`: the overflow of `*`, the overflow of `+`, and the index bound,
since a `Vec`'s length is a `usize`. Placeholders: `Lot`; `r4_plate` reads the plate in space `k`.

| Experiment | Verifier |
|---|---|
| off R4 `proof { use_type_invariant(self); }` | ✗ precondition `self.cars[k]` |

Without the step, nothing ties `cars.len()` to `n`, so `k < size()` does not put `k` in bounds.

## Part 3 · `set`

Statement: `set(&mut self, i, j, x)` keeps both sizes and changes entry `(i, j)` to `x`:
`final(self)@ == old(self)@.update(i, old(self)@[i].update(j, x))`, where `s.update(k, v)` is `s`
with position `k` replaced by `v`. Row `i` is replaced by itself with column `j` replaced.

### Writing one entry of a field

**R5 · an IndexMut write on a field, `self.data[k] = x;`,** changes the **context**: afterwards
`data@` is the old one with position `k` replaced by `x`. Under a type invariant it is allowed,
but `inv` is checked at the end of the call to `vec_index_mut`, before the new value is stored.
This exercise's `inv` mentions only the length, which the write does not change, so the check
passes once `inv` of the old value is known: ask first with `proof { use_type_invariant(&*self); }` (`&*self`, since
`self` is a `&mut` here; E089). A method call that takes `&mut` of a field (`set`, `push`) is
rejected outright. Placeholders: `Lot`; `r5_park` parks plate `p` in space `k`.

| Experiment | Verifier |
|---|---|
| probe `self.cars[k] = p;` | ✗ unknown: value may fail to meet its declared type invariant after mutation (checked at the end of `vec_index_mut`), and precondition not satisfied on the index |
| probe `self.cars.set(k, p);` | ✗ unknown: this function call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus, this function should be marked no_unwind (Verus stops before verifying) |
| off R5 `self.cars[k] = p;` | ✗ postcondition `final(self)@ == old(self)@.update(k as int, p)` · ✘ `(mut_ref_future(old(self))).view() =~= (mut_ref_current(old(self))).view().update(old(k), old(p))` |

The first probe sits above the `use_type_invariant` line: the same write, before `inv` is known.

### A split into quotient and remainder is unique

**R6 · `by (nonlinear_arith)` proving an equality** changes the **context** as R3 does: from
`q1 * w + r1 == q2 * w + r2` with `0 <= r1, r2 < w` it proves `q1 == q2`, and then `r1 == r2`
follows linearly. In `set`, after the write, an entry `(a, b)` reads `data[a * cols + b]`. When
that index is `k = i * cols + j`, this fact turns it into `a == i` and `b == j`, the one entry
that changed. For any other index, `data` is unchanged there. Prove both cases inside one
`assert forall|a: int, b: int| … implies #[trigger] self@[a][b] == want[a][b]` (W1's shape), with
`if a * self.cols + b == k { <the uniqueness helper> }` in its body, then finish with R2's `=~~=`.
Placeholders: a count split into `q` full packs of `w` and `r` loose items.

| Experiment | Verifier |
|---|---|
| probe `assert(q1 == q2);` | ✗ unknown |
| off R6 `assert(q1 == q2) by (nonlinear_arith) requires 0 <= r1 < w, 0 <= r2 < w, q1 * w + r1 == q2 * w + r2;` | ✗ postcondition `q1 == q2` · ✗ postcondition `r1 == r2` · ✘ `old(q1) == old(q2)` |

## Traps

- **The invariant is not assumed by itself** (R4, R5). Every `Matrix` satisfies `inv`, but Verus
  adds it to the context only at a `use_type_invariant` line. Without it, `get` and `set` fail
  with overflow errors on `i * self.cols + j`, not with an error that names `inv`.
- **`&mut self` needs `&*self`**: `use_type_invariant(self)` there stops Verus with "this type is
  not a datatype".
- **Ask before you write** (R5). The IndexMut write checks `inv` at the end of `vec_index_mut`,
  before the store, so the old value's `inv` must already be known: put the
  `use_type_invariant(&*self)` line first.
- **How a type invariant constrains mutation** (pinned Verus). A `&mut` call on a field
  (`self.data.set(k, x)`, `self.data.push(x)`) is rejected outright. An IndexMut write is checked
  at the end of `vec_index_mut`, before the new value is stored, so it verifies only when `inv`
  does not constrain that cell; here `inv` is about the length only. When `inv` constrains the
  cells, swap the struct out with `std::mem::swap`, change the local, and rebuild it with a
  literal (M052).
- **Verus does not multiply bounds** (R3). `i < rows` and `j < cols` give nothing about
  `i * cols + j`. And `nonlinear_arith` sees only its own `requires`: restate the bounds there.
- **`==` between nested sequences compares one level** (R2). With every entry known, the
  `ensures` `m@ == Seq::new(…)` still fails until `assert(m@ =~~= …);`. But a ✘ followed by
  `datatype is opaque here` does not by itself mean `=~~=` is missing: a failing `=~~=` prints the
  same note when the entries are not proved yet (zeros without its `assert forall`).
- **Trigger the two-index `assert forall` on the nested read** `m@[i][j]` (W1), the term that
  `=~~=` and the `ensures` look at.
- **The client sees only contracts.** It cannot read the fields, use `inv` or unfold the view.
  `client` verifies from the `ensures` of `zeros`, `set` and `get`. `client_any` holds a matrix
  it did not build, so it does not know `m@.len() == 2` or `m@[1].len() == 3` until it calls the
  given `lemma_shape`; without that call, `set`'s and `get`'s `ensures` read past lengths it does
  not know, and its `assert` fails. A closed view needs such a public shape fact.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a `Vec` of `n` copies of `x` | `vec![x; n]` (length `n`, every entry `x`) | R1 |
| prove two `Seq<Seq<…>>` equal | `assert(s =~~= t);` after the entries are known | R2 |
| a bound on a product | `assert(i * c + j < r * c) by (nonlinear_arith) requires 0 <= i < r, 0 <= j < c;` | R3 |
| a fact for every entry | `assert forall\|i: int, j: int\| 0 <= i < r && 0 <= j < c implies #[trigger] s[i][j] == … by { … }` | W1 |
| use the invariant of `&self` | `proof { use_type_invariant(self); }` | R4 |
| use the invariant of `&mut self` | `proof { use_type_invariant(&*self); }` | R5 |
| change one cell of a `Vec` field | `self.v[k] = x;` (not `self.v.set(k, x)`) | R5 |
| a split `q * w + r` with `r < w` is unique | `assert(q1 == q2) by (nonlinear_arith) requires 0 <= r1 < w, 0 <= r2 < w, q1 * w + r1 == q2 * w + r2;` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
