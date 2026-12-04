# M065 · Lookup with a custom equality: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). The guide's type **Letter** (an ASCII letter code, equal
ignoring case) has a frozen-style `PartialEqSpecImpl`; **R1** is its **impl PartialEq for Letter**.
Entry **Rn** / **Wn** otherwise is function **rn_…** / **wn_…** there. Toggle a step, save, and
watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation (M037 R3), `Vec` and its view `v@`, `Option` results with `r matches Some(i)` and
`r is None`; and E092: a generic fn whose `requires` says that a std trait's exec method obeys its
vstd spec (`T::obeys_cmp_spec()`). **New here:** how vstd specifies `PartialEq`
(`PartialEqSpecImpl`, `obeys_eq_spec`, `eq_spec`); writing `impl PartialEq` against that spec;
exec `==` on a generic `T`; `eq_spec` versus spec `==`; calling a generic fn on a concrete type
whose `eq_spec` unfolds.

**Symbols.** For a type `S`, `impl PartialEqSpecImpl for S` gives two spec fns:
`a.eq_spec(&b)`, the spec meaning of the exec test `a == b`, and `S::obeys_eq_spec()`, the promise
that exec `==` returns exactly `eq_spec`. In generic code they are read through the trait
`PartialEqSpec` (`T::obeys_eq_spec()`, `a.eq_spec(&b)`), which every `T: PartialEq` has. Spec `==`
is equality of values: same fields.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M065` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, `--> std_specs/cmp.rs:20:12`, and `at the end of the function body` under your `eq` | your `eq` does not return `eq_spec`; the tree shows vstd's clause `obeys_eq_spec() ==> %return == old(self).eq_spec(old(other))` | compare exactly what `eq_spec` compares (R1) |
| postcondition not satisfied on a clause with `eq_spec`, `at this exit` of a `return` after an exec `==` test | the test's result is not known to be that `eq_spec`: `obeys_eq_spec()` is not known there, or the operands are the other way round | restate `T::obeys_eq_spec()` in the invariant (W1); write the element on the left (R2) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass, do not give the invariant again | the same two causes, or a missing early return (R3) |
| postcondition not satisfied on the `r is None` clause, at the final `None` | the invariant does not carry "no hit before `i`" to the end | the invariant of R3 |
| error[E0034]: multiple applicable items in scope | `a.eq_spec(&b)` on a concrete type: both imported traits have an `eq_spec` | `PartialEqSpec::eq_spec(&a, &b)` (R4) |
| error[E0277]: can't compare `S` with `S` | `S` has a `PartialEqSpecImpl` (or is passed as `T: PartialEq`) but no `impl PartialEq` | write the impl (R1) |
| no method named `eq_spec` found for type parameter `T` (E0599) | `PartialEqSpec` is not imported | `use vstd::std_specs::cmp::{PartialEqSpec, PartialEqSpecImpl};` |
| error[E0277]: the trait bound `T: vstd::std_specs::cmp::PartialEqSpecImpl` is not satisfied, at `T::obeys_eq_spec()` | the same missing import: without `PartialEqSpec` in scope, `T::obeys_eq_spec()` is looked up in `PartialEqSpecImpl` | the same `use` line. Do not follow rustc's help (add `PartialEqSpecImpl` to `T`'s bounds): that edits the frozen signature |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, printed even when the file verifies (here for `find_by_id`'s `r is None` clause); not an error. Only the `verification results:: N verified, M errors` line counts | nothing |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved. On a generic `eq_spec` it adds "expand-errors is currently limited in its support for resolving generic trait functions": just information | look at the `✘` part only |

In the trees Verus writes `v[k]` as `old(v).view().index(k)` and `x` as `old(x)` (every parameter is
printed with `old`), and the function's result as `%return`.

---

## Part 1 · `eq` (impl PartialEq for Key)

Statement: a `Key { id: u32, rev: u16 }` names a record, and two keys are the same record when their
ids match. Key's `PartialEqSpecImpl` is frozen: `obeys_eq_spec()` is `true` and `k.eq_spec(&o)` is
`k.id == o.id`. Write `eq` so that exec `==` on keys means exactly that.

### The impl that vstd checks

**R1 · `impl PartialEq for S`** on a type with a `PartialEqSpecImpl` changes the **goal list**:
vstd gives `PartialEq::eq` the ensures `Self::obeys_eq_spec() ==> r == self.eq_spec(other)`. With
`obeys_eq_spec()` true, the body must return exactly `eq_spec`, with `S`'s spec fn bodies put in.
The impl restates no contract, and the failure
points into vstd's `std_specs/cmp.rs` and at the end of `eq`'s body, not at a line of yours.
Placeholders: `Letter { code: u8 }` with `eq_spec` "`code % 32` agrees" ('A' is 65, 'a' is 97).

| Experiment | Verifier |
|---|---|
| probe `return self.code == other.code;` | ✗ unknown: postcondition not satisfied in vstd (std_specs/cmp.rs, eq's ensures), at the end of eq's body |

The probe compares codes exactly. That is too strict: `eq_spec` says 'A' and 'a' are equal, so `eq`
must say so too. A test that is too loose fails the same way: `eq` must be `eq_spec`, no more and no
less. In `Key`'s `eq`, comparing `rev` as well is the too-strict mistake.

## Part 2 · `find`

Statement: for any `T: PartialEq` with `T::obeys_eq_spec()`, return `Some(i)` with `i < v.len()`
and `v[i].eq_spec(x)`, or `None` when no element of `v` is `eq_spec`-equal to `x`. The body is
checked once, for an unknown `T`.

### Exec `==` on a generic T

**R2 · exec `a == b` on a generic `T: PartialEq`** changes the **context**: the call's ensures
gives `T::obeys_eq_spec() ==> r == a.eq_spec(&b)`. With `obeys_eq_spec()` known, `r` is
`a.eq_spec(&b)`; without it, `r` is a `bool` with no known meaning. For a generic `T`, vstd knows
**no law** of `eq_spec`: not symmetry, not even reflexivity. So `b == a` gives `b.eq_spec(&a)`,
which is a different fact. Placeholders: `a b: &T`, the result `r: bool`.

| Experiment | Verifier |
|---|---|
| off R2 `T::obeys_eq_spec(),` | ✗ postcondition `r == a.eq_spec(b),` · ✘ `old(a).eq_spec(old(b))` |
| probe `assert(a.eq_spec(b) == b.eq_spec(a));` | ✗ unknown |
| probe `assert(a.eq_spec(a));` | ✗ unknown |
| probe `return *b == *a;` | ✗ postcondition `r == a.eq_spec(b),` · ✘ `old(a).eq_spec(old(b))` |

`find`'s spec talks about `v[i].eq_spec(x)`, so the test is `v[i] == *x` (or `v[i].eq(x)`), with
`v[i]` on the left. `*x == v[i]` fails as the last probe does.

### Return at a hit

**R3 · `return Some(i);` inside a `for` loop** changes the **goal list**: at that exit the ensures
must hold, from the branch condition and the invariant. The `None` after the loop is proved from
the invariant at `i = v.len()`, so the invariant says that no position before `i` is a hit.
Placeholders: `v: &Vec<u64>`, a hit is an odd element.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|j: int\| 0 <= j < i ==> v[j] % 2 == 0,` | ✗ postcondition `r is None ==> forall\|i: int\| 0 <= i < v.len() ==> v[i] % 2 == 0,` · ✘ `old(v).view().index(i) % 2 == 0` |
| off R3 `return Some(i);` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> v[j] % 2 == 0,` |

Without the early return the loop goes on past a hit, and "no hit before `i`" stops being true.
The ensures accept any hit, not only the first: a loop with no early return that keeps the last
hit in `let mut r: Option<usize>`, with one invariant per `Option` case (`r matches Some(k) ==> k <
i && hit(k)`, `r is None ==> forall j < i, !hit(j)`), also verifies on `find`. Returning at the
first hit is shorter.

### Worked combination

**W1 · R2 + R3 for a generic `T`:** are all elements of `v` `eq_spec`-equal to `x`? Return
`false` at the first that is not. Invariant: `T::obeys_eq_spec()`, restated (loop isolation:
inside the loop the `requires` is not known, so each `==` result would be unconstrained), and
every element before `i` is `eq_spec`-equal to `x`.

| Experiment | Verifier |
|---|---|
| off W1 `T::obeys_eq_spec(),` | ✗ postcondition `b <==> forall\|j: int\| 0 <= j < v.len() ==> v[j].eq_spec(x),` · ✗ invariant maintained `forall\|j: int\| 0 <= j < i ==> v[j].eq_spec(x),` · ✘ `old(v).view().index(j).eq_spec(old(x))` |
| off W1 `forall\|j: int\| 0 <= j < i ==> v[j].eq_spec(x),` | ✗ postcondition `b <==> forall\|j: int\| 0 <= j < v.len() ==> v[j].eq_spec(x),` · ✘ `old(v).view().index(j).eq_spec(old(x))` |
| probe `if !(*x == v[i]) { return false; }` | ✗ postcondition `b <==> forall\|j: int\| 0 <= j < v.len() ==> v[j].eq_spec(x),` · ✘ `old(v).view().index(j).eq_spec(old(x))` |

Without the restated `requires` the error is the one a reversed test gives (last row): in both
cases the test's result is not `v[i].eq_spec(x)`. `find` is the same loop with the opposite
question: it stops at the first element that **is** `eq_spec`-equal, so its invariant says that
no earlier element is, and its exits are R3's `Some(i)` and `None`.
`#[verifier::loop_isolation(false)]` above the loop also makes the `requires` known inside it, and
`find` then verifies without the restated invariant. The restated invariant is the usual form.

## Part 3 · `find_by_id`

Statement: return a position whose key has the given `id`, or `None` when there is none, by calling
`find` with a probe key.

### A concrete type unfolds

**R4 · exec `==` on a concrete type** changes the **context**: `Letter`'s `PartialEqSpecImpl`
bodies are known, so `obeys_eq_spec()` is true and `eq_spec` unfolds to
`a.code % 32 == b.code % 32` by itself. `eq_spec`-equal is **not** spec `==`: 'A' and 'a' are
`eq_spec`-equal, and they are different values. To name `eq_spec` on a concrete type in a proof,
write `PartialEqSpec::eq_spec(&a, &b)` (and `<Letter as PartialEqSpec>::obeys_eq_spec()`): the
method form is ambiguous there. Placeholders: `a` is 'A' (65), `b` is 'a' (97).

| Experiment | Verifier |
|---|---|
| probe `assert(<Letter as PartialEqSpec>::obeys_eq_spec());` | ✓ known |
| probe `assert(PartialEqSpec::eq_spec(&a, &b));` | ✓ known |
| probe `assert(a.eq_spec(&b));` | ✗ unknown: rustc error E0034, multiple applicable items in scope |
| probe `assert(a == b);` | ✗ unknown |

### Worked combination

**W2 · R4 with W1:** is every letter of `v` an 'a', in either case? One call,
`w1_all_same(v, &a)`, with a probe letter `a`. Its ensures says `v[j].eq_spec(&a)`, which for
`Letter` unfolds to `v[j].code % 32 == 1`: the ensures here, with nothing to add. The probe's case
does not matter; its letter does.

| Experiment | Verifier |
|---|---|
| probe `let a = Letter { code: 97 };` | ✓ known |
| probe `let a = Letter { code: 66 };` | ✗ postcondition `b <==> forall\|j: int\| 0 <= j < v.len() ==> v[j].code % 32 == 1,` · ✘ `old(v).view().index(j).code % 32 == 1` |
| probe `assert(b ==> forall\|j: int\| 0 <= j < v.len() ==> v[j] == a);` | ✗ unknown |

`find_by_id` is the same: a probe key with the wanted `id` and any `rev`. The key found is
`eq_spec`-equal to the probe, so its `id` is the wanted one, and exec `==` on the two returns
`true`. It need not be spec `==` to the probe: its `rev` may differ (the last probe).

## Traps

- **`eq` must be `eq_spec`, exactly** (R1). Comparing `rev` too makes `eq` stricter than `eq_spec`,
  and vstd's postcondition for `eq` fails, reported in `std_specs/cmp.rs`.
- **Restate `T::obeys_eq_spec()` in the loop invariant** (W1). Inside the loop the `requires` is not
  known, and then `v[i] == *x` is a `bool` with no meaning.
- **`v[i] == *x`, not `*x == v[i]`** (R2). The second gives `x.eq_spec(&v[i])`, and for a generic
  `T` nothing says that equals `v[i].eq_spec(x)`. The failure looks exactly like a missing
  `obeys_eq_spec()`.
- **`eq_spec`-equal is not spec `==`** (R4). The key `find` returns is exec `==` to the probe (same
  `id`), but need not be spec `==` to it: its `rev` may differ.
- **`a.eq_spec(&b)` on a concrete type does not compile** (E0034, R4): write
  `PartialEqSpec::eq_spec(&a, &b)`. In generic code `v[i].eq_spec(x)` is fine.
- **Import both traits.** Without `PartialEqSpec`, `.eq_spec` gives E0599 "no method named
  `eq_spec` found for type parameter `T`", and `T::obeys_eq_spec()` gives E0277 "the trait bound
  `T: vstd::std_specs::cmp::PartialEqSpecImpl` is not satisfied". rustc then suggests adding
  `PartialEqSpecImpl` to `find`'s bounds: don't, that edits the frozen signature; add the import.
  Without `PartialEqSpecImpl`, the frozen impl does not compile.
- **Don't delete `impl PartialEq for Key`.** The frozen `PartialEqSpecImpl` needs it: rustc E0277
  "can't compare `Key` with `Key`".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| exec `==` on `S` that means `eq_spec` | `impl PartialEq for S { fn eq(&self, other: &S) -> bool { /* exactly eq_spec */ } }` | R1 |
| exec `==` on a generic `T` with a known meaning | `requires T::obeys_eq_spec()`; then `a == b` returns `a.eq_spec(&b)` | R2 |
| test against the spec's `v[i].eq_spec(x)` | `v[i] == *x` (element on the left) | R2 |
| stop a scan at the first hit | `if hit { return Some(i); }`, `invariant forall\|j: int\| 0 <= j < i ==> !hit(j)` | R3 |
| the `requires` inside the loop | restate `T::obeys_eq_spec()` in the invariant | W1 |
| name `eq_spec` on a concrete type | `PartialEqSpec::eq_spec(&a, &b)`, `<S as PartialEqSpec>::obeys_eq_spec()` | R4 |
| search with a custom equality | a probe value whose irrelevant fields are anything; the result is `eq_spec`-equal, not spec `==` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
