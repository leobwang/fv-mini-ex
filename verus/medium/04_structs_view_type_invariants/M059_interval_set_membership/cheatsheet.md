# M059 · Interval set: membership and validation: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R4 is two
functions, `r4_all_ok` and `r4_from_list`). Toggle its step, save, and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `Vec` and its view `v@`, `spec fn`, `proof fn`, `forall`/`exists`; Rust modules
(`mod m { pub … }`, private fields); `impl View` and `self@` (E088); `use_type_invariant` (E089);
what a type invariant must allow and rule out (E090). **New here:** an `ISet<int>` view built with
`ISet::new`, a named membership predicate as the trigger of an `exists`, asserting a witness, the
"nothing matches so far" loop invariant, a validation scan before a struct literal, and mentioning a
term so that a `forall` fires.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M059` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at that return does not imply that clause | at a `return true`: a witness assert (R1); at the final `false`: the scan invariant (R2); in a method: `use_type_invariant` (R3) |
| a ✘ on `….view().contains(…)` | the `exists` inside the `ISet` view was not proved (or not ruled out) | R1's witness, or R2's invariant |
| assertion failed | the asserted fact is not known there; the tree shows which part | the step that would supply it (R3 for a field bound from `inv`) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body, often an assert that mentions a missing term (R5) |
| constructed value may fail to meet its declared type invariant | a struct literal whose fields are not known to satisfy `inv`; the ✔/✘ tree shows the failing conjunct with `tmp%` for the new value | build only after a check that proves `inv` (R4) |
| type invariant function … is not visible to this program point | `use_type_invariant` outside the struct's module | work from the `ensures` of the module's pub fns |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; or mark the term with `#[trigger]` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)` and
`s@` as `s.view()`; `old(x)` is `x` as passed in.

---

## Part 1 · `contains`

Statement: an `IntervalSet` holds a private `Vec` `iv` of pairs `(lo, hi)` of `u64`, each the
half-open interval `[lo, hi)`: the integers `x` with `lo <= x < hi`, which the given
`in_iv(p, x)` states. Its view `s@` is `cov(iv@)`, an `ISet<int>` (a set of integers that may be
infinite, built by `ISet::new(|x| P(x))`, so that `s@.contains(y)` is `P(y)`); here `P(x)` is
`exists|i| 0 <= i < iv.len() && in_iv(iv[i], x)`. `contains(x)` returns whether `x` is in the set:
`r == self@.contains(x as int)`. The type invariant is not needed for it.

### Proving an `exists`: name the witness

**R1 · `assert(stocks(s[i], x));`** changes the **context**: it puts the term `stocks(s[i], x)` in
play. An `exists|i| … stocks(s[i], x)` in a goal is proved only from such a term, its trigger: the
verifier needs an index, and it looks for one only among the `stocks` terms it has seen. Knowing the
bounds of jar `i` (the fields, the `if` test) is not enough: the view marks the named test
(`stocks`, `in_iv`) as the trigger, so only a line that writes that test supplies it. This is a
cost of the named form: with the bounds written inline in the exercise's view and
`#[trigger] s[i].1`, the `if` test's `self.iv[i].1` would itself be the trigger term and
`contains` verifies with no witness line (measured). The topic freezes the named `in_iv` anyway,
because the `ISet` equalities of the later interval hard problem need it. Placeholders: a pantry `Shelf` of jars `(label, count)`, view: the labels in stock,
`stocks(j, x) = j.0 == x && 0 < j.1`.

| Experiment | Verifier |
|---|---|
| probe `assert(self@.contains(self.jars@[i as int].0 as int));` | ✗ assertion `assert(self@.contains(self.jars@[i as int].0 as int));` |
| off R1 `assert(stocks(self.jars@[i as int], self.jars@[i as int].0 as int));` | ✗ postcondition `self@.contains(self.jars@[i as int].0 as int),` |

The probe sits above the step: the `requires` give both facts that make up `stocks`, yet the
membership is not known until the step names the term.

### Ruling out an `exists`: nothing matches so far

**R2 · a loop invariant `forall|k| 0 <= k < i ==> !P(k)`** changes the **goal list**: it must hold
before the loop and after each pass, and after the loop (`i == s.len()`) it rules out every index,
which proves `!exists|k| P(k)` at the final `false`. `P` may use the view's named predicate or
its unfolded body: `in_iv` is an `open spec fn`, so `!in_iv(self.iv@[k], x)` and
`!(self.iv@[k].0 <= x && x < self.iv@[k].1)` both verify in the exercise (measured); the named one
reads better. Placeholders: `r2_any_full` asks
whether some jar holds at least `q` items; its `exists` is about `s@[k].1 >= q`, a term the `if`
test already produces, so its `true` branch needs no R1 step.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|k: int\| 0 <= k < i ==> #[trigger] s@[k].1 < q,` | ✗ postcondition `false` · ✘ `r` |

### Putting R1 and R2 together

`contains` needs both: R2's invariant over the intervals scanned so far, written with `in_iv` (or
its unfolded bounds), for the final `false`, and R1's witness assert at the `return true`. The guide
has no worked scan of this kind; the SKELETON gives the order.

## Part 2 · `lowest`

Statement: `lowest()` returns the least element of the set: `Some(m)` with `m` in the set and
`m <= y` for every `y` in it, or `None` when the set has no element. The frozen invariant
`valid(iv@)` says that every interval is non-empty (`lo < hi`) and that for `i < j`, interval `i`
ends before interval `j` starts (`iv[i].1 < iv[j].0`).

### Using the invariant of a Vec-backed struct

**R3 · `proof { use_type_invariant(self); }`** changes the **context**: from that line on, `inv` of
`self` is known, with every `forall` in it. Before it nothing is known about the `Vec`'s entries,
although every value satisfies `inv`. Inside the module the closed view's body is known too, so
`self@.contains(y)` unfolds to the named predicate. Placeholders: `Shelf`, `inv` =
`shelf_ok(jars@)`: no empty jar, labels strictly increasing pairwise; `r3_first_count` returns the
first jar's count, which is not 0.

| Experiment | Verifier |
|---|---|
| probe `assert(self.jars@[0].1 > 0);` | ✗ assertion `assert(self.jars@[0].1 > 0);` |
| off R3 `proof { use_type_invariant(self); }` | ✗ postcondition `c > 0,` |
| probe `assert(self.jars.len() >= 2 ==> self.jars@[0].0 < self.jars@[1].0);` | ✓ known |

The first probe sits above the step. The last one, after it, shows that the pairwise `forall` of
the invariant is known as well, for any two positions, not only for neighbours.

### Worked combination

**W1 · R3 + R1:** does the shelf stock two different labels,
`r <==> exists|a, b| self@.contains(a) && self@.contains(b) && a < b`? With the invariant, that
is "at least two jars". For `true`, R1's `stocks` assert for jars 0 and 1 proves each label is in
the view, and one more assert names both memberships: those `contains` terms are what the outer
`exists|a, b|` is proved from. For `false` no line is needed.

| Experiment | Verifier |
|---|---|
| off W1 `proof { use_type_invariant(self); }` | ✗ assertion `assert(stocks(self.jars@[0], self.jars@[0].0 as int));` · ✗ assertion `assert(stocks(self.jars@[1], self.jars@[1].0 as int));` · ✘ `0 < self.jars.view().index(0).1` |
| off W1 `assert(stocks(self.jars@[0], self.jars@[0].0 as int));` | ✗ assertion `assert(self@.contains(self.jars@[0].0 as int) && self@.contains(self.jars@[1].0 as int));` · ✘ `self.view().contains(self.jars.view().index(0).0)` |
| off W1 `assert(stocks(self.jars@[1], self.jars@[1].0 as int));` | ✗ assertion `assert(self@.contains(self.jars@[0].0 as int) && self@.contains(self.jars@[1].0 as int));` · ✘ `self.view().contains(self.jars.view().index(1).0)` |
| off W1 `assert(self@.contains(self.jars@[0].0 as int) && self@.contains(self.jars@[1].0 as int));` | ✗ postcondition `r <==> exists\|a: int, b: int\| self@.contains(a) && self@.contains(b) && a < b,` · ✘ `(exists a, b old(self).view().contains(a) && old(self).view().contains(b) && a < b)` |

`lowest` uses the same two entries on a different question: an `Option`, one witness, and a least
element instead of a pair. Whether its `forall|y|` half needs a line depends on which form of the
order the invariant states; try it without one first.

## Part 3 · `from_vec`

Statement: `from_vec(v)` takes a `Vec` of pairs by value and returns `Some(s)` with
`s@ == cov(v@)`, or `None`, and `None` only when `!valid(v@)`. So a valid `v` must give `Some`.
The literal `IntervalSet { iv: v }` is checked against `inv`, so it can be built only for a valid
`v`. (The spec does not forbid `Some` for an invalid `v`, as long as the returned set has the same
coverage, for example an empty list when `v` holds only empty intervals; the simple solution just
returns `None`.)

### Check first, then build

**R4 · a validation scan** checks at run time what the invariant states. Its loop invariants are
the invariant's conjuncts restricted to the first `i` entries; they change the **goal list** (each
pass must keep them) and at `i == v.len()` they are the invariant itself. A `return` at a failed
check needs no step: the entry that failed is a counterexample. A struct literal adds the goal
`inv` of the new value, so build it only where that check has succeeded (`r4_from_list`).
Placeholders: `r4_all_ok(v)`, with `ok <==> shelf_ok(v@)`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|k: int\| 0 <= k < i ==> #[trigger] v@[k].1 > 0,` | ✗ postcondition `ok <==> shelf_ok(v@),` · ✘ `shelf_ok(old(v).view())` · ✘ `old(v).view().index(i).1 > 0` |
| off R4 `forall\|k: int, l: int\| 0 <= k < l < i ==> #[trigger] v@[k].0 < #[trigger] v@[l].0,` | ✗ postcondition `ok <==> shelf_ok(v@),` · ✘ `old(v).view().index(i).0 < old(v).view().index(j).0` |
| probe `return Some(Shelf { jars: v });` | ✗ unknown: constructed value may fail to meet its declared type invariant |

The probe sits at the top of `r4_from_list`, before the check: the ✔/✘ tree marks both conjuncts
of `shelf_ok` with `tmp%` for the new value. In the guide the check compares neighbours, and the
pairwise invariant still reaches entry `i` by itself: the neighbour test mentions `v@[i - 1].0`,
which is the term the pairwise fact at `(k, i - 1)` needs. In the exercise the test is
`v[i - 1].1 >= v[i].0`, so that term is missing (R5).

### Mention a term so a `forall` fires

**R5 · `assert(s[j].0 <= s[j].1);`** (a fact already known) changes the **context**: it puts the
term `s[j].0` in play, and a `forall` whose trigger includes that term can now be used at `j`.
A `forall` in the context is used only at terms that appear; a chain `a < b <= c < d` through an
entry that nothing mentions fails until a line mentions it. Placeholders: volumes of an
encyclopedia, volume `k` holding pages `s[k].0` to `s[k].1`; the first `n - 1` volumes are in page
order pairwise, and volume `n - 1` starts after volume `n - 2` ends.

| Experiment | Verifier |
|---|---|
| probe `assert(s[0].1 < s[n - 1].0);` | ✗ assertion `assert(s[0].1 < s[n - 1].0);` |
| off R5 `assert(s[n - 2].0 <= s[n - 2].1);` | ✗ postcondition `forall\|k: int\| 0 <= k < n - 1 ==> #[trigger] s[k].1 < s[n - 1].0,` |

In `from_vec` the new pairs `(k, i)` come through interval `i - 1`:
`v[k].1 < v[i - 1].0 < v[i - 1].1 < v[i].0`. Without a line that mentions `v@[i - 1].0`, the
pairwise invariant fails with "invariant not satisfied at end of loop body".

## Traps

- **The invariant is not assumed by itself** (R3). Every `IntervalSet` satisfies `valid`, but
  Verus adds it to the context only at a `use_type_invariant` line; `lowest` needs it for `lo < hi`
  of interval 0. `contains` does not need it.
- **A true `if` test is not a witness** (R1). `self.iv[i].0 <= x && x < self.iv[i].1` is exactly
  `in_iv`, but the view's `exists` fires only on an `in_iv` term: assert it before `return true`.
- **Check before you build** (R4). `Some(IntervalSet { iv: v })` without the scan fails with
  "constructed value may fail to meet its declared type invariant"; a too-weak loop invariant
  (neighbours only, `v[k - 1].1 < v[k].0`) fails the same way at the literal after the loop, with
  ✘ on valid's pairwise conjunct.
- **Neighbour checks, pairwise invariant** (R5). The check looks at `v[i - 1]` only; the chain to
  older intervals runs through `v[i - 1].0`, which no line mentions until you do.
- **No overflow to guard here.** `lo <= x && x < hi` has no arithmetic. Code that computes
  `hi - lo` or `x - lo` must test first (`x >= lo && x - lo < len`), never subtract and then compare.
- **How a type invariant constrains mutation** (pinned Verus): a `&mut` call on a field
  (`self.iv.push(p)`) is rejected unless the called fn is marked `no_unwind` ("this function call
  takes a &mut ref of a field of a datatype with a user-defined type invariant; thus, this function
  should be marked no_unwind"); `Vec::push` is not, so `push` is out. An IndexMut write is checked before the store, and
  updates through an invalid state use swap-and-rebuild. `from_vec` avoids all of it: it checks
  the `Vec` it owns and builds the struct once.
- **The client sees only contracts.** Outside `mod intervals` the view's body and `inv` are
  hidden, so the frozen `client` verifies from `from_vec`'s and `contains`' `ensures` alone.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a set of integers as a view | `type V = ISet<int>;` with `ISet::new(\|x: int\| P(x))` | R1 |
| prove `s@.contains(x)` (an `exists`) | `assert(pred(s[i], x));` with the view's named predicate | R1 |
| prove `!s@.contains(x)` after a scan | `invariant forall\|k: int\| 0 <= k < i ==> !pred(s[k], x)` | R2 |
| use the invariant of `&self` | `proof { use_type_invariant(self); }` | R3 |
| build a type-invariant value from input | scan with the invariant's conjuncts on the first `i` entries, then the literal | R4 |
| reject invalid input | `return None;` at the failed check (the entry is the counterexample) | R4 |
| make a `forall` fire at entry `j` | `assert(…s[j].0…);` mentioning the trigger term | R5 |
| prove an `exists` over view members | `assert(pred(s[i], x));` for each witness, then `assert(s@.contains(a) && s@.contains(b));` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
