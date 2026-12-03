# M038 · Filter evens: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants,
`u32`/`u64`/`usize`, `Vec` and its view `v@`, `Vec::new`/`push`, `spec fn`, `proof fn`, `assert`
and `=~=` on sequences. **New here:** vstd's `Seq::filter` with a spec closure as the predicate,
`reveal(Seq::filter)` (filter is opaque) and how far a reveal reaches in a loop, the prefix
invariant over `v@.subrange(0, i as int)`, and closing it with `=~=` after the loop.
**Seq notation:** `s.subrange(a, b)` is `s[a..b)`, the elements `a` to `b-1` (`a`, `b` are `int`), so
`v@.subrange(0, i as int)` is the first `i` elements of `v`; `s.last()` is `s[s.len()-1]`;
`s.drop_last()` is `s` without it; `s.push(x)` is `s` with `x` appended.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M038` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on a clause with `s.filter(…)` | the verifier cannot see what the filter is: it is opaque, its argument is not syntactically the sequence it knows about, or the invariant's closure is written differently from the spec's | `reveal(Seq::filter);` (R1), the prefix step (R2), `=~=` to replace the argument (R3), or copy the spec's closure text into the invariant (R1) |
| `datatype is opaque here`, under an `=~=` line of the ✔/✘ tree | `--expand-errors` cannot split this `Seq` equality into smaller parts; it is **not** about `Seq::filter` being opaque, and a `reveal` does not fix it | see the row above |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a reveal **inside** the body (R1, W1) and the prefix step (R2) |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values or the invariant at `i = 0` |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `==` on sequences as `=~=`, `v@` as `v.view()`, `v.len()` as
`spec_vec_len(v)` and `v[k]` as `v.view().index(k)`; `old(v)` is `v` at the start of the function.
Every failed postcondition in this exercise (the stub, a missing R3 step, a differently written
closure) shows the same tree: `r.view() =~= old(v).view().filter((|x| x % 2 == 0))` followed by
`datatype is opaque here`.

---

## Part 1 · `evens`

Statement: return a new `Vec<u64>` `r` whose view is `v@.filter(|x: u64| x % 2 == 0)`: the even
elements of `v`, in their order in `v`. `s.filter(p)` is vstd's `Seq::filter`, and
`|x: u64| x % 2 == 0` is a spec closure, a predicate written inline.

### Filter and reveal

**R1 · `reveal(Seq::filter);`** changes the **context**. vstd's `Seq::filter` is **opaque**: outside
a reveal the verifier knows only a few library facts about it (the filter of an empty sequence is
empty; a filter is no longer than its sequence), not its definition. After the reveal it may unfold
the definition one level. That definition peels off the **last** element: `s.filter(p)` is
`s.drop_last().filter(p)`, with `s.last()` pushed on when `p(s.last())` holds. The predicate is a
spec closure; the verifier compares closures by their **form** after Verus's own simplification
(constant folding, parentheses), not by their meaning. Renaming the bound variable gives the same
closure, but a different body that means the same thing (`x <= 99`, `100 > x`) does not: copy the
spec's closure.
Placeholders: `s: Seq<u32>` with `s.len() > 0`, the predicate `|x: u32| x < 100`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.filter(\|x: u32\| x < 100).len() <= s.len());` | ✓ known |
| probe `assert(s.filter(\|x: u32\| x < 100) == s.filter(\|y: u32\| y < 100));` | ✓ known |
| probe `assert(s.filter(\|x: u32\| x < 100) == s.filter(\|x: u32\| x <= 99));` | ✗ unknown |
| off R1 `reveal(Seq::filter);` | ✗ postcondition `s.filter(\|x: u32\| x < 100) == if s.last() < 100 {` |

The first probe is a library fact, known without a reveal. The third asks about two closures that
agree on every `u32` but are written differently: the verifier treats them as different predicates.

**R2 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**.
To unfold the filter of the prefix `s[0..k+1)` one level, the verifier needs "the longer prefix
without its last element is the shorter prefix". Even with filter revealed it does not see that by
itself: `=~=` makes it compare the two sequences element by element (extensionality), and then the
unfolding of R1 applies. Placeholders: `s: Seq<u32>`, `k: int` with `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `s.subrange(0, k + 1).filter(\|x: u32\| x < 100) == if s[k] < 100 {` |

### The prefix invariant

**R3 · `invariant r@ == F(v@.subrange(0, i as int))`** changes the **goal list**: it must hold at
`i = 0` and be kept by each pass, and in exchange it is known after the loop, at `i = v.len()`. But
then it speaks about `v@.subrange(0, v.len() as int)`, not `v@`. When the postcondition applies a
function such as `filter` to `v@`, the verifier does not replace one by the other by itself:
**`assert(v@.subrange(0, v.len() as int) =~= v@);`** changes the **context** and closes the gap.
Placeholders: `v: &Vec<u32>`, a copy `r: Vec<u32>`, the predicate `|x: u32| x < 100`.

| Experiment | Verifier |
|---|---|
| off R3 `r@ == v@.subrange(0, i as int),` | ✗ postcondition `r@.filter(\|x: u32\| x < 100) == v@.filter(\|x: u32\| x < 100),` |
| probe `assert(r@ == v@.subrange(0, v.len() as int));` | ✓ known |
| probe `assert(r@.filter(\|x: u32\| x < 100) == v@.filter(\|x: u32\| x < 100));` | ✗ unknown |
| off R3 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `r@.filter(\|x: u32\| x < 100) == v@.filter(\|x: u32\| x < 100),` |

The first probe is the invariant at `i = v.len()`; the second is the postcondition, still out of
reach until the `=~=` step.

### Worked combination

**W1 · R3 + R1 + R2:** count the elements of `v` below 100, as the length of a filter, with a
running count `c: usize`. Invariant: `c` is the filter length of the scanned prefix. Body: reveal
filter and unfold the prefix one element, in a proof block **inside** the loop body. A reveal above
the loop (the guide has one) does not reach the body: inside a loop only the invariant and the
loop's own facts are known. After the loop, the scanned prefix is all of `v`. No overflow bound is
needed for `c + 1`: from the invariant, the library fact "a filter is no longer than its sequence"
gives `c <= i`. Without the invariant that bound is gone too, so the `+ 1` may overflow; the two
`✘` lines are Verus checking both possible sizes of `usize` (32 and 64 bits).

| Experiment | Verifier |
|---|---|
| off W1 `c == v@.subrange(0, i as int).filter(\|x: u32\| x < 100).len(),` | ✗ overflow `c = c + 1` · ✗ postcondition `c == v@.filter(\|x: u32\| x < 100).len(),` · ✘ `c + 1 < 4294967296` · ✘ `c + 1 < 18446744073709551616` |
| off W1 `reveal(Seq::filter);` | ✗ invariant maintained `c == v@.subrange(0, i as int).filter(\|x: u32\| x < 100).len(),` |
| off W1 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ invariant maintained `c == v@.subrange(0, i as int).filter(\|x: u32\| x < 100).len(),` |
| off W1 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `c == v@.filter(\|x: u32\| x < 100).len(),` |
| probe `assert(c == v@.filter(\|x: u32\| x <= 99).len());` | ✗ unknown |

The probe is the postcondition with the closure written differently (`x <= 99`): it fails even
after the loop is fully proved. The exercise builds a `Vec` with `push` instead of counting, so its
invariant is about the filtered sequence itself, not its length.

## Traps

- **Copy the spec's closure into your invariant** (R1). Closures are compared by their form after
  Verus's own simplification, not by meaning. `|y: u64| y % 2 == 0` is fine (only the variable is
  renamed), but `|x: u64| x % 2 != 1` is a different predicate to the verifier, and the
  postcondition then fails even though the loop is right.
- **`datatype is opaque here` in the tree is not a request to reveal.** It is `--expand-errors`
  saying it cannot split the `Seq` equality further; the cause is one of the rows of
  "Reading the verifier output".
- **`Seq::filter` is opaque** (R1). Without `reveal(Seq::filter)` the invariant is "not satisfied at
  end of loop body", even though it is true.
- **Reveal inside the loop body** (W1). A reveal above the loop does not reach the body.
- **`filter` peels off the last element** (R2). Unfolding it on `v@.subrange(0, i + 1)` needs the
  `drop_last() =~=` step.
- **After the loop the invariant is about `v@.subrange(0, v.len() as int)`** (R3). Assert it `=~=`
  `v@`, or the postcondition fails.
- **`subrange` takes `int`.** In spec code `i + 1` on a `usize` is already an `int`, but a bare `i`
  is a `usize`: write `v@.subrange(0, i as int)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a predicate on elements | the spec closure `\|x: u64\| x % 2 == 0`, copied from the spec everywhere | R1 |
| the definition of `s.filter(p)` | `reveal(Seq::filter);` (in exec code: `proof { reveal(Seq::filter); }`, inside the loop body) | R1 |
| unfold the filter of a prefix one element | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R2 |
| "the result so far is F of the scanned prefix" | `invariant r@ == F(v@.subrange(0, i as int))` | R3 |
| the prefix of length `v.len()` is `v@` | `assert(v@.subrange(0, v.len() as int) =~= v@);` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
