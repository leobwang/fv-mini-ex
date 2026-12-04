# M248 · Fill against one price level, time priority: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with
invariants, `u8`/`u32`/`u64`/`usize`, `Vec` and its view `v@`, `Seq`, `spec fn`, `proof fn`. From
M037: `Vec::new`/`push`, loop isolation of `requires`, widening with `as u64`, unfolding a
last-element spec fn with `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`.
**New here:** a `while` whose condition reads `v[i]` behind `i < n &&`, a Vec described as a prefix
(`w@ == v@.subrange(0, i)`) or as "head, then a copied part" with a ghost variable, a lemma for a
spec fn after `push`, an exact narrowing cast, and restating a fact from before a loop.
Domain words: a **price level** is the queue of orders resting at one price; **time priority**
means the earliest order trades first; a **fill** is the number of shares taken from one order;
the **remainder** of a partly filled order stays on the level, at the front.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M248` checks that.
To try a step of the exercise on its own, copy the file and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| invariant not satisfied before loop | the invariant is false on entry. Here it is usually a sum the code before the loop changed by a `push` without telling the verifier | the R5 lemma call before that push, and R3 on the prefix of `resting` |
| invariant not satisfied at end of loop body | invariant + loop condition, then one pass of the body, do not give the invariant again | a step in the body (R3, R5), or a missing invariant that the kept one needs (R7) |
| postcondition not satisfied, ✘ `w.view() =~= old(v).view().subrange(0, spec_vec_len(w))` | a sequence equality the verifier could not show, here because `i <= v.len()` was not in the invariant and `subrange(0, i)` past the end means nothing | add the bound to the invariant (R1, W1) |
| postcondition not satisfied, ✘ `sum(r.0.view()) == …` with ✘ on a whole-sequence sum | the sums are known for the prefix `resting@.subrange(0, n)`, not for `resting@` | `assert(resting@.subrange(0, n as int) =~= resting@);` after the loop (R3) |
| precondition not satisfied, at `v[i]` | the index is not known to be `< v.len()` | test `i < n` first, on the left of `&&` (R1) |
| possible arithmetic underflow/overflow, ✘ `0 <= left - clip(u64, x)` | an exec `-` where the right side may be larger | subtract only where a test or the loop condition says it fits (R4) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. A failed invariant prints no tree |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v@` as `v.view()`, `v[k]` as
`v.view().index(k)`, `x as u64` as `clip(u64, x)`, and `old(x)` for the parameter `x` as passed
in. `r.0`, `r.1` are the two Vecs of the returned pair, and `=~=` is a sequence equality compared
element by element.

---

## Part 1 · `fill_level`

Statement: `resting` holds the open sizes (shares, each > 0) of the orders at one price, oldest
first. An incoming order for `q` shares fills them in that order. `fill_level` returns
`(fills, rest)`: `fills[i]` is what order `i` gave, every fill is > 0, all are full except perhaps
the last, and `rest` is the level afterwards, `level_after(resting@, fills@)`: the last touched
order's remainder if it was filled only partly, then the untouched orders. The total filled is
`min(q, sum(resting@))`, and `sum(fills) + sum(rest) == sum(resting)`. `sum` peels off the last
element: `sum(s) == sum(s.drop_last()) + s.last()`.

The guide works on `weight(s)`, the same kind of last-element sum over `Seq<u8>` (parcels on a
truck), never on orders.

### Scanning while the next entry qualifies

**R1 · `while i < n && P(v[i])`** changes the **goal list** and the **context**. The right side of
`&&` is evaluated knowing the left side is true, so the read `v[i]` is in bounds there; in the other
order it is not. After the loop the verifier knows the invariant and the negated condition,
`!(i < n && P(v[i]))`: the scan reached the end, or it stopped at an entry that fails `P`. A
`while` needs `decreases` (here `n - i`). Placeholders: `v: &Vec<u8>`, the threshold `t: u8`, the
result `i: usize`.

| Experiment | Verifier |
|---|---|
| off R1 `forall\|k: int\| 0 <= k < i ==> v[k] <= t,` | ✗ postcondition `forall\|k: int\| 0 <= k < i ==> v[k] <= t,` · ✘ `old(v).view().index(k) <= old(t)` |
| probe `assert(i == v.len() \|\| v[i as int] > t);` | ✓ known |
| probe `let bad = v[i] <= t && i < v.len();` | ✗ precondition `let bad = v[i] <= t && i < v.len();` |

The second probe sits after the loop, where `i == v.len()` is possible: `v[i]` comes first, before
anything tests `i`.

### A Vec that is a prefix

**R2 · `invariant w@ == v@.subrange(0, i as int)`** changes the **goal list**: a Vec built by pushing
`v[0]`, `v[1]`, … is described as a whole, as the prefix of `v` scanned so far. After
`w.push(v[i])` the verifier proves `w@ == v@.subrange(0, i + 1)` by itself (a sequence equality in
an invariant is compared element by element), so the body needs no step. Placeholders:
`v: &Vec<u8>`, the length `m <= v.len()`, the result `w`.

| Experiment | Verifier |
|---|---|
| off R2 `w@ == v@.subrange(0, i as int),` | ✗ postcondition `w@ == v@.subrange(0, m as int),` |

### Unfolding the sum of a prefix

**R3 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**, as
in M037. `weight` (and the exercise's `sum`) peels off the last element, so unfolding
`weight(s.subrange(0, k + 1))` one step needs "the longer prefix without its last element is the
shorter prefix", which `=~=` makes the verifier check element by element. The same move at the end
of a scan, `assert(s.subrange(0, s.len() as int) =~= s);`, turns a fact about the full prefix into
one about `s`. Placeholders: `s: Seq<u8>`, `k: int` with `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| off R3 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `weight(s.subrange(0, k + 1)) == weight(s.subrange(0, k)) + s[k],` |

### Subtracting and narrowing safely

**R4 · exec `left - x` and `left as u8`** change the **goal list** and the **context**. An exec `-`
on an unsigned type adds an underflow goal, which a test such as `if (x as u64) <= left` (or a
loop condition) discharges. A narrowing cast is exact only where the value is known to fit: in the
else branch `left < x <= 255`, so `left as u8 == left` is known. Placeholders: `left: u64`,
`x: u8` (`u32` in the exercise, so the partial fill `left as u32` is exact because
`left < resting[i]`).

| Experiment | Verifier |
|---|---|
| probe `let bad: u64 = left - x as u64;` | ✗ overflow `let bad: u64 = left - x as u64;` · ✘ `0 <= left - clip(u64, x)` |
| probe `assert(left as u8 == left);` | ✓ known |

### The sum after a push

**R5 · a lemma `weight(s.push(x)) == weight(s) + x`** changes the **context** where it is called. After
`w.push(x)`, `w@` is the old `w@` with `x` appended, and the spec fn peels off exactly that element.
Prove the lemma once (its body is R3's `=~=` on `s.push(x).drop_last()`), then call it before each
push with the Vec's view **before** the push: `proof { lemma_weight_push(w@, x); } w.push(x);`. The
call also covers an empty `w`: there the caller only has to unfold the sum of the empty sequence
once, within the verifier's default of one unfolding.
Placeholders: `s: Seq<u8>`, `x: u8`, the Vec `w` with two pushes `a`, `b`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(s.push(x).drop_last() =~= s);` | ✗ postcondition `weight(s.push(x)) == weight(s) + x,` |
| off R5 `proof { lemma_weight_push(w@, a); }` | ✗ postcondition `weight(w@) == a + b,` |
| off R5 `proof { lemma_weight_push(w@, b); }` | ✗ postcondition `weight(w@) == a + b,` |

### Appending to a Vec that already has entries

**R6 · `let ghost head = w@;` with `invariant w@ == head + v@.subrange(k as int, j as int)`** changes
the **goal list**. The ghost variable names the entries that were there before the loop, so the
invariant can say "what was there, then the part copied so far". As in R2 the verifier keeps it
after a push without help, and at `j == v.len()` it is the whole suffix. Placeholders: the starting
Vec `w0`, `v: &Vec<u8>`, the start `k <= v.len()`.

| Experiment | Verifier |
|---|---|
| off R6 `w@ == head + v@.subrange(k as int, j as int),` | ✗ postcondition `w@ == w0@ + v@.subrange(k as int, v.len() as int),` |

### A fact from before the loop

**R7 · restating a fact in the invariant** changes the **context** inside a loop. Loop isolation
(M037 R3) hides not only the `requires` but every fact proved before the loop, even about a
variable the loop never changes. Here `x > 5 ==> d == 1` holds after the `let`, and the invariant
`x > 5 ==> c == i` needs it to survive `c = c + d`. Restate it; after the loop it is known again
anyway. Placeholders: `n: u32`, `x: u64`, the step `d: u64`, the count `c`.

| Experiment | Verifier |
|---|---|
| off R7 `x > 5 ==> d == 1,` | ✗ invariant maintained `x > 5 ==> c == i,` |

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** load parcels onto a truck in order while the next one still fits in
the capacity left. The condition reads `v[i]` behind `i < v.len() &&` (R1); the loaded Vec is the
prefix scanned so far (R2); the weight of that prefix plus `left` is `cap`, unfolded one parcel per
pass (R3); the loop condition makes `left - v[i]` safe (R4).

| Experiment | Verifier |
|---|---|
| off W1 `i <= v.len(),` | ✗ postcondition `w@ == v@.subrange(0, w.len() as int),` · ✗ postcondition `w.len() < v.len() ==> weight(w@) + v[w.len() as int] > cap,` · ✘ `w.view() =~= old(v).view().subrange(0, spec_vec_len(w))` |
| off W1 `w@ == v@.subrange(0, i as int),` | ✗ postcondition `w@ == v@.subrange(0, w.len() as int),` · ✘ `weight(w.view()) <= old(cap)` |
| off W1 `weight(v@.subrange(0, i as int)) + left == cap,` | ✗ postcondition `weight(w@) <= cap,` · ✘ `weight(w.view()) + old(v).view().index(spec_vec_len(w)) > old(cap)` |
| off W1 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ invariant maintained `weight(v@.subrange(0, i as int)) + left == cap,` |

**W2 · R2 + R3 + R5:** split `v` at `k` into a front part (R2's prefix) and a back part, and show
that the two weights add up to the whole. The back part is built by push with the running total
"front + back so far == weight of the prefix scanned so far", kept by R3 on the prefix and the R5
lemma at the push. After the loop the scanned prefix is all of `v` (R3).

| Experiment | Verifier |
|---|---|
| off W2 `weight(front@) + weight(back@) == weight(v@.subrange(0, j as int)),` | ✗ postcondition `weight(r.0@) + weight(r.1@) == weight(v@),` |
| off W2 `assert(v@.subrange(0, j + 1).drop_last() =~= v@.subrange(0, j as int));` | ✗ invariant maintained `weight(front@) + weight(back@) == weight(v@.subrange(0, j as int)),` |
| off W2 `proof { lemma_weight_push(back@, v[j as int]); }` | ✗ invariant maintained `weight(front@) + weight(back@) == weight(v@.subrange(0, j as int)),` |
| off W2 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `weight(r.0@) + weight(r.1@) == weight(v@),` |

The exercise is W1 with the shares still wanted as the capacity, then one step W1 does not have:
a partial fill of the next order (R4's exact cast, two pushes, each with the R5 lemma), then W2's
loop copying the untouched orders into `rest`, which already holds the remainder (R6's ghost
head). That loop also keeps the min clause with `resting` cut at `j`, and to keep it the loop needs
one fact known by the end of the partial step, restated (R7): whenever orders remain (`k < n`),
`q` is used up. That holds also when the partial step was skipped because the whole fills used up
`q` exactly, so it says nothing about a partial fill.

## Traps

- **A boundary is part of the spec.** The scan takes an order whole only while
  `resting[i] <= left`; with `<` an order of exactly `left` shares becomes a "partial" fill equal to
  the whole order, and `rest` gets a remainder of 0, which `level_after` does not have:
  "postcondition not satisfied", ✘ on the `level_after` clause.
- **"Fill nothing" must fail.** `(Vec::new(), Vec::new())` breaks the min clause and the
  `level_after` clause: the spec pins both Vecs exactly.
- **Read `resting[i]` behind `i < n &&`** (R1). In the other order the read may be out of bounds.
- **Exec `-` can underflow** (R4): `left - resting[i] as u64` is safe only under the loop condition,
  and `resting[i] - left as u32` only where `left < resting[i]`.
- **A bare `drop_last` assert falls one unfolding short on an empty Vec.** Before the first push to
  `rest`, `assert(rest@.push(x).drop_last() =~= rest@)` leaves `sum(rest@)` unknown ("invariant not
  satisfied before loop"): the verifier would have to unfold the sum of the one-entry `rest` and
  then the sum of the empty sequence, two unfoldings in a row, and it does only one by default.
  With the R5 lemma call the caller unfolds only the sum of the empty sequence, once; the call
  works for an empty and a non-empty Vec alike.
- **Facts from before a loop are hidden inside it** (R7). The copy loop does not touch `fills`, but
  what is known about `sum(fills@)` by the end of step 2 (`q` is used up whenever orders remain,
  whether or not step 2 ran) is gone inside the loop until you restate it.
- **The last sum is over a prefix** (R3). After the copy loop the facts are about
  `resting@.subrange(0, n)`; one `=~=` with `resting@` turns them into the postconditions.
- **`r.0.len() - 1` in the spec is an `int`**, so it is `-1` for no fills, and the time-priority
  clause is then empty, not an underflow.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| loop while the next entry qualifies | `while i < n && (v[i] as u64) <= left invariant … decreases n - i { … }` | R1 |
| after the loop: why it stopped | `!(i < n && …)` is known: `i == n` or the entry failed the test | R1 |
| "w is the prefix scanned so far" | `invariant w@ == v@.subrange(0, i as int)` | R2 |
| unfold a last-element sum on a prefix | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R3 |
| a fact about the full prefix as one about `s` | `assert(s.subrange(0, s.len() as int) =~= s);` | R3 |
| subtract without underflow | only under a test or loop condition `x <= left` | R4 |
| an exact narrowing cast | `left as u32` where `left < (some u32)` is known | R4 |
| the sum after a push | `proof { lemma_sum_push(w@, x); } w.push(x);` with the lemma body `assert(s.push(x).drop_last() =~= s);` | R5 |
| "head, then the copied part" | `let ghost head = w@;` and `invariant w@ == head + v@.subrange(k as int, j as int)` | R6 |
| a fact from before the loop, inside it | restate it in the invariant | R7 |
| a running "nothing lost" total | `invariant weight(a@) + weight(b@) == weight(v@.subrange(0, j as int))` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
