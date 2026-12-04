# H112 · MoE dispatch and combine: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (R1 also has
`r1_weak_bound`, R7 also has `r7_step_all` and `r7_call_below`), and entries **W1**, **W2** are `w1_stock` and `w2_lookup`. Toggle its step,
save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `for` loops with
invariants, `u32`/`usize`, `Vec` and its view `v@`, `Vec::new`/`push`/`set`, `vec![x; n]`,
`spec fn`, lemma calls, a `struct` with `pub` fields. M202: `count`, `rank`, the counter loop `assign` and the induction
`lemma_count_grows`, whose solutions you can copy into the first two milestones; if you have not
done M202, R7 is the one step of both that is not a Verus basic. M191:
`assert(F) by (nonlinear_arith) requires A;`. **New here:** an exec product bounded by a literal
for both overflow and indexing (R1), disjoint ranges with a branch-only fact (R2),
`assert forall … implies … by { lemma(i, …); }` (R3), a generic call through a trait with an
abstract `spec fn` (R4), division by a variable undone by `nonlinear_arith` (R5), loop
isolation forgetting a callee's `ensures` (R6), and, for the M202 milestones, unfolding `count`
on a prefix with `drop_last` and `=~=` (R7).

**Domain words.** A *mixture-of-experts* (MoE) layer replaces one feed-forward network by `ne`
*experts*. With *top-1 routing* (Switch Transformer) the *router* sends each *token* `t` to one
expert `e[t]`; here a token carries one *hidden value* `x[t]`. On a GPU the experts run as one
batched kernel over a fixed-size *capacity buffer* of `ne * c` entries: expert `a` owns entries
`a*c .. a*c + c`, its `c` *slots*. *Dispatch* copies each token into its expert's next free slot,
`e[t]*c + rank(e, t)`; the *expert pass* runs every entry `k` through the expert that owns it,
`k / c` (empty slots are *padding* and are computed too); *combine* (gather) reads each token's
result back from its slot. A token whose rank reaches `c` is *dropped*: it has no slot and no
expert output (0). The layer's output `y` comes after the *residual connection*, which adds the
input back for every token: `y[t] = x[t] + gate * E_a(x[t])` for a kept token sent to expert `a`
(`E_a` is that expert's network, `gate` the router's weight for it), and `y[t] = x[t]` for a
dropped one. The abstract `f(a, v)` stands for the whole kept-token formula, residual included.
Training keeps the dispatch buffer and the expert outputs for the *backward pass*; `moe_layer`
returns them with `y` in one `Activations`. `assigned(e, c, slot)` says `slot` is M202's output:
`rank(e, t)` for a kept token, `u32::MAX` for a dropped one.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H112` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| possible arithmetic underflow/overflow, with ✘ `clip(usize, a) * clip(usize, c) < 4294967296` | an exec product of two variables is not known to fit in a `usize` (checked for 32 and 64 bits, so two ✘ lines) | a nonlinear assert bounding it, in a chain ending in a literal (R1) |
| precondition not satisfied, at `out[s]`, `slot[t]` or `v[i]` | the index is not known to be below the length | the R1 chain (`s < ne * c`), or the length fact restated in the invariant (R6) |
| invariant not satisfied at end of loop body | invariant + guard, then the body, do not give the invariant for `t + 1` | after a `set`, an assert forall (R3); in the gather, the shelf fact (R5) or a restated callee fact (R6) |
| assertion failed, on an `assert forall` | for some `i` the block does not prove the body | the lemma call inside the block (R3, W1) |
| assertion failed, on an `assert … by (nonlinear_arith) requires A` | `F` does not follow from `A` alone | add the missing fact, often a branch condition, to `A` (R2) |
| requires not satisfied | one of a nonlinear assert's own `requires` is not known at that point | restate it in the invariant, or prove it before the assert |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at the return, the context does not give that clause | the step that supplies it (a lemma call, a nonlinear assert) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)`, and
`x as usize` as `clip(usize, x)`; `old(v)` is `v` at the start of the function, and `tmp%` is an
operand computed earlier on the line. A failed overflow check is assumed afterwards, so it can
hide later errors on the same path (an index precondition, a postcondition).

---

## Part 1 · `dispatch`

Statement: given the tokens `x`, their experts `e` (each `< ne`, `ne <= 256`), the capacity
`1 <= c <= 4096` and M202's `slot` (`assigned(e@, c, slot@)`), return `buf` with `ne * c`
entries in which every kept token `t` sits at `e[t] * c + rank(e@, t)`. The milestones
`lemma_count_grows` and `lemma_slot_injective` (two kept tokens never share a slot) come first.

### Unfolding a count on a prefix (the M202 milestones)

This entry is numbered last because it is M202 background, but it comes first in the work:
`assign` and `lemma_count_grows` both use it. Skip it if you are copying your M202 solutions.

**R7 · `assert(s.subrange(0, k).drop_last() =~= s.subrange(0, k - 1));`** changes the **goal**.
A spec fn defined by recursion on `drop_last()`/`last()`, such as `count`, unfolds one level on
`s.subrange(0, k)` by itself, but the result mentions `s.subrange(0, k).drop_last()`, and the
verifier does not know by itself that this is the sequence `s.subrange(0, k - 1)`. `=~=` is
extensional equality: the assert proves the two sequences equal entry by entry, and from then on
they are the same term, so `f(s.subrange(0, k))` is `f(s.subrange(0, k - 1))` plus the last
item's term. The last item needs no step: `s.subrange(0, k).last() == s[k - 1]` is known (the
first probe). In `assign` this is the assert at the top of the body (with `t + 1` and `t`); in
`lemma_count_grows` it comes before the recursive call at `k - 1`. Placeholders: a row `s` of
item weights and `light(row, cap)`, the number of items weighing at most `cap`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(0, k).last() == s[k - 1]);` | ✓ known |
| off R7 `assert(s.subrange(0, k).drop_last() =~= s.subrange(0, k - 1));` | ✗ postcondition `light(s.subrange(0, k), x) == light(s.subrange(0, k - 1), x) + if s[k - 1] <= x { 1nat } else { 0nat },` |

**A step lemma stated at `j + 1` does not fire at `k`.** `r7_step_all(s, j)` proves the same step
as `ensures forall|x: u32| #[trigger] light(s.subrange(0, j + 1), x) == …`. Called at
`j = k - 1`, its trigger term is `light(s.subrange(0, k - 1 + 1), x)`, and E-matching (how the
verifier picks a `forall`'s instances: by matching the `#[trigger]` term against terms already
present) does not do the arithmetic `k - 1 + 1 == k`, so nothing about `light(s.subrange(0, k), x)`
is learned: an explicit assert of that instance fails too (the probe). State the step at `k` with
`subrange(0, k)` and `subrange(0, k - 1)`, and take `x` as a parameter, as `r7_unfold` does; or
write the `=~=` assert inline where it is needed.

| Experiment | Verifier |
|---|---|
| probe `assert(light(s.subrange(0, k), x) == light(s.subrange(0, k - 1), x) + if s[k - 1] <= x { 1nat } else { 0nat });` | ✗ unknown |
| off R7 `r7_unfold(s, k, x);` | ✗ postcondition `light(s.subrange(0, k), x) >= light(s.subrange(0, k - 1), x),` |

### Bounding an exec product by a literal

**R1 · `assert(x * y + z < n * m <= LIT) by (nonlinear_arith) requires …;`** changes the **goal
list**: it discharges the overflow goal of the exec `x as usize * y as usize + z as usize`, and
the index goal `x * y + z < v.len()` when `v.len() == n * m`. The verifier never multiplies two
bounds by itself. It must be **a chain ending in a literal**: either the chain
`s * w + b < ns * w <= 0x10_0000`, which gives the index bound (the middle term) and the overflow
bound (the literal) at once, or a direct bound `s * w + b < 0x10_0000`, which gives only the
overflow bound. A bound by another product alone, `s * w + b < ns * w`, leaves the overflow
open: nothing says `ns * w` fits in a `usize`. Exec `u32` variables (`s`, `w`, and in the
exercise `a`, `r`, `c`) may appear in `F` and `A` beside `int` terms, as opaque numbers in their
type's range. Placeholders: `ns <= 256` shelves of `w <= 4096` bins, shelf `s < ns`, bin `b < w`.

| Experiment | Verifier |
|---|---|
| off R1 `assert(ns * w <= 0x10_0000) by (nonlinear_arith) requires ns <= 256, w <= 4096;` | ✗ overflow `vec![7i32; ns as usize * w as usize]` · ✘ `clip(usize, ns) * clip(usize, w) < 4294967296` · ✘ `clip(usize, ns) * clip(usize, w) < 18446744073709551616` |
| off R1 `assert(s * w + b < ns * w <= 0x10_0000) by (nonlinear_arith) requires s < ns, b < w, ns <= 256, w <= 4096;` | ✗ overflow `bins[s as usize * w as usize + b as usize]` · ✘ `clip(usize, s) * clip(usize, w) < 4294967296` |
| probe `let k: usize = s as usize * w as usize + b as usize;` | ✗ overflow `let k: usize = s as usize * w as usize + b as usize;` · ✘ `clip(usize, clip(usize, s) * clip(usize, w)) + clip(usize, b) < 4294967296` |

The second row has no index error beside the overflow: the failed overflow check is assumed
afterwards. The probe sits in `r1_weak_bound`, after the true but weak `s * w + b < ns * w`.

### Different shelves, different entries

**R2 · a branch fact in the `requires` of a nonlinear assert** changes the **goal**:
`s1 != s2` with `0 <= b1, b2 < w` gives `s1 * w + b1 != s2 * w + b2`, because shelf `s` owns
`[s * w, s * w + w)` and those ranges are disjoint. That is nonlinear. `s1 != s2` is known only
in its branch, and `nonlinear_arith` sees only its own `requires` (not the fn `requires`, not the
branch condition, not earlier asserts), so the branch fact must be listed there. The same shelf
with different bins is linear and needs nothing. Terms of other types may appear in `F` and `A`
beside `int` terms, as opaque numbers in their type's range: in the exercise, the `u32` sequence
entry `e[t1]` and the `nat` spec value `rank(e, t1)`. Placeholders: shelves
`s1, s2`, bins `b1, b2`, width `w`.

| Experiment | Verifier |
|---|---|
| probe `assert(s1 * w + b1 != s2 * w + b2) by (nonlinear_arith) requires 0 <= b1 < w, 0 <= b2 < w;` | ✗ unknown |
| off R2 `assert(s1 * w + b1 != s2 * w + b2) by (nonlinear_arith) requires s1 != s2, 0 <= b1 < w, 0 <= b2 < w;` | ✗ postcondition `s1 * w + b1 != s2 * w + b2,` |

In the exercise this is the different-experts half of `lemma_slot_injective`, with
`e[t1] != e[t2]` as the branch fact and the ranks (both `< c`) as the bins. The same-expert half
is `lemma_count_grows(e, t1, t2)`: same shelf, and the ranks differ.

### A lemma for every index at once

**R3 · `assert forall|i| P(i) implies Q(i) by { lemma(i, n); }`** changes the **context**: inside
the block `i` is arbitrary and `P(i)` is known; the lemma call adds its `ensures` **at that `i`**.
Afterwards `forall|i| P(i) ==> Q(i)` is known. This is how a lemma about one pair `(i, n)` becomes
the fact about every `i` that a loop invariant needs. Write `implies`, not `==>`: with `==>`,
`P(i)` is not known inside the block. Placeholders: `sq(i) = i * i`, the lemma
`lemma_sq_lt(i, j)` (`0 <= i < j` gives `sq(i) < sq(j)`).

| Experiment | Verifier |
|---|---|
| off R3 `lemma_sq_lt(i, n);` | ✗ assertion `assert forall\|i: int\| 0 <= i < n implies sq(i) < sq(n) by {` |

### Worked combination: stock the shelves

**W1 · R1 + R2 + R3:** item `i` goes to bin `bn[i]` of shelf `sh[i]`, no two items share a
`(shelf, bin)` pair, and `m` is the flat store of `ns * w` entries. Before the loop, R1 bounds
`ns * w` for `vec!`. In the body, R1 bounds the entry, then `m.set`. The invariant "every item
before `t` is in its bin" survives the `set` because every earlier item's entry differs from
this one: `Vec::set` changes only its own index, but that `sh[i] * w + bn[i]` is not
`s * w + b` is nonlinear, so an `assert forall` over `i < t + 1` calls R2's lemma for each
`i < t` (at `i == t` the `set` itself gives the entry).

| Experiment | Verifier |
|---|---|
| off W1 `forall\|i: int\| 0 <= i < t ==> m[sh[i] * w + bn[i]] == id[i],` | ✗ assertion `assert forall\|i: int\| 0 <= i < t + 1 implies m[sh[i] * w + bn[i]] == id[i] by {` · ✗ postcondition `forall\|i: int\| 0 <= i < id.len() ==> m[sh[i] * w + bn[i]] == id[i],` |
| off W1 `r2_apart(sh[i] as int, bn[i] as int, s as int, b as int, w as int);` | ✗ assertion `assert forall\|i: int\| 0 <= i < t + 1 implies m[sh[i] * w + bn[i]] == id[i] by {` |

`dispatch` is W1 with tokens for items: the shelf is `e[t]`, the bin is `rank(e@, t)` (read as
`slot[t]`), only kept tokens are stored (the invariant's range carries `&& rank(e@, i) < c`), and
the distinct slots are not given: `lemma_slot_injective` proves them, so it takes `r2_apart`'s
place in the `assert forall`.

## Part 2 · `moe_layer`

Statement: for a generic `ex: &X` with `X: Experts`, return `r: Activations` with three arrays.
`r.buf` is laid out as `dispatch` lays it out; `r.out` is every entry `k` of `r.buf` run through
its expert `k / c`; and `r.y[t]`, for a kept token, is `r.out` at the token's slot and equals
`ex.f(e[t], x[t])`, while a dropped token has `r.y[t] == x[t]`. The route: `assign`, `dispatch`,
the milestone `expert_pass`, then a gather loop. The first four ensures are the callees'
ensures; the work is the gather, whose kept branch must show that the slot's entry of `out` is
the token's own result.

### An abstract model behind a trait

**R4 · a call `p.quote(s, v)` with `P: Pricer`** changes the **context**: afterwards the result
equals `p.price(s, v)`, and nothing more. `price` is a `spec fn` with no body, so no fact about
its value can be proved (not that it returns `v`, not its sign); the specs relate results to it
by name. The exec `(k / w as usize) as u32` and the spec `(k as int / w as int) as u32` are the
same division and the same cast, so the call's result matches an `ensures` written with the spec
form. Placeholders: a pricing rule per shelf, `Pricer` with `price` and `quote`.

| Experiment | Verifier |
|---|---|
| off R4 `r = p.quote((k / w as usize) as u32, v);` | ✗ postcondition `r == p.price((k as int / w as int) as u32, v),` |
| probe `assert(r == v);` | ✗ unknown |

In the exercise, `expert_pass` makes this call once per buffer entry, with M037's
"every entry pushed so far" invariant.

### The shelf of an entry

**R5 · `assert((s * w + b) / w == s) by (nonlinear_arith) requires 0 <= b < w;`** changes the
**goal**. Division by a variable is nonlinear: the verifier does know `0 <= x % w < w` and,
for `x >= 0`, `x / w <= x`, but it does not get `(s * w + b) / w == s` by itself (the probe).
The nonlinear assert gets the quotient back. As in R1, exec `u32` values (`a`, `r`, `c` in the exercise) may appear in `F` and `A`
beside `int` terms, as opaque in-range numbers. Placeholders: shelf `s`, bin `b`, width `w`.

| Experiment | Verifier |
|---|---|
| probe `assert((s * w + b) / w == s);` | ✗ unknown |
| off R5 `assert((s * w + b) / w == s) by (nonlinear_arith) requires 0 <= b < w;` | ✗ postcondition `(s * w + b) / w == s,` |

### A callee's ensures inside a later loop

**R6 · loop isolation forgets a call's `ensures`** (a change to the **context**), as it forgets
the function's `requires`: after `let v = r6_doubles(n);` the verifier knows `v.len() == n` and
every `v[k]` (the probe), but inside the next loop it knows only that loop's invariant, even
about a `v` the loop never changes. Restate every fact the body uses. Placeholders: `r6_doubles`
returns `v[k] == 2 * k`.

| Experiment | Verifier |
|---|---|
| probe `assert(v.len() == n);` | ✓ known |
| off R6 `v.len() == n,` | ✗ precondition `w.push(v[i] + 1);` |
| off R6 `forall\|k: int\| 0 <= k < n ==> v[k] == 2 * k,` | ✗ overflow `w.push(v[i] + 1);` · ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w[k] == 2 * k + 1,` · ✘ `tmp% + 1 < 18446744073709551616` |

In the gather loop that means five callee facts: `assigned(…)`, `buf.len()`, dispatch's slot
facts, `out.len()` and expert_pass's entries. Only the inside of the loop is isolated: after the
loop the calls' `ensures` about `buf` and `out`, which the loop does not change, are known again
(ANNOTATION_EFFECTS: "after a loop"), so `moe_layer`'s first four ensures need no step of their own.

### Worked combination: look up a priced item

**W2 · R1 + R4 + R5:** `out` holds, for every entry `k`, the price that `k`'s shelf `k / w` puts
on `v[k]` (what a pass of R4's call over every entry gives). The entry of bin `b` on shelf `s` is
in range (R1), and its shelf is `s` (R5), so `out` there is `price(s, v[s * w + b])`.

| Experiment | Verifier |
|---|---|
| off W2 `assert(s * w + b < ns * w <= 0x10_0000) by (nonlinear_arith) requires s < ns, b < w, ns <= 256, w <= 4096;` | ✗ overflow `out[s as usize * w as usize + b as usize]` · ✗ precondition `out[s as usize * w as usize + b as usize]` · ✘ `clip(usize, clip(usize, s) * clip(usize, w)) + clip(usize, b) < 4294967296` |
| probe `assert(out[s * w + b] == p.price(s, v[s * w + b]));` | ✗ unknown |
| off W2 `assert((s * w + b) / (w as int) == s) by (nonlinear_arith) requires b < w, w >= 1;` | ✗ postcondition `r == p.price(s, v[s * w + b]),` |

The probe sits between the two steps: the entry is in range, but its shelf is not yet known to
be `s`. The gather's kept branch is W2 with `s = e[t]` and `b = slot[t]`, plus dispatch's fact
that `buf` at that slot is `x[t]`.

## Traps

- **`count` on `subrange(0, k)` needs the `drop_last` assert** (R7). Without
  `s.subrange(0, k).drop_last() =~= s.subrange(0, k - 1)` the one-level unfolding is about a
  sequence the verifier does not identify with the shorter prefix. A step lemma whose `forall`
  is triggered on `subrange(0, j + 1)` does not fire when called at `j = k - 1`.
- **Bound every exec product by a literal** (R1). `ne * c` for `vec!` and `e[t] * c + r` for the
  slot both need their own nonlinear assert; a bound by `ne * c` alone leaves the overflow open.
- **A failed overflow check hides what comes after it.** With the slot's assert missing, the
  overflow is the only error reported, though the index and the invariant also depend on it.
- **`nonlinear_arith` sees only its own `requires`.** The fn `requires`, the invariant, earlier
  asserts and the branch condition are invisible there: in `lemma_slot_injective` list
  `e[t1] != e[t2]` and both ranks in `[0, c)` (R2).
- **`Vec::set` keeps every other entry, but "other" must be proved.** The slots invariant after
  `buf.set(s, x[t])` needs, for every earlier kept token, that its slot is not `s`: an
  `assert forall` with a lemma call per index (R3), not a single call.
- **Write `implies` in `assert forall`.** With `==>` the left side is not known inside the block
  (Verus only warns).
- **Loop isolation forgets callee `ensures`** (R6). The gather loop restates `assigned(…)`, both
  lengths, dispatch's slot facts and expert_pass's entries, though the loop changes none of them.
- **The kept test is `slot[t] < c`.** `assigned` makes `slot[t]` the rank when the rank is below
  `c` and `u32::MAX` otherwise, and `c <= 4096`, so `slot[t] < c` is exactly "kept".
- **The expert of slot `s` is `s / c`, which is nonlinear** (R5). Without it `out[s]` is known as
  `f((s / c) as u32, buf[s])`, which the verifier cannot match with `f(e[t], x[t])`.
- **`y[t]` must be `out` at the slot, not only the right value.** The last ensures says a kept
  token's `r.y[t]` is `r.out` at its slot, so the pushed-entries invariant needs
  `y[i] == out[e[i] * c + rank(e@, i)]` beside `y[i] == ex.f(e[i], x[i])`; with the second
  alone the postcondition fails. Pushing `ex.apply(e[t], x[t])` instead of `out[s]` does not
  avoid R5: without the quotient assert the invariant fails all the same.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `count` one level down on a prefix (M202) | `assert(e.subrange(0, k).drop_last() =~= e.subrange(0, k - 1));` (`last()` is free) | R7 |
| a buffer of `ne * c` padding entries | `assert(ne * c <= 0x10_0000) by (nonlinear_arith) requires ne <= 256, c <= 4096;` then `vec![0i32; ne as usize * c as usize]` | R1 |
| a slot index that cannot overflow and is in range | `assert(a * c + r < ne * c <= 0x10_0000) by (nonlinear_arith) requires a < ne, r < c, ne <= 256, c <= 4096;` | R1 |
| two experts' slot ranges are disjoint | `assert(a1 * c + r1 != a2 * c + r2) by (nonlinear_arith) requires a1 != a2, 0 <= r1 < c, 0 <= r2 < c;` | R2 |
| a lemma at every index | `assert forall\|i: int\| P(i) implies Q(i) by { lemma(i, …); }` | R3 |
| entries survive a `set` | `assert forall` over `i < t + 1`, a disjointness lemma for each `i < t` | W1 |
| use an abstract model | call it: `let r = p.quote(s, v);` gives `r == p.price(s, v)`, nothing else | R4 |
| the expert of slot `s` | `assert((a * c + r) / (c as int) == a) by (nonlinear_arith) requires r < c, c >= 1;` | R5 |
| a callee's result inside a later loop | restate its `ensures` in the invariant | R6 |
| read a result back from a slot | R1's chain, then R5's quotient, then index | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
