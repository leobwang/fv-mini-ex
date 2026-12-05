# H131 · XOR butterfly all-reduce: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, a lemma call; `Seq`, `Seq::new`, `s.drop_first()`, `s.subrange(a, b)`;
`assert(F) by (bit_vector);` and the bridge `x & 31 == x % 32` (E137); the shuffle-down reduction
(M239), whose rounds are the same lockstep `Seq::new` shape. **New here:** bit-vector facts on
`u32` copies of `int` arguments, with a disjunction of literals and a computed copy in the
`requires` (R1, R2); an induction that steps an index by a stride (R3); proving an open-spec
`forall` predicate lane by lane with lemma calls (R4); recursion on `o / 2` over a fixed set of
powers of two, and the folded last call (R5); `drop_first` extensionality on subranges (R6);
unfolding a folded call by mentioning it (R7).

**Terms.** *Butterfly* (XOR) exchange: in the pass with mask `o`, lane `l` swaps values with lane
`l ^ o`, whose lane number differs from `l` in exactly the bit `o`. *All-reduce*: every lane ends
with the full sum, not just lane 0 (a *reduce*). *Residue class mod p*: the lanes `j` with
`j % p == r` for a fixed `r < p`; mod 32 each class is a single lane, mod 1 there is one class,
the whole warp. *Lockstep*: within a pass every lane reads the values from before the pass, which
is what `Seq::new(32, |l| … v[…] …)` over the old `v` says.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H131` checks that.
The exercise's SKELETON checkpoints can be tried on a copy of your file:
`tools/check-file <copy>.rs`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the recursive call (R3, R5), a lemma call, a mention of a folded call (R5, R7), or a `drop_first` assert (R6) |
| bitvector assertion not satisfied | the bit-vector solver could not prove the assert from its own `requires` (it sees nothing else), or the fact is false at the fixed width | add what it needs to the assert's `requires`: the ranges, the possible values, how a computed copy is made (R1, R2) |
| assertion failed, on an `assert forall … by {` line | the block did not prove the body for an arbitrary lane | the lemma call at that lane that supplies the missing fact (R4) |
| precondition not satisfied (at a lemma call, often the recursive one) | that call's `requires`, at the arguments you passed, is not known there | a lemma call before it that supplies it (W2) |
| function body check: Resource limit (rlimit) exceeded | the verifier kept unfolding spec fns without finding the fact it needs | the missing fact, not more time: usually a lemma call or a mention of a folded call |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met (at `w[l]` and the like) | an index whose range is not known; not an error by itself | nothing, unless it is the only note next to a real error |

In the trees Verus writes `old(x)` for every parameter `x` (also the by-value ones) and `tmp%…`
for a value it computed for a call argument. `forall` bodies are printed with
`let tmp%% = 0 in let tmp%% = l in …` for the range test `0 <= l < 32`.

---

## Part 1 · `warp_allreduce`

Statement: for a warp of 32 lanes holding `v` (`v.len() == 32`), after the five XOR passes at
masks 16, 8, 4, 2, 1, every lane `l` with `0 <= l < 32` holds `sum(v)`:
`allreduce(v)[l] == sum(v)`. Why it holds: after the passes down to `o`, lane `l` holds the sum of
`v` over its residue class mod `o`. The pass at `o` adds lane `l` and its partner `l ^ o`, which
sit in the two classes mod `2o` that make up one class mod `o`. The proof is the five milestones;
this part's entries are the constructs they use, in SKELETON order.

### Bit-vector facts on lane numbers

**R1 · `assert(F) by (bit_vector) requires A;` on `u32` copies of `int` arguments** adds `A` to
the **goal list**, then `F` to the **context**. The ordinary solver knows nothing about `|` (or
`^`): first probe. The bit-vector solver knows them exactly, but it sees only `A`: the fn's
`requires` `0 <= x < 8, flag(f)` are invisible to it (second probe). It works on fixed-width
values, so give it `u32` copies, `let xu = x as u32;`. Since `x` is known to fit, `x as u32` is
`x`, and the fact about `xu` is a fact about `x`. Placeholders: a status code `x` of 3 bits, a flag
bit `f` in `{1, 2, 4}`, `set_flag(x, f) = ((x as u32) | (f as u32)) as int`.

| Experiment | Verifier |
|---|---|
| probe `assert(xu \| fu < 8);` | ✗ unknown |
| probe `assert(xu \| fu < 8) by (bit_vector);` | ✗ unknown |
| off R1 `assert(xu \| fu < 8) by (bit_vector) requires xu < 8, fu == 1 \|\| fu == 2 \|\| fu == 4;` | ✗ postcondition `0 <= set_flag(x, f) < 8` |

One assert covers all three values of `f`: the disjunction in its `requires` is enough. In the
exercise the mask `o` has five values and the operation is `^`.

**R2 · a bit-vector fact about `%` by a variable** changes the **context** with an `int` fact. On
`u32` copies, `xu % tu` is the `int` `x % (2 * f)` as soon as `tu` is known to be `2 * f` (first
probe), so the fact needs no translating back. But to the bit-vector solver the copy
`tu = (2 * f) as u32` is just another variable: without `tu == fu + fu` in its `requires` it knows
nothing about it (second probe). Placeholders: as R1; the fact "when flag `f` is clear in `x`,
setting it adds `f`".

| Experiment | Verifier |
|---|---|
| probe `assert(xu % tu == x % (2 * f));` | ✓ known |
| probe `assert(xu % tu < fu ==> (xu \| fu) == xu + fu) by (bit_vector) requires xu < 8, fu == 1 \|\| fu == 2 \|\| fu == 4;` | ✗ unknown |
| off R2 `assert(xu % tu < fu ==> (xu \| fu) == xu + fu) by (bit_vector) requires xu < 8, fu == 1 \|\| fu == 2 \|\| fu == 4, tu == fu + fu;` | ✗ postcondition `x % (2 * f) < f ==> set_flag(x, f) == x + f` |

In the exercise milestone 1 is one assert of this kind with three conjuncts: the partner is a
lane, and which of `l`, `l ^ o` sits at `l % o` and which at `l % o + o`, mod `2o`.

### A class splits in two

**R3 · an induction that steps an index by a stride** changes the **context**: the recursive call
at `i + h` adds the fact for the rest of the column. `decreases 24 + h - i` allows it: the measure
must be `>= 0` at the call's arguments, which holds since `i < 24` there, and it drops by
`h > 0`. (`24 - i` alone fails at a call with `i + h > 24`.) The verifier unfolds `col(px, i, h)`
one level by itself, so the rest of the column is all it lacks: the probe sits before the call.
Placeholders: a framebuffer row of 24 pixels `px`,
`col(px, i, h) = px[i] + px[i + h] + px[i + 2h] + …` below 24.

| Experiment | Verifier |
|---|---|
| probe `assert(col(px, i + h, h) >= 0);` | ✗ unknown |
| off R3 `r3_col_nonneg(px, i + h, h);` | ✗ postcondition `col(px, i, h) >= 0` |

In the exercise `lemma_strided_split` is an induction of this shape: `strided(v, r, o)` steps
`r` by `o`, and after one unfolding on each side the rest is the same lemma at `r + o`.

### One pass, lane by lane

**R4 · `assert forall|i| R(i) implies Q(i) by { … }`** changes the **context**: it proves `Q` for
an arbitrary `i`, with lemma calls at that `i` inside the block, and then `∀ i. R(i) ⟹ Q(i)` is
known. Here `Q` is the body of `all_le` for a table built by `Seq::new`. Entry `i` of
`spread(w, f)` reads `w` at `set_flag(i, f)`; that read matches the trigger `w[i]` of the
`requires` `all_le(w, b)`, so the `requires` at that index comes by itself, once the index is
known to be in range: R1's lemma at `i`. Placeholders: a table `w` of 8 entries,
`spread(w, f)[i] = w[set_flag(i, f)]`.

| Experiment | Verifier |
|---|---|
| probe `assert(w[set_flag(i, f)] <= b);` | ✗ unknown |
| off R4 `r1_flag_bound(i, f);` | ✗ assertion `assert forall\|i: int\| 0 <= i < 8 implies #[trigger] spread(w, f)[i] <= b by {` |

In the exercise `round_xor(w, o)[l]` reads `w` at `l` and at the partner, so the `requires`
`class_sums(v, w, 2 * o)` comes at both lanes by itself; the block calls milestones 1 and 2.

### Recursion over the masks

**R5 · recursion on `f / 2` over a fixed set of powers of two** changes the **context** as R3
does. The call at `f / 2` needs `flag(f / 2)`: for `f` in `{2, 4}` that is division by a literal,
known by itself (the probe). At the last value the spec fn stops at `fill(·, 0)`, but the verifier
unfolds each call one level only, so `fill(x + 1, 0)` stays folded until a line mentions it.
Placeholders: `fill(x, f) = x + f + f / 2 + … + 1`.

| Experiment | Verifier |
|---|---|
| probe `assert(flag(f / 2));` | ✓ known |
| off R5 `r5_fill(x + f, f / 2);` | ✗ postcondition `fill(x, f) == x + 2 * f - 1` |
| off R5 `assert(fill(x + f, 0) == x + f);` | ✗ postcondition `fill(x, f) == x + 2 * f - 1` |

In the exercise the masks are 16, 8, 4, 2, 1, and the folded call is
`rounds_from(round_xor(w, 1), 0)`. There, leaving its mention out ends in "Resource limit
(rlimit) exceeded" rather than a failed postcondition.

### Period 1 is the whole sum

**R6 · `assert(s.subrange(i, n).drop_first() =~= s.subrange(i + 1, n));`** changes the
**context**. `lit` peels the FRONT, so unfolding `lit(s.subrange(i, n))` needs "the subrange
without its first entry is the next subrange". The verifier does not see that by itself; `=~=`
compares the two element by element, and afterwards the unfolding reaches
`lit(s.subrange(i + 1, n))`. Placeholders: `lit(s)`, the number of positive entries of `s`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(s.subrange(i, s.len() as int).drop_first() =~= s.subrange(i + 1, s.len() as int));` | ✗ postcondition `lit(s.subrange(i, s.len() as int)) == (if s[i] > 0 { 1int } else { 0int }) + lit(s.subrange(i + 1, s.len() as int))` |

In the exercise `sum` peels the front too: milestone 5 needs this assert once per step, and the
main proof needs `v.subrange(0, 32) =~= v` at the end.

### The start: period 32

**R7 · mentioning a folded call** changes the **context**. `col(px, i, 24)` unfolds one level, to
`px[i] + col(px, i + 24, 24)` (the probe), and the new call stays folded. An assert that mentions
it unfolds it too: it is `0`, since `i + 24 >= 24`. Placeholders: as R3.

| Experiment | Verifier |
|---|---|
| probe `assert(col(px, i, 24) == px[i] + col(px, i + 24, 24));` | ✓ known |
| off R7 `assert(col(px, i + 24, 24) == 0);` | ✗ postcondition `col(px, i, 24) == px[i]` |

In the exercise the start `class_sums(v, v, 32)` asks `v[k] == strided(v, k % 32, 32)`: the same
one-element class, inside an `assert forall` over `k`.

### Worked combinations

**W1 · R1 + R2 + R4:** in the identity table (`w[i] == i`), adding each entry to its entry with
flag `f` set gives `2 * i + f` wherever flag `f` is clear. Per entry, inside an `assert forall`:
the index is in range (R1's lemma) and equals `i + f` (R2's lemma).

| Experiment | Verifier |
|---|---|
| off W1 `r1_flag_bound(i, f);` | ✗ assertion `assert forall\|i: int\| 0 <= i < 8 && i % (2 * f) < f implies w[i] + #[trigger] w[set_flag(i, f)] == 2 * i + f by {` |
| off W1 `r2_flag_add(i, f);` | ✗ assertion `assert forall\|i: int\| 0 <= i < 8 && i % (2 * f) < f implies w[i] + #[trigger] w[set_flag(i, f)] == 2 * i + f by {` |

`lemma_round_inv` has this shape: one `assert forall` over the lanes, a bit-fact lemma at the
lane, and a second lemma (here R2's, there the split) that turns the two reads into the goal.

**W2 · R4 + R5:** a fact that every pass keeps is kept by `spread_from`. The one-pass lemma (R4)
comes first: it gives the recursive call's `requires` for the next table. Then the call at
`f / 2`, and at `f == 1` the mention of `spread_from(·, 0)`.

| Experiment | Verifier |
|---|---|
| off W2 `r4_spread(w, b, f);` | ✗ postcondition `all_le(spread_from(w, f), b)` · ✗ precondition `all_le(w, b)` |
| off W2 `w2_spread_from(spread(w, f), b, f / 2);` | ✗ postcondition `all_le(spread_from(w, f), b)` |
| off W2 `assert(spread_from(spread(w, f), 0) == spread(w, f));` | ✗ postcondition `all_le(spread_from(w, f), b)` |

`lemma_rounds_from` has exactly this shape, with `class_sums` for `all_le`; the difference is
that the fact changes from pass to pass (period `2o` before, `o` after), so the recursive call's
`requires` is the one-pass lemma's `ensures` read at `o / 2`.

## Traps

- **The bit-vector solver is blind** (R1, R2). It sees only its own `requires`: the lane range,
  the five values of `o`, and `tu == ou + ou` for the copy of `2 * o` must all be there, or the
  answer is "bitvector assertion not satisfied".
- **`%` and `/` by a variable `o` are not evaluated, even when `o` is pinned to five values.**
  Verus treats them as unknown functions: `2 * (32int / (2 * o)) == 32int / o` fails even inside
  `if o == 1 { … }`. That is why `strided` counts by stepping the index (no `32 / p`), and why
  the residue facts come from the bit-vector solver, where `%` is exact.
- **`16 / o` on `int` does not type-check** ("type annotations needed" on the literal): write
  `16int / o` if you need it.
- **`decreases 32 - r` fails for a step `r + p`** (the measure must stay `>= 0` at the call):
  `strided` uses `32 + p - r`, and `lemma_strided_split` copies it.
- **`l % (2 * o)` needs `l: int`.** On a `u32` lane `2 * o` is an `int` and the `%` does not
  type-check; work with `int` lanes and make `u32` copies only for the bit-vector assert.
- **The last pass ends at `rounds_from(·, 0)`, folded** (R5). Without a line that mentions it the
  verifier does not fail cleanly: it runs out of resources.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about `\|`, `^`, `&` on `int` arguments | `let xu = x as u32;` then `assert(F) by (bit_vector) requires xu < 8, …;` | R1 |
| one assert for several values of a parameter | a disjunction of literals in the assert's `requires` | R1 |
| `x % (2 * f)` from the bit-vector solver | `let tu = (2 * f) as u32;` and `tu == fu + fu` in its `requires` | R2 |
| a fact about a sum that steps by `h` | `decreases N + h - i` and `if i < N { lemma(…, i + h, h); }` | R3 |
| prove an open-spec `forall` for a `Seq::new` result | `assert forall\|i: int\| 0 <= i < n implies #[trigger] t[i] … by { lemma(i, …); }` | R4 |
| recurse over `f`, `f / 2`, …, 1 | `if f > 1 { lemma(…, f / 2); } else { assert(g(…, 0) == …); }` | R5 |
| unfold a front-peeling fn on a subrange | `assert(s.subrange(i, n).drop_first() =~= s.subrange(i + 1, n));` | R6 |
| unfold a recursive call one level further | `assert(f(next args) == value);` | R7 |
| a pass lemma: two reads per lane, two facts | W1: `assert forall` with the bit-fact lemma and the combining lemma | W1 |
| carry a fact through all passes | W2: one-pass lemma first, then the call at `f / 2` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
