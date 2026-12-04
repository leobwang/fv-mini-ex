# M203 · Group-wise absmax int8 quantization: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and
entries **W1**, **W2** are `w1_room_spare` (with its helper `w1_spare`) and `w2_all_rooms`. Toggle
its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `for` loops with
invariants, loop isolation, `i32`/`i8`/`u32`, `Vec` and its view `v@`, `push`, `spec fn`,
`proof { … }` blocks in exec code, `if`/`else`, a tuple result `-> (r: (A, B))` read as `r.0`,
`r.1`. A `Vec` built by `push` with the invariant "every entry pushed so far is right". From M197:
`|x|` by a sign split without overflow, and the rounding itself, which is given here as
`quantize_in_range`. **New here:** a recursive maximum over a stretch of a sequence and the
running-max invariant (the given `group_absmax` uses it; you read it, R1), an induction lemma for
"every value is at most the maximum" (you prove it), what `/` by a literal gives for free (a rounded-up quotient covers its dividend; `i / 32 == g` inside a
group), and nested loops: the inner loop forgets what the outer body computed.

**Domain words.** *Quantization* stores a tensor of numbers in fewer bits: an 8-bit integer `q`
and a *scale* `s`, read back as `q * s` (*dequantization*). *Symmetric absmax* quantization picks
`s` from the largest magnitude `m` (the *absmax*), so that `127 * s` reaches `m` and no value is
*clipped* (forced to ±127 although it should be further out). *Group-wise* quantization gives
every *group* of consecutive values its own scale: llama.cpp's Q8_0 format uses groups of 32 with
the scale `m / 127`, and the 4-bit weight quantizers GPTQ and AWQ also use per-group scales, with
groups of 64 or 128 (they also pick `q` differently). One large value then coarsens only
its own group's step, not the whole tensor's. Here every number is an integer (fixed point), the
scale is the integer ceiling `⌈m / 127⌉ = (m + 126) / 127` (at least 1), and "round to nearest" is
the error bound `-s <= 2 * (x - q * s) <= s` (M197). Group `g` is `x[32 * g]`, …, `x[32 * g + 31]`,
so value `i` belongs to group `i / 32`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M203` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the invariant that carries it (R1), or the recursive call of an induction lemma (R2) |
| recursive function must have a decreases clause, on a `proof fn` name | the lemma calls itself, and Verus needs a measure that shrinks | `decreases n` between `// END SPEC` and the body (R2) |
| precondition not satisfied, pointing at a call `f(…)` | `f`'s `requires` is not known there; the ✘ tree names the part (`tmp%` is the argument, already computed) | the lemma call that supplies it (W1), or restate the fact in the loop invariant (R4, W2) |
| precondition not satisfied, on a recursive call of a lemma | the call's own `requires` fails for some argument (the tree shows `tmp%% < tmp%%`, the range test) | guard the call with the case where it holds (R2) |
| possible arithmetic underflow/overflow on an exec `+`, `*` or `-v` | the result may leave its type (the tree shows the bound it could not prove; on `usize` there are two branches, `< 4294967296` and `< 18446744073709551616`, for 32- and 64-bit) | restate the bound in the invariant (R4) |
| invariant not satisfied at end of loop body | one pass of the body does not keep that invariant | add the invariant that carries the missing fact (R4, W2) |
| invariant not satisfied before loop | the invariant is false when the loop starts | do first what it describes (push the scale before the inner loop) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `old(x)` is the parameter `x`, `0 - 127` is `-127` |
| note: automatically chose triggers for this expression | information about a `forall`, not an error; `./check` hides it, `./check -v` shows it | nothing |

---

## Part 1 · `lemma_absmax_bound`

Statement: for `lo <= i < lo + n`, prove `abs(x[i] as int) <= absmax(x, lo, n)`: every value of a
stretch is at most its absmax. `quantize_groups` calls it once per value (Part 2).

### The running maximum (the given `group_absmax`)

**R1 · the invariant `m == loudest(v@, lo, j)` of a running-max loop** changes the **goal list**:
one pass must keep it, and in that pass `m` may grow to the value at `lo + j`. The recursive spec fn
unfolds one level wherever it is mentioned, so `loudest(v@, lo, j + 1)` is known to be the larger
of `loudest(v@, lo, j)` and that value: the invariant is kept with no assert. Only one level is
unfolded: after the loop `m >= v[lo + 7]` (the last value) is known, `m >= v[lo + 6]` is not (that
needs R2). A bound on `m` is a separate invariant, because a bound on the recursive fn is a fact
about all its levels. Placeholders: noise readings `v: Vec<u32>`, a floor of 8 rooms starting at
`lo`, `loudest(v, lo, n)` the largest of the `n` readings from `lo`.

| Experiment | Verifier |
|---|---|
| off R1 `m <= 1000,` | ✗ postcondition `m <= 1000,` · ✘ `m <= 1000` |
| off R1 `m == loudest(v@, lo as int, j as nat),` | ✗ postcondition `m == loudest(v@, lo as int, 8),` · ✘ `m == loudest(old(v).view(), old(lo), 8)` |
| probe `assert(m >= v[lo + 7]);` | ✓ known |
| probe `assert(m >= v[lo + 6]);` | ✗ unknown |

The given `group_absmax` is R1 with `|v|` in place of the reading, over the 32 values from
`32 * g`. Its loop restates two `requires`: `32 * g + 32 <= x.len()` (the read `x[32 * g + j]` and
the exec `32 * g + j` on `usize`) and the bound on every entry (so that `-v` cannot overflow,
M197's R1). The probe `m >= v[lo + 6]` is why you prove the lemma: `group_absmax`'s
postcondition `m == absmax(x@, 32 * g, 32)` unfolds only one level, so it says nothing directly
about the values before the last one.

### Every value is at most the maximum

**R2 · a recursive proof fn (induction on `n`)** changes the **context** of its callers: "every
value of the stretch is at most `loudest(v, lo, n)`" is a fact about all `n` levels, so no fixed
number of unfoldings gives it. The proof unfolds once (automatic). If value `i` is the last one,
the unfolding says it. Otherwise the recursive call on `n - 1` gives it for the shorter stretch, and
the unfolding finishes. `decreases n` makes the call legal, and the `if` guard keeps the call's
`requires` (`i < lo + n - 1`) true. Placeholders: `v: Seq<u32>`, `lo: int`, `n: nat`, `i: int`.

| Experiment | Verifier |
|---|---|
| off R2 `r2_at_most_loudest(v, lo, (n - 1) as nat, i);` | ✗ postcondition `v[i] <= loudest(v, lo, n),` |
| probe `r2_at_most_loudest(v, lo, (n - 1) as nat, i);` | ✗ precondition `r2_at_most_loudest(v, lo, (n - 1) as nat, i);` · ✘ `tmp%% < tmp%%` |

The probe is the call without the guard: for the last value, `i < lo + (n - 1)` is false.
`lemma_absmax_bound` has the same shape, with `abs(x[i] as int)` on the left and `absmax` on the
right; its `decreases n` goes between `// END SPEC` and the body.

## Part 2 · `quantize_groups`

Statement: for `x.len() == 32 * ng` and every `|x[i]| <= 2^24`, return `(q, s)` with one scale per
group, `s[g] == scale(absmax(x@, 32 * g, 32))`, one `q` per value, and
`quantizes(x[i], s[i / 32], q[i])` for every `i`. Before calling `quantize_in_range(x[i], s)` you must
show `-127 * s <= x[i] <= 127 * s`: that `|x[i]|` is at most the group's absmax (your Part 1
lemma), and that `127 * s` covers the absmax (R3).

### Division by a literal is free

**R3 · `/` by a literal** changes the **context** with no call: `x == 10 * (x / 10) + x % 10` and
`0 <= x % 10 < 10` are known, and so is every linear consequence. Two of them matter. A rounded-up
quotient covers its dividend: `p <= 10 * ((p + 9) / 10)`. In the exercise that is
`m <= 127 * ((m + 126) / 127)`, so `127 * sg >= m` needs no step. An index of the stretch of 8 that
starts at `8 * f` lies on floor `f`: `i / 8 == f`. In the exercise `(32 * g + j) / 32 == g`, so
`s[i / 32]` for the new value is `s[g]`. By a **variable** divisor `w` neither is known (that needs
`lemma_fundamental_div_mod`, M197's R3). Placeholders: `p i f w: int`.

| Experiment | Verifier |
|---|---|
| probe `assert(p <= 10 * ((p + 9) / 10));` | ✓ known |
| probe `assert(i / 8 == f);` | ✓ known |
| probe `assert(p <= w * ((p + w - 1) / w));` | ✗ unknown |

### Worked combination: one value

**W1 · R1 + R2 + R3:** a floor gets `fans = (loudest + 9) / 10`, and one room's spare capacity
`10 * fans - level` comes from the given `w1_spare`, whose `requires level <= 10 * fans` is a goal
at the call. `r1_loudest` gives the maximum `m` (and `m <= 1000`, so `m + 9` cannot overflow). The R2
lemma, called on **that room's** index, puts the room's reading below `m`. R3 gives
`10 * fans >= m` with no call.

| Experiment | Verifier |
|---|---|
| off W1 `r2_at_most_loudest(v@, 8 * f as int, 8, 8 * f + k);` | ✗ precondition `w1_spare(v[8 * f + k], fans)` · ✘ `tmp% <= 10 * fans` |

In the exercise the same call, at `(x@, 32 * g, 32, 32 * g + j)`, gives `abs(x[i]) <= absmax`, and
`abs`'s body (not recursive, so known) turns that into `-absmax <= x[i] <= absmax`. Together with
`127 * sg >= absmax`, both halves of `quantize_in_range`'s range `requires` are linear.

### Nested loops

**R4 · an inner loop** changes the **context** inside it. It is isolated like any loop: what the
outer body learned before it (`c < 100` from `let c = …`, and the outer loop's own invariants) is
**not** known inside, so the inner invariant restates what the inner body needs. After the inner
loop, facts about variables it does not modify are known again: `c == f % 100` holds after it with
no invariant, and in the exercise so does `s.len() == g + 1` (the inner loop never touches `s`).
Placeholders: `t: Vec<u32>` with 8 entries per floor, `c` a value computed once per floor.

| Experiment | Verifier |
|---|---|
| off R4 `c < 100,` | ✗ overflow `t.push(c + 1);` · ✘ `c + 1 < 4294967296` |
| probe `assert(f % 100 == c);` | ✗ unknown |
| probe `assert(c == f % 100);` | ✓ known |

The first probe is inside the inner loop, the second after it.

### Worked combination: all groups

**W2 · R4 + W1 + push loops:** one entry of `fans` per floor and one of `spare` per room. The outer
body computes the floor's `m` and `c` and pushes `c` **before** the inner loop, so `fans[f]` exists
while the floor's rooms are done. The inner invariant restates the facts about the locals that the
helper call needs (the formula for `c`, `m`'s bound and what `m` is), and **where `c` sits in
`fans`** (`fans[f as int] == c`), which, with `i / 8 == f` (R3), links `c` to `fans[i / 8]` in the
"every room so far" invariant.

| Experiment | Verifier |
|---|---|
| off W2 `c == (m + 9) / 10,` | ✗ precondition `let r = w1_spare(v[8 * f + k], c);` · ✘ `c <= 200` · ✘ `tmp% <= 10 * c` |
| off W2 `fans[f as int] == c,` | ✗ invariant maintained `forall\|i: int\| 0 <= i < 8 * f + k ==> spare[i] + v[i] == 10 * fans[i / 8],` |

`quantize_groups` is W2 with `group_absmax` for `r1_loudest`, the exec scale for `(m + 9) / 10` and
`quantize_in_range` for `w1_spare`. Its inner loop needs about `sg`: its bounds
(`quantize_in_range` requires `1 <= s <= 0x4_0000`), a fact that makes `127 * sg` cover this group's
absmax (work out which), and `s[g as int] == sg`.

## Traps

- **Only one level of `absmax` unfolds** (R1). The loop invariant `m == absmax(x@, 32 * g, j)` is
  kept for free, but "every value is at most `m`" is not: it needs the induction lemma (R2).
- **Guard the recursive call** (R2). For the last value of the stretch the call's `requires` is
  false; the unfolding alone covers that case.
- **The lemma goes on the value you are about to quantize**, `32 * g + j`, inside the inner loop,
  not once per group.
- **Push the scale before the inner loop.** Pushed after it, `s[g]` does not exist while the
  group's values are checked ("invariant not satisfied before loop" on `s[g as int] == sg`).
- **The inner loop forgets `sg`** (R4): its bounds, what it is, and where it sits in `s` must be
  restated. It also forgets the outer invariants (`x.len() == 32 * ng`), so the read
  `x[32 * g + j]` needs `x.len() == 32 * ng` and `g < ng` restated.
- **The given `group_absmax` promises `m <= 2^24`.** That keeps `m + 126` in `i32` and gives
  `sg <= 0x4_0000`, which `quantize_in_range` requires.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| maximum of a stretch, as a spec | recursive spec fn on `n` that peels off the last value, `decreases n` | R1 |
| running maximum in a loop | `invariant m == maxfn(v@, lo, j as nat)`; body `if a > m { m = a; }` | R1 |
| a bound on that maximum | its own invariant (`m <= B`): the equation does not give it | R1 |
| every value <= the maximum | `proof fn` by induction: `if i < lo + n - 1 { lemma(v, lo, (n - 1) as nat, i); }` | R2 |
| use that fact at one index | `proof { lemma(v@, lo, n, i); }` right before the call that needs it | W1 |
| ceiling that covers its dividend | `(m + k - 1) / k` with a literal `k`: `m <= k * ((m + k - 1) / k)` is known | R3 |
| index `i` in group `g` | `i / 32 == g` for `32 * g <= i < 32 * g + 32`: known (literal divisor) | R3 |
| same with a variable divisor | `lemma_fundamental_div_mod(x, d)` (M197's R3) | R3 |
| an inner loop that uses the outer body's locals | restate their facts in the inner invariant | R4 |
| facts about what the inner loop leaves alone | known again after it, nothing to restate | R4 |
| a per-group value seen from the inner loop | push it first, then `invariant s[g as int] == sg` | W2 |
| return two Vecs | `-> (r: (Vec<A>, Vec<B>))`, return `(q, s)`; `ensures` reads `r.0`, `r.1` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
