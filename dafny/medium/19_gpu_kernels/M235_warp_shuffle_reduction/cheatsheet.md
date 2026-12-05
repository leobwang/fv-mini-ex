# M235 · Warp-shuffle reduction: every lane holds the sum: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, sequences, slices `s[..k]` and
`s[k..]`, recursive functions, helper lemmas called from a proof. The topic's synchronous step
model (E132: a step is one seq comprehension over the threads). **New here:** a per-lane
invariant whose index is `t % (2 * s)`, a ghost function of your own written as a seq
comprehension, `reveal` for an opaque function, and chaining lemma calls so that one call's
`ensures` is the next call's `requires`. The two `Sum` helpers are M226's, word for word: the
append helper (W1) with `{:induction false}` and its recursive call, and the pointwise helper
with no attribute and an empty body (see R2). If you solved M226, copy them.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M235` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (related location: the `ensures`) | on that path (an `if` branch is its own path) the context does not give the `ensures` | the recursive call (R2), an extensionality step (R1, R3), a `reveal` (R5), or a helper call (W4) |
| a precondition for this call could not be proved (related location: a `requires` of the callee) | the facts before the call do not give that `requires`; in the exercise, the per-lane `requires` of your step helper | the call before it that supplies the fact (W4: the step helper at the previous stride) |
| function precondition could not be proved (related location: `requires … s in {1, 2, 4, 8, 16}`) | a use of `XorStep(v, s)` or `Partner(t, s)` where `s` is not known to be one of the five strides | state the strides as the set, as XorStep does |
| Verification out of resource | the verifier gave up within its limit; in this exercise, AllLanesSum missing one of its helper calls | the missing call (W4) |

---

## Part 1 · `AllLanesSum`

Statement: a warp is `WARP = 32` lanes, and `v[t]` is lane `t`'s int. The butterfly reduction
of the CUDA C++ Programming Guide runs `value += __shfl_xor_sync(0xffffffff, value, s)` for
`s = 16, 8, 4, 2, 1`: lane `t` adds the value of lane `t ^ s` (`t` with its bit of value `s`
flipped). `Partner(t, s)` is that lane, `t + s` when `(t / s) % 2 == 0` and `t - s` otherwise; it
is opaque, and its range `0 <= Partner(t, s) < WARP` is its `ensures`. `XorStep(v, s)` is one
step and `WarpAllReduce(v)` the five. `Sum(a)` is the sum of the ints in `a`, peeling off the
last element. Prove `WarpAllReduce(v)[t] == Sum(v)` for **every** lane `t`.

The steps are synchronous: every lane reads its partner's value from before the step, and all
lanes update together. For a shuffle that is exact: it is one warp-wide exchange of registers,
with no shared memory and no race.

Why a per-lane fact: a step adds every lane's partner to it, so the total over the 32 lanes
doubles at each step, and no total over the lanes is kept. What is kept: before the step at `s`
the lanes repeat with period `2 * s` (lane `t` holds `f[t % (2 * s)]` for a list `f` of `2 * s`
values), and after it they repeat with period `s`, through the list that folds `f` in half. Lane
`t` and lane `t ^ s` are the two halves of one period, so each adds the other's value.

### Sum over appends and halves

**R1 · `assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];`** changes the **context**. A
last-element recursive function (`Pages` in the guide, `Sum` in the exercise) unfolds on `a + b`
by itself, but to `Pages((a + b)[..|a + b| - 1])`, as the probe shows. A fact about
`a + b[..|b| - 1]` (an induction hypothesis on the shorter `b`) is about a different term. The
assert compares the two sequences element by element (extensionality); afterwards `Pages` of one
is `Pages` of the other. Placeholders: `a b: seq<int>` with `|b| > 0`.

| Experiment | Verifier |
|---|---|
| probe `assert Pages(a + b) == Pages((a + b)[..\|a + b\| - 1]) + b[\|b\| - 1];` | ✓ known |
| off R1 `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1];` | ✗ postcondition `ensures Pages(a + b) == Pages(a + b[..\|b\| - 1]) + b[\|b\| - 1]` |

**R2 · `{:induction false}` with a recursive call on shorter sequences** changes the **context**.
With the attribute, the lemma's own `ensures` at smaller arguments is known only where the body
calls the lemma; the call is the induction hypothesis, and `decreases |book|` is its termination
measure. The guide's lemma: if each book is its text pages plus its picture pages, the shelf is
the text total plus the picture total. The call's `requires` on the three prefixes holds by
itself (the probe). Without the attribute Dafny's automatic induction makes this call itself
and proves the lemma with an empty body; the exercise's pointwise helper can be left that way.
The append lemma (W1) still needs its extensionality steps. Placeholders:
`book text pics: seq<int>` of one length, `n = |book| - 1`.

| Experiment | Verifier |
|---|---|
| probe `assert forall i :: 0 <= i < n ==> book[..n][i] == text[..n][i] + pics[..n][i];` | ✓ known |
| off R2 `R2_pairwise(book[..n], text[..n], pics[..n]);` | ✗ postcondition `ensures Pages(book) == Pages(text) + Pages(pics)` |

**R3 · `assert a == a[..k] + a[k..];`** changes the **context**. A fact about an append,
`Pages(x + y) == …`, applies to a whole sequence only once it is known to BE that append. The
assert proves it element by element; afterwards `Pages(a)` and `Pages(a[..k] + a[k..])` are
interchangeable. The probe shows that splitting the total itself still needs the append lemma
(W1). Placeholders: `a: seq<int>`, `k` with `0 <= k <= |a|`.

| Experiment | Verifier |
|---|---|
| probe `assert Pages(a) == Pages(a[..k]) + Pages(a[k..]);` | ✗ unknown |
| off R3 `assert a == a[..k] + a[k..];` | ✗ postcondition `ensures Pages(a) == Pages(a[..k] + a[k..])` |

### The fold, and one step per lane

**R4 · a ghost function written as one seq comprehension,
`seq(k, i requires 0 <= i < k => a[i] + a[i + k])`,** changes the **context** wherever it is
used: its length `k` and each element (at an index in range) are known with no step, so it needs
no `ensures` of its own. `requires 0 <= i < k` inside the lambda is what lets the body index
`a[i + k]`. In the guide, `Bind(a, k)` binds book `i` of a shelf of `2 * k` books with book
`i + k`; the exercise's fold is the same shape on lane values. This entry has no step: the
probes show what is known. Placeholders: `a: seq<int>`, `k > 0` with `|a| == 2 * k`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Bind(a, k)\| == k;` | ✓ known |
| probe `assert Bind(a, k)[0] == a[0] + a[k];` | ✓ known |
| probe `assert Bind(a, k)[k - 1] == a[k - 1] + a[2 * k - 1];` | ✓ known |

**R5 · `reveal Right();`** changes the **context**: from that line on, the body of the opaque
function is known, so `Right(t, m)` can be computed. Before it, only its `ensures` (the range,
the probe) is known. The exercise's `Partner` is opaque the same way. In the guide, `Right(t, m)`
is the seat `m` places to the right of seat `t` at a round table of `SEATS = 16`. Placeholders:
`t` with `0 <= t < SEATS`.

| Experiment | Verifier |
|---|---|
| probe `assert 0 <= Right(t, 4) < SEATS;` | ✓ known |
| off R5 `reveal Right();` | ✗ postcondition `ensures Right(t, 4) == (t + 4) % SEATS` |

### Worked combinations

**W1 · R1 + R2:** two shelves side by side add up, `Pages(a + b) == Pages(a) + Pages(b)`.
Induction on `b` with `{:induction false}`: when `b` is empty, `a + b` is `a` (one extensionality
step); otherwise unfold the last book (R1) and call the lemma on `b[..|b| - 1]` (R2). Every step
is needed, on its own branch.

| Experiment | Verifier |
|---|---|
| off W1 `assert a + b == a;` | ✗ postcondition `ensures Pages(a + b) == Pages(a) + Pages(b)` |
| off W1 `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1];` | ✗ postcondition `ensures Pages(a + b) == Pages(a) + Pages(b)` |
| off W1 `W1_append(a, b[..\|b\| - 1]);` | ✗ postcondition `ensures Pages(a + b) == Pages(a) + Pages(b)` |

**W2 · R2 + R3 + R4 + W1:** binding keeps the page count, `Pages(Bind(a, k)) == Pages(a)`.
`Bind(a, k)` is pointwise the first half plus the second half (R4), so R2 on `Bind(a, k)`,
`a[..k]`, `a[k..]` gives the sum of the halves' totals (the probe after it is known); R3 sees `a`
as the halves appended, and W1 adds them.

| Experiment | Verifier |
|---|---|
| off W2 `R2_pairwise(Bind(a, k), a[..k], a[k..]);` | ✗ postcondition `ensures Pages(Bind(a, k)) == Pages(a)` |
| probe `assert Pages(Bind(a, k)) == Pages(a[..k]) + Pages(a[k..]);` | ✓ known |
| off W2 `assert a == a[..k] + a[k..];` | ✗ postcondition `ensures Pages(Bind(a, k)) == Pages(a)` |
| off W2 `W1_append(a[..k], a[k..]);` | ✗ postcondition `ensures Pages(Bind(a, k)) == Pages(a)` |

**W3 · R4 + R5:** one round at the table, seat by seat. In a round with gap `m` every guest adds
the number of the guest `m` seats to the right. If the numbers repeat with period `2 * m`
(seat `t` holds `f[t % (2 * m)]`), then after the round they repeat with period `m`, through
`Bind(f, m)`: seat `t` and seat `t + m` lie in the two halves of one period, so each adds the
other's number. The only step is the reveal. After it the verifier splits `m` over the set
`{1, 2, 4, 8}` and `t % (2 * m)` into its lower and upper half by itself. The probe shows that
the round's elements are known before the reveal (R4); what is missing is `Right`'s body.

| Experiment | Verifier |
|---|---|
| probe `assert Round(v, m)[0] == v[0] + v[Right(0, m)];` | ✓ known |
| off W3 `reveal Right();` | ✗ postcondition `ensures forall t :: 0 <= t < SEATS ==> Round(v, m)[t] == Bind(f, m)[t % m]` |

**W4 · W3 + W2:** two rounds, gaps 8 then 4, on named lists (`var g8 := Bind(v, 8);`). The first
W3 call, with `f = v` (at gap 8, `t % 16` is `t`, so its `requires` holds by itself), gives the
per-seat fact that the second call requires. The W2 calls carry the page total through both
bindings. Each call is needed. Without the first, the second call's `requires` fails; without
the second, the verifier tries to unfold both rounds for every seat and runs out of resource,
just as AllLanesSum does when one of its step calls is missing.

| Experiment | Verifier |
|---|---|
| off W4 `W3_round(v, v, 8);` | ✗ precondition `requires forall t :: 0 <= t < SEATS ==> v[t] == f[t % (2 * m)]` |
| off W4 `W3_round(Round(v, 8), g8, 4);` | ✗ out of resource `W4_two_rounds` |
| off W4 `W2_bind(v, 8);` | ✗ postcondition `ensures Pages(Bind(Bind(v, 8), 4)) == Pages(v)` |
| off W4 `W2_bind(g8, 4);` | ✗ postcondition `ensures Pages(Bind(Bind(v, 8), 4)) == Pages(v)` |

The exercise is W4 with five steps instead of two: the step helper is W3 with `XorStep` for
`Round` and `Partner` for `Right` (the lane `t ^ s` is in the other half of `t`'s period, as seat
`t + m` is), the fold-total helper is W2 with `Sum` for `Pages`, and after the step at `s = 1`
every lane holds the single element of the last fold, whose `Sum` is that element.

## Traps

- **A total over the lanes is the wrong invariant.** Unlike M226, where only the live cells
  change, every lane adds a partner at every step, so the sum over all 32 lanes doubles. And the
  claim is about every lane, so tracking lane 0 alone (or the first few lanes) is not enough.
  Track each lane's value as `f[t % (2 * s)]`.
- **Strides as a set, not a range.** `XorStep(v, s)` requires `s in {1, 2, 4, 8, 16}`. A step
  helper with `requires 1 <= s && 2 * s <= WARP` gets "function precondition could not be
  proved" at `XorStep(v, s)` in its own `ensures` (and runs out of resource). The set also lets
  the verifier split `s` into the five cases by itself.
- **The reveal goes in the step helper, not in AllLanesSum.** Without `reveal Partner();` the
  step helper fails with the postcondition error on its `ensures`. AllLanesSum needs no reveal:
  it only uses the helper's `ensures`.
- **Name the intermediate lists.** `var f8 := Fold(Fold(v, 16), 8);` and the like keep the
  chain of calls readable and the terms identical between one call's `ensures` and the next
  call's `requires`. A missing call in the chain usually shows as "Verification out of
  resource" on AllLanesSum, not as a clean error; the first call (at `s = 16`) shows as a
  precondition error on the call at `s = 8`.
- **Extensionality is never automatic for a function argument.** `Sum(a + b)` against
  `Sum(a + b[..|b| - 1])`, and `Sum(a)` against `Sum(a[..k] + a[k..])`, each need an `assert`
  that the two sequences are equal (R1, R3).
- **`{:induction false}` makes the recursive call yours.** Without the attribute Dafny's
  automatic induction supplies the hypothesis: the pointwise helper verifies with an empty body
  (the SKELETON leaves it that way), and the append helper with only its two extensionality
  steps. With the attribute (as the guide does), every hypothesis is a call you can see; the
  pointwise helper with the attribute and an empty body fails with the postcondition error.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact: usually a recursive
  call, an extensionality step, a reveal, or a helper call.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element recursive function on `a + b` | `assert (a + b)[..\|a + b\| - 1] == a + b[..\|b\| - 1];` | R1 |
| the empty case of an append | `assert a + b == a;` (when `\|b\| == 0`) | W1 |
| an induction hypothesis on shorter sequences | `{:induction false}`, `decreases \|x\|`, then `L(x[..n], a[..n], b[..n]);` | R2 |
| `F(x) == F(a) + F(b)` from a pointwise sum | a pointwise lemma: by R2, or no attribute and an empty body | R2, W2 |
| apply an append lemma to a whole sequence | `assert a == a[..k] + a[k..];` | R3 |
| a list folded in half, as a ghost function | `seq(k, i requires 0 <= i < k => a[i] + a[i + k])` | R4 |
| folding keeps the total | pointwise lemma + split step + append lemma | W2 |
| use an opaque function's body | `reveal F();`, first line of the helper that needs it | R5 |
| one step, every lane | `requires forall t :: … v[t] == f[t % (2 * s)]`, `ensures forall t :: … Step(v, s)[t] == Fold(f, s)[t % s]` | W3 |
| a chain of steps | named lists, one step call and one fold-total call per stride | W4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
