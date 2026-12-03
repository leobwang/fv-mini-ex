# M003 · Pointwise lemma over a Seq: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn` with `decreases`, `proof fn` with `requires`/`ensures`,
`assert`, `Seq<nat>` and indexing `s[i]`. **New here:** calling a lemma at chosen arguments,
`assert forall … implies … by { … }` to apply it at every element (or every pair), supplying a
missing fact (by a lemma call, or by a helper lemma of your own proved by induction), and
`s.map_values(f)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M003` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures`) | what the verifier knows at the end does not imply that clause | the lemma call (R1) or `assert forall` (R2) that supplies it |
| assertion failed, pointing at the right side of an `assert forall … implies Q by {` | the block did not prove `Q` for its fixed `k` | the lemma call inside the block (R2) |
| precondition not satisfied, with `failed precondition` under the lemma's `requires` | at the call, the verifier does not know the lemma's `requires` for these arguments | call it at the right arguments (R1), or write `implies` so the range is known inside the block (R2) |
| warning: using ==> in `assert forall` does not currently assume the antecedent in the body | the left side of `==>` is **not** known inside the block | write `implies` instead of `==>` (R2) |
| recursive function must have a decreases clause | a lemma calls itself and has no `decreases` | add `decreases n,` after its `ensures` (R3) |
| note: recommendation not met, at `s[i]` | information only: Verus could not see that the index is in range there; a symptom of the `==>` warning above | nothing by itself |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `s[i]` as `s.index(i)` and `old(s)` for a parameter `s`.

---

## Part 1 · `lemma_pow2_sorted`

Statement: `pow2(n)` is 2 to the power n, and `lemma_pow2_mono(a, b)` (provided) says `a <= b` implies
`pow2(a) <= pow2(b)`. `sorted(s)` means `s[i] <= s[j]` for every pair of indices `i < j`. Prove that
then `pow2(s[i]) <= pow2(s[j])` for every pair `i < j` too.

### One pair: a lemma call

**R1 · a lemma call `lemma_tri_le(a, b);`** changes the **context** for **one** pair of arguments.
Its `requires` at `(a, b)` become a goal at the call, and afterwards its `ensures` at `(a, b)` are
known. Nothing is known for other arguments. The verifier never calls a lemma by itself, and a lemma
proved by induction (as `lemma_tri_le` and the exercise's `lemma_pow2_mono` are) is a fact it cannot
find alone. Placeholders: `tri(n) = 0 + 1 + … + n`, `s: Seq<nat>` with `s[0] <= s[1]`.

| Experiment | Verifier |
|---|---|
| probe `lemma_tri_le(s[1], s[0]);` | ✗ precondition `x <= y` |
| off R1 `lemma_tri_le(s[0], s[1]);` | ✗ postcondition `tri(s[0]) <= tri(s[1])` |

The probe calls the lemma with its arguments swapped: its `requires` `x <= y` would need
`s[1] <= s[0]`, which is not known.

### Every element: `assert forall … implies … by`

**R2 · `assert forall|k: int| R(k) implies Q(k) by { … }`** changes the **context**. Inside the
block `k` is one fixed but arbitrary value and `R(k)` is known; the block must prove `Q(k)`. After
the block `forall|k: int| R(k) ==> Q(k)` is known. This is the direct way to apply a lemma at every
element: call it inside the block, at `k` (a broadcast wrapper lemma, E068, is the alternative). Write `implies`, not `==>`: with `==>` the left side is **not**
known inside the block (Verus only warns), so a lemma whose `requires` depends on it fails. Several
bound variables work the same way (`forall|i: int, j: int|`, W1). Placeholders: `s: Seq<nat>` whose
elements are all `<= m`.

| Experiment | Verifier |
|---|---|
| probe `assert forall\|k: int\| 0 <= k < s.len() ==> tri(s[k]) <= tri(m) by { lemma_tri_le(s[k], m); }` | ✗ precondition `x <= y` |
| probe `assert(s[k] <= m);` | ✓ known |
| off R2 `lemma_tri_le(s[k], m);` | ✗ assertion `implies tri(s[k]) <= tri(m) by {` |
| probe `assert(forall\|k: int\| 0 <= k < s.len() ==> tri(s[k]) <= tri(m));` | ✓ known |

The first probe is the `==>` version: inside its block `0 <= k < s.len()` is unknown, so the
`requires` forall gives nothing about `s[k]`. The second probe, inside the `implies` block, knows
`s[k] <= m`: the range is known there, so the `requires` forall applies at `k`.

### Worked combination

**W1 · R2 + R1 with two bound variables:** every element of `s` is at most every element of `t`, so
the same holds after `tri`. Inside the block `i` and `j` are fixed and both ranges are known, so the
`requires` gives `s[i] <= t[j]`, exactly what the lemma call at `(s[i], t[j])` needs.

| Experiment | Verifier |
|---|---|
| probe `assert(s[i] <= t[j]);` | ✓ known |
| off W1 `lemma_tri_le(s[i], t[j]);` | ✗ assertion `implies tri(s[i]) <= tri(t[j]) by {` |

The exercise has the same shape over one sequence: its pairs are `i < j`, and `sorted(s)` supplies
the lemma's `requires` inside the block.

## Part 2 · `lemma_pow2_strict`

Statement: `a < b` implies `pow2(a) < pow2(b)`. `lemma_pow2_mono` gives only `<=`, so the strict
step comes from one unfolding of `pow2(b)`, and that step multiplies by 2.

### A helper lemma by induction

**R3 · induction: a lemma that calls itself at a smaller argument** changes the **context**. With
`decreases n` the call at `n - 1` is allowed (the verifier checks that `n - 1 < n`), and its
`ensures` at `n - 1` is the induction hypothesis: afterwards that fact is known, and one unfolding
of the definition takes it to `n`. Without the call the verifier knows the definition only one
level deep, which is not enough for a fact about every `n`. Write such a lemma yourself, outside
the spec, when a fact you need is "for every n" over a recursive definition and no lemma you
already have gives it. Placeholders:
`twice(n) = 2 + … + 2` (`n` times), defined by recursion; the lemma proves `twice(n) == 2 * n`.

| Experiment | Verifier |
|---|---|
| probe `assert(twice((n - 1) as nat) == 2 * (n - 1));` | ✗ unknown |
| probe `assert(twice(n) == twice((n - 1) as nat) + 2);` | ✓ known |
| off R3 `r3_induction((n - 1) as nat);` | ✗ postcondition `twice(n) == 2 * n` |

The first probe, before the call, is the induction hypothesis: not known until the recursive call.
The second is one unfolding, which the verifier does by itself.

### Worked combination

**W2 · R1 + one unfolding, for a strict bound:** `x < y`, so `y > 0` and the verifier unfolds
`tri(y)` once by itself to `y + tri(y - 1)`. The lemma at `(x, y - 1)` gives
`tri(x) <= tri(y - 1)`, and `y > 0` makes the sum strictly larger.

| Experiment | Verifier |
|---|---|
| probe `assert(tri(y) == y + tri((y - 1) as nat));` | ✓ known |
| probe `assert(tri(x) <= tri((y - 1) as nat));` | ✗ unknown |
| off W2 `lemma_tri_le(x, (y - 1) as nat);` | ✗ postcondition `tri(x) < tri(y)` |

The exercise has the same shape with `pow2` and `lemma_pow2_mono` at `(a, b - 1)`, with one
difference: `pow2(b)` unfolds to `2 * pow2(b - 1)`, a product, and `2 * p > p` holds only when
`p > 0`. The verifier does not know `pow2(a) > 0` (it sees `pow2` one unfolding deep), so that
missing fact needs one more call at `a`. Two routes work: `lemma_pow2_mono(0, a)` (R1), which gives
`pow2(a) >= pow2(0) == 1`, or a helper lemma of your own that proves `pow2(n) > 0` for every `n`
by induction (R3).

## Part 3 · `lemma_map_strict`

Statement: `strictly_sorted(s)` means `s[i] < s[j]` for every pair of indices `i < j`. Prove that
the sequence `s.map_values(|x: nat| pow2(x))`, which holds `pow2(s[k])` at every index `k`, is
strictly sorted too.

### A mapped sequence: `map_values`

**R4 · `let t = s.map_values(|x: nat| f(x));`** names the sequence of `f` applied to every element.
It changes the **context** by itself: `t.len() == s.len()` is known, and for `k` in range
`t[k] == f(s[k])`. What is known about `f(s[k])` is still only what `f`'s definition and your lemma
calls give, so the lemma call is the step. Placeholders: `s: Seq<nat>`, an index `k` in range with
`s[k] <= 9`, and `f = tri`.

| Experiment | Verifier |
|---|---|
| probe `assert(t.len() == s.len());` | ✓ known |
| probe `assert(t[k] == tri(s[k]));` | ✓ known |
| off R4 `lemma_tri_le(s[k], 9);` | ✗ postcondition `s.map_values(\|x: nat\| tri(x))[k] <= tri(9)` |

The exercise combines R4 with W1's shape: an `assert forall` over the pairs `i < j` of `t`, with the
goal `t[i] < t[j]`, and inside the block the strict lemma at `(s[i], s[j])`.

## Traps

- **`==>` in `assert forall` drops the hypothesis.** Inside the block the left side of `==>` is not
  known; Verus warns and the lemma call fails with "precondition not satisfied". Write `implies`
  (R2).
- **A lemma is a fact about its arguments only.** Calling `lemma_pow2_mono` once outside the block
  proves one pair; the direct way to get the forall is the call inside `assert forall … by`, at
  the block's `i` and `j` (R1, R2). (A broadcast wrapper lemma, E068, is the alternative.)
- **Argument order matters.** The lemma's `requires a <= b` must hold for the arguments in the order
  given (R1's probe).
- **`sorted(s)` is used at the pair automatically.** Its body is a forall over `s[i]`, `s[j]`; inside
  the block the terms `s[i]` and `s[j]` appear, so the verifier instantiates it with no extra step
  (W1's probe shows the same).
- **`2 * p > p` needs `p > 0`.** In the strict lemma, `lemma_pow2_mono` at `(a, b - 1)` and the
  unfolding of `pow2(b)` still leave `pow2(a) > 0` unknown, and the error is just "postcondition not
  satisfied". Name the missing fact, then get it from `lemma_pow2_mono(0, a)` (R1), which gives
  `pow2(a) >= pow2(0) == 1`, or prove it as a helper by induction (R3).
- **A recursive helper needs `decreases`.** Without it Verus stops with "recursive function must
  have a decreases clause" before verifying anything (R3).
- **Use the strict lemma's order too.** In `lemma_map_strict` the call is at `(s[i], s[j])` with
  `i < j`; `strictly_sorted(s)` gives `s[i] < s[j]` inside the `implies` block only.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma's fact at chosen arguments | `lemma_pow2_mono(x, y);` (its `requires` at `x, y` must be known) | R1 |
| a lemma's fact at every element of a range | `assert forall\|k: int\| R(k) implies Q(k) by { lemma(…k…); }` | R2 |
| the hypothesis known inside the block | `implies`, not `==>` | R2 |
| a fact for every pair | `assert forall\|i: int, j: int\| R(i, j) implies Q(i, j) by { … }` | W1 |
| a "for every n" fact over a recursive spec fn | a helper `proof fn` with `decreases n,` that calls itself at `n - 1` | R3 |
| a strict bound from a monotone lemma | unfold once, then the lemma at `(x, y - 1)`; for a product also the factor `> 0` | W2 |
| `f` applied to every element | `let t = s.map_values(\|x: nat\| f(x));` then `t.len() == s.len()`, `t[k] == f(s[k])` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
