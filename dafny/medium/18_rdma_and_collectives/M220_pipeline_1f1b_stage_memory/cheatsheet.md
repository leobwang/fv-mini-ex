# M220 · 1F1B: per-stage activation bound: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes, sequences and slices
`s[..k]`, `forall`/`exists` in specs, recursion. **New here:** what the verifier knows about seq
comprehensions and `+`, unfolding a last-element count on a prefix (extensionality), induction on
the prefix length toward a closed form, forall statements, and witnesses for `x in s[..j]`.

**The domain in one paragraph.** In pipeline parallelism a model is cut into S stages, each on its
own GPU, and a batch into M microbatches. A forward op F(m) on stage s computes microbatch m's
activations and keeps them, because the backward op B(m) needs them; B(m) frees them. GPipe runs all
M forwards, then all M backwards, so every stage holds M activations at its peak. 1F1B
(PipeDream-Flush) starts backwards as early as the dependencies allow: stage s runs only
w = min(S - 1 - s, M) warm-up forwards, then alternates one forward and one backward, then drains the
remaining backwards. Its peak is min(M, S - s) activations: at most S - s whatever M is, and exactly
S - s once M >= S - s. The last stage (s = S - 1) has no warm-up at all and holds at most 1.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M220` checks that. To try a SKELETON
checkpoint, edit a copy of your file and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a lemma call, a witness `assert`, or a forall statement that supplies it |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove the statement's own `ensures` for an arbitrary bound value | a step in the body: a lemma call, or a witness (R5) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it; or the assert itself is false (a wrong witness position) |
| index out of range | `s[p]` with `p` not known to be in `0 .. \|s\| - 1` | a bound in `requires`, or a different index |
| Warning: the conclusion of the body of this forall statement will not be known outside the forall statement | a forall statement without `ensures` whose body is more than one lemma call: it concludes nothing. Warnings fail the checker | add `ensures` to the forall statement (W3) |
| Warning: Could not find a trigger for this quantifier | here: a forall statement with an empty body, so the quantifier has no term to trigger on. Warnings fail the checker | put the lemma call in the body (R4) |
| value does not satisfy the subset constraints of 'nat' | an `int` is passed where a `nat` is expected, for example a bound variable of a forall statement whose type is (or is inferred as) `int`, passed to `Fetch(c)` (W3) | declare it `c: nat` |

---

## Part 1 · `ActivationBound`

Statement: for every prefix length `k` from 0 to `|Order(S, s, M)|` (that is `2 * M`), the
activations stage `s` holds after the first `k` ops of its 1F1B order lie between 0 and `S - s`.
`Order` is three seq comprehensions joined by `+`: warm-up forwards, steady pairs, cool-down
backwards. `InFlight` is a ghost function that peels off the last op, like `OnRack` in the guide.

"At most `S - s`" is not inductive: knowing it after `k - 1` ops says nothing about op `k`. The
exact value after `k` ops is inductive, so the proof is a helper lemma with a closed form (W1),
proved by induction on `k` (R3) with one extensionality step (R2), and a forall statement (R4) that
turns it into the bound for every `k` (W2).

### What the verifier knows about the order

**R1 · `seq(n, i requires 0 <= i < n => e)` and `a + b`** change the **context**: the length of a
comprehension, and every one of its elements, are known with no step, and so are the length and
elements of a concatenation (element `n + k` of `a + b` is element `k` of `b` when `|a| == n`). The
`requires` in the lambda is what lets the body use `i` as an index or as a `nat` (`Hang(i)` needs
`i >= 0`). What is not known is a recursive count over a prefix of symbolic length: that needs an
induction. Placeholders: `Evening(n)`, `n` hung coats then `n` fetched; `2 <= n`, `k < n`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Evening(n)\| == 2 * n;` | ✓ known |
| probe `assert Evening(n)[k] == Hang(k);` | ✓ known |
| probe `assert Evening(n)[n + k] == Fetch(k);` | ✓ known |
| probe `assert OnRack(Evening(n)[..k]) == k;` | ✗ unknown |

In the exercise this is why the helper's induction step needs no case split on the segment:
which op `Order(S, s, M)[k - 1]` is, the verifier works out from `k`, `w` and `M` by itself, `% 2`
and `/ 2` included.

### The helper: the exact count after every prefix

**R2 · `assert t[..k][..k - 1] == t[..k - 1];`** changes the **context**. `OnRack` (and the
exercise's `InFlight`) peels off the last element, so unfolding `OnRack(t[..k])` needs "`t[..k]`
without its last element is `t[..k - 1]`". The verifier does not see that by itself. The assert
makes it compare the two sequences element by element (extensionality); afterwards
`OnRack(t[..k])` unfolds to `OnRack(t[..k - 1])` plus the contribution of `t[k - 1]`.
Placeholders: `t: seq<Tag>`, `0 < k <= |t|`.

| Experiment | Verifier |
|---|---|
| off R2 `assert t[..k][..k - 1] == t[..k - 1];` | ✗ postcondition `ensures OnRack(t[..k]) == OnRack(t[..k - 1]) + (if t[k - 1].Hang? then 1 else -1)` |

**R3 · a recursive call `L(n, k - 1);`** changes the **context**: the induction hypothesis, `L`'s
`ensures` at `k - 1`, becomes known. Dafny's automatic induction does not supply it for these
lemmas, so the call is needed. With the R2 step on the prefix, the value after `k` elements follows
from the value after `k - 1`. Placeholders: the first half of `Evening(n)`, `k <= n`.

| Experiment | Verifier |
|---|---|
| off R3 `R3_hung(n, k - 1);` | ✗ postcondition `ensures OnRack(Evening(n)[..k]) == k` |

### From one k to every k

**R4 · `forall k | R(k) { L(n, k); }`** (a forall statement whose body is a single lemma call)
changes the **context**: Dafny proves `L` at an arbitrary `k` in the range and concludes
`forall k :: R(k) ==> (L's ensures at k)`. No `ensures` is needed on the statement when the body
is one call. Placeholders: `R3_hung` as `L`, the range `0 <= k <= n`.

| Experiment | Verifier |
|---|---|
| off R4 `forall k \| 0 <= k <= n { R3_hung(n, k); }` | ✗ postcondition `ensures forall k :: 0 <= k <= n ==> OnRack(Evening(n)[..k]) == k` |

### Worked combinations

**W1 · R2 + R3 with regimes:** the coats on the rack after every prefix of the evening: `k` while
coats are hung, `2 * n - k` while they are fetched. One `if` in the `ensures`. The proof does not
split on it: the recursive call and the extensionality step are all, because R1 tells the verifier
which event `Evening(n)[k - 1]` is. The exercise's helper has the same shape with three regimes.

| Experiment | Verifier |
|---|---|
| off W1 `W1_evening(n, k - 1);` | ✗ postcondition `ensures OnRack(Evening(n)[..k]) == if k <= n then k else 2 * n - k` |
| off W1 `assert Evening(n)[..k][..k - 1] == Evening(n)[..k - 1];` | ✗ postcondition `ensures OnRack(Evening(n)[..k]) == if k <= n then k else 2 * n - k` |

**W2 · R4 + W1:** a bound over every prefix, from the exact value. The arithmetic from "the value
is `k` or `2 * n - k`" to "between 0 and `n`" is linear, so the verifier does it by itself. After
the forall statement the fact is known at any particular `k`, such as the peak `k = n`.

| Experiment | Verifier |
|---|---|
| off W2 `forall k \| 0 <= k <= 2 * n { W1_evening(n, k); }` | ✗ postcondition `ensures forall k :: 0 <= k <= 2 * n ==> 0 <= OnRack(Evening(n)[..k]) <= n` |
| probe `assert OnRack(Evening(n)[..n]) == n;` | ✓ known |

## Part 2 · `BackwardAfterForward`

Statement: whenever op `j` of the order is `B(m)`, `F(m)` occurs among the ops before position
`j`, that is, in `Order(S, s, M)[..j]`. `x in s` is an `exists` over positions, so the proof
names the position of `F(m)`.

**R5 · `assert t[p] == x;` before a goal `x in t[..j]`** changes the **context**. The verifier never
invents a position: it tries only terms already in the proof. Asserting the element at a concrete
`p < j` puts the term in, and the membership follows. Placeholders: `t` with `t[i] == 2 * i` for
every `i`, `0 <= c < j <= |t|`.

| Experiment | Verifier |
|---|---|
| off R5 `assert t[c] == 2 * c;` | ✗ postcondition `ensures 2 * c in t[..j]` |

**W3 · R5 inside a forall statement with `ensures`:** every `Fetch(c)` of the evening comes after
`Hang(c)`. The statement is `forall j, c: nat | range ensures goal { body }`: the body is not a
single lemma call, so the statement needs its own `ensures`, and the body supplies the witness
`Hang(c)` at position `c`. Declare `c: nat`: without it Dafny types `c` as `int` there and
`Fetch(c)` gets "value does not satisfy the subset constraints of 'nat'".

| Experiment | Verifier |
|---|---|
| off W3 `assert Evening(n)[c] == Hang(c);` | ✗ forall postcondition `forall j, c: nat \| 0 <= j < 2 * n && Evening(n)[j] == Fetch(c) ensures Hang(c) in Evening(n)[..j] {` |

In the exercise `F(m)` has two possible positions: `m` in the warm-up when `m < w`, and
`w + 2 * (m - w)` in the steady pairs otherwise. One `var p := if … then … else …;` covers both.

## Part 3 · `BoundAttained`

Statement: with `M >= S`, stage 0 holds exactly `S` activations after its first `S` ops. Then the
bound of Part 1 at `s = 0` is reached, so it is not vacuous. Nothing new: as the probe of W2 shows,
the closed form gives the value at one particular `k`, here by one call of the Part 1 helper at
`s = 0`, `k = S` (the warm-up is `w = S - 1`, and op `S - 1` is the first steady `F`).

## Traps

- **The bound is not inductive.** A helper lemma that states only `0 <= InFlight(…) <= S - s` for
  prefix `k` cannot be proved from the same fact at `k - 1`: after the warm-up InFlight goes up
  and down. State the exact value (three regimes), then derive the bound.
- **Two steps, both needed.** The helper needs the recursive call (R3) and the extensionality
  step on `o[..k]` (R2). Either one missing gives the same single error at `if k > 0 {`.
- **Steady-state parity.** In the steady pairs InFlight is `w` after a whole number of pairs and
  `w + 1` just after the `F` of a pair. Writing `w + 1` for the whole regime fails.
- **The cool-down value is `2 * M - k`**, the backwards still to run, not `w - k`.
- **A forall statement without `ensures`** concludes something only when its body is a single
  lemma call. With a `var` and an `assert` in the body, add `ensures` (W3); otherwise Dafny warns
  that the conclusion is not known outside, and warnings fail the checker.
- **`nat` for the bound variable of a forall statement.** `Fetch(c)`, `B(m)` and `F(m)` need a
  `nat`. In W3, `forall j, c | …` infers `int` for `c` and fails; write `c: nat`. In the exercise
  Dafny happens to infer `nat` for `m` when you leave the type out, but `m: int` fails the same
  way. Writing `m: nat` is always safe.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact (a call, a step, a
  witness), not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| know an element of a comprehension or a concatenation | nothing: known by itself | R1 |
| unfold a last-element recursive count on a prefix | `assert o[..k][..k - 1] == o[..k - 1];` | R2 |
| induction on the prefix length | `if k > 0 { L(…, k - 1); … }` | R3 |
| a bound that is not inductive | prove the exact value (closed form with an `if` per regime), then the bound | W1, W2 |
| name a long term inside an `ensures` | `ensures var w := Warmup(S, s, M); …` | |
| a lemma about one k → a fact about every k | `forall k \| R(k) { L(…, k); }` | R4 |
| prove `x in s[..j]` | `assert s[p] == x;` for a concrete `p < j` | R5 |
| a forall statement whose body is more than one call | `forall j, m: nat \| R(j, m) ensures Q(j, m) { … }` | W3 |
| a value at one particular k | one call of the closed-form lemma at that k | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
