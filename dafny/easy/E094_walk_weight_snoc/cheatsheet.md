# E094 · Weight of an extended walk: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, recursive functions, sequences,
slices `s[1..]` and concatenation `s + [x]`. **New here:** the weighted-graph model this topic
uses (a square weight matrix `W` and the front-recursive walk weight `Weight`), induction on a
sequence by a recursive lemma call under `{:induction false}`, and the extensionality step that
lets a front-recursive function see past an element appended at the end.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E094` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (the `if` branch, or the end of the lemma) the context does not give the `ensures` | the missing step on that path: the induction call (R1) or the extensionality assert (R2) |
| a precondition for this call could not be proved (+ related location: a `requires` of the lemma) | a recursive call where the smaller argument breaks the lemma's own `requires` (here `p[1..]` is empty) | guard the call: that guard is the base case (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Verification out of resource | on a lemma about a recursive function, often Dafny's own induction attempt failing | add `{:induction false}`, then read the real error (R2) |

---

## Part 1 · `WeightSnoc`

Statement: the graph is a **complete digraph** on the vertices `0 .. n - 1`, where `n = |W|`: every
ordered pair `u, v` has an edge `u -> v` of weight `W[u][v]`, a `nat`. `Square(W)` says `W` is an
`n`-by-`n` matrix (every row has `n` entries). A **walk** is a nonempty vertex sequence `p`
(every `p[i] < n`); it has `|p| - 1` edges, `p[0] -> p[1]`, `p[1] -> p[2]`, and so on.
`Weight(W, p)` is the sum of their weights, defined from the **front**: 0 for a walk with one
vertex, else `W[p[0]][p[1]] + Weight(W, p[1..])`. `WeightSnoc` says that appending a vertex `v`
("snoc", cons at the end) adds the weight of the new last edge `p[|p| - 1] -> v`. Every problem in
this topic uses the same `Square` and `Weight`; Dijkstra's proof reuses this fact.

### Induction on a sequence

**R1 · a recursive lemma call `L(s[1..]);`** changes the **context**: the lemma's own `ensures`
at `s[1..]` becomes known (the induction hypothesis). The call adds two goals: the argument is
smaller (`|s[1..]| < |s|`, which Dafny sees by itself) and the lemma's `requires` hold at
`s[1..]`. A lemma that needs `|s| >= 1` can call itself only when `|s| >= 2`, so the call sits
under `if |s| >= 2`; the other case, `|s| == 1`, is the base case. `{:induction false}` turns off
Dafny's automatic induction, which would otherwise assume the hypothesis by itself: the exercise's
lemma carries it so that the empty body fails and you write the call. Placeholders:
`Dist(a, b)`, the distance between positions `a`, `b` on a number line; `Travel(s)`, the total
distance walked through the positions `s[0], s[1], …` (front-recursive over consecutive pairs,
like `Weight`); `ensures Travel(s) >= Dist(s[0], s[|s| - 1])` (walking never beats the straight
line).

| Experiment | Verifier |
|---|---|
| probe `R1_induction(s[1..]);` | ✗ precondition `requires \|s\| >= 1` |
| probe `assert Travel(s) == Dist(s[0], s[1]) + Travel(s[1..]);` | ✓ known |
| probe `assert Travel(s[1..]) >= Dist(s[1], s[\|s\| - 1]);` | ✗ unknown |
| off R1 `R1_induction(s[1..]);` | ✗ postcondition `ensures Travel(s) >= Dist(s[0], s[\|s\| - 1])` |

The second probe shows that one unfolding of `Travel` is free; the third that the hypothesis is
not, until the call.

### The tail of an extended sequence

**R2 · `assert (s + [x])[1..] == s[1..] + [x];`** changes the **context**. `Travel(s + [x])`
unfolds by itself to its first pair plus `Travel((s + [x])[1..])`, and `(s + [x])[1] == s[1]` is
known. But `(s + [x])[1..]` and `s[1..] + [x]` are different terms to the verifier, so the
induction hypothesis, which talks about `s[1..] + [x]`, does not apply. The assert makes it compare
the two sequences element by element (extensionality); afterwards they are the same term.
Placeholders: `x: int`, `requires |s| >= 2`. `R2_tail` is no induction, but it carries
`{:induction false}` as well, so the failure reads as a postcondition and not as "out of resource".

| Experiment | Verifier |
|---|---|
| probe `assert (s + [x])[1] == s[1];` | ✓ known |
| probe `assert Travel(s + [x]) == Dist(s[0], s[1]) + Travel((s + [x])[1..]);` | ✓ known |
| off R2 `assert (s + [x])[1..] == s[1..] + [x];` | ✗ postcondition `ensures Travel(s + [x]) == Dist(s[0], s[1]) + Travel(s[1..] + [x])` |

### Worked combinations

**W1 · R1 + R2:** staying put at the end adds no distance: with `x` the last position,
`Travel(s + [x]) == Travel(s)`. Split on `|s| >= 2`. In the branch, the extensionality assert
(R2) and then the call on `s[1..]` (R1); `x` is still the last position of `s[1..]`, so the call's
`requires` holds. For `|s| == 1`, `s + [x]` is two equal positions, distance 0: no step.

| Experiment | Verifier |
|---|---|
| off W1 `assert (s + [x])[1..] == s[1..] + [x];` | ✗ postcondition `ensures Travel(s + [x]) == Travel(s)` |
| probe `assert Travel(s[1..] + [x]) == Travel(s[1..]);` | ✗ unknown |
| off W1 `W1_stay(s[1..], x);` | ✗ postcondition `ensures Travel(s + [x]) == Travel(s)` |

The exercise has the same shape, with `W[p[|p| - 1]][v]` in place of the zero distance.

## Traps

- **`{:induction false}` is why the empty body fails.** Without the attribute, Dafny's automatic
  induction supplies the hypothesis and the extensionality assert alone verifies `WeightSnoc`.
  With it, the hypothesis exists only where you call the lemma (R1).
- **Both steps are needed.** The recursive call alone fails (the hypothesis is about
  `p[1..] + [v]`, the unfolding about `(p + [v])[1..]`), and the assert alone fails (no
  hypothesis). Both failures are the same postcondition error, on the `if |p| >= 2` branch.
- **Guard the call.** Calling `WeightSnoc(W, p[1..], v)` unconditionally gives "a precondition for
  this call could not be proved" on `requires |p| >= 1`. The base case `|p| == 1` needs no step:
  `Weight(W, p + [v])` is one edge, `W[p[0]][v]`, and the verifier sees that by itself.
- **"Out of resource" on a lemma about a recursive function** often hides a plain failed
  postcondition behind Dafny's own induction attempt. `{:induction false}` shows the real error
  (R2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: here, a missing call or a missing extensionality step.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a sequence `s` | `if \|s\| >= 2 { …; L(s[1..]); }` in a lemma `L` | R1 |
| turn off Dafny's own induction | `lemma {:induction false} L(…)` | R1 |
| base case of a lemma with `requires \|s\| >= 1` | the `\|s\| == 1` path: no recursive call | R1 |
| unfold a front-recursive function past an appended element | `assert (s + [x])[1..] == s[1..] + [x];` | R2 |
| append one element and recurse | R2's assert, then `L(s[1..], x);` under the guard | W1 |
| weight of a walk in this topic | `Weight(W, p)`, front-recursive, `requires Square(W)` and every `p[i] < \|W\|` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
