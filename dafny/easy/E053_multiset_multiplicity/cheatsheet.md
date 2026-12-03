# E053 · Multiset multiplicity: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions and methods with `ensures`, a `forall` inside an `ensures`, and
the multiset type `multiset<T>` with its literal `multiset{3, 1, 3}` and the conversion
`multiset(s)` of a sequence (E014). **New here:** reading one element's multiplicity `m[x]`, and
the multiplicity update `m[x := n]`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E053` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the value the function or method returns does not have the multiplicity that `ensures` names | check the new count in the update, and which multiset it is read from (W1) |
| new number of occurrences might be negative | in `m[x := n]`, `n` is not known to be `>= 0` (a count is a `nat`) | make `n` a sum of nats, or add a `requires` that keeps it nonnegative (`requires x in m` before `m[x] - 1`) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `AddCopies`

Statement: `AddCopies(m, x, k)` is the multiset `m` with `k` more copies of `x`. In the result, the
multiplicity of `x` (its number of copies) is `m[x] + k`, and every other element `y` has the same
multiplicity as in `m`. The body is one expression.

### Counting copies, and setting one count

**R1 · multiplicity `m[x]` and multiplicity update `m[x := n]`.** For `m: multiset<int>`, `m[x]` is
a `nat`: the number of copies of `x` in `m`. It is `0` when `x` is absent; unlike a sequence index,
it is never an error. `x in m` means `m[x] > 0`. The update `m[x := n]` is a new multiset: `m` with
the multiplicity of `x` set to `n` and every other multiplicity unchanged. The assignment
`r := m[x := n];` changes the **context**: afterwards the verifier knows `r[x] == n`, and
`r[y] == m[y]` for every `y != x`, which is exactly the shape of a "nothing else changed"
`ensures`. The new count `n` must be a `nat`. The same syntax updates a sequence element or a map
entry; for a multiset it sets a count. Placeholders: `m: multiset<int>`, `x: int`, the result `r`,
the new count `2`.

| Experiment | Verifier |
|---|---|
| probe `assert multiset{3, 1, 3}[3] == 2;` | ✓ known |
| probe `assert multiset{5, 5}[7] == 0;` | ✓ known |
| probe `assert r[x] == 2;` | ✗ unknown |
| off R1 `r := r[x := 2];` | ✗ postcondition `ensures r[x] == 2` |
| probe `assert x in r;` | ✓ known |
| probe `assert r[x + 1] == m[x + 1];` | ✓ known |
| probe `assert \|r\| == \|m\| - m[x] + 2;` | ✓ known |

Before the step, `r` is `m`, whose count of `x` is unknown. After it the verifier knows the count of
`x` (so `x in r`), that every other count is `m`'s (`x + 1` is just some other element), and even
the new size `|r|`: `m`'s size, minus the old copies of `x`, plus the new ones. Only the first
`ensures` is reported without the step; the second holds, since `r` is `m`.

### Worked combinations

**W1 · R1 twice:** swap the multiplicities of `x` and `y`. Two updates in a row, each reading its
new count from the **old** multiset `m`. After the first update, `r[x]` is already `m[y]`, so a
second update that reads `r[x]` would copy the wrong count.

| Experiment | Verifier |
|---|---|
| off W1 `r := r[x := m[y]];` | ✗ postcondition `ensures r[x] == m[y] && r[y] == m[x]` |
| probe `assert r[x] == m[x];` | ✗ unknown |
| off W1 `r := r[y := m[x]];` | ✗ postcondition `ensures r[x] == m[y] && r[y] == m[x]` |
| probe `r := r[y := r[x]];` | ✗ postcondition `ensures r[x] == m[y] && r[y] == m[x]` |

The probe between the steps shows the half-updated `r`: its count of `x` is no longer `m[x]`. The
last probe is the broken alternative: a third update that reads `r[x]` (now `m[y]`) sets `y`'s count
back to `m[y]`.

The exercise is one R1 update in a function body: the count of `x` set to a new value computed from
the old multiset `m` (W1), and every other count kept, which is what the second `ensures` asks.

## Traps

- **The checker cannot force the update.** A recursive body that adds one copy per call with
  multiset union (`+ multiset{x}`) also verifies (measured), since a function's `ensures` may be
  assumed for its recursive call. The point of the problem is the one-step update `m[x := …]`
  (H3); the recursive route is longer and teaches nothing new.
- **Counts are `nat`.** `m[x := m[x] - 1]` with nothing known about `m[x]` gives "new number of
  occurrences might be negative"; it needs `requires x in m`. `m[x] + k` with `k: nat` is always
  fine.
- **Read the new count from the old multiset.** `m[x := k]` forgets the copies `m` already had
  (the postcondition on `m[x] + k` fails). In a chain of updates, a count read from the
  half-updated value is already changed (W1).
- **`m[x]` is never out of range.** An absent `x` has multiplicity `0`; there is no index error, as
  there would be for a sequence.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the number of copies of `x` in `m` | `m[x]` (a `nat`; `0` when absent) | R1 |
| is `x` in `m` | `x in m` (the same as `m[x] > 0`) | R1 |
| `m` with `x`'s count set to `n` | `m[x := n]` (`n` a `nat`; all other counts kept) | R1 |
| size after an update | `\|m[x := n]\| == \|m\| - m[x] + n` (known automatically) | R1 |
| several updates in a row | read each new count from the old multiset, not the half-updated one | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
