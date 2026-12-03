# E015 · Histogram increment: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** functions (a body that is one expression) with `ensures` that name the result as the
call `F(x)`, and the conditional expression `if c then e1 else e2` (E003). `nat` is the type of
integers `>= 0`. **New here:** maps: the type `map<K, V>`, membership `k in m`, the lookup `m[k]`
and its domain check, and the update `m[k := v]`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

A probe row may also list its failures, written as for a step (`✗ kind` and the clause), when the
kind of failure is the point of the experiment.

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E015` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, pointing into a function body (+ related location: the `ensures`) | the map the body builds does not satisfy that `ensures` | fix the key or the value of the update (R1), or the arm that chooses it (R2) |
| a postcondition could not be proved on this return path, pointing at a method's `{` (+ related location) | at the end of the method, what the verifier knows does not imply that `ensures` | assign the out-parameter a value that satisfies it |
| element might not be in domain | a lookup `m[k]` where `k in m` is not known | guard it: `if k in m then … m[k] … else …`, or `k in m && … m[k] …` (R2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Inc`

Statement: `Inc(m, k)` is the histogram `m` (a map from keys to counts) with the count of `k`
increased by one. A key that is absent from `m` counts as 0, so afterwards it is present with count
1. Every other key keeps its presence and its count.

### Updating a map

**R1 · `m[k := v]`** is an expression: a *new* map, and `m` itself is unchanged. It changes the
**context**: about `m[k := v]` the verifier knows by itself that `k` is a key with value `v`, that
every other key `j` is a key exactly when it is a key of `m`, and that such a `j` keeps its value
`m[j]`. It does not know whether `k` was a key of `m` before, so it cannot tell the size
`|m[k := v]|`. Placeholders: the price list `stock: map<string, int>`, the key `"pen"`, the value 3;
the body is written over two lines (`stock` / `["pen" := 3]`), as E003 does, so that the update
alone can be toggled.

| Experiment | Verifier |
|---|---|
| probe `assert "pen" in stock;` | ✗ unknown |
| off R1 `["pen" := 3]` | ✗ postcondition `ensures "pen" in R1_SetPen(stock)` · ✗ postcondition `ensures R1_SetPen(stock)["pen"] == 3` |
| probe `assert "pen" in s && s["pen"] == 3;` | ✓ known |
| probe `assert "ink" in stock ==> "ink" in s && s["ink"] == stock["ink"];` | ✓ known |
| probe `assert "ink" in s ==> "ink" in stock;` | ✓ known |
| probe `assert \|s\| == \|stock\| + 1;` | ✗ unknown |

The first probe is in front of the body (`assert F; e` is an expression too): `"pen"` may or may not
be a key of `stock`. The other probes are in `R1_probe`, on `s := stock["pen" := 3]`: the key and its
new value, and the other keys unchanged, are known. The size is not: if `"pen"` was already a key,
`s` has as many keys as `stock`.

### Looking up a key

**R2 · `k in m`, `m[k]`, and the guard `if k in m then m[k] else d`.** `k in m` is a `bool`: is `k`
a key of `m`? (`k !in m` is its negation.) The lookup `m[k]` has a **goal** of its own: `k in m` must
be known where it is written, otherwise Dafny says "element might not be in domain". The conditional
expression supplies it: in the then-arm the verifier knows `k in m` (E003), and the else-arm gives
the value for an absent key. A left conjunct does the same: in `k in m && m[k] > 0` the right side is
checked knowing the left. So does the left side of `==>`: in `k in m ==> m[k] > 0` the right side is
checked knowing `k in m`. That is how the exercise's last `ensures`
(`j != k && j in m ==> Inc(m, k)[j] == m[j]`) may look up `m[j]`. Its lookup `Inc(m, k)[j]` needs
`j in Inc(m, k)` as well: that comes from the `ensures` before it, because earlier `ensures` are
known when a later one is checked. (Delete the third `ensures` from a copy of `solution.dfy` and the
last one gives "element might not be in domain"; delete the first and the second one does, at
`Inc(m, k)[k]`.)
Placeholders: `stock: map<string, int>`, `item: string`, the default 0; `r` starts as 0.

| Experiment | Verifier |
|---|---|
| probe `r := stock[item];` | ✗ unknown (Dafny: element might not be in domain) |
| probe `assert item in stock && stock[item] > 0;` | ✗ assertion `assert item in stock && stock[item] > 0;` |
| probe `assert stock[item] > 0 && item in stock;` | ✗ unknown (element might not be in domain, then assertion might not hold) |
| off R2 `r := if item in stock then stock[item] else 0;` | ✗ postcondition `ensures item in stock ==> r == stock[item]` |

The two `assert` probes say the same thing in a different order. The first fails only as an
assertion (the facts are unknown, but the lookup is well-formed: `item in stock` is checked first).
The second also gives the domain error, because `stock[item]` comes before the guard.

### Worked combinations

**W1 · R1 + R2:** a ballot box `votes: map<string, int>` from voter to choice; only a voter's first
vote counts. If `v` already voted, the map stays as it is; otherwise `v` is added with choice `c`.
Here the conditional expression chooses between two *maps*, and the update adds the new key.

| Experiment | Verifier |
|---|---|
| probe `assert v in votes;` | ✗ unknown |
| off W1 `if v in votes then votes else` | ✗ postcondition `ensures v in votes ==> W1_FirstVote(votes, v, c)[v] == votes[v]` |

Without the guard the body is `votes[v := c]`: a voter who already voted gets the new choice, and the
`ensures` for that case fails. Its other two `ensures` still hold.

The exercise combines the two: an update at `k` (R1) whose new value is chosen by a guard on `k in m`
(R2). Putting the conditional outside, as W1 does, and updating in both arms works too.

## Traps

- **`m[k]` on a key that may be absent** gives "element might not be in domain", not a postcondition
  error. Look up only where `k in m` is known (R2).
- **`m[k := v]` does not change `m`.** It is a new map; a function body returns it, it does not assign
  it.
- **An absent key counts as 0 here,** so its new count is 1, not `m[k] + 1` (which is not even
  well-formed there).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a map type | `map<int, nat>`, `map<string, int>` | R1 |
| m with key k set to v | `m[k := v]` (a new map) | R1 |
| is k a key? | `k in m`, `k !in m` | R2 |
| the value at k | `m[k]`, only where `k in m` is known | R2 |
| the value at k, or d if absent | `if k in m then m[k] else d` | R2 |
| choose between two maps | `if k in m then m else m[k := v]` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
