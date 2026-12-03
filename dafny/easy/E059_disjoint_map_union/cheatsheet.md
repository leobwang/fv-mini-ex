# E059 · Disjoint map union: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions and methods with `requires`/`ensures`, a `forall` inside an
`ensures`, maps `map<K, V>` with membership `k in m`, lookup `m[k]` and update `m[k := v]` (E015),
the key set `m.Keys` (E041), and set union `A + B`. **New here:** map union `a + b` (the right map
overrides), and disjointness `A !! B` of two sets.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E059` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the map the function or method returns lacks a key, or has a different value at a key, than that `ensures` names | check that the result holds the keys of both maps (R1), and which map wins on a shared key (W1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Merge`

Statement: `m1` and `m2` map `int` keys to `int` values, and no key is in both
(`m1.Keys !! m2.Keys`). `Merge(m1, m2)` is one map whose keys are the keys of both, where a key
of `m1` keeps its `m1` value and a key of `m2` keeps its `m2` value. The body is one expression.

### Union of two maps

**R1 · map union `a + b`** changes the **context**. For `a b: map<int, int>`, `a + b` is a new map
whose keys are `a.Keys + b.Keys`. A key of `b` maps to its `b` value; a key of `a` that is not in
`b` maps to its `a` value. On a key in both maps the **right** map wins: `+` on maps is an
override, not a symmetric union. After `r := a + b;` the verifier knows the key set and the values
from `b` in full, but for a key of `a` only "if it is not a key of `b`". Placeholders:
`defaults: map<int, int>` (built-in settings), `user: map<int, int>` (the settings a user changed),
the result `r`.

| Experiment | Verifier |
|---|---|
| probe `assert map[1 := 10, 2 := 20] + map[2 := 99] == map[1 := 10, 2 := 99];` | ✓ known |
| probe `assert map[2 := 99] + map[1 := 10, 2 := 20] == map[1 := 10, 2 := 99];` | ✗ unknown |
| off R1 `r := defaults + user;` | ✗ postcondition `ensures r.Keys == defaults.Keys + user.Keys` · ✗ postcondition `ensures forall k :: k in user ==> r[k] == user[k]` |
| probe `assert forall k :: k in defaults && k !in user ==> r[k] == defaults[k];` | ✓ known |
| probe `assert forall k :: k in defaults ==> r[k] == defaults[k];` | ✗ unknown |

The two concrete probes show the override: key `2` takes the right map's value, `99` in the first
and `20` in the second, so the second equation is false. Without the step `r` is just `defaults`,
which lacks the user's keys. The last probe fails because a key in both maps has the user's value,
not the default.

### Worked combinations

**W1 · R1 + disjointness `!!`.** For two sets `A` and `B`, `A !! B` means they have no element in
common: no `x` has both `x in A` and `x in B`. As a `requires` on key sets, `requires a.Keys !! b.Keys` changes
the **context**: no key of `a` is a key of `b`. Then `b` overrides nothing in `a`, so
`(a + b)[k] == a[k]` for every key of `a`, and the order of `+` stops mattering: `a + b == b + a`.
Placeholders: `a b: map<int, int>`.

| Experiment | Verifier |
|---|---|
| off W1 `requires a.Keys !! b.Keys` | ✗ postcondition `ensures a + b == b + a` |
| probe `assert {1, 2} !! {3};` | ✓ known |
| probe `assert {1, 2} !! {2, 3};` | ✗ unknown |
| probe `assert forall k :: k in a ==> k !in b;` | ✓ known |
| probe `assert forall k :: k in a ==> (a + b)[k] == a[k];` | ✓ known |

The last probe is the fact R1 could not give for `defaults`: under the disjointness `requires`, the
left map's values survive the union too.

The exercise is one R1 union. The frozen `requires` is W1's disjointness, so the values of `m1`
survive as well as those of `m2`, in either order of `+`.

## Traps

- **The checker cannot force `+`.** A map comprehension,
  `map k | k in m1.Keys + m2.Keys :: if k in m1 then m1[k] else m2[k]`, also verifies (measured).
  The point of the problem is the one-operator union `m1 + m2` (H3); the comprehension is longer
  and spells out by hand what `+` already means.
- **Map `+` is not symmetric.** On a key in both maps the right operand wins (R1). Only because the
  keys here are disjoint does `m2 + m1` verify as well (W1).
- **The disjointness `requires` is what saves `m1`'s values.** On a copy with it deleted, `m1 + m2`
  fails the `ensures` about `m1`'s values (measured): a shared key would take its `m2` value.
- **`!!` is about the key sets, not the values.** `m1.Keys !! m2.Keys` allows the two maps to hold
  equal values under different keys.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| one map with the entries of both | `a + b` (keys `a.Keys + b.Keys`) | R1 |
| which value a shared key gets | the right map's: `(a + b)[k] == b[k]` for `k in b` | R1 |
| a key of the left map | `(a + b)[k] == a[k]` only if `k !in b` | R1 |
| "these two sets share no element" | `A !! B` (no `x` with `x in A` and `x in B`) | W1 |
| two maps with no common key | `requires a.Keys !! b.Keys` | W1 |
| union of maps with disjoint keys | `a + b == b + a`; both maps' values survive | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
