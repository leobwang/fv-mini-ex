# M076 · Memoized grid paths: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `if`, ghost functions and predicates,
sequences, maps `map<K, V>` with `k in m`, `m[k]` and `m[k := v]`, and pairs `(a, b)`. **New
here:** a grid model and the topic's only top-down DP: a memo map that a predicate keeps
right, recursive methods with two out-parameters, `return e1, e2;`, threading a map through
calls, and pairs as map keys.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M076` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and inside `MemoOK`) | at that return the memo is not known to be right, or `(i, j)` is not a key | store the right value last (R2); compute `v` for every case of the recurrence |
| a precondition for this call could not be proved (related location: `MemoOK` in the `requires`) | the memo passed to a recursive call is not known to be right | pass a memo the verifier knows is right: `memo` itself, or the `memo'` a call returned (W1); never store a placeholder first |
| function precondition could not be proved | a function with a `requires` is applied where it is not known, e.g. `Paths(blocked, k.0, k.1)` without `InGrid` | guard the application, as `MemoOK` does with `InGrid(…) &&` (R4) |
| element might not be in domain | a lookup `m[k]` where `k in m` is not known | look up only under `if k in m` (R1) |
| value does not satisfy the subset constraints of 'nat' | an argument `i - 1` that may be `-1` is passed as a `nat` | make the call only under `if i > 0` (R3) |
| cannot prove termination; try supplying a decreases clause | a recursive call whose arguments do not go down | call on a smaller cell, `i - 1` or `j - 1` (R3) |
| a call to a ghost function is allowed only in specification contexts | code calls `Paths` (ghost); rejected before verification | compute the value with recursive calls |

---

## Part 1 · `PathsMemo`

**The grid model.** A grid is given as `blocked: seq<seq<bool>>`: row `i`, column `j`, and
`blocked[i][j]` means cell `(i, j)` cannot be entered. `Rect(blocked)`: there is at least one row,
and every row is as long as row 0. `InGrid(blocked, i, j)`: the grid is `Rect` and
`i < |blocked|`, `j < |blocked[0]|`. A path from `(0, 0)` to `(i, j)` steps only down (`i + 1`)
or right (`j + 1`) and never enters a blocked cell. `Paths(blocked, i, j)` counts them, by the
textbook recurrence:

- `0` if `(i, j)` is blocked;
- `1` at the origin `(0, 0)` when it is open;
- otherwise the value above, `Paths(blocked, i - 1, j)` (`0` when `i = 0`), plus the value to
  the left, `Paths(blocked, i, j - 1)` (`0` when `j = 0`).

The recurrence itself is the spec: it is frozen, and your code must compute the same numbers.
`Paths` is a `ghost function`, so code cannot call it. A **memo** is a `map<(nat, nat), nat>` from
cells to numbers. `MemoOK(blocked, memo)`: every key `k` is a cell (`InGrid(blocked, k.0, k.1)`)
and its value is `Paths(blocked, k.0, k.1)`.

Statement: given a cell `(i, j)` and a right memo, return `v == Paths(blocked, i, j)` and a memo
`memo'` that is still right, contains `(i, j)`, and keeps every key of `memo`; if `(i, j)` was
already a key, `memo'` is `memo` itself. Memoization means: a cell already in the memo is answered
by a lookup; any other cell is computed from its two neighbours by recursive calls that pass the
memo along, and then stored. The last `ensures`, `(i, j) in memo ==> memo' == memo`, forces a
hit to return `memo` itself, and nothing more: the spec cannot force the memo to be read. Any
correct computation of `v` that returns `memo` on a hit passes. See Traps.

### A memo hit

**R1 · a "the memo is right" predicate in the context (`requires TriOK(t)`)** changes the
**context**: for a key `n` of `t`, the `forall` in `TriOK` fires at `t[n]` and gives
`t[n] == Tri(n)`. So a memo hit can return the stored value. The lookup `t[n]` itself adds the
**goal** `n in t`. Without the predicate, `t[n]` is some number the verifier knows nothing about.
`Tri` is ghost, like `Paths`: code cannot call it. Placeholders: `t: map<nat, nat>`, `n: nat`,
`Tri(n) = 0 + 1 + … + n`, `TriOK(t)`: every value stored in `t` is right.

| Experiment | Verifier |
|---|---|
| off R1 `requires TriOK(t)` | ✗ postcondition `ensures r == Tri(n)` |
| probe `r := Tri(n);` | ✗ unknown (rejected before verification: a call to a ghost function is allowed only in specification contexts) |
| probe `r := t[n + 1];` | ✗ unknown (element might not be in domain) |

### Storing a result

**R2 · `t' := t[n := v];`** changes the **context**: `n` is a key of `t'` with value `v`, every other
key keeps its value, and `t.Keys <= t'.Keys`. `TriOK(t')` then follows from `TriOK(t)` exactly when
the stored value is right, `v == Tri(n)`. So the store comes last, after `v` is computed.
Placeholders: `t t': map<nat, nat>`, `n v: nat`.

| Experiment | Verifier |
|---|---|
| off R2 `requires v == Tri(n)` | ✗ postcondition `ensures TriOK(t')` |
| probe `assert t'[n] == v;` | ✓ known |
| probe `assert t' == t;` | ✗ unknown |

The last probe fails because `n` may be a new key, or have had another value.

### Recursive calls

**R3 · a recursive method call `s, t' := R3_tri(n - 1, t);`** changes the **context**: the callee's
`ensures` at those arguments become known, and nothing else, because a method's body is never
looked at by its callers. That is the induction hypothesis of the recursion. It adds **goals**: the
callee's `requires` at the arguments; the arguments' types (`n - 1` must be a `nat`, so the call
sits under `if n > 0`); and termination. With no `decreases`, the measure is all the parameters
in order, compared lexicographically: here `decreases n, t`, and `n - 1` is smaller than `n`. In the
exercise it is `decreases blocked, i, j, memo` (`dafny resolve --show-hints` prints it): `blocked`
is passed unchanged, so the comparison moves on to `i` and then `j`, and `(i - 1, j)` and
`(i, j - 1)` are both smaller than `(i, j)`. `return e1, e2;` assigns both out-parameters and ends
the path: every `ensures` is a goal there, and the code after `if c { return …; }` knows `!c`. So
an `ensures` of the form `n in t ==> …` holds trivially on every path below a hit `if n in t`.
Placeholders: `n: nat`, `t: map<nat, nat>`, out-parameters `r` and `t'`.

| Experiment | Verifier |
|---|---|
| off R3 `ensures r == Tri(n)` | ✗ postcondition `ensures TriOK(t')` |
| probe `assert n !in t;` | ✓ known |
| probe `var s0, t0 := R3_tri(n - 1, t);` | ✗ unknown (value does not satisfy the subset constraints of 'nat') |
| probe `var s1, t1 := R3_tri(n, t);` | ✗ termination `var s1, t1 := R3_tri(n, t);` |
| probe `assert s == Tri(n - 1);` | ✓ known |

The step is the `ensures` about the result. Without it the call tells the caller nothing about `s`,
so the value stored at the end is not known to be `Tri(n)`, and `TriOK(t')` fails. The `s0` probe sits
before the `if n > 0`, where `n` may be 0.

### Pairs as keys

**R4 · a pair as a key, `map<(nat, nat), nat>`,** is looked up as `m[(a, b)]`; for a key `k`, `k.0`
and `k.1` are its two parts. A predicate over all keys that applies a function with a `requires`
must state that `requires` for each key before the application (a **goal** for every
application), or the predicate itself is ill-formed. That is why `MemoOK` says
`InGrid(blocked, k.0, k.1) &&` before `Paths(blocked, k.0, k.1)`. In return, every key of a right
memo is known to be a cell. Placeholders: `m: map<(nat, nat), nat>`, `Gap(a, b) = b - a`, which
needs `a <= b`, and `GapOK(m)`: every key has `k.0 <= k.1` and value `Gap(k.0, k.1)`.

| Experiment | Verifier |
|---|---|
| off R4 `k.0 <= k.1 &&` | ✗ precondition `m[k] == Gap(k.0, k.1)` |
| probe `assert a <= b;` | ✓ known |

### Worked combinations

**W1 · R1 + R2 + R3: `Stairs` with a memo.** `Stairs(n)` counts the ways to climb `n` stairs taking 1
or 2 at a time: 1 for `n <= 1`, otherwise `Stairs(n - 1) + Stairs(n - 2)`. A hit returns the stored
value (R1). Otherwise: the base case, or two recursive calls (R3). The memo is **threaded**: the
first call gets `t'`, its returned map is assigned back to `t'`, and that is what the second call
gets. Last, the store (R2). Like the exercise, `W1_stairs` also ensures `n in t ==> t' == t`: the
hit returns `t` itself, and below the hit `n !in t` is known, so it adds no work.

| Experiment | Verifier |
|---|---|
| off W1 `ensures StairsOK(t')` | ✗ precondition `b, t' := W1_stairs(n - 2, t');` |
| probe `t' := t'[n := 0];` | ✗ precondition `a, t' := W1_stairs(n - 1, t');` |
| probe `assert n - 1 in t';` | ✓ known |
| off W1 `t' := t'[n := r];` | ✗ postcondition `ensures n in t'` |

The first step shows why the frozen `ensures` of the exercise says the returned memo is right:
the second call needs it as its `requires`, and the first call's `ensures` is the only place it can
come from. The `n := 0` probe is the "mark it as in progress" mistake: a placeholder breaks the
memo predicate before the calls. The third probe is threading at work: the key `n - 1`, stored by
the first call, survives the second. The exercise is W1 on a grid: two neighbours instead of two
smaller staircases, a blocked case, and pair keys (R4).

## Traps

- **The spec forces a hit to return `memo`, not to read it.** Without the memo-hit line, the
  solution fails `ensures (i, j) in memo ==> memo' == memo`: it recomputes the hit and stores the
  neighbours, a bigger memo. But any correct computation that returns `memo` itself on a hit
  still verifies: a compiled copy of `Paths` (a non-ghost function with
  `ensures P(…) == Paths(…)`), called directly; or recursion on every call, hits included, with
  fresh empty memos `map[]` whose returned maps are dropped. Both take time exponential in
  `i + j`. They are correct and skip the exercise. Write the lookup first.
- **Thread the memo.** Passing `memo` instead of `memo'` to the second call also verifies, and throws
  away everything the first call stored. Specs state correctness, never time.
- **Store last.** Storing a placeholder for `(i, j)` before the calls ("in progress") makes the memo
  wrong, and both calls fail their precondition `MemoOK`.
- **`i - 1` on a `nat`.** The call above needs `i > 0`, the call to the left `j > 0`; without the
  guard: "value does not satisfy the subset constraints of 'nat'". The recurrence adds 0 for the
  missing neighbour, so `up` and `left` start at 0.
- **Every case of the recurrence.** Leaving out the blocked case or the origin case gives a wrong
  `v`; the verifier reports it on `MemoOK(blocked, memo')`, because the stored value is checked
  first.
- **`Paths` is ghost.** `return Paths(blocked, i, j), memo;` is rejected before verification.
- **No `decreases` is needed.** The default measure, `decreases blocked, i, j, memo`, goes down at
  both calls: `blocked` stays the same in both, `i` goes down in the first, `i` stays and `j` goes
  down in the second. `Paths` states
  `decreases i + j`, which also goes down at both.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a memo hit | `if (i, j) in memo { return memo[(i, j)], memo; }` | R1, R3 |
| a hit leaves the memo unchanged | return `memo` itself; below the `if`, `(i, j) !in memo` is known | R3, W1 |
| a hit's value is right | `MemoOK(blocked, memo)` in the context (here the `requires`) | R1 |
| return two values and stop | `return e1, e2;` | R3 |
| call with two out-parameters | `up, memo' := PathsMemo(blocked, i - 1, j, memo');` | R3 |
| recursion on `i - 1` | under `if i > 0 { … }` | R3 |
| what the caller learns from a call | the callee's `ensures` only | R3 |
| store a computed value | `memo' := memo'[(i, j) := v];`, after `v` is computed | R2 |
| keys only grow | `m.Keys <= m[k := v].Keys` is known | R2 |
| pass the memo along | each call gets `memo'` and assigns its result back to `memo'` | W1 |
| a pair key and its parts | `m[(a, b)]`, `(a, b) in m`, `k.0`, `k.1` | R4 |
| a predicate over keys that calls a partial function | guard first: `k in m ==> Ok(k) && m[k] == F(k)` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
