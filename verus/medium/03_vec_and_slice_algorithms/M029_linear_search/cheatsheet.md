# M029 · Linear search: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants,
`usize`/`u32`/`u64`, `Vec` and its view `v@`, spec code on `int`. **New here:** a `match` on an
`Option` result in `ensures`, `decreases` on a `while` loop, a `forall` invariant over the scanned
prefix, an early `return` from inside a loop.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M029` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing at the whole `match r { … }` and at one return | at that return, what the verifier knows does not give the arm for the value returned; the ✔/✘ tree marks the part not proved | an invariant that supplies the missing fact (R3) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | leave the loop before the element that breaks it (R4), or a stronger invariant |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values or the invariant at `i = 0` |
| loop must have a decreases clause | a `while` loop has no termination measure | `decreases v.len() - i` (R2) |
| decreases not satisfied at end of loop | a pass of the body does not make the measure smaller | make the body advance `i` on every path that stays in the loop |
| precondition not satisfied (at `v[i]`) | exec indexing needs `i < v.len()` | index only under the loop guard, or keep a bound in the invariant |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function.

---

## Part 1 · `linear_search`

Statement: return `Some(i)` where `i` is the index of the first element of `v` equal to `key`, or
`None` when no element equals `key`.

### The contract

**R1 · `ensures match r { Some(h) => P(h), None => Q }`** changes the **goal list**: at each return
the verifier proves only the arm for the value returned. A `return Some(..)` must give `P` for that
value; a `return None` (or a final `None`) must give `Q`. After `if c { return ..; }` the code below
knows `!c`. A postcondition failure points at the whole `match`; the ✔/✘ tree says which part of
which arm failed. Placeholders: `x: u32`, the result `r: Option<u32>`.

| Experiment | Verifier |
|---|---|
| off R1 `return Some(x / 2);` | ✗ postcondition `None => x % 2 == 1,` · ✘ `old(x) % 2 == 1` |
| probe `assert(x % 2 == 1);` | ✓ known |

Without the early return, an even `x` reaches the final `None`, whose arm says `x` is odd.

### The loop

**R2 · `while c decreases e { … }`** changes the **goal list**: a `while` loop must say why it stops.
Every pass must make `e` smaller while keeping it `>= 0`; for an index walking up to `n`, that is
`n - i`. After the loop the verifier knows the negated guard `!c`, and nothing more about `i` unless
an invariant says so. Placeholders: `n: u64`, the index `i: u64`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases n - i,` | ✗ termination `while i < n` |
| probe `assert(i >= n);` | ✓ known |
| probe `assert(i == n);` | ✗ unknown |

`i == n` would need the invariant `i <= n`. The exercise does not need it: `i >= v.len()` already
covers every `j < v.len()`.

**R3 · `invariant forall|k: int| 0 <= k < i ==> P(v[k])`** changes the **goal list**: it records what
the scan has learned so far, "every element before `i` has `P`". It holds at `i = 0` (nothing
scanned), one pass keeps it once `v[i]` is known to have `P`, and after the loop (`i >= v.len()`) it
covers the whole `Vec`. In spec code `v[k]` takes an `int` index. Placeholders: `v: &Vec<u32>`, the
bound `b: u32`, `P(x) = x < b`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|k: int\| 0 <= k < i ==> v[k] < b,` | ✗ postcondition `r ==> forall\|k: int\| 0 <= k < v.len() ==> v[k] < b,` |
| probe `assert(v[i as int] < b);` | ✓ known |

The probe sits after `if v[i] >= b { return false; }`: past the early return, `v[i] < b` is known,
which is what the invariant needs for `i + 1`.

### Leaving the loop early

**R4 · `return` inside a loop** changes the **goal list**: on that path the loop ends, so the
invariant need not hold again. The postcondition must hold right there, from the invariant at the
start of this pass and what the body has learned. Without the return the pass goes on, and the
invariant must survive an element that breaks it. Placeholders: `v: &Vec<u32>`, `P(x) = x` even.

| Experiment | Verifier |
|---|---|
| probe `assert(!(forall\|k: int\| 0 <= k < v.len() ==> v[k] % 2 == 0));` | ✓ known |
| off R4 `return false;` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> v[k] % 2 == 0,` |

The probe shows that at the return the verifier already has its counterexample: `v[i]` is odd.

### Worked combinations

**W1 · R1 + R2 + R3 + R4:** two `Vec`s `a`, `b` of the same length; return some position where they
agree, or `None` when they agree nowhere. The invariant says they differ at every position before
`i`; the early return proves the `Some` arm; the final `None` proves the `None` arm from the
invariant at `i >= a.len()`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| 0 <= k < i ==> a[k] != b[k],` | ✗ postcondition `None => forall\|k: int\| 0 <= k < a.len() ==> a[k] != b[k],` · ✘ `!(old(a).view().index(k) == old(b).view().index(k))` |
| off W1 `return Some(i);` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> a[k] != b[k],` |

The exercise asks for more in its `Some` arm: the position is the **first** one. The same invariant
supplies that at the early return.

## Traps

- **Each arm is checked only where its value is returned** (R1). The `Some` arm needs "no key before
  `i`" at the `return Some(i)`: that comes from the invariant, not from the test `v[i] == key`.
- **A `while` loop needs `decreases`** (R2), and the body must advance `i` on every path that stays
  in the loop: without `i += 1` Verus says "decreases not satisfied at end of loop".
- **Return as soon as you find `key`** (R4). Stepping past it breaks the invariant "no key before
  `i`", which is then "not satisfied at end of loop body".
- **Index types.** Spec code indexes a `Vec` with an `int`: `v[i as int]`, `v[j]` with `j: int`.
  Exec code writes `v[i]` with `i: usize`, which needs `i < v.len()`; the loop guard gives it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a contract on an `Option` result | `ensures match r { Some(i) => P(i), None => Q, }` | R1 |
| a loop with an index that stops | `while i < v.len() invariant … decreases v.len() - i, { … i += 1; }` | R2 |
| "nothing before `i` has failed the test" | `invariant forall\|k: int\| 0 <= k < i ==> P(v[k])` | R3 |
| stop as soon as you find it | `if test(v[i]) { return Some(i); }` inside the loop | R4 |
| what the verifier knows after the loop | the invariant and the negated guard `i >= v.len()` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
