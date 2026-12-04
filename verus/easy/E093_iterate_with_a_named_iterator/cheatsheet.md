# E093 · Loop over v.iter() with its ghost index: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, `Vec` and its view `v@`, and
E013's loop `for i in 0..v.len()` with a "scanned so far" invariant and a `return` inside the
loop. **New here:** the named iterator loop `for x in it: v.iter()`, the reference `x` and `*x`,
and the ghost position `it.index@` in an invariant.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E093` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return (`at the end of the function body`, or a `return` the error points to) the verifier's knowledge does not imply the clause | an invariant through `it.index@` that carries the missing fact out of the loop (R2) |
| invariant not satisfied at end of loop body | invariant + body facts at the start of the pass, then the body, do not give the invariant at `it.index@ + 1` | leave the loop early on the bad case (R3), or strengthen the invariant |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a fact that bounds the operands, such as an invariant |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| cannot find value `it` in this scope (rustc E0425) | `it` is used after the loop; it exists only in the loop's header, invariant and body | state the fact in the invariant; after the loop it holds at `it.index@ == v.len()` |
| cannot perform operation with mode spec (followed by a long internal dump) | exec code reads a ghost value such as `it.index@` | use `it.index@` only in an invariant or `assert`; in exec code use `*x` |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`.
`old(x)` is any parameter `x` as it was on entry to the function (`old(v)`, and also `old(k)` for
the by-value `k: u64`). `tmp%%` stands for a subexpression: a chained comparison `a <= i < n` is
printed with a `let tmp%% = …` for each bound. A `*x` in the code is printed as plain `x`.

---

## Part 1 · `all_below`

Statement: given `v: &Vec<u64>` and `k: u64`, return `true` exactly when every element of `v` is
strictly below `k`. The postcondition `b <==> forall …` rules out both wrong answers: `true` when
some element is too big, and `false` when none is. It is E013's task; the point is to write the
loop as `for x in it: v.iter()` and state its invariant through `it.index@`.

### The named iterator loop

**R1 · `for x in it: v.iter()`** changes the **context** in the loop body. `x` is a reference
`&u64` to the current element (read it as `*x`), and `it:` names the iterator so that spec code can
talk about it. The iterator's ghost field `it.index@` is an `int` usable only in spec code (an
invariant, an `assert`): the position of `x` in `v`. In the body Verus knows by itself that
`*x == v@[it.index@]` and `0 <= it.index@ < v.len()`. What earlier passes saw is forgotten unless
an invariant keeps it. `it` exists only in the loop's header, invariant and body. Placeholders:
`v: &Vec<u64>`, looking for the value `7`.

| Experiment | Verifier |
|---|---|
| probe `assert(*x == v@[it.index@]);` | ✓ known |
| probe `assert(it.index@ < v.len());` | ✓ known |
| probe `assert(*x == v[0]);` | ✗ unknown |
| probe `assert(forall\|j: int\| 0 <= j < it.index@ ==> v[j] != 7);` | ✗ unknown |

`x` is the current element, not the first, so the third probe fails. The fourth is true (an earlier
`7` would have returned), but the loop has no invariant that keeps it: that is the gap R2 closes.
The `return true` needs no step: its postcondition asks for an index holding `7`, and the known
`*x == v@[it.index@]` supplies `it.index@`.

### The invariant through the ghost index

**R2 · an `invariant` stated through `it.index@`** changes the **goal list**, as E013's R2 does
with `i`. "Every element scanned so far is fine" is
`forall|j: int| 0 <= j < it.index@ ==> P(v[j])`. It holds at the start, where `it.index@ == 0`
and the range is empty. One pass of the body must extend it from `it.index@` to `it.index@ + 1`.
After the loop it holds with `it.index@` replaced by `v.len()`, and then it *is* the `forall` over
all of `v`. As with `for i in 0..n`, the range of the position and the termination argument come
with the loop: no `it.index@ <= v.len()` invariant and no `decreases`. Placeholders: `v: &Vec<u64>`,
a running maximum `m: u64`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|j: int\| 0 <= j < it.index@ ==> v[j] <= m,` | ✗ postcondition `forall\|k: int\| 0 <= k < v.len() ==> v[k] <= m,` |
| probe `assert(forall\|j: int\| 0 <= j < it.index@ + 1 ==> v[j] <= m);` | ✗ unknown |
| probe `assert(forall\|j: int\| 0 <= j < v.len() ==> v[j] <= m);` | ✓ known |

The first probe sits at the top of the body: the current element is not checked yet, so the longer
range is not known. The `if` that follows extends it. The second sits after the loop, where the
invariant holds at `it.index@ == v.len()`.

### Leaving early

**R3 · `return e;` inside a `for x in it` loop** changes the **goal list**, exactly as inside a
`for i` loop. The postcondition becomes a goal right there, proved from the invariant, R1's facts
about `*x`, and the `if` condition. The rest of the pass, and the invariant at `it.index@ + 1`, need
not hold on that path. Placeholders: `v: &Vec<u64>`, a running total `t: u64` capped at `1000`.

| Experiment | Verifier |
|---|---|
| off R3 `return t;` | ✗ overflow `t = t + *x;` · ✗ invariant maintained `t <= 1000,` · ✘ `t + x < 18446744073709551616` |

Without the `return`, the pass goes on to add an element that is too big: the sum may overflow and
the cap is lost.

The exercise uses all three: R1's loop, R2's invariant over the ghost position, and R3's
`return false` at the first element that is not below `k`.

## Traps

- **`x` is a reference.** Compare and compute with `*x` (`*x >= k`); in spec code `*x` is the
  element `v@[it.index@]`.
- **`it.index@` is ghost.** It is an `int` for invariants and asserts only. Exec code that reads
  it (`let i = it.index@;`) is rejected with "cannot perform operation with mode spec"; there is no
  exec index in this loop.
- **`it` is gone after the loop** (rustc: "cannot find value `it` in this scope"). Whatever the code
  after the loop needs goes into the invariant, which then holds at `it.index@ == v.len()`.
- **The invariant's range is half-open,** `0 <= j < it.index@`: the current element is checked in
  this pass, not yet covered.
- **An index loop also verifies,** and nothing in the spec can forbid it. The exercise asks for the
  iterator form; use it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop over the elements of `v`, with a name for the iterator | `for x in it: v.iter() invariant … { … }` | R1 |
| the current element, in exec and spec code | `*x` (in spec code it equals `v@[it.index@]`) | R1 |
| the current position, in spec code | `it.index@` (an `int`, `0 <= it.index@ < v.len()` in the body) | R1 |
| "every element scanned so far is fine" | `invariant forall\|j: int\| 0 <= j < it.index@ ==> P(v[j]),` | R2 |
| stop as soon as the answer is known | `if … { return e; }` inside the loop | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
