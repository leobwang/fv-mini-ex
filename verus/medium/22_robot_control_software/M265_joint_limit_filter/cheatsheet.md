# M265 · Joint position, velocity and acceleration limiter: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `i16`/`i32`,
`Vec` with `push` and its view `v@`, `spec fn`, `struct`, `Option`, arithmetic in spec code on `int`.
**New here:** a model `forall` over several Vecs at once; `max`/`min` in exec code; an `exists` over a
named predicate, with its witness; an `Option` result whose `None` is pinned by a `<==>`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M265` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, marked `at this exit` | an early `return` does not prove the clause marked `failed this postcondition` | under `return None`: name the witness (R5) |
| postcondition not satisfied, marked `at the end of the function body` | the last expression does not prove that clause | an invariant that says it for the entries passed so far (R4, R6) |
| precondition not satisfied, at a read `v[i]` | `i < v.len()` is not known there | restate the equal lengths in the invariant (R3) |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type's range | restate the model (R3) and read the element it is triggered by first (R1) |
| invariant not satisfied at end of loop body | invariant + body do not give the invariant for `i + 1` | compare what the body computes with the spec's formula; keep the length invariant (R4) |
| assertion failed | the asserted fact is not known there | for a witness: the test before it does not match the predicate (R5) |
| note: while loop (or: function body check): not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus listed only the first failures of that loop (`while` also means a `for` loop) or function body | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `old(x)` is the parameter as passed, `tmp%` is a value without a name, and hex literals
print in decimal (`4096` is `0x1000`). A clause `r is None <==> E` prints as `r is None == (…)`,
followed by its two directions. Their marks are not reliable for one particular return, so go by the
line the error marks (`at this exit` or `at the end of the function body`).

---

## Part 1 · `limit`

Statement: joint `i` is at `pos[i]` with velocity `vel[i]`, and someone asks for position `target[i]`
at the next tick. The allowed next positions are those inside the position range, within `vmax` of
`pos[i]`, and within `amax` of `pos[i] + vel[i]` (where the joint lands if its velocity does not
change). `[feas_lo, feas_hi]` is the intersection of the three intervals. Return `None` exactly when
some joint's intersection is empty (`stuck`), and otherwise every target clamped into its joint's
interval. The measured state is trusted to respect the limits (`joint_ok`); the target is not.

### The model and the arithmetic

**R1 · a `forall` in `requires`, triggered by a reading `tanks[k]`** changes the **context**, but only
at the indices where that term has already appeared. The model `tank_ok(level[k], tanks[k])` speaks
about two Vecs, and the marked term `#[trigger] tanks[k]` is in only one of them. So reading
`tanks[i]` makes the bounds on `level[i]` known, and reading `level[i]` does not. The order of the
lines matters: an overflow goal sees only what stands above it. Placeholders: `level: &Vec<i16>`,
`tanks: &Vec<Tank>`, `x = level[i]`.

| Experiment | Verifier |
|---|---|
| probe `let bad = x + 0x1000;` | ✗ overflow `let bad = x + 0x1000;` · ✘ `x + 4096 < 32768` |
| off R1 `let _t = tanks[i];` | ✗ overflow `x + 0x1000` · ✘ `x + 4096 < 32768` |
| probe `assert(0 <= x <= 0x2000);` | ✓ known |

The probe with `bad` stands above the reading, where the bounds are still unknown. Every
intermediate result must fit, not only the final one. In the exercise each magnitude is at most
`2^28`, so a sum of three stays below `2^30` and fits in `i32` without a cast.

**R2 · `a.max(b)` and `a.min(b)`** change the **context**: the result is the larger (smaller) of the
two integers. Calls chain, `a.max(b).max(c)`, and add no overflow goal of their own. The verifier
matches the result with a spec fn written as an `if` chain by itself. Placeholders:
`a, b, c, top: i16`; the function returns the largest of `a, b, c`, cut off at `top`.

| Experiment | Verifier |
|---|---|
| probe `assert(r == a \|\| r == b);` | ✓ known |
| off R2 `r = r.max(c);` | ✗ postcondition `r == top \|\| (r >= a && r >= b && r >= c),` · ✘ `r >= old(c)` |
| off R2 `r = r.min(top);` | ✗ postcondition `r <= top,` · ✘ `r <= old(top)` |
| probe `assert(r >= c);` | ✗ unknown |

The last probe stands after the `min`: a `min` can undo what the `max` before it gave, when
`top < c`. A clamp `x.max(lo).min(hi)` is at least `lo` only because `lo <= hi`.

### The loop

**R3 · loop isolation** changes the **context** inside a loop: the function's `requires` are not known
there. The equal lengths and the model `forall` are restated in the invariant. The loop changes
neither, so keeping them is no work. Placeholders: `level`, `tanks` as in R1.

| Experiment | Verifier |
|---|---|
| off R3 `level.len() == tanks.len(),` | ✗ precondition `let left = level[i] - t.drain;` |
| off R3 `forall\|k: int\| 0 <= k < tanks.len() ==> tank_ok(level[k] as int, #[trigger] tanks[k]),` | ✗ overflow `let left = level[i] - t.drain;` · ✘ `tmp% - t.drain < 32768` |

**R4 · `w.len() == i` and `forall|k: int| 0 <= k < i ==> P(w[k])`** change the **goal list**: `push`
must keep the length and "every entry pushed so far is right". The length says where the next push
lands. At `i = v.len()` the pair is the postcondition. Placeholders: `v: &Vec<i16>`, the result
`w: Vec<i16>`.

| Experiment | Verifier |
|---|---|
| off R4 `w.len() == i,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w[k] >= v[k] && w[k] >= 0,` · ✗ postcondition `w.len() == v.len(),` · ✘ `spec_vec_len(w) == spec_vec_len(old(v))` |
| off R4 `forall\|k: int\| 0 <= k < i ==> w[k] >= v[k] && w[k] >= 0,` | ✗ postcondition `forall\|k: int\| 0 <= k < v.len() ==> w[k] >= v[k] && w[k] >= 0,` · ✘ `w.view().index(k) >= 0` |

### None and Some

**R5 · a goal `exists|k| … #[trigger] odd(s, k)`** is proved only from a **witness** already in the
context: a line that mentions `odd(s, w)`, with `odd(s, w)` true. The verifier does not search for
one. Knowing the body of `odd` at `w` is not enough, because the trigger is the name `odd(…)`, so
`assert(odd(v@, i as int));` changes the **context**. The predicate takes a `Seq` and an `int`: pass
`v@` and `i as int`. Placeholders: `v: &Vec<u32>`, `i: usize`.

| Experiment | Verifier |
|---|---|
| probe `assert(v[i as int] % 2 == 1);` | ✓ known |
| off R5 `assert(odd(v@, i as int));` | ✗ postcondition `exists\|k: int\| 0 <= k < v.len() && #[trigger] odd(v@, k),` |

**R6 · `ensures r is None <==> E, r matches Some(h) ==> P(h)`** changes the **goal list** at every
return. `r matches Some(h)` is true when `r` is a `Some`, and it names the payload `h` for the rest of
the clause; for `None` the clause says nothing. `return None` must prove `E`; with `E` an `exists`, that is a witness (R5). `Some(h)` must
prove `P(h)` and also **not `E`**: a statement about every index. Without a loop, each failed test
supplies it for one index. Placeholders: `v: &Vec<u32>` of length 2, `E` = "one of the two is odd".

| Experiment | Verifier |
|---|---|
| probe `assert(!odd(v@, 0));` | ✓ known |
| probe `assert(forall\|k: int\| 0 <= k < 2 ==> !odd(v@, k));` | ✗ unknown |
| off R6 `if v[1] % 2 == 1 { assert(odd(v@, 1)); return None; }` | ✗ postcondition `r is None <==> exists\|k: int\| 0 <= k < 2 && #[trigger] odd(v@, k),` · ✘ `r is None` |

Both probes stand after the first test only: index 0 is settled, index 1 is not.

### Worked combinations

**W1 · R1 + R3 + R4:** the free space of every tank after one tick, `cap - level + drain`. The model
is restated, the tank is read before the sum, and one entry is pushed per tank.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| 0 <= k < tanks.len() ==> tank_ok(level[k] as int, #[trigger] tanks[k]),` | ✗ overflow `w.push(t.cap - level[i] + t.drain);` · ✗ overflow `w.push(t.cap - level[i] + t.drain);` · ✘ `tmp% - tmp% < 32768` |
| off W1 `forall\|k: int\| 0 <= k < i ==> #[trigger] w[k] == room(level[k] as int, tanks[k]),` | ✗ postcondition `forall\|k: int\| 0 <= k < tanks.len() ==> #[trigger] w[k] == room(level[k] as int, tanks[k]),` · ✘ `w.view().index(k) == room(old(level).view().index(k), old(tanks).view().index(k))` |

The two overflow errors are the two operations of the one line, `-` and `+`.

**W2 · R3 + R5:** an alarm that leaves the loop at the first tank that runs dry within the tick. The
contract is one-sided: `true` promises a dry tank, and `false` promises nothing.

| Experiment | Verifier |
|---|---|
| off W2 `assert(dry(level@, tanks@, i as int));` | ✗ postcondition `b ==> exists\|k: int\| 0 <= k < tanks.len() && #[trigger] dry(level@, tanks@, k),` |
| probe `assert(forall\|k: int\| 0 <= k < tanks.len() ==> !dry(level@, tanks@, k));` | ✗ unknown |

The probe stands after the loop: W2 found no dry tank, but nothing it kept says so. W2 does not
need that. The exercise has a two-sided contract (R6), so ask there what its last return needs.

## Traps

- **Read `lims[i]` before adding.** The bounds on `pos[i]` and `vel[i]` come with `lims[i]`, the
  trigger of the model (R1). With `pos[i] + vel[i]` above that line, the sum "may overflow".
- **`requires` are forgotten inside loops** (R3): restate the lengths and the model.
- **The acceleration interval is centered at `pos + vel`, not at `pos`.** At the same velocity the
  joint lands at `pos + vel`, and `amax` bounds the change of velocity.
- **`pos` itself may be forbidden.** Staying put means velocity 0, which a fast joint cannot reach
  in one tick. So "hold the current position" is no answer for a stuck joint, and the spec asks for
  `None`.
- **An interval with one point is not empty.** The test is `lo > hi`, not `lo >= hi`.
- **The witness is the named predicate**, `stuck(…)`, not its body: `assert(lo > hi)` leaves the
  postcondition unproved (R5).
- **A bare `i` is a `usize`.** As an argument of a spec fn that takes an `int` it gives rustc error
  E0308, "mismatched types": write `i as int`.
- **`std::cmp::max(a, b)` is rejected** ("`core::cmp::max` is not supported"). Use `a.max(b)` (R2) or
  an `if`.
- **`continue` is rejected** ("for-loops do not yet support continue"). Return early, or put the
  rest of the body in an `else`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a model `forall` at index `i` | read the element it is triggered by: `let t = tanks[i];` | R1 |
| the largest / smallest of three | `a.max(b).max(c)` / `a.min(b).min(c)` | R2 |
| clamp `x` into `[lo, hi]`, with `lo <= hi` | `x.max(lo).min(hi)` | R2 |
| a `requires` fact inside the loop | restate it in the invariant | R3 |
| "every entry pushed so far is right" | `invariant w.len() == i, forall\|k: int\| 0 <= k < i ==> …w[k]…` | R4 |
| prove `exists\|k\| … p(s, k)` | `assert(p(v@, i as int));` | R5 |
| `return None` under `r is None <==> E` | prove `E` just before it | R5, R6 |
| `Some(x)` under `r is None <==> E` | prove that `E` is false, for all indices | R6 |
| 2^28 / 2^12 | `0x1000_0000` / `0x1000` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
