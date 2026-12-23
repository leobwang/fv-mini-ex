# M085 · Open-addressing lookup with linear probing: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `Vec` and its view `v@`, `Option` and `match`, `spec fn`; loop isolation for `requires`
(M037); a search loop with an early return and a "not found so far" invariant (M029); proving an
`exists` by naming its witness (E014).
**New here:** a wrap-around index `(h + d) % cap` and the bound that keeps `h + d` in range, a value
computed before a loop restated as an invariant, an assert that names an exec number as a spec term
so a frozen quantifier fires there, and the open-addressing argument: why a lookup may stop at the
first empty slot.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M085` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `r is None ==> !present(t@, k)`, at the `return None` of the empty slot | the verifier has not used `no_gaps` at the probe distance `d` | assert that `j` is the spec probe at distance `d` (R3); check that `no_gaps(t@)` is restated in the invariant (R2) |
| postcondition not satisfied, on `r is None ==> …`, at both `None` exits | nothing says the probes before `d` were checked | the search invariant over the distances `0 .. d - 1` (W1's last invariant, with `has_key`) |
| postcondition not satisfied, on `r is Some ==> exists …`, at `return Some(..)` | the verifier does not search for the witness slot | assert `has_key` at the slot found (R4) |
| possible arithmetic underflow/overflow, on `(h + d) % cap` | inside the loop `h`, or the bound on `cap`, is not known | restate `h` (R2) and `0 < cap < usize::MAX / 2` (R1) in the invariant |
| invariant not satisfied at end of loop body, on the search invariant | the verifier does not know that `j` is the probe at distance `d` | restate `h == k as int % cap as int` (R2) |
| invariant not satisfied before loop, on `h == k as int % cap as int` | `h` was computed with `k as usize`, which may cut off bits of `k` | compute `k % (cap as u64)` first, then cast (Traps) |
| precondition not satisfied, at `t[j]` | the index is not known to be below `t.len()` | restate `cap == t.len()` in the invariant |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus M085` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus M085`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; a `#[trigger]` on the probe term silences it |

In the trees Verus writes `t.len()` as `spec_vec_len(t)`, `t@` as `t.view()`, and `old(t)`, `old(k)`
for the parameters.

---

## Part 1 · `lookup`

Statement: `t` is a table of `cap = t.len()` slots, each `None` (empty) or `Some((key, value))`.
Key `k`'s probe at distance `d` is `probe(k, d, cap) = (k % cap + d) % cap`: the home slot
`k % cap`, then the next slots, wrapping past the last slot to slot 0. `has_key(t, j, k)`: slot `j`
holds `k`. `present(t, k)`: some slot holds `k`. `reached(t, k, j, dk)`: slot `j` is `k`'s probe at
distance `dk < cap`, and every probe at a distance below `dk` is occupied. `no_gaps(t)`: every stored
key is reached from its home slot that way. Return `Some(v)` only when some slot holds `(k, v)`, and
`None` only when `k` is in no slot at all. `cap < usize::MAX / 2` keeps the exec sum `h + d` in
range.

**Why probing may stop at an empty slot.** Suppose probe `d` is empty, no probe before it holds `k`,
and still some slot `jj` holds `k`. `no_gaps` gives the distance `dk` with probe `dk == jj` and every
probe before `dk` occupied. If `dk < d`, probe `dk` holds `k`: the search ruled that out. If
`dk == d`, the empty slot holds `k`: impossible. If `dk > d`, probe `d` lies before `dk` and so is
occupied: it is empty. So `k` is nowhere. After the loop (`d == cap`) only the first case is left.
The verifier finds this case split by itself once the term `t@[probe(k, d, cap)]` is in the
context (R3). You need no `choose`. As an optional extension, write the split out in the empty-slot
arm: `assert forall|jj: int| 0 <= jj < t.len() implies !has_key(t@, jj, k) by { … }`, where the
body takes `dk` with `choose|dk: int| reached(t@, k, jj, dk)` and asserts the contradicting probe in
the cases `dk < d` and `dk > d`. It verifies too.

The guide's objects, used as placeholders in every entry below: a ring of `n` lamps
`lamps: Vec<u32>` (brightness, 0 for off), `ahead(s, e, n) = (s + e) % n` (the lamp `e` steps
clockwise from lamp `s`), `glows(l, i)` (lamp `i` is on), `start(x, n) = x % n` (where the walker
with ticket `x` starts), and `one_run(l, s)` (the lamps that glow, clockwise from `s`, form one
unbroken run).

### The wrap-around index

**R1 · exec `(s + e) % n`** changes the **goal list**: it adds the overflow goal for `s + e`, which
is computed before `%` wraps anything. With `s < n` and `e < n`, the bound `n < usize::MAX / 2`
makes the sum safe. The exec result is the spec value `(s + e) % n`, the same expression as in
`ahead`, so no lemma about `%` is needed to match them. The verifier does not simplify `%` by a
variable on its own: even `s + e < n ==> (s + e) % n == s + e` is unknown. Placeholders: lamps
`s`, `e` below `n`.

| Experiment | Verifier |
|---|---|
| off R1 `n < usize::MAX / 2,` | ✗ overflow `(s + e) % n` · ✘ `s + e < 4294967296` · ✘ `s + e < 18446744073709551616` |
| probe `assert(s + e < n ==> (s + e) % (n as int) == s + e);` | ✗ unknown |

The two `✘` lines are Verus checking both possible sizes of `usize` (32 and 64 bits).

### Values from before the loop

**R2 · a value computed before a loop** changes the **context** only up to the loop. Inside it (loop
isolation, as for `requires` in M037) the verifier knows only the invariant, so `let s = …` before
the loop is an arbitrary `usize` in the body. Restate what the body needs as an invariant, as a spec
value: `s == start(x, n as int)`. After the loop the fact is known again. Placeholders: the walker's
ticket `x`, its start lamp `s`. The guide casts first, `(x as usize) % n`, which is exact only
because `x` is a `u32` (every `usize` holds it). The exercise's key is a `u64`: take `%` in `u64`
first, then cast (Traps).

| Experiment | Verifier |
|---|---|
| probe `assert(s == start(x, n as int));` | ✓ known |
| off R2 `s == start(x, n as int),` | ✗ overflow `let lamp = (s + e) % n;` · ✘ `s + e < 4294967296` |
| probe `assert(s < n);` | ✓ known |

The first probe sits before the loop, where `s`'s value is known. The second sits in the body, where
it is known only through the invariant: `x % n < n` for `n > 0` the verifier knows by itself.

### Naming the term a quantifier waits for

**R3 · `assert(j == ahead(s, d, n));`** changes the **context**: it puts the term `ahead(s, d, n)`
there. A `forall` in the context is used only at terms that match its trigger, here
`ahead(s, e, n)`. The exec index `j` has the same value, but it is a different term, so on its own
it fires nothing. In the exercise the quantifier is the inner `forall` of `reached`, inside an
`exists`, inside `no_gaps`: the verifier unpacks the `exists` by itself, and then needs the term
`t@[probe(k, d, cap)]`. Placeholders: lamps `s` and `d < m`, the requirement that every lamp fewer
than `m` steps ahead of `s` glows.

| Experiment | Verifier |
|---|---|
| probe `assert(glows(lamps@, j as int));` | ✗ unknown |
| off R3 `assert(j == ahead(s as int, d as int, lamps.len() as int));` | ✗ postcondition `b > 0,` |

### A witness for the found slot

**R4 · `assert(glows(lamps@, j as int));`** changes the **context**: it puts the term
`glows(lamps@, j)` there. A goal `exists|i| … glows(lamps@, i) …` is proved only from a term that
matches its trigger (E014). The exec test `lamps[j] > 0` is the same fact, but not that term. In the
exercise the witness term is `has_key(t@, j, k)`, and the exec test is `p.0 == k`. Placeholders: a
lamp `j`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(glows(lamps@, j as int));` | ✗ postcondition `r is Some ==> exists\|i: int\| 0 <= i < lamps.len() && #[trigger] glows(lamps@, i) && lamps@[i] == r->0,` |

### Worked combinations

**W1 · R1 + R2 + R3:** a walker starts at lamp `start(x, n)` and counts the glowing lamps clockwise
until the first lamp that is off; `one_run` then says every lamp beyond it is off too. Invariant:
`start` and `one_run` restated (R2), and every lamp passed so far glows. Body: the lamp
`(s + d) % n` (R1); at the first lamp that is off, name it as `ahead(s, d, n)` (R3), so `one_run`
fires there.

| Experiment | Verifier |
|---|---|
| off W1 `s == start(x, n as int),` | ✗ postcondition `forall\|e: int\| 0 <= e < m ==>` · ✗ postcondition `forall\|e: int\| m <= e < lamps.len() ==>` · ✗ overflow `let j = (s + d) % n;` |
| off W1 `one_run(lamps@, s as int),` | ✗ postcondition `forall\|e: int\| m <= e < lamps.len() ==>` |
| off W1 `forall\|e: int\| 0 <= e < d ==> #[trigger] glows(lamps@, ahead(s as int, e, n as int)),` | ✗ postcondition `forall\|e: int\| 0 <= e < m ==>` · ✗ postcondition `forall\|e: int\| 0 <= e < m ==>` |
| off W1 `assert(j == ahead(s as int, d as int, n as int));` | ✗ postcondition `forall\|e: int\| m <= e < lamps.len() ==>` · ✘ `!(glows(old(lamps).view(), ahead(start(old(x), spec_vec_len(old(lamps))), e, spec_vec_len(old(lamps)))))` |

Without the "passed so far" invariant the first postcondition fails at both exits: the `return d`
in the loop and the `d` after it.

The exercise has the same loop, with three changes: it searches for a key, so its invariant says
the opposite (no probe passed so far holds `k`); it has a second exit, the found key, with R4's
witness; and its restated fact is `no_gaps`, whose hidden `exists` the verifier unpacks by itself.

## Traps

- **The home slot: `k % (cap as u64)`, then `as usize`.** `k` is a `u64` and `cap` a `usize`. Taking
  `%` in `u64` gives a value below `cap`, so the cast is exact. `(k as usize) % cap` may cut off the
  high bits of `k` (Verus also checks a 32-bit `usize`): "invariant not satisfied before loop" on
  `h == k as int % cap as int`, with the note "value may be out of range of the target type".
- **Restate `h`, `cap`, the bound and `no_gaps(t@)`** (R1, R2). The loop forgets all four, even
  though the loop changes none of them.
- **An exec index is not a spec term** (R3). `t[j]` being `None` is known, but `no_gaps` speaks
  about `t[probe(k, d, cap)]`. One assert, `j == probe(…)`, connects them.
- **Index the search invariant by the probe distance `e`, not by the slot.** "No probe at a distance
  below `d` holds `k`" is what the empty-slot argument needs; "no slot below `j` holds `k`" is false
  after the probe sequence wraps.
- **`t@[j]->0.0` is a parse error.** Write `t@[j].unwrap().0`, or use `has_key`.
- **A full scan of every slot also meets the spec**, without `no_gaps`. It skips what this exercise
  teaches; probe instead.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the slot at probe distance `d` | `let j = (h + d) % cap;` with `cap < usize::MAX / 2` known | R1 |
| the home slot of a `u64` key in a `usize` table | `let h = (k % (cap as u64)) as usize;` | Traps |
| a value from before the loop, inside it | `invariant h == k as int % cap as int` | R2 |
| a `requires` fact inside the loop | restate it in the invariant (`no_gaps(t@)`) | R2 |
| make a quantifier fire at an exec index | `assert(j == f(…));` with `f(…)` its trigger term | R3 |
| prove `exists\|j\| P(j)` at a return | `assert(P(j));` | R4 |
| "no probe so far matched" | `invariant forall\|e: int\| 0 <= e < d ==> !Q(#[trigger] f(e))` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
