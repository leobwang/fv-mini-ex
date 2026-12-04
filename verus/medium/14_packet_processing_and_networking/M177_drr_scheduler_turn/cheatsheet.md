# M177 · Deficit round robin turn: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, loop isolation (a `requires` is not known inside a loop unless restated), `u16`/`u32`/
`usize`, `Vec` and its view `v@`, tuples (`r.0`, `r.1`), `spec fn`, `proof fn`, and the
`drop_last` unfolding of a recursive sum on a prefix `subrange(0, i)` (M037).
**New here:** a ghost parameter `Ghost(m): Ghost<int>` that bounds exec values through
`requires`, a loop condition that holds both the bounds test and the stop test, a countdown
conservation invariant, and unfolding a sum on a subrange that starts at `lo`, not `0`.

**Terms.** *Deficit Round Robin* (DRR; Shreedhar and Varghese, SIGCOMM 1995) serves several packet
queues in turn. Each queue keeps a *deficit counter*: the bytes it may still send. A turn adds a
fixed *quantum* to the counter, then sends packets from the head of the queue while the next one
fits, subtracting each length. Whatever is left carries over to the queue's next turn, except
that an emptied queue drops its credit to 0. With quantum at least the largest packet length
`maxp`, every turn of a non-empty queue sends at least one packet, and the counter always stays
below `maxp`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M177` checks that.
To try a step of the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | the conservation invariant (R4), the reset after the loop, or `head <= i` in the invariant |
| invariant not satisfied at end of loop body | invariant + loop condition, then one pass of the body, do not give the invariant again | the unfolding step in the body (R3), or the stop test in the condition (R2) |
| possible arithmetic underflow/overflow | an exec `+ -` may leave its type's range: `d - q[i]` with `q[i] <= d` not known, or `a + b` without a bound | the fit test in the loop condition (R2), or the bound chain in `requires` (R1) |
| precondition not satisfied, pointing at a `v[i]` read | the index `i < v.len()` is not known there | test `i < v.len()` first, on the left of `&&` (R2) |
| precondition not satisfied, pointing at a call and at the callee's `requires` | the call's arguments, with the ghost argument substituted, do not satisfy that `requires` | pass a ghost value that makes the chain true (R1) |
| assertion failed | the asserted fact is not known there | the invariant it relies on (`head <= i` for the R3 assert) |
| note: while loop: not all errors may have been reported | Verus stopped listing failures inside that loop | fix the listed ones and rerun |
| note: function body check: not all errors may have been reported | Verus stopped looking for more failures in that function body; the exercise prints it when the conservation invariant or the reset is missing | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met, pointing into `seq.rs` | a `subrange(lo, hi)` whose `lo <= hi` is not known; information, not an error | it disappears once the clause is proved |

In the trees Verus writes `v[k]` as `v.view().index(k)` and `v.len()` as `spec_vec_len(v)`;
`old(v)` and `old(budget)` are parameters as passed in. A cast `e as u32` prints as `clip(u32, e)`,
and hex literals print in decimal (`0x1_0000_0000` is `4294967296`).

---

## Part 1 · `serve_turn`

Statement: starting at `head`, send packets while the next one fits in the credit
`deficit + quantum`. Return `(r.0, r.1)`: the first packet not sent and the credit left over. The
sent bytes `sum(q@.subrange(head, r.0))` never exceed the credit. If a packet is still waiting,
sent bytes plus leftover equal the credit and the waiting packet does not fit (`r.1 < q[r.0]`).
If the queue emptied, the leftover is `0`. Either way `r.1 < maxp`.

### The credit cannot overflow

**R1 · a ghost parameter `Ghost(m): Ghost<int>`** changes the **context**: `m` is a spec value that
the `requires` may use, here to chain two bounds `a < m <= b`, and the code never reads it (reading
it in exec code is a compile error). The chain `a < m`, `m <= b <= 0x7FFF_FFFF` is linear, so the
verifier follows it by itself and `a + b` fits a `u32`. A caller passes `Ghost(e)` and must prove
the `requires` with `m := e`. In the exercise `deficit < maxp <= quantum <= 0x7FFF_FFFF` is the same
chain, so `deficit + quantum` needs no widening. Placeholders: `a, b: u32`, the ghost `m`.

| Experiment | Verifier |
|---|---|
| off R1 `a < m,` | ✗ overflow `a + b` · ✘ `a + b < 4294967296` |
| probe `assert(a + b < 0xFFFF_FFFF);` | ✓ known |
| probe `let bad: u32 = a + b + b;` | ✗ overflow `let bad: u32 = a + b + b;` · ✘ `clip(u32, a + b) + b < 4294967296` |
| probe `let u = r1_total(7, 10, Ghost(5));` | ✗ precondition `let u = r1_total(7, 10, Ghost(5));` · ✘ `7 < 5` |

The bound covers one addition only: `a + b + b` can exceed `2^32`. The bad call fails on `a < m`
with `a := 7`, `m := 5`; the error points both at the call and at that `requires` line.

### The loop condition

**R2 · a loop condition `i < v.len() && v[i] <= t`** changes the **context** twice. Inside the
condition, `&&` evaluates `v[i]` knowing `i < v.len()`, so the read is in bounds. After the loop
the negated condition is known: `i == v.len()`, or `v[i] > t`. The scan stops at the first element
that fails the stop test, and the code after the loop learns why it stopped. Placeholders:
`v: &Vec<u16>`, the threshold `t: u16`.

| Experiment | Verifier |
|---|---|
| off R2 `&& v[i] <= t` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> v[k] <= t,` |
| probe `assert(i < v.len() ==> v[i as int] > t);` | ✓ known |
| probe `let bad = v[i] > t;` | ✗ precondition `let bad = v[i] > t;` |

Without the stop test the scan runs over large elements too, so "every scanned element is small"
is not kept. After the loop `i` may equal `v.len()`, so the probe read `v[i]` is out of bounds.
In the exercise the stop test is the fit test `q[i] <= d`; without it the first failure is
"possible arithmetic underflow/overflow" on `d - q[i]` instead.

### Unfolding the sum from `head`

**R3 · `assert(s.subrange(lo, k + 1).drop_last() =~= s.subrange(lo, k));`** changes the
**context** for a subrange that starts at `lo`. A recursive spec fn on sequences (`load` in the
guide, `sum` in the exercise) peels off the last element, so unfolding
`load(s.subrange(lo, k + 1))` needs "the longer range without its last element is the shorter
range". `=~=` makes the verifier compare the two element by element; afterwards the range unfolds
to the shorter one plus `s[k]`. The only change from the prefix case is `lo` in place of `0`, which
needs `lo <= k` to be known. Placeholders: `s: Seq<u16>`, `lo, k: int` with `0 <= lo <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(lo, k + 1).last() == s[k]);` | ✓ known |
| off R3 `assert(s.subrange(lo, k + 1).drop_last() =~= s.subrange(lo, k));` | ✗ postcondition `load(s.subrange(lo, k + 1)) == load(s.subrange(lo, k)) + s[k],` |

The last element is known without help; the shorter range is not. In the exercise the same missing
step is reported as "invariant not satisfied at end of loop body" on the conservation invariant,
since that invariant is what needs the unfolding.

### Conservation

**R4 · a countdown conservation invariant `load(v@.subrange(0, i)) + d == budget`** changes the
**goal list**. Each pass moves `v[i]` from the budget `d` to the spent part, so the sum stays the
same. The R2 condition makes `d - v[i]` safe, and the R3 step (here with `lo = 0`) unfolds `load`.
Because `d` is a `u32`, `d >= 0`, so the invariant gives "spent <= budget" for free: no separate
bound is needed. Placeholders: `v: &Vec<u16>`, `budget: u32`, the counter `d`.

| Experiment | Verifier |
|---|---|
| off R4 `load(v@.subrange(0, i as int)) + d == budget,` | ✗ postcondition `load(v@.subrange(0, r.0 as int)) + r.1 == budget,` · ✘ `load(old(v).view().subrange(0, r.0)) + r.1 == old(budget)` |
| probe `assert(load(v@.subrange(0, i as int)) <= budget);` | ✓ known |

In the exercise the same missing invariant breaks two postconditions, the bound
`sum(…) <= deficit + quantum` and the equation `sum(…) + r.1 == deficit + quantum`, one more than
this row.

The exercise is R4 started at `head` (with R3's `lo`), a credit of `deficit + quantum` (R1), an
invariant `head <= i` so the subrange from `head` is well formed, and the reset to `0` when the
queue empties. That reset is what makes `r.1 < maxp` hold; the other case gets `r.1 < q[r.0]` from
R2's negated condition and `q[r.0] <= maxp` from `requires`, which is known again after the loop
because the loop does not change `q`.

## Traps

- **Bounds test first.** `while q[i] <= d && i < q.len()` gives "precondition not satisfied" on the
  read: `&&` checks its right side knowing the left, never the reverse (R2).
- **The fit test belongs in the loop condition.** Without it the loop sends every packet and
  `d - q[i]` underflows. With it, the negated condition after the loop is the "next packet does not
  fit" postcondition (R2).
- **Reset the credit when the queue empties.** It is the rule implementations most often drop. Without
  it `r.0 == q.len() ==> r.1 == 0` fails, and so does `r.1 < maxp`: a leftover can be as large as
  `deficit + quantum`.
- **The subrange starts at `head`.** Write the R3 step with `head as int` in both ranges, and keep
  `head <= i` in the invariant: without it the R3 assert itself fails.
- **No widening needed.** `deficit + quantum` fits a `u32` through the chain over the ghost `maxp`
  (R1). The code never reads `maxp`; reading it in exec code is a compile error.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a spec-only bound between exec inputs | `fn f(a: u32, b: u32, Ghost(m): Ghost<int>) requires a < m, m <= b, …`; call `f(x, y, Ghost(e))` | R1 |
| scan while in bounds and a test holds | `while i < v.len() && test(v[i]) invariant … decreases v.len() - i` | R2 |
| why the scan stopped | after the loop: `i == v.len()` or `!test(v[i])` is known | R2 |
| unfold a last-element spec fn on a range from `lo` | `assert(s.subrange(lo, k + 1).drop_last() =~= s.subrange(lo, k));` | R3 |
| a counter that only moves amounts | `invariant spent(v@.subrange(lo, i)) + d == budget` | R4 |
| "spent <= budget" | free from the R4 invariant, since `d: u32` is `>= 0` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
