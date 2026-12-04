# E142 · Iceberg refresh goes to the back: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `let`, `if`, `u64`, `Vec` and its view
`v@`, `struct`, `spec fn`. **New here:** `&mut` struct parameters with `old`/`final` and field
assignment, `Vec::remove(0)` followed by `push` (moving an entry to the back), and a case split
whose branches each prove every `ensures` clause. Domain words: an **iceberg** order shows
`displayed` shares of its leaves and keeps `hidden` in reserve; **peak** is its display size; a
**refresh** reloads the displayed part from the reserve, and the venue gives it new time priority.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E142` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at some return the code does not make that clause true; the error also marks the branch it failed in | the missing assignment or queue operation in that branch (R1, R3, W1) |
| precondition not satisfied, at `v.remove(0)` | `0 < v.len()` is not known there | a `requires` (R2); the exercise's says `old(queue).len() > 0` |
| possible arithmetic underflow/overflow | an exec `-` may go below 0 (tree `0 <= … - q ✘`) | a test or `requires` showing the right side is not larger (R1), or subtract a smaller amount |

In the ✔/✘ tree `mut_ref_current(old(o))` is `old(o)`, `mut_ref_future(old(o))` is `final(o)`,
`mut_ref_current(o)` is `o`'s current value in the body, and `old(q)` is the parameter `q` as
passed in.

---

## Part 1 · `on_fill`

Statement: a fill of `q` shares (`0 < q <= displayed`) hits the iceberg at the front of its
price-level queue. A partial fill lowers `displayed` and keeps the queue. A fill that empties the
displayed part either refreshes it to `min(peak, hidden)` from `hidden` and moves the id from the
front to the back of the queue, or, with nothing hidden, finishes the order (`done`) and drops it
from the queue. Leaves `displayed + hidden` always drop by exactly `q`; `id` and `peak` are
unchanged.

### Updating the order

**R1 · a `&mut` struct parameter** changes the **goal list**: `old(o)` is the struct on entry and
`final(o)` the struct on return, and every `ensures` about `final(o)` is a goal at the return.
`o.leaves = e;` changes that one field. Every field the body does not assign keeps its old value, so
`final(o).id == old(o).id` needs no code. In the body, `o` is the current value. The subtraction is
an exec `-`, so it adds an underflow goal, discharged here by `requires q <= old(o).leaves`.
Placeholders: `o: &mut Order` with fields `id` and `leaves`, `q: u64`.

| Experiment | Verifier |
|---|---|
| off R1 `q <= old(o).leaves,` | ✗ overflow `o.leaves = o.leaves - q;` · ✘ `0 <= (mut_ref_current(o)).leaves - q` |
| off R1 `o.leaves = o.leaves - q;` | ✗ postcondition `final(o).leaves == old(o).leaves - q,` · ✘ `(mut_ref_future(old(o))).leaves == (mut_ref_current(old(o))).leaves - old(q)` |
| probe `assert(o.id == old(o).id);` | ✓ known |
| probe `let bad: u64 = o.leaves - 1;` | ✗ overflow `let bad: u64 = o.leaves - 1;` |

The last probe fails because `o.leaves` may now be 0: after the assignment only `o.leaves ==
old(o).leaves - q` is known.

### Taking the front of the queue

**R2 · `v.remove(0)`** adds a **goal**, then changes the **context**. The goal is its precondition
`0 < v.len()`. Afterwards `v@` is the old `v@` without its first entry, which the verifier already
knows equals `old(v)@.subrange(1, old(v).len() as int)`; the length is one less, and the returned
value is the old `v[0]`. A following `v.push(x)` appends `x` at the back. Placeholders:
`v: &mut Vec<u64>`, the returned `x: u64`.

| Experiment | Verifier |
|---|---|
| off R2 `v.len() > 0,` | ✗ precondition `let x = v.remove(0);` |
| probe `assert(v@ == old(v)@.subrange(1, old(v).len() as int));` | ✓ known |
| probe `assert(v.len() == old(v).len() - 1);` | ✓ known |

### One branch per case

**R3 · `if / else` with implication clauses** changes the **goal list**: each branch ends at its own
return, and every `ensures` clause is a goal at each of them. A clause `c ==> P` holds by itself in a
branch whose test rules `c` out, and in a branch the test is known (the probe). A branch that does
not assign a field leaves it at its old value, so a clause about that field must still hold there:
the closing branch must set `leaves` to 0, just as the exercise's done branch must clear
`displayed`. Placeholders: `o: &mut Order`, `q: u64`, the result `closed: bool`.

| Experiment | Verifier |
|---|---|
| probe `assert(q == o.leaves);` | ✓ known |
| off R3 `o.leaves = 0;` | ✗ postcondition `final(o).leaves == old(o).leaves - q,` · ✘ `(mut_ref_future(old(o))).leaves == (mut_ref_current(old(o))).leaves - old(q)` |

### Worked combination

**W1 · R1 + R2 + R3:** a round-robin run queue of task ids, front first. The task at the front ran
one time slice; if it finished it leaves the queue, otherwise it goes to the back. Both cases start
with `remove(0)` (R2), and only the unfinished case pushes the id back (R3's case split). The `&mut`
Vec is described by `old(v)` and `final(v)` as in R1.

| Experiment | Verifier |
|---|---|
| off W1 `v.push(front);` | ✗ postcondition `!finished ==> final(v)@ == old(v)@.subrange(1, old(v).len() as int).push(old(v)[0]),` · ✘ `(mut_ref_future(old(v))).view() =~= (mut_ref_current(old(v))).view().subrange(1, spec_vec_len((mut_ref_current(old(v))))).push((mut_ref_current(old(v))).view().index(0))` |

The exercise's refresh branch is W1's unfinished case, with the order's fields updated as in R1,
and its done branch is W1's finished case plus R3's clearing assignment.

## Traps

- **Keeping priority on a refresh is the bug the spec rules out.** A refreshed iceberg goes to the
  back: `remove(0)` and then `push` the id. Leaving the queue alone fails the refresh clause.
- **A field you do not assign keeps its old value** (R1, R3). In the done branch `displayed` still
  holds `q` unless you set it to 0, and the leaves clause fails.
- **Exec subtraction can underflow.** `ice.hidden - ice.peak` fails when `hidden < peak`; subtract
  the refill `min(peak, hidden)`, computed first with an exec `if`.
- **`min` in the spec is a spec fn on `int`.** In exec code write the comparison yourself:
  `if ice.hidden < ice.peak { ice.hidden } else { ice.peak }`.
- **In `ensures`, a `&mut` parameter needs `old(..)` or `final(..)`.** In the body, `ice` and `queue`
  are the current values, and `old(ice)` is the value on entry.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| change one field of a `&mut` struct | `o.leaves = o.leaves - q;` (other fields stay `== old(o).…`) | R1 |
| an exec `-` that cannot underflow | a `requires` or test showing `q <= o.leaves` first | R1 |
| take the front entry of a Vec | `let x = v.remove(0);` (needs `0 < v.len()`; then `v@ == old(v)@.subrange(1, n)`) | R2 |
| move the front entry to the back | `let x = v.remove(0); v.push(x);` | W1 |
| one branch per case of the spec | `if c1 { … } else if c2 { … } else { … }`, each branch making every clause true | R3 |
| min of two exec values | `if a < b { a } else { b }` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
