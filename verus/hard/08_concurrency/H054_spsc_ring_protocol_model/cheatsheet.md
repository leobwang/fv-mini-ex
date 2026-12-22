# H054 · SPSC ring buffer: no slot race, FIFO: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `requires`/`ensures`, structs and the update `State { x: e, ..s }`,
`spec fn`, `proof fn`, lists of `&&&` lines, `Seq` (`s[i]`, `len`, `push`, `update`, `subrange`,
`last`), `forall` with `#[trigger]`, and a `proof fn` that calls itself. **Seen before, repeated
here** so the sheet stands alone: an inductive invariant of a transition system and how to
strengthen it (M105), `lemma_fundamental_div_mod` (E030), and `by (nonlinear_arith)` next to a
remainder by a variable (M013). **New here:** facts about stale copies of a shared counter, a test
whose result is used in a later step, contents of an array at computed places, and lifting an
invariant to every run.

**The model.** A *ring buffer* has `N` slots; item number `k` (counted from 0) goes into slot
`k % N`, so slots are used again after `N` items. *SPSC* means one producer thread and one consumer
thread. The shared counters are `tail` (items pushed; only the producer writes it) and `head` (items
popped; only the consumer writes it). `ph` is the producer's private copy of `head` and `ct` the
consumer's private copy of `tail`, as in fast SPSC queues, where a thread rereads the other's counter
only when its copy says "full" or "empty". So a copy may be many steps old: *stale*. In the model
`N` is `s.buf.len()`, and each action is one step of one thread:

| Step | Allowed when | Effect |
|---|---|---|
| `p_look` | `ppc == 0` | `ph = head` |
| `p_write` | `ppc == 0` and `tail - ph < N` | an arbitrary item `v` goes into slot `tail % N` and into `pval`; `ppc = 1` |
| `p_publish` | `ppc == 1` | `tail + 1`; `produced` gets `pval`; `ppc = 0` |
| `c_look` | `cpc == 0` | `ct = tail` |
| `c_read` | `cpc == 0` and `head < ct` | `cval` = slot `head % N`; `cpc = 1` |
| `c_publish` | `cpc == 1` | `head + 1`; `consumed` gets `cval`; `cpc = 0` |

`produced` and `consumed` are *ghost* lists: bookkeeping for the statement, which no step tests. A
*data race* on a slot would be a write and a read of it that can both happen next. A *run* is a
start state followed by any interleaving of such steps. The memory model is sequentially consistent:
one action at a time, seen by both threads at once. The property is safety only: nothing says that an
item ever arrives.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H054` checks that
(it needs all four files of this folder, `solution.rs` included).
To try a checkpoint of the exercise, copy `solution.rs` or your `problem.rs` somewhere outside the
problem folders, edit the copy, and run `tools/check-file <copy>`.

**The guide's objects** are not the exercise's (no ring, no head, no tail):

- `Gauge { total, note, alarm }`: `total` is a counter that one thread raises; a watcher copies it
  into `note` now and then, and raises `alarm` when `note >= 100`.
- `Teller { limit, asked, paid, pc }`: a manager raises `limit` at any time; the teller takes a
  request `asked`, tests `asked <= limit` (then `pc` is 1), and pays in a later step.
- `sq(k)` is `k * k`, the place where item `k` of a list is kept, and `sq_apart(a, b)` is a lemma:
  different items (`0 <= a < b`) have different places.
- `front(all, done)`: `done` is a prefix of `all`, written with `==`; `front_ext` is the same with
  `=~=`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, in `inv_init` | some start state does not satisfy `inv` | a fact in `inv` is false at the start, or is an equation written with `==` (R6) |
| postcondition not satisfied, in `inv_step` | from some old state that `inv` allows, a step leads to a state that `inv` forbids; the `✘` lines are the facts that break | if a run can reach that old state, the `✘` fact is false: weaken it. If no run can, add the fact that rules the old state out (R1, R2) |
| postcondition not satisfied, in `inv_safe` | `inv` allows an unsafe state, or the lemma call about `%` is missing | the `✘` line says which part of `safe` |
| precondition not satisfied, at a lemma call | the lemma's `requires` is not known there | put the call under the `if` that makes it true, or add the missing fact to `inv` |
| assertion failed, on an `assert forall … by` | its `by` block does not prove the body for an arbitrary `k` | the lemma call for that `k` (R5) |
| requires not satisfied, at `by (nonlinear_arith)` | a fact in that `requires` list is not known there | the lemma call before it (R3), or the right `if` branch |
| assert_nonlinear_by: Resource limit (rlimit) exceeded | the nonlinear solver gave up; the statement may be true | one inequality per assert (R4) |
| could not prove termination | the recursive call is not on a smaller argument | guard it with `if k > 0` |
| Could not automatically infer triggers for this quantifier | Verus found no term to mark by itself, and stopped before proving anything | write `#[trigger]` before a term that contains the bound variable |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is one that was not proved | look at the `✘` lines only |
| datatype is opaque here | the tree cannot split that part any further | nothing |

In the trees Verus writes `s.buf[k]` as `old(s).buf.index(k)`, `a != b` as `!(a == b)`, an argument
already computed as `tmp%`, and a chain such as `a <= b <= c` as a `let tmp%%` with one line
`tmp%% <= tmp%%` per link, in order. `old(t)` is just the parameter `t`, not an earlier state.

---

## Part 1 · `inv`

Statement: write `inv(s)`, a statement about one state that every state of every run satisfies, and
that is strong enough to carry the proof of Part 2. No frozen text mentions it: any `inv` with which
`spsc_safe` verifies is right.

### Facts about the other thread

**R1 · a fact about a stale copy** changes the **context** of the step proof. `note` was equal to
`total` when it was copied. The other thread has moved on since, so the equation is false in most
states. What survives every step of the other thread is an inequality: `total` only grows, so
`note <= total`. With it, a test on the old copy (`note >= 100`) says something about the counter
now (`total >= 100`). Without it, the step that raises the alarm breaks the first fact. To find
such facts, ask in which direction the original moves. Placeholders: `s t: Gauge`, the states before
and after a step.

| Experiment | Verifier |
|---|---|
| off R1 `&&& s.note <= s.total` | ✗ postcondition `r1_good(t),` |
| probe `assert(s.note == s.total);` | ✗ unknown |

**R2 · a test in one step, used in a later one** changes the **context**. The step that pays does not
look at `limit` again; `pc == 1` is all that is left of the test. A fact `pc == 1 ==> (what the test
found)` keeps it. Two things make such a fact survive: the thread's own variables (`asked`) do not
change while `pc == 1`, and the other thread moves the shared one (`limit`) only in the harmless
direction. Placeholders: `s t: Teller`, and `by`, the thread that takes the step.

| Experiment | Verifier |
|---|---|
| off R2 `&&& s.pc == 1 ==> s.asked <= s.limit` | ✗ postcondition `r2_good(t),` |
| probe `assert(by == 1 && s.pc == 0 ==> s.asked <= s.limit);` | ✗ unknown |

### Facts about contents

**W3 · R2 + R5: a list written in two steps.** Step 1 puts an item at place `sq(n)`, step 2 counts it
and records it in the ghost list `q`. The `forall` speaks of the counted items only. In between, the
new item is in `p` but not yet in `q`, so it has its own fact, tied to `pc`. When step 2 counts it,
that fact becomes the last instance of the `forall`. The length of `q` is a fact too: it says that
`push` lands at index `n`. Placeholders: `s t: Shelf`, before and after step 2.

| Experiment | Verifier |
|---|---|
| off W3 `&&& s.pc == 1 ==> s.p[sq(s.n)] == s.hand` | ✗ postcondition `w3_good(t),` · ✘ `old(t).p.index(sq(k)) == old(t).q.index(k)` |
| probe `assert(s.p[sq(s.n)] == s.hand);` | ✓ known |

**R6 · an equation between sequences inside a `spec fn`** changes the **goal**. `=~=` asks for the
comparison element by element (extensionality) wherever the fact has to be proved, and it gives `==`
where the fact is known. The same fact written with `==` inside a `spec fn` is not compared that way,
and the proof needs an `assert` with `=~=` first. In a definition that you write yourself, `=~=`
saves that line in every proof. Placeholders: `all done: Seq<int>`, and `more`, which is `done` with
the next item of `all` pushed.

| Experiment | Verifier |
|---|---|
| off R6 `assert(more =~= all.subrange(0, more.len() as int));` | ✗ postcondition `front(all, done.push(all[done.len() as int])),` |
| probe `assert(front_ext(all, more));` | ✓ known |
| probe `assert(front(all, more));` | ✗ unknown |

---

## Part 2 · `spsc_safe`

Statement: for a run `tr` with the threads `who`, the last state `tr.last()` is `safe`: a write and
a read of a slot that could both happen next are in different slots, and `consumed` is a prefix of
`produced`. The number of slots is any `N >= 1`.

### Remainders by a variable

**R3 · `lemma_fundamental_div_mod(x, d)`** (from `vstd::arithmetic::div_mod`) changes the
**context**: `x == d * (x / d) + x % d`. For a literal divisor (`x % 4`) the verifier knows this by
itself. For a variable `d` it knows only the bounds of the remainder. The lemma's parameters are
`int`, so a `nat` needs a cast: `n as int`. Placeholders: `x d: int` with `0 < d`.

| Experiment | Verifier |
|---|---|
| off R3 `lemma_fundamental_div_mod(x, d);` | ✗ postcondition `d * (x / d) == x - x % d,` |
| probe `assert(0 <= x % d < d);` | ✓ known |

**R4 · `assert(F) by (nonlinear_arith) requires A;`** changes the **goal list**. Outside such an
assert, Verus does not reason about the size of a product of two variables. Inside it, `F` is proved
from `A` alone: nothing else that is known at that point is visible. In exchange, each fact in `A`
must be known there. Ask for one inequality per assert. Placeholders: `d c: int`, both positive.

| Experiment | Verifier |
|---|---|
| off R4 `assert(d <= d * c) by (nonlinear_arith) requires 0 < d, 0 < c;` | ✗ postcondition `d <= d * c,` |
| probe `assert(d <= d * c);` | ✗ unknown |

**W1 · R3 + R4:** a positive number with remainder 0 is at least `d`. R3 writes `x` as
`d * (x / d) + 0`, so the quotient `x / d` is not 0. R4, called as a lemma, says that `d` times a
positive number is at least `d`. The exercise's lemma has two numbers and compares their quotients.

| Experiment | Verifier |
|---|---|
| off W1 `lemma_fundamental_div_mod(x, d);` | ✗ postcondition `d <= x,` · ✗ precondition `0 < c,` |
| off W1 `r4_product(d, x / d);` | ✗ postcondition `d <= x,` |

### One write among many slots

**R5 · `p.update(j, v)` at a computed place** changes the **context**: entry `i` is unchanged only if
`i != j` is known. "Every item is still in its place" therefore needs, for every counted item `k`,
that `sq(k)` is not `sq(n)`. `assert forall|k| … implies … by { … }` proves this once for an
arbitrary `k`: inside the `by` block the part before `implies` is known, and a lemma call gives the
rest. Afterwards the whole `forall` is known, and is used at every term that matches its
`#[trigger]`. Placeholders: `p` the array, `q` the items, `n` the number of items so far, `v` the new
item.

| Experiment | Verifier |
|---|---|
| off R5 `sq_apart(k, n);` | ✗ assertion `assert forall\|k: int\| 0 <= k < n implies #[trigger] sq(k) != sq(n) by {` |
| probe `assert(sq(k) != sq(n));` | ✗ unknown |

### From steps to runs

**R7 · induction along a run** changes the **context**: the recursive call at `k - 1` gives the
property one step earlier. `decreases k` and the guard `if k > 0` make the recursion legal. The run
is described by a `forall` over its steps, and the verifier uses it only at terms that match its
trigger. Here the trigger is `add[j]`, so some line has to mention `add[k - 1]`. Placeholders: `c`,
numbers of which each is the one before plus `add[j] >= 0`.

| Experiment | Verifier |
|---|---|
| off R7 `r7_grows(c, add, k - 1);` | ✗ postcondition `c[0] <= c[k],` |
| off R7 `assert(add[k - 1] >= 0);` | ✗ postcondition `c[0] <= c[k],` |

**W2 · R2 + R7:** in every state of a run of the teller, `r2_good` holds. The induction needs two
calls: itself at `k - 1`, then the step lemma `r2_keeps` for the step from `st[k - 1]` to `st[k]`. The
second call mentions `by[k - 1]`, the trigger, so no extra assert is needed.

| Experiment | Verifier |
|---|---|
| off W2 `w2_everywhere(st, by, k - 1);` | ✗ precondition `r2_good(s),` · ✘ `r2_good(tmp%)` |
| off W2 `r2_keeps(st[k - 1], st[k], by[k - 1]);` | ✗ postcondition `r2_good(st[k]),` |

## Traps

- **A copy is not the counter.** `ph == head` and `ct == tail` are false as soon as the other thread
  moves. Which way each copy errs is what makes the algorithm safe (R1).
- **"The ring holds at most `N` items" is true, but a dead end as the only extra fact.** The step
  `p_publish` adds 1 to `tail` and tests nothing. To keep the bound you must also say what the
  producer's test had found (R2). The proof needs neither.
- **An item is in three places in turn:** in the producer's hand (written, not yet in `produced`), in
  the ring, in the consumer's hand (read, not yet in `consumed`). Each needs its own fact (W3).
- **The content fact is not about every item ever pushed.** Slots are used again, so ask which items
  are still in theirs.
- **`==` between sequences inside `inv`** makes `inv_init` and `inv_step` fail although the fact is
  true. Write `=~=` (R6).
- **The two lemma calls about slots are true only under a condition.** In `inv_step` the producer may
  be doing something else than writing, and then `tail` may be `N` ahead of `head`. Hence the
  `if can_write(s)` (and in `inv_safe` an `if` on both threads).
- **One big `by (nonlinear_arith)` is unreliable.** Asking for a contradiction from
  `0 < n * x - n * y < n` in one step verifies in some files and gives "Resource limit (rlimit)
  exceeded" in others. Compare `x` and `y` first, then ask for one inequality (R4).
- **`inv = false` passes `inv_step`, `inv_safe` and `spsc_safe`'s own calls.** Only the start state
  rejects it: `inv_init` fails (and `inv_trace` too, if it does not call `inv_init` for `k == 0`). So
  read which function fails, not how many.
- **Off by one is a real race.** With `tail - ph <= N` in place of `<`, a ring with one slot races
  after three steps: the producer writes and publishes item 0, the consumer looks, and now the
  producer may write slot 0 while the consumer may read it.
- **A model, not a queue you can ship.** Real code needs at least release stores and acquire loads on
  `head` and `tail`, or the consumer could see the new `tail` before the item. Real counters also
  wrap around; the model's are unbounded.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about an old copy of a growing counter | an inequality, `copy <= counter` | R1 |
| the result of a test, one step later | `pc == 1 ==> (what the test found)` | R2 |
| the contents of the used places | `forall\|k: int\| lo <= k < hi ==> p[place(k)] == #[trigger] q[k]` | R5, W3 |
| an item written but not yet counted | its own fact under `pc == 1 ==> …` | W3 |
| "is a prefix of", inside a `spec fn` | `done =~= all.subrange(0, done.len() as int)` | R6 |
| `x` from its quotient and remainder, variable `d` | `lemma_fundamental_div_mod(x, d);` | R3 |
| an inequality between products of variables | `assert(d <= d * c) by (nonlinear_arith) requires 0 < d, 0 < c;` | R4 |
| a write leaves all the other places alone | `assert forall\|k: int\| A(k) implies #[trigger] place(k) != place(n) by { lemma(k, n); }` | R5 |
| a lemma that needs a condition | `if cond { lemma(…); }` | |
| the invariant in every state of a run | recursive call at `k - 1`, then the step lemma | R7, W2 |
| the run's `forall` is not used | mention its trigger term at `k - 1` | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
