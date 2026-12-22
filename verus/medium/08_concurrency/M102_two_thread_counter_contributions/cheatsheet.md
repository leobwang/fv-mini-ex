# M102 · Two threads, one counter, ghost contributions: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (and **Wn**
is **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `u64`, `spec fn`, `proof fn`, tuples. From
E073: a ghost variable is two tracked halves with the same `id()`, `GhostVarAuth<int>` (the
authority) and `GhostVar<int>`; `x@` is a half's value, `agree` says that the two values are equal,
and `update` changes both. From E076: `struct_with_invariants!` and `atomic_with_ghost!` with one
authority stored next to the atomic. From E074 and E100: `spawn` with a closure that has an
`ensures`, `h.predicate(t)`, and a tracked value that a thread hands back. **New here:** an atomic
that stores one authority per thread, an invariant that must be strong enough for every thread's
step, and a structure shared between threads through an `Arc`.

**Terms.** A thread's **contribution** is what this thread alone has added to the shared value so
far. No variable of the program holds it, so the proof adds a ghost variable for it (an *auxiliary
variable*, the method of Owicki and Gries). An invariant is **inductive** if every operation that
starts in a state allowed by the invariant ends in one. `Loc` is vstd's type for the ids of ghost
variables. The memory model is sequentially consistent: all threads see one common order of the
atomic operations, and each of them is one step.

**Why contributions.** After thread A's `fetch_add(1)`, the count may be 1 or 2, and A cannot tell
what it will be a moment later. A's `ensures` therefore cannot mention the count. It can say "my
contribution is now 1", because only A can change that: `update` needs both halves, and A owns one of
them. The invariant connects the contributions with the count, and whoever holds both halves at the
end knows the count.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M102` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| Cannot show invariant holds at end of block (pointing at the whole `atomic_with_ghost!`) | the invariant is not known for the new value and the authorities as the block left them | the `update` is missing or wrong (R3), or the invariant is not inductive (R2) |
| `trait function (note: expand-errors is currently limited …)` under that error | the tree does not open the invariant, so it does not say which part fails | name the new value with `update prev -> next;` and assert the invariant's predicate at the end of the block (R3) |
| precondition not satisfied on the macro, with ✘ on `… + operand <= 18446744073709551615` | `fetch_add` might overflow: the invariant allows a value that is too big | limit each contribution in the invariant (R2) |
| precondition not satisfied on `g.0.update(..)` or `g.0.agree(..)` | the two halves are not known to have the same id | use the authority that belongs to your half (R1) |
| precondition not satisfied on `AtomicU64::new(..)` | the invariant does not hold for the starting values | weaken the invariant until it allows the start |
| postcondition not satisfied, on `forall … h.predicate(t) ==> …` | the closure does not promise that much about its result | add the `✘` parts to the closure's `ensures` (W1) |
| unable to prove post-condition of closure | the closure's body does not prove the closure's own `ensures` | fix the body (W1) |
| E0382, on a variable that a closure or a rebinding has taken (`use of moved value`, or ``the type `Arc` does not implement `Copy` ``) | the variable has moved | `clone` the `Arc` before the `spawn` (R4); return the rebound half (R3) |
| E0597 `` `c` does not live long enough ``, and the same for `is_a` | the closure borrows them, but the thread may outlive the function | write `move \|\|` (R4) |
| E0502 `` cannot borrow `(Verus spec mine)` as immutable … `` | `g.0.update(&mut mine, mine@ + 1)` reads `mine` while it is lent out | write the new value without `mine`: `1`, or `f@ + 1` (R3) |
| `proof blocks inside spec code is currently supported only for …` | a `proof { }` inside the ghost block | the ghost block is proof code already: write the call directly (R3) |

**One `@` or two.** A parameter written `Tracked(f): Tracked<GhostVar<int>>` is already unwrapped: `f`
is the half and `f@` its value. A result `out: Tracked<GhostVar<int>>` is still in its `Tracked`
wrapper. The first `@` takes the wrapper off and the second reads the value: `out@` is the half,
`out@.id()` its id, and `out@@` its value.

In the trees `x@` is `x.view()`, and the `Tracked` wrapper is left out: `out@@ == 1` appears as
`out.view() == 1`, and `t.1@.id()` as `t.1.id()`. `old(f)` is `f` as it was passed in, and `tmp%%`
stands for a value that Verus has given no name.

---

## Part 1 · `tally`

Statement: `tally(v, a, b)` is the part of the atomic's invariant that you write. `v` is the count,
`a` the contribution of thread A and `b` that of thread B, all as `int`. It must imply
`v == a + b` (the given `count_is_sum`), hold at the start for `tally(0, 0, 0)` (the given `start`),
and let `inc` go through for either thread.

### An invariant that every step keeps

**R2 · a conjunct of an invariant** changes both sides. It is **context** at the start of every
atomic operation, and a **goal** at its end. So the invariant must be inductive. That can be tested
without any atomic, on plain `int`s: assume it before a step, and prove it for the values after the
step. What a thread knows before its own step is its own part, and about the other part only what
the invariant says. Placeholders: `plan(v, x, y)`, for a stock that starts at 10 and two customers.
X buys 3 boxes at once and has bought `x` so far; Y buys 5 at once and has bought `y`. `low` is the
same without the two limits, but with `v >= 2`.

| Experiment | Verifier |
|---|---|
| off R2 `&&& x <= 3` | ✗ postcondition `y == 0 ==> v >= 5 && plan(v - 5, x, 5),` · ✘ `old(v) >= 5` |
| off R2 `&&& y <= 5` | ✗ postcondition `x == 0 ==> v >= 3 && plan(v - 3, 3, y),` · ✘ `old(v) >= 3` |
| probe `assert(low(v, x, y));` | ✓ known |
| probe `assert(forall\|w: int, z: int\| #[trigger] low(w, 0, z) ==> low(w - 3, 3, z));` | ✗ unknown |

Each customer needs the limit on the *other* one: without `x <= 3`, Y does not know that 5 boxes are
left. The two probes compare a limit on each part with a limit on the total. `plan` implies `low`, so
`v >= 2` is true in every run. But `low` is not inductive: it also allows `x == 0, y == 8, v == 2`,
and from there X's purchase leaves `-1`.

## Part 2 · `inc`

Statement: you get your half `f` of the contribution named by `is_a`, with value 0. Add 1 to the
count, and return the half with value 1 and the same id.

### Knowing your own part

**R1 · `g.0.agree(f);`** in the ghost block changes the **context**: `g.0@ == f@`. When the atomic
stores a pair of authorities, `g.0` and `g.1` are used one at a time, and an ordinary `if` on an exec
`bool` chooses between them. Its **goal** is equal ids. After it, the thread knows its own part
exactly, but about the other part only what the invariant says. So it gets a bound on the value, not
the value. Placeholders: `s: &Stock`, whose atomic `left` obeys `rule(v, g.0@, g.1@)` (the stock of
R2, with `0 <=` added to both limits), and `f`, the half of X or of Y.

| Experiment | Verifier |
|---|---|
| off R1 `g.0.agree(f);` | ✗ postcondition `r <= 10 - f@,` |
| off R1 `g.1.agree(f);` | ✗ postcondition `r <= 10 - f@,` |
| probe `assert(r == 10 - f@);` | ✗ unknown |
| probe `assert(r >= 2);` | ✓ known |

### Changing your own part

**R3 · a writing operation with `g.0.update(&mut mine, x)`** changes the **context** and has a
**goal**. Both halves of your own variable get the value `x`; then the invariant must hold for the
new value of the atomic. The other authority is left alone, so what the invariant said about it still
holds. The half arrives by value, so rebind it first (`let tracked mut mine = f;`) and return
`Tracked(mine)`. `update` also says that the two halves were equal before it, so no `agree` is needed.
Placeholders: X buys 3 boxes with `fetch_sub(3)`; `fetch_sub(n)` requires that the value is at least
`n`.

| Experiment | Verifier |
|---|---|
| off R3 `atomic_with_ghost!(&s.left => fetch_sub(3); ghost g => { g.0.update(&mut mine, 3); });` | ✗ postcondition `out@@ == 3,` · ✘ `out.view() == 3` |
| probe `atomic_with_ghost!(&s.left => fetch_sub(3); ghost g => { g.0.agree(&mine); });` | ✗ unknown: Verus says *Cannot show invariant holds at end of block* |
| probe `atomic_with_ghost!(&s.left => fetch_sub(3); update prev -> next; ghost g => { g.0.agree(&mine); assert(rule(next as int, g.0@, g.1@)); });` | ✗ assertion `&&& v == 10 - x - y` · ✘ `next == 10 - g.0.view() - g.1.view()` |
| probe `let v = atomic_with_ghost!(&s.left => load(); ghost g => { g.0.agree(&mine); }); atomic_with_ghost!(&s.left => store(v - 3); ghost g => { g.0.update(&mut mine, 3); });` | ✗ unknown: Verus says *Cannot show invariant holds at end of block* |

The first two probes change the stock but not `x`. The second shows how to see *which* part of the
invariant fails: `update prev -> next;` names the values before and after the operation, and an
`assert` at the end of the block gets a readable tree. The third splits the purchase into a load and
a store. Y may buy in between, and then the store puts Y's boxes back: a *lost update*. Its `v` is an
old value, and the invariant relates `y` only to the value at the moment of the store.

## Part 3 · `spawn_inc`

Statement: `c` is a shared pointer to the counter, and `f` a half as in Part 2. Return the
`JoinHandle` `h` of a thread that runs `inc`. Every result `t` it can return (`h.predicate(t)`) is
the half with the same id and value 1.

### Sharing a structure between threads

**R4 · `Arc<T>`, taken over by a `move` closure**, changes the **context** of the thread. An `Arc` is
a shared pointer: `s.clone()` makes a second pointer to the same `T`, and Verus knows that both point
to the same value, so `s.ok()` is known for the clone too. The closure takes its pointer with it, and
what the function knew about it is known inside. Where a `&T` is wanted, `&s` is accepted. The caller
learns only the closure's `ensures`. Placeholders: `s: Arc<Stock>`, and a thread that reports the
stock.

| Experiment | Verifier |
|---|---|
| off R4 `s.ok(),` | ✗ precondition `{ atomic_with_ghost!(&s2.left => load(); ghost g => { }) },` |
| probe `assert(s2.ok());` | ✓ known |
| off R4 `2 <= r,` | ✗ postcondition `forall\|r: u64\| #[trigger] h.predicate(r) ==> 2 <= r <= 10,` |
| off R4 `r <= 10,` | ✗ postcondition `forall\|r: u64\| #[trigger] h.predicate(r) ==> 2 <= r <= 10,` |
| probe `let again = s;` | ✓ known |
| probe `let again = s2;` | ✗ unknown |

The last two probes sit after the `spawn`. The closure took `s2`, so using it again is E0382; `s` is
still there. `spawn_inc` needs no clone, because its caller has already made one.

### Worked combination

**W1 · R1 + R4:** a thread that owns a ghost half. Y's half `f` moves into the thread, which uses it
to look at the stock and hands it back next to the number. After the join the caller knows about the
returned half only what the closure promises: which variable it belongs to, and its value. In the
closure's `ensures`, `f` still means the half as it was passed in.

| Experiment | Verifier |
|---|---|
| off W1 `t.0 <= 10 - f@,` | ✗ postcondition `h.predicate(t) ==> t.0 <= 10 - f@ && t.1@.id() == f.id() && t.1@@ == f@,` · ✘ `t.0 <= 10 - old(f).view()` |
| off W1 `t.1@.id() == f.id(),` | ✗ postcondition `h.predicate(t) ==> t.0 <= 10 - f@ && t.1@.id() == f.id() && t.1@@ == f@,` · ✘ `t.1.id() == old(f).id()` |
| off W1 `t.1@@ == f@,` | ✗ postcondition `h.predicate(t) ==> t.0 <= 10 - f@ && t.1@.id() == f.id() && t.1@@ == f@,` · ✘ `t.1.view() == old(f).view()` |

In the exercise the thread returns the half alone, and it has changed the value.

## Part 4 · `read_total`

Statement: given shared borrows of both halves, return the count, and prove that it is the sum of the
two contributions.

### Worked combination

**W2 · R1 twice:** whoever holds both halves knows both parts, so the invariant gives the exact
value. Nobody can change the stock during that time, because an operation that changes it must
`update` one of the two variables, and that needs its other half. `w2_both_bought` uses this to
answer a question about `x@` and `y@` that compiled code cannot ask directly.

| Experiment | Verifier |
|---|---|
| off W2 `g.0.agree(x);` | ✗ postcondition `r == (x@ == 3 && y@ == 5),` |
| off W2 `g.1.agree(y);` | ✗ postcondition `r == (x@ == 3 && y@ == 5),` |
| probe `assert(v == 10 - x@ - y@);` | ✓ known |

## Traps

- **True in every run is not enough.** `v <= 2` holds at every moment of the real program, but with it
  in place of a limit on each contribution, `inc` fails (R2). An invariant is used from *every* state
  that it allows, also from those that no run reaches.
- **The errors of a wrong `tally` appear elsewhere.** `tally` itself is only a definition. If `inc`
  looks right and still fails, look at `tally` again.
- **One atomic operation, not a load and a store.** `load`, then `store(v + 1)`, loses the other
  thread's add if it comes in between. Verus rejects it (R3).
- **Move only your own authority.** `is_a` says which one that is. With `g.0` in both cases the call
  for thread B fails with "precondition not satisfied", because the ids differ (R1).
- **`g` exists only in the ghost block.** The authorities live inside the atomic. All calls of `agree`
  and `update` go into the block, without a `proof { }` around them.
- **`c.count.fetch_add(1)` does not exist** (E0599): this type offers its writing operations only
  through the macro. `c.count.load()` exists but promises nothing about the value it returns.
- **Verus does not see which thread does the work.** Calling `inc` before the `spawn` and passing only
  the changed half through the closure verifies too. The exercise asks you to do it in the thread.
- **`join` can return `Err`**, and then the half is lost, and nothing can be said about the count. That
  is why the given `count_to_two` returns an `Option`. `spawn_inc` does not join, so it needs none.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an invariant that every thread's step keeps | what the value is, and a limit on each thread's part | R2 |
| test an invariant without atomics | a `proof fn`: assume it before a step, prove it for the values after | R2 |
| know your own part inside the block | `g.0.agree(f);` | R1 |
| choose the authority by an exec `bool` | `if is_x { g.0.… } else { g.1.… }` in the ghost block | R1 |
| change the value and your part in one step | `atomic_with_ghost!(&s.a => fetch_sub(n); ghost g => { g.0.update(&mut mine, x); });` | R3 |
| change a half that you own | `let tracked mut mine = f;` … `Tracked(mine)` | R3 |
| see which part of the invariant fails | `update prev -> next;` before `ghost g`, and `assert(rule(next as int, g.0@, g.1@));` at the end of the block | R3 |
| share a structure with a thread | `s.clone()` before the `spawn`, a `move` closure, `&s` where a `&T` is wanted | R4 |
| hand a half to a thread and get it back | `move \|\| -> (t: Tracked<GhostVar<int>>) ensures t@.id() == …, t@@ == … { … }` | W1 |
| know the exact value | hold both halves, and `agree` with both in one block | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
