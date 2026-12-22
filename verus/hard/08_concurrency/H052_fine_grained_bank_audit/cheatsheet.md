# H052 · Fine-grained bank: a concurrent audit sees the total: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old`/`final`,
structs, `u32`/`u64`, `spec fn`, `proof fn`, `proof { }` blocks. From E073: a ghost variable is two
tracked halves with the same `id()`, `GhostVarAuth<T>` (the authority) and `GhostVar<T>`. From M086:
`Tracked<T>` and `Ghost<T>` in parameters, results and patterns. From M099: an `RwLock` with a
predicate, and an authority stored in the lock. From M101: `AtomicInvariant::new` and
`open_atomic_invariant!`. From M102: a rule that several threads keep, each knowing only its own part.
**New here:** a fact about data behind *two* locks, an invariant opened only for ghost work, a
reservation that makes a run-time test unnecessary, and a ghost step packed into a proof fn.

**Terms.** Locking is **fine-grained** when each object has its own lock, and **coarse** when one lock
guards everything (M099). The **ledger** is an `AtomicInvariant<K, V, P>`, a ghost **box** that
threads share. It has a fixed **constant** of type `K` and a **content** of type `V`, and the rule
`P::inv(constant, content)` holds whenever no thread is inside the box. A **budget** is a
**reservation**: a ghost number that only its owner can lower, and that the box's rule counts as
part of the shared number. The memory model is sequentially consistent: all threads see one common
order of the lock operations.

**Why a ledger.** `AccountInv::inv` sees one account, so neither lock can promise anything about
`a + b`. The two exec balances have no single moment at which they change together: `transfer` writes
one after the other. What does change in one step is the ghost state, inside one ledger block. Each
lock then promises that its exec number equals its ghost number whenever the lock is free. A thread
that holds both locks therefore finds two numbers that satisfy the ledger's rule.

**Where the halves are.** Changing a ghost variable takes both halves, so the table also says what a
thread must hold to change it:

| Ghost variable | Authority `GhostVarAuth<int>` | Other half `GhostVar<int>` |
|---|---|---|
| balance of `a` | in `a`'s lock (`Account.auth`) | in the ledger (`st.a`) |
| balance of `b` | in `b`'s lock (`Account.auth`) | in the ledger (`st.b`) |
| budget of thread 0 | in the ledger (`st.bud0`) | with thread 0 |
| budget of thread 1 | in the ledger (`st.bud1`) | with thread 1 |

**Operations** used here, with the facts they add. `@` on a `Tracked<X>` gives the `X` inside, and `@`
on a half gives its value, so `v.auth@@` is the stored ghost number.

| Call | Needs | Gives |
|---|---|---|
| `GhostVarAuth::new(x)` (proof) | | a pair of halves `(auth, frag)` with the same new id, both with value `x` |
| `auth.agree(&frag)` (proof) | equal ids | `auth@ == frag@` |
| `auth.update(&mut frag, x)` (proof) | equal ids | both values are `x`, ids unchanged; the old values were equal |
| `l.acquire_write()`, `h.release_write(v)` | release: `l.pred().inv(v)` | acquire: the stored `v` and a handle, with `l.pred().inv(v)` |
| `l.acquire_read()`, `h.borrow()`, `h.release_read()` | | a shared reference to the stored value, with `l.pred().inv(..)` |
| `AtomicInvariant::new(k, st, ns)` (proof) | `P::inv(k, st)` | a box with constant `k` |
| `open_atomic_invariant!(inv => st => { … })` | `P::inv(k, st)` at the end of the block | in the block: the content `st`, with `P::inv(k, st)` |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H052` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| Cannot show invariant holds at end of block (pointing at the whole block) | the changed content does not satisfy the box's rule | change everything that the rule relates in the same block (R3); put `proof { assert(P::inv(k, st)); }` last in the block to see which part fails |
| precondition not satisfied at `AtomicInvariant::new(..)` or `RwLock::new(..)` | the rule or the lock's predicate is not known for what you put in | make constant, predicate value and content fit each other (W1); an `assert` of the same `inv` just above shows the part |
| precondition not satisfied at `h.release_write(v)`, pointing into `rwlock.rs` | the exec number and the authority you put back do not match | write the exec number too (R3); `assert(l.pred().inv(v));` just above, with your lock as `l`, shows the part |
| `trait function (note: expand-errors is currently limited …)` under one of these three errors | the tree does not open `inv` here, so it marks no part with ✘ | the `assert` from that error's row: its own tree marks each part |
| precondition not satisfied at `agree` or `update` | the two halves are not known to have the same id | pick the half that belongs to this authority; the ids come from `wf`, the lock's predicate and the box's rule |
| possible arithmetic underflow/overflow after a block | nothing connects the exec numbers to the box's rule | tie them in the block (R1, R4), and do the arithmetic after it |
| postcondition not satisfied on a clause about the total or the budgets | the same | one `agree` for each half the clause depends on (R2) |
| `The Verus types 'nat' and 'int' can only be used in ghost code` | `who as int` in exec code: the call is not in a proof block | wrap it in `proof { }` |
| `cannot take mutable borrow of ghost-mode place` | `&mut va.auth@`: `@` gives a spec copy | `va.auth.borrow_mut()` |
| E0596 `cannot borrow budget as mutable, as it is not declared as mutable` | `&mut budget`, but `budget` is already a `&mut` | pass `budget` as it is |
| E0596 / E0594 `… as va is not declared as mutable` | the acquired value is bound without `mut` | `let (mut va, ha) = bk.a.acquire_write();` |
| E0505 `cannot move out of ha because it is borrowed` | a reference from `ha.borrow()` is still used after `ha.release_read()` | copy the number out first |
| E0308 ``expected `GhostVar<int>`, found `GhostVar<u64>` ``, and the same for `GhostVarAuth` where the authority goes | `GhostVarAuth::new(a0)` with a `u64` | `GhostVarAuth::new(a0 as int)` |

In the trees, for a `&mut` parameter `mut_ref_current(old(x))` is `old(x)` and
`mut_ref_future(old(x))` is `final(x)`. `x.view()` is `x@`.

---

## Part 1 · `books`

Statement: `books(total, reserve, a, b, bud0, bud1)` is the part of the ledger's rule that you write.
All six are `int`: the two constants, the two balances and the two budgets. It must hold for the
opening numbers (the `requires` of `open_bank`), survive every transfer, and give the other functions
the facts they need.

### Choosing the rule

**R6 · each conjunct of the rule** is **context** for every function that opens the box, and a **goal**
for every block that changes the content. So first collect what the functions need, then check that
every change keeps it, and add what is missing for that. The guide's rule is `twin_ok(x, y)`, for two
copies of one setting. Its two conjuncts have different users. Placeholders: `x`, `y` are the values
of the two ghost variables.

| Experiment | Verifier |
|---|---|
| off R6 `&&& x == y` | ✗ overflow `let d = w.n - v.n;` · ✗ postcondition `d == 0,` · ✗ postcondition `old(a)@ == old(b)@,` · ✗ postcondition `a@ == b@,` · ✗ postcondition `y - x == 0,` · ✗ postcondition `x + y <= 2000,` |
| off R6 `&&& x <= 1000` | ✗ overflow `let d = v.n + v.n;` · ✗ postcondition `d <= 2000,` · ✗ postcondition `old(a)@ <= 1000,` · ✗ postcondition `x + y <= 2000,` |

The errors do not point at the rule. They point at its users: R2 for the first conjunct, R1 for the
second, and R5's lemmas and `r6_uses`. No error appears where the content is *changed*: a
weaker rule is easier to keep. A rule that is too strong fails there instead, or at
`AtomicInvariant::new`.

A thread never knows all the numbers in the rule. Ask for each function which ones it does know, and
let the rule say what it needs about the rest.

## Part 2 · `balances_add_up` and `audit`

Statement: `audit` is given the bank and returns the sum of the two balances, which must equal the
constant `total`. It may run at any moment, also between two transfers. `balances_add_up` is its ghost
step as a lemma: two authorities and the ledger's content in, `xa@ + xb@ == k.total` out.

### Opening the box only to learn something

**R1 · `open_atomic_invariant!(t.inv.borrow() => st => { proof { … } });` without an atomic
operation** changes the **context**. The lock gives the authority, the box gives the other half
`st.p`, and `agree` says that `st.p@` is the exec number `v.n`. What the rule says about `st.p@`
becomes a fact about `v.n`. The fact is still known after the block, since `v.n` is a value you hold
under the lock, and there it can justify exec arithmetic. Placeholders: `t: &Twin`, `v: &Num` with the
exec field `n` and the authority `gv`.

| Experiment | Verifier |
|---|---|
| probe `assert(v.n <= 1000);` | ✗ unknown |
| off R1 `proof { v.gv.borrow().agree(&st.p); }` | ✗ overflow `let d = v.n + v.n;` · ✗ postcondition `d <= 2000,` · ✘ `v.n + v.n < 4294967296` |

The probe sits before the block. Opening the box is not enough by itself: without `agree`, the rule
speaks about `st.p@`, and nothing relates that to `v.n`.

### Two locks at the same time

**R2 · one `agree` per lock, in one block, while both locks are held** changes the **context**. Each
acquire gives only its own lock's predicate, so before the block nothing relates the two numbers.
The box's rule relates `st.p@` and `st.q@`, and the two `agree`s carry that over to `v.n` and `w.n`.
Placeholders: `v`, `w` are the values borrowed from the two locks.

| Experiment | Verifier |
|---|---|
| probe `assert(v.n == w.n);` | ✗ unknown |
| off R2 `v.gv.borrow().agree(&st.p);` | ✗ overflow `let d = w.n - v.n;` · ✗ postcondition `d == 0,` · ✘ `0 <= w.n - v.n` |
| off R2 `w.gv.borrow().agree(&st.q);` | ✗ overflow `let d = w.n - v.n;` · ✗ postcondition `d == 0,` · ✘ `0 <= w.n - v.n` |
| probe `let k = v.n; hx.release_read(); let hx = t.x.acquire_read(); let v = hx.borrow(); assert(k == v.n);` | ✗ assertion `let k = v.n; hx.release_read(); let hx = t.x.acquire_read(); let v = hx.borrow(); assert(k == v.n);` |

The last probe releases the first lock and takes it again. The number read before is out of date by
then. This is why an audit cannot read one account, release it, and then read the other.

## Part 3 · `move_money` and `transfer`

Statement: `transfer` is given the bank, the thread's number `who`, an amount and the thread's budget as
a tracked `&mut`, with `amt <= old(budget)@`. It moves `amt` from `a` to `b` and lowers the budget by
`amt`. It returns nothing and cannot fail. `move_money` is its ghost step as a lemma.

### Changing the box's content

**R3 · two `update`s in one block** change the **context**: both halves of each ghost variable get the
new value. The box's rule is the **goal** at the end of the block, and it relates the two variables, so
both must change there. That is possible only while you hold both locks, since each lock has one of the
authorities. The exec numbers follow after the block. No other thread can see them in between,
because the locks are still held, and `release_write` has the **goal** that number and authority
match. Placeholders: `a`, `b` are the owned `Num`s (bound with `mut`), `v: u32` the new value.

| Experiment | Verifier |
|---|---|
| off R3 `a.gv.borrow_mut().update(&mut st.p, v as int);` | ✗ assertion `assert(TwinPred::inv(t.inv@.constant(), st));` · ✗ precondition `ha.release_write(a);` · ✘ `st.p.view() == st.q.view()` |
| probe `assert(TwinPred::inv(t.ids(), st));` | ✗ assertion `assert(TwinPred::inv(t.ids(), st));` · ✘ `st.p.view() == st.q.view()` |
| off R3 `b.gv.borrow_mut().update(&mut st.q, v as int);` | ✗ assertion `assert(TwinPred::inv(t.inv@.constant(), st));` · ✗ precondition `hb.release_write(b);` · ✘ `st.p.view() == st.q.view()` |
| off R3 `a.n = v;` | ✗ precondition `ha.release_write(a);` |

The probe sits between the two updates, where the rule is false. That is allowed inside the block.

### A reservation

**R4 · `st.claim.update(claim, claim@ - n);`** changes the **context** and pays for a **goal**. The
caller owns one half of `claim`, so nobody else can change it, and `n <= claim@` stays true
however long the caller waits for the lock. The box's rule `claim@ <= n@` turns that into `n <= v.n`,
which is the underflow goal of `v.n - n`. The price: the shared number gets smaller, so the claim must
get smaller in the same block, or the rule fails. An `update` also says that the halves agreed
before it, so a path that updates needs no `agree`. Placeholders: `r: &Room`, `n: u32` seats to take,
`claim: &mut GhostVar<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert(n <= v.n);` | ✗ unknown |
| probe `st.claim.agree(claim); assert(n <= st.n@);` | ✓ known |
| off R4 `st.claim.update(claim, claim@ - n);` | ✗ assertion `assert(RoomPred::inv(r.inv@.constant(), st));` · ✗ overflow `v.n = v.n - n;` · ✘ `st.claim.view() <= st.n.view()` |
| off R4 `v.gv.borrow_mut().update(&mut st.n, v.n - n);` | ✗ overflow `v.n = v.n - n;` · ✗ precondition `h.release_write(v);` · ✘ `0 <= v.n - n` |
| probe `assert(v.n - n >= 0);` | ✓ known |

The first probe sits before the block, the second at its start and the last one after it. The second
shows how to learn from a claim without changing it: the receiver of `agree` is always the authority.
Here that is the box's `st.claim`, not something from the lock, and a shared borrow of the caller's half
is enough. If the half is already a parameter of type `&GhostVar<int>`, pass it as it is.

A `Room` has one reservation. The bank has two, plus a reserve, all inside the same balance, and a
thread knows only its own part. Which authority belongs to the caller's half may depend on a
value: an ordinary `if … { … } else { … }` in the proof fn chooses between them.

### The ghost step as a lemma

**R5 · a `proof fn` with `tracked st: &mut State`** changes the **goal list**: its `requires` has the rule
for `*old(st)`, and the rule for `*final(st)` is a goal in its `ensures`. A failure is reported in the
lemma, with the tree, instead of at the end of an exec block. The caller knows about the changed things
only what the `ensures` say: the new values, the unchanged ids, and whatever it needs about the *old*
values. Placeholders: `k` the box's constant, `a`, `b` the two authorities, `v: int`.

| Experiment | Verifier |
|---|---|
| off R5 `old(a)@ == old(b)@,` | ✗ overflow `let s = a.n + b.n;` · ✗ postcondition `s % 2 == 0,` · ✘ `a.n + b.n < 4294967296` |
| off R5 `a.update(&mut st.p, v);` | ✗ postcondition `TwinPred::inv(k, *final(st)),` · ✗ postcondition `final(a)@ == v,` · ✘ `(mut_ref_future(old(st))).p.view() == (mut_ref_future(old(st))).q.view()` |
| off R5 `b.update(&mut st.q, v);` | ✗ postcondition `TwinPred::inv(k, *final(st)),` · ✗ postcondition `final(b)@ == v,` · ✘ `(mut_ref_future(old(st))).p.view() == (mut_ref_future(old(st))).q.view()` |
| probe `assert(st.p.id() == k.0);` | ✓ known |

| off R5 `a.agree(&st.p);` | ✗ postcondition `a@ == b@,` |
| off R5 `b.agree(&st.q);` | ✗ postcondition `a@ == b@,` |

The first row removes an `ensures` clause. The lemma still verifies, and the errors appear in its caller,
`w2_replace`. The last two rows are about `r5_look`, the read-only form: a lemma that only learns takes
`tracked st: &State` and `tracked a: &GhostVarAuth<int>`, and has no `old` or `final`.

### Worked combination

**W2 · R2 + R3 + R5:** overwrite both copies and return the sum of the old ones. The block is one call:
the content goes in as `&mut st`, the authorities as `a.gv.borrow_mut()`. The sum comes after the
block, whose facts bound it, and before the writes that overwrite the old numbers. A read-only lemma
gets shared borrows instead: `&st` and `a.gv.borrow()`, as in the probe that calls `r5_look`.

| Experiment | Verifier |
|---|---|
| probe `let early = a.n + b.n;` | ✗ overflow `let early = a.n + b.n;` · ✘ `a.n + b.n < 4294967296` |
| probe `r5_look(t.ids(), &st, a.gv.borrow(), b.gv.borrow()); assert(a.n == b.n);` | ✓ known |
| off W2 `r5_set_both(t.ids(), &mut st, a.gv.borrow_mut(), b.gv.borrow_mut(), v as int);` | ✗ overflow `let s = a.n + b.n;` · ✗ precondition `ha.release_write(a);` · ✘ `a.n + b.n < 4294967296` |
| probe `assert(a.n == b.n);` | ✓ known |
| off W2 `b.n = v;` | ✗ precondition `hb.release_write(b);` |

## Part 4 · `open_bank`

Statement: given two opening balances whose sum fits in `u64`, and a split of the first one into a
reserve and two budgets, return the bank and the two threads' halves of the budgets. The constants
`total` and `reserve` are the ones given, and `wf()` holds.

### Worked combination

**W1 · put every half in its place:** one `GhostVarAuth::new` per ghost number. For the locked number, the
authority goes into the lock and the other half into the box. For the reservation, the authority goes into
the box and the other half to the caller. The box's constant and the lock's predicate value name the
variables by `id()`. Both are ghost, so they may be written before or after the halves have moved.

| Experiment | Verifier |
|---|---|
| probe `let ghost k = (fc.id(), fn_.id());` | ✗ precondition `let free = RwLock::new(Num { n, gv: Tracked(xn) }, Ghost(NumInv { id: k.0 }));` · ✗ postcondition `r.1@.id() == r.0.ids().1,` · ✗ precondition `let tracked inv = AtomicInvariant::new(k, st, 7);` |
| probe `let tracked (_, fc) = GhostVarAuth::new(c);` | ✗ postcondition `r.1@.id() == r.0.ids().1,` · ✘ `r.1.id() == r.0.ids().1` |
| probe `assert(RoomPred::inv(k, st));` | ✓ known |

The first probe exchanges the two ids. The second returns the half of another variable, which has the
right value and the wrong id.

## Part 5 · `balance_a`

Statement: given the bank and shared borrows of *both* budget halves, return the balance of `a`, and prove
that it is `reserve + f0@ + f1@`. It is R1 with R4's kind of ghost variable: one half in the ledger meets
its authority from the lock, and two authorities in the ledger meet the caller's halves. Nobody can
make a transfer while you hold both halves, so the result is still right after the lock is released.

## Traps

- **Two correct reads are not a correct audit.** Read `a`, release it, take `b`, read `b`: a transfer that
  runs in between is counted twice. The proof fails at the same place: once `a` is released, its
  authority is gone, and no block can tie the old number to the ledger (R2).
- **One block, not two.** Even with both locks held, one `agree` in each of two blocks proves nothing about
  the sum. The verifier treats the content of the second block as new, so the rule never speaks
  about both numbers at once.
- **A budget is not a balance.** `amt <= old(budget)@` says something about `a` only through `books`, and
  only if no other part of `a` can be negative. `a >= 0` in the rule does not help: `move_money`
  cannot keep it.
- **The overflow bound belongs in the rule.** `u64` balances fit one by one, but that says nothing about
  their sum. `total` is an `int`, so `total <= u64::MAX` must be stated.
- **Verus does not check releases or waiting.** A `transfer` without the two releases verifies, and the
  next call waits forever. Taking a lock that you already hold also verifies. If one of the two
  acquires is a write, the second waits forever: the code after it is never reached, and ghost steps
  there can prove even `false`. If both are reads, the second normally succeeds and nothing false
  follows, but it waits forever if a writer started to wait in between. Check by eye that each lock is
  taken once and released once.
- **Lock order.** `b` before `a` in one function verifies too. If another function takes `a` first, two
  threads can each hold one lock and wait for the other (a deadlock). Keep one order everywhere.
- **`transfer` is not specified as one step.** Its spec compares the budget before and after, so two
  smaller transfers in a row satisfy it. The audit is right in between as well. A spec that says "in
  one step" needs a history (M099).
- **An `assert` is a known fact for the lines after it, even when it fails.** A failing `assert(P::inv(k,
  st));` above `AtomicInvariant::new` can therefore be the only error left: the errors that it hides are
  not fixed, and return when you delete it. Use it to find the part that fails, then repair that
  part. Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a shared rule without an atomic operation | `open_atomic_invariant!(x.inv.borrow() => st => { proof { … } });` | R1 |
| a fact about one locked number | `v.gv.borrow().agree(&st.p);` in the block | R1 |
| a fact about two locked numbers | hold both locks, both `agree`s in one block | R2 |
| change two related numbers | both locks, both `update`s in one block, then the exec writes | R3 |
| subtract without a test | a claim that you own, a rule that covers it, and an `update` of both | R4 |
| a ghost step you can debug alone | `proof fn` with `tracked st: &mut S`, the rule for `*old(st)` and `*final(st)` | R5 |
| call it | `step(k, &mut st, a.gv.borrow_mut(), …)` in `proof { }` in the block | W2 |
| call a lemma that only learns | `look(k, &st, a.gv.borrow(), …)` in `proof { }` in the block | R5, W2 |
| learn from a claim that you own | `st.claim.agree(claim);` in the block, authority first | R4 |
| choose the rule | what each function needs, about the numbers it does not know | R6 |
| make lock, box and token | `GhostVarAuth::new(x)` per number, ids into constant and predicate | W1 |
| see which part of a rule fails | `proof { assert(P::inv(k, st)); }` last in the block | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
