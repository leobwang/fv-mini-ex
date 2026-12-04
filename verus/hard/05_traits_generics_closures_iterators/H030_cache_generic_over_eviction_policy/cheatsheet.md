# H030 · Cache safe under any eviction policy: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (**R2** is the
method **Booth::r2_send**, **R6** is **impl Gate for Turnstile**, **R7** is **Marks::r7_mark**, **W2**
is **Booth::w2_retoll**). The entries are numbered in the order this sheet uses them. Toggle its step, save, and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and its
view `v@`, `Option`, `spec fn`; and M061/M062: a trait with `spec fn` members and method contracts,
`impl Trait for S`, a generic client, `old`/`final` of a `&mut self`. **New here:** a struct generic
over a trait (`Cache<P: Policy>`); `Ghost(cap): Ghost<nat>` parameters on trait methods; `&mut`
calls on one field (`self.pol.touch(..)`); abstract spec fns that only a call can establish;
witnesses for `exists` goals; `assert forall … implies … by { choose … }`; early-return search
loops; a running-minimum loop; implementing a trait whose capacity is ghost.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H030` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on a clause about `final(self).pol.recent(i)` (or `final(g).last(..)` in the guide) | the generic code never called the method whose `ensures` gives that abstract fact | the call, through the field, with the right ghost argument (R1, R2) |
| postcondition not satisfied on a `held(..)` / `present(..)` clause, ✘ on the whole `held(…)` | an `exists` goal with no witness term in the context | `assert(s[i] == x);` at the index that works (R4) |
| assertion failed on an `assert forall … implies … by {` line | the block did not prove the right side for an arbitrary value | inside the block, `choose` the witness of the left side and assert the new witness (R5) |
| postcondition not satisfied on `r is None ==> !…` after a search loop | the loop's invariant does not say "nothing before i matches" | that invariant (R3) |
| precondition not satisfied at a call `x.m(.., Ghost(e))`, pointing at the trait's `requires` | the requires is not known with the ghost value `e`: facts proved for another value do not carry over | pass the value the facts are about (R1) |
| postcondition not satisfied, pointing at an `ensures` in the trait, `at the end of the function body` of an impl's fn | that impl's body does not establish the trait's ensures with its own spec fn bodies | fix the body; the impl restates no contract (R6) |
| possible arithmetic underflow/overflow on `c + 1` | a counter may already be at its type's maximum | `if c < u64::MAX { c = c + 1; }` (R7) |
| cannot access spec-mode place in executable context | exec code read a `Ghost` parameter such as `cap` | read the exec field that `wf` ties to it (R6) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees, `mut_ref_current(old(self))` is `old(self)` and `mut_ref_future(old(self))` is
`final(self)`; `old(k)` is the parameter `k`; `%return` is the fn's result; `tmp%` is an argument
already computed.

---

## Part 1 · `get` (and milestone `find_slot`)

Statement: a `Cache<P>` holds pairs `(key, value)` in `slots: Vec<Option<(u64, u64)>>` and a policy
`pol: P`. It is `wf` when it has a slot, no two slots share a key (`keys_unique`), and
`pol.wf(number of slots)`. `get(k)` returns `Some(v)` with `(k, v)` held, or `None` when no slot has
key `k`; it changes no slot and leaves the slot holding `k` `recent`. `P` is unknown: the only facts
about `pol` are the `ensures` of `Policy` calls.

### A ghost argument, and facts only a call can give

**R1 · `x.m(.., Ghost(e))` on a trait method with a `Ghost(lanes): Ghost<nat>` parameter** changes
the **goal**, then the **context**: the call's `requires` are goals with `lanes := e`, and its
`ensures` are known afterwards with `lanes := e`. In a fn generic over `G: Gate`, `ready()` and
`last()` have no body, so `last(1)` can come only from the `ensures` of a call. A call with another
ghost value proves nothing about `n`: afterwards `ready(n)` is lost too. Placeholders: `g: &mut G`,
`n: usize` lanes.

| Experiment | Verifier |
|---|---|
| probe `g.go(1, Ghost(n as nat + 1));` | ✗ precondition `g.go(1, Ghost(n as nat + 1));` · ✗ precondition `g.go(1, Ghost(n as nat));` · ✘ `(mut_ref_current(tmp%)).ready(tmp%)` |
| off R1 `g.go(1, Ghost(n as nat));` | ✗ postcondition `final(g).last(1),` · ✘ `(mut_ref_future(old(g))).last(1)` |

### A call on one field

**R2 · `self.g.go(j, Ghost(..))`, a `&mut` call on one field of a generic struct,** changes the
**context** for that field only: afterwards the verifier knows about `self.g` exactly `go`'s
`ensures`, and knows by itself that the other fields (`self.tolls`) are unchanged. Passing the
tolls' length as the ghost argument keeps `ok()`, which is about that length. Placeholders:
`Booth<G> { tolls: Vec<u32>, g: G }`, `ok()`.

| Experiment | Verifier |
|---|---|
| off R2 `self.g.go(j, Ghost(self.tolls.len() as nat));` | ✗ postcondition `final(self).g.last(j as int),` · ✘ `(mut_ref_future(old(self))).g.last(old(j))` |
| probe `assert(self.tolls@ == old(self).tolls@);` | ✓ known |

### The search loop

**R3 · `for i in 0..n` with an early `return Some(i)`** changes the **goal list**: at the return the
`ensures` must hold for `Some(i)`, from the branch condition; after the loop (the `None` case) only
the invariant is known, at `i = n`. So the invariant says "no index before `i` matches".
Placeholders: `v: &Vec<u32>`, value `x`, `present(s, x)` = some entry of `s` is `x`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|j: int\| 0 <= j < i ==> v[j] != x,` | ✗ postcondition `r is None ==> !present(v@, x),` · ✘ `!(present(old(v).view(), old(x)))` |

### Worked combination

**W1 · R1 + R3:** a generic client finds the lane whose toll is `x`, and when there is one sends a
car down it. The ghost argument is the number of tolls, which `ready()` is about.

| Experiment | Verifier |
|---|---|
| off W1 `g.go(i, Ghost(tolls.len() as nat));` | ✗ postcondition `r matches Some(i) ==> tolls[i as int] == x && final(g).last(i as int),` · ✘ `(mut_ref_future(old(g))).last(i)` |

`get` is W1 on the cache: `find_slot` is the search (its predicate is `key_at`, not `==`), and the
call is `self.pol.touch(i, ..)` (R2), with the number of slots as the ghost cap.

## Part 2 · `put` (and milestone `free_slot`)

Statement: afterwards `(k, v)` is held in a `recent` slot, and the pairs are the old ones with
`(k, v)` in place of `k`'s old pair. Another old pair is lost only when the cache was full without
`k`; it is returned as `evicted`, and it sat in a slot that the policy's `may_evict` allowed (which
only `victim`'s `ensures` can show, for pol as it was at the start).

### A witness for an exists

**R4 · a goal `present(s, x)`**, an `exists` behind a spec fn, changes the **goal list** to "find a
witness": the verifier does not search for an index. After `w.set(j, x)` it knows `w@[j] == x` only
once a line mentions `w@[j]`. `assert(w@[j as int] == x);` supplies that term, and the `exists` is
proved with `i := j`. Placeholders: `w: &mut Vec<u32>`, `j`, `x`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(w@[j as int] == x);` | ✗ postcondition `present(final(w)@, x),` |

### Every old value is still there

**R5 · `assert forall|y| A(y) implies B(y) by { let i = choose|i| P(i, y); … }`** changes the
**context**: inside the block `y` is arbitrary and `A(y)` is known. When `A(y)` is an `exists`
(`present(s, y)`), `choose` names its witness `i`, with `P(i, y)` known. Prove `B(y)` from it, with a
witness for `B` (R4), and afterwards `forall y. A(y) ==> B(y)` is known. Here: after a set at `j`,
every value that was held somewhere other than `j` is still held. Placeholders: `w0`, a ghost
snapshot of `w@` before the set; `gone`, the value overwritten.

| Experiment | Verifier |
|---|---|
| probe `assert(i != j);` | ✓ known |
| probe `assert(present(w@, y));` | ✗ unknown |
| off R5 `assert(w@[i] == y);` | ✗ assertion `implies present(w@, y)` |

`i != j` is known because `y != gone`: a slot holding `y` is not the slot that held `gone`.

### Worked combination

**W2 · R2 + R4 + R5:** set lane `j`'s toll to `x`, send a car down lane `j`, and prove what the tolls
hold now: `x`, and every old toll except the one overwritten. A ghost snapshot before the set, the
set, the call on `self.g`, a witness, and an `assert forall` with `choose`.

| Experiment | Verifier |
|---|---|
| off W2 `self.g.go(j, Ghost(self.tolls.len() as nat));` | ✗ postcondition `final(self).g.last(j as int),` |
| off W2 `assert(self.tolls@[j as int] == x);` | ✗ postcondition `present(final(self).tolls@, x),` |
| off W2 `assert(self.tolls@[i] == y);` | ✗ assertion `implies present(self.tolls@, y)` |

`put` is W2 on the cache, after choosing the slot: `find_slot`, else `free_slot`, else
`self.pol.victim(Ghost(n))`. The other clauses come by themselves: unique keys after the set, "every
final pair is `(k, v)` or old", and the `evicted` clauses (the `exists` with `may_evict` has its
witness in `victim`'s `ensures`).

## Part 3 · `Fifo`'s `touch` and `victim`

Statement: `Fifo { next, n }` evicts slots in turn: `next` is the next victim, `n` the number of
slots. Frozen: `wf(cap)` is `n == cap && next < n`, `may_evict(slot)` is `slot == next`, `recent` is
always true.

### An impl with a ghost capacity

**R6 · `impl Gate for Turnstile`** changes the **goal list**: each fn proves `Gate`'s `ensures`, with
`Turnstile`'s spec fn bodies, which are known inside the impl. The ghost `lanes` cannot be read in
exec code, but `ready()` ties it to a field (`size == lanes`), and exec code reads the field.
`pick` must keep `at < size`: stepping past the last lane wraps to 0. Placeholders:
`Turnstile { at, size }`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.size == lanes);` | ✓ known |
| off R6 `self.at = 0;` | ✗ postcondition `final(self).ready(lanes),` · ✘ `(mut_ref_future(old(self))).ready(old(lanes))` |

The error points at `ready` in the trait's `ensures`, not at the impl.

## Part 4 · `LruStamps`'s `touch` and `victim` (and milestone `argmin`)

Statement: `LruStamps { stamps, clock }`: `stamps[i]` is the clock value at slot `i`'s last touch.
Frozen: `wf(cap)` is `stamps.len() == cap`, and every stamp is `< clock` unless `clock == u64::MAX`;
`may_evict(slot)`: slot's stamp is a smallest; `recent(slot)`: slot's stamp is above every other
stamp, unless `clock == u64::MAX`. Once the clock saturates, both escape clauses hold for any stamps.

### A counter kept above a Vec

**R7 · `marks.set(j, now)` then `now = now + 1` under the bound "every entry `< now`"** changes the
**context**: the new entry is the old `now`, so it is above every other entry, and every entry is
below the new `now`. Without the increment the new entry equals `now` and the strict bound breaks.
`now + 1` may overflow: guard it with `if now < u64::MAX`. At the maximum `now` stays, which is why
both facts carry the escape "or `now == u64::MAX`". Placeholders: `Marks { marks: Vec<u64>, now: u64 }`.

| Experiment | Verifier |
|---|---|
| off R7 `self.marks.set(j, self.now);` | ✗ postcondition `==> final(self).marks[i] < final(self).marks[j as int],` · ✘ `(mut_ref_future(old(self))).marks.view().index(i) < (mut_ref_future(old(self))).marks.view().index(old(j))` |
| probe `self.now = self.now + 1;` | ✗ overflow `self.now = self.now + 1;` · ✘ `(mut_ref_current(self)).now + 1 < 18446744073709551616` |
| off R7 `self.now = self.now + 1;` | ✗ postcondition `==> final(self).marks[i] < final(self).now,` · ✘ `(mut_ref_future(old(self))).marks.view().index(i) < (mut_ref_future(old(self))).now` |

### A running extremum

**R8 · `for i in 1..n` with a best index `m`** needs two invariants (**goal list**): `m < i` keeps
`v[m]` in bounds and gives the first `ensures`; "`v[m]` beats every `v[j]` with `j < i`" is the
second `ensures` with the bound `n` replaced by `i`. Starting at 1 with `m = 0` makes both true at
entry. Placeholders: `v: &Vec<u32>` with `v.len() > 0`; the guide's entry is an argmax.

| Experiment | Verifier |
|---|---|
| off R8 `m < i,` | ✗ precondition `if v[i] > v[m] {` · ✗ postcondition `m < v.len(),` |
| off R8 `forall\|j: int\| 0 <= j < i ==> v[j] <= v[m as int],` | ✗ postcondition `forall\|j: int\| 0 <= j < v.len() ==> v[j] <= v[m as int],` · ✘ `old(v).view().index(j) <= old(v).view().index(m)` |

## Traps

- **Generic code knows nothing about `P`** (R1). `recent(i)` and `may_evict(i)` come only from the
  `ensures` of `touch` and `victim`. Evicting slot 0 yourself verifies nothing about `may_evict`.
- **The ghost cap must be the number of slots**, `Ghost(self.slots.len() as nat)` (R1): `wf` gives
  `pol.wf` at that value only, and a call with another value loses even that.
- **Call `victim` before touching anything.** `put`'s last `ensures` speaks of `old(self).pol`, and
  `victim`'s `ensures` speaks of `pol` as it was just before the call.
- **`held` and `has_key` are `exists`** (R4): after the set, assert the slot you set. `has_key`'s
  `exists` carries `#![trigger s[i]]` in the frozen spec, so any mention of a slot `s[i]` applies a
  known `!has_key(s, k)` to that slot: that is why unique keys after the set come by themselves.
- **Write `(s[i]->0).0`** for the key of slot `i`. `s[i]->0.0` is a parse error, "expected
  identifier or integer" (`0.0` is read as a number).
- **Don't name a helper `has`.** In Verus `!has(..)` is read as the keyword `hasnt`: rustc error
  E0425, "cannot find function `hasnt` in this scope".
- **`cap` is a ghost parameter**: reading it in exec code gives "cannot access spec-mode place in
  executable context" (R6). Read `self.n` or `self.stamps.len()`, which `wf` ties to `cap`.
- **The impl fns restate no contract** (`fn touch(&mut self, slot: usize, Ghost(cap): Ghost<nat>)
  { … }`): an impl fn cannot add `requires`, and the trait's `ensures` are its goals.
- **A snapshot needs `let ghost`**: `let s0 = self.slots@;` in exec code gives "cannot call
  function `vstd::view::View::view` with mode spec".
- **The spec cannot force a real FIFO.** A `victim` that returns `next` without advancing it also
  verifies. Advancing without the wrap breaks `next < n`.
- **Nor a real LRU.** A `touch` that sets the clock straight to `u64::MAX` verifies: at the maximum,
  `wf` and `recent` hold for any stamps. A `touch` that never advances the clock, or that resets the
  stamps, fails `final(self).wf(cap)` (the new stamp is not below the clock) or the `recent` clause.
- **Extra policy calls verify.** `Policy`'s contracts say what holds after each call, not how many
  calls there were: a `put` that also calls `victim` on a hit, before its `touch`, verifies. With
  `Fifo` that moves `next` on without an eviction, so later evictions leave insertion order. The
  abstract interface cannot rule it out; call `victim` only when there is no free slot.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| call a trait method with a ghost capacity | `self.pol.touch(i, Ghost(self.slots.len() as nat));` | R1, R2 |
| a fact about an abstract spec fn (`recent`, `may_evict`) | the call whose `ensures` gives it | R1 |
| the other fields after a call on one field | nothing: they are unchanged by themselves | R2 |
| search with an early return | `for i in 0..n invariant forall\|j: int\| 0 <= j < i ==> !match(j) { if match(i) { return Some(i); } } None` | R3 |
| prove `exists i. s[i] == x` after `set(j, x)` | `assert(s@[j as int] == x);` | R4 |
| "every old value is still there" | `assert forall\|y\| old_has(y) && y != gone implies new_has(y) by { let i = choose\|i: int\| …; assert(w@[i] == y); }` | R5 |
| a snapshot before a mutation | `let ghost s0 = self.slots@;` | R5 |
| use a ghost capacity in an impl | read the field that `wf` ties to it (`self.n`) | R6 |
| advance in turn, staying below `n` | `if x + 1 < n { x = x + 1; } else { x = 0; }` | R6 |
| a counter that cannot overflow | `if c < u64::MAX { c = c + 1; }` | R7 |
| a stamp above every other, below the clock | `s.set(j, c); if c < u64::MAX { c = c + 1; }` | R7 |
| index of a smallest element | `m = 0; for i in 1..n invariant m < i, forall\|j: int\| 0 <= j < i ==> v[m as int] <= v[j]` | R8 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
