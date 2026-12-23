# H160 · Discrete-event loop: causality, FIFO ties, nothing lost: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and `decreases`,
`Vec` and its view `v@`, `spec fn`, `proof fn`, `proof { }` blocks, structs, `old(v)`/`final(v)` for a
`&mut` parameter, `forall` with `#[trigger]`, `match` on an `Option`. **New here:** choosing the
invariant of a struct, a `forall` over two sequences, a spec fn that peels off the first element and
passes on a counter, multisets as "nothing lost", ghost snapshots, a loop with a budget, and the part
of a `Vec` added since a call began. The queue itself is the subject of the medium problem M284; here
it is given.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H160` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `final(self).wf()` | one part of your `wf()` is not known at the end. The tree marks it `✘` | in `schedule`: the index lies in the queue (R2, R3), or a part about the clock or the counter is missing (R1) |
| postcondition not satisfied, on `final(self).q.wf()` | your `wf()` does not say that the queue is well formed, or the loop invariant does not say `self.wf()` | add the missing one (R1) |
| postcondition not satisfied, on `in_order(final(self).log@)` | your `wf()` says nothing about the order of the log | add it to `wf()` (R1) |
| postcondition not satisfied, on the clause for `final(self).q.now` | at an exit of `run_until`, the clock is not known | a clause for the clock in the loop invariant |
| invariant not satisfied at end of loop body, on `self.wf()` | after the pop and the push, some part of `wf()` is lost | `wf()` must relate the log to the pending events (R2) |
| precondition not satisfied, on a call of a method | the method's `requires` is not known there: `wf()`, a time `>= now`, or room for one more number | the part of `wf()`, or a bound restated in the invariant |
| invariant not satisfied at end of loop body, on an equation between totals | the pass changed both sides, and the verifier does not see that they changed alike | say how each side changed (R5, R6, W1) |
| precondition not satisfied, on `lemma_add_one` | the index is not known to be `<= len` | `lemma_count_le` before the call (R3) |
| possible arithmetic underflow/overflow | the child's time may not fit in `u64` | restate `t_end <= …` in the invariant; the branch gives `e.t <= t_end` |
| note: recommendation not met | a spec term such as `s.insert(i, x)` is used where its index is not known to be valid. Printed only beside a real error | often a hint at the missing fact (R2) |

In the trees `mut_ref_current(old(self))` is `old(self)`, `mut_ref_future(old(self))` is `final(self)`, and
`mut_ref_current(self)` is `self` at this point. `spec_vec_len(v)` is `v.len()`, `v.view().index(k)` is
`v[k]`, and `v@.skip(m)` appears as `v.view().subrange(m, v.view().len())`. `tmp%` is a temporary, and
`datatype is opaque here` under a multiset says only that the tree stops there.

---

## Part 1 · `wf` and `schedule`

Statement: a simulator holds a queue of pending events and a log of handled ones. You choose the
invariant `wf()` that relates the two. The frozen `new`, your `schedule` and your `run_until` must all
verify with it.

| Name | Meaning |
|---|---|
| `Ev { t, seq, kind }` | an event due at tick `t`, with scheduling number `seq` and handler `kind` |
| `key_lt(a, b)` | `a` pops before `b`: a smaller `t`, or the same `t` and a smaller `seq` |
| `in_order(s)` | every event of `s` is `key_lt` every later one |
| `self.q.v` | the pending events. The **last** entry pops first |
| `self.q.next_seq`, `self.q.now` | the next scheduling number; the time of the last popped event |
| `count_gt(s, t)` | how many events of `s` have a time `> t`: the index at which the queue inserts |
| `SEQ_MAX` | `2^63`. All scheduling numbers stay below it |

### Choosing an invariant

**R1 · an invariant `ok()` that you choose for a struct** changes the **goal list** and the **context** of
every method: `old(g).ok()` is known at the start, and `final(g).ok()` is a goal at the end. So `ok()`
needs every fact that some method relies on, and no fact that some method breaks. A method that
fails tells you which kind of mistake you made. Placeholders: `g: &mut Gauge`, which keeps the values
it has `seen` and their `max`; `ok()` says that no value is above `max`.

| Experiment | Verifier |
|---|---|
| off R1 `old(g).ok(),` | ✗ postcondition `final(g).ok(),` |
| off R1 `g.max = x;` | ✗ postcondition `final(g).ok(),` |
| probe `assert(g.ok());` | ✗ unknown |

The probe stands between the two assignments. `ok()` may be false inside a method; only the end counts.

### A fact about two sequences

**R2 · a `forall` over two sequences**, with one `#[trigger]` in each, puts "every `a` below every `b`" in
the **context**. `b.insert(k, y)` moves the entries from `k` on up by one. The verifier finds the old
entry behind each new index by itself, but only when it knows `0 <= k <= b.len()`. Outside that range
the value of `insert` is unknown. Placeholders: `a b: Seq<u32>`, an index `k`, a new entry `y`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|i: int\| 0 <= i < a.len() ==> #[trigger] a[i] < y,` | ✗ postcondition `#[trigger] a[i] < #[trigger] b.insert(k, y)[j],` |
| off R2 `0 <= k <= b.len(),` | ✗ postcondition `#[trigger] a[i] < #[trigger] b.insert(k, y)[j],` |

### A bound on a recursive spec fn

**R3 · a lemma by induction** puts a bound such as `total(s) <= 255 * s.len()` in the **context** of its
caller. The verifier unfolds a recursive spec fn one level and stops, so it does not find the bound
itself. The lemma calls itself on the shorter sequence that the definition uses. Placeholders:
`s: Seq<u8>`, `total(s)` its sum.

| Experiment | Verifier |
|---|---|
| probe `assert(s.len() == 0 ==> total(s) == 0);` | ✓ known |
| off R3 `r3_bound(s.drop_last());` | ✗ postcondition `total(s) <= 255 * s.len(),` |

---

## Part 2 · `run_until`

Statement: handle events in order until none is due by `t_end` (return `true`) or until `budget` events
are handled (return `false`). The log stays in order, the queue stays sorted, the clock shows the time of
the last handled event, and no event is lost.

| Name | Meaning |
|---|---|
| `child(e)` | `Some((delay, kind))` of the event that `e` schedules, or `None` |
| `children(s, seq0)` | the children of the events of `s`, handled from first to last, numbered from `seq0` on |
| `handled(a, b)` | the part of `b`'s log that `a`'s log did not have |
| `together(x, y)` | the events of `x` and `y` as one `Multiset`: how often each occurs, without an order |

### One more element at the end

**R4 · induction for a spec fn that peels off the first element.** The question is what one more element
at the **end** changes. The induction runs on `s.drop_first()`, and two steps change the **context**:
`push` and `drop_first` can be swapped (an `=~=`), and the recursive call. The call must take the
argument that the definition passes on, here `b + s.first()` and not `b`. In the base case the unfolding
stops at `balance(s, b + x)`, so a line has to mention that term. Placeholders: `balance(s, b)`, the
money in an account that opened with `b` after the payments `s`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(s.push(x).drop_first() =~= s);` | ✗ postcondition `balance(s.push(x), b) == balance(s, b) + x,` |
| probe `assert(balance(s, b) == b);` | ✓ known |
| off R4 `assert(balance(s, b + x) == b + x);` | ✗ postcondition `balance(s.push(x), b) == balance(s, b) + x,` |
| off R4 `assert(s.push(x).drop_first() =~= s.drop_first().push(x));` | ✗ postcondition `balance(s.push(x), b) == balance(s, b) + x,` |
| probe `assert(balance(s.drop_first().push(x), b + s.first()) == balance(s, b) + x);` | ✗ unknown |
| off R4 `r4_one_more(s.drop_first(), x, b + s.first());` | ✗ postcondition `balance(s.push(x), b) == balance(s, b) + x,` |

The second probe stands just before the recursive call. It is what the call supplies.

### Counting without an order

**R5 · `s.to_multiset()` with `broadcast use vstd::seq_lib::group_to_multiset_ensures;`** A multiset keeps how
often each value occurs and forgets the order. The group puts into the **context** what `push` and
`insert` do to it: one more `x`, wherever `x` lands. For `insert` the index must be known to be valid.
Placeholders: `s: Seq<u32>`, an index `k`, a value `x`.

| Experiment | Verifier |
|---|---|
| off R5 `0 <= k <= s.len(),` | ✗ postcondition `s.insert(k, x).to_multiset() == s.push(x).to_multiset(),` |
| off R5 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `s.insert(k, x).to_multiset() == s.push(x).to_multiset(),` |
| probe `assert(s.push(x).to_multiset() == s.to_multiset().insert(x));` | ✓ known |

**R6 · an equation between two totals**, `pool(a, b) == pool(c, d)`, is one fact in the **context** about
those two terms. The goal has two other terms, and even an `=~=` between those two fails. Say how a new
total comes from an **old** one: "one more `x`". Then the equation applies. Placeholders: multisets
`a b c d`, a value `x`, and `pool(a, b)`, which is `a.add(b)`.

| Experiment | Verifier |
|---|---|
| probe `assert(pool(a, b.insert(x)) =~= pool(c, d.insert(x)));` | ✗ unknown |
| off R6 `assert(pool(a, b.insert(x)) =~= pool(a, b).insert(x));` | ✗ postcondition `pool(a, b.insert(x)) == pool(c, d.insert(x)),` |

### Before and after a change

**R7 · `let ghost p = v@;`** keeps an old value under a name for later proof steps. After a pop the
**context** has `v@ == p.drop_last()`. The library facts speak of `push`, so say it the other way round:
`p` is `v@` with `e` pushed. Placeholders: `v: &mut Vec<u32>`, the popped value `e`.

| Experiment | Verifier |
|---|---|
| probe `assert(v@ == p.drop_last());` | ✓ known |
| off R7 `assert(p =~= v@.push(e));` | ✗ postcondition `old(v)@.to_multiset() == final(v)@.to_multiset().insert(e),` |

### A loop with a budget

**R8 · `while n < budget` with a `return` inside** has two ways out, and each is its own **goal**. The
`return` in the body proves the `ensures` from the invariant and the branch. After the loop only the
negated guard `n >= budget` is known, so `n == budget` needs `n <= budget` from the invariant.
Placeholders: `v: &Vec<u32>`, a result `(found, position)`.

| Experiment | Verifier |
|---|---|
| off R8 `n <= budget,` | ✗ postcondition `!r.0 ==> r.1 == budget,` · ✘ `r.1 == old(budget)` |
| probe `return (true, n);` | ✗ postcondition `r.0 ==> r.1 < v.len() && v[r.1 as int] == 0,` |

### What a call has added

**R9 · `v@.skip(m)` and `a.is_prefix_of(b)`.** `v@.skip(m)` is `v@` without its first `m` entries: what was
added since the length was `m`. After a push the added part has `x` at its end, and one `=~=` puts that
into the **context**. "The new list starts with all of the old one" needs no step. Placeholders:
`v: &mut Vec<u32>`, a ghost number `m`.

| Experiment | Verifier |
|---|---|
| off R9 `assert(v@.skip(m) =~= old(v)@.skip(m).push(x));` | ✗ postcondition `final(v)@.skip(m).to_multiset() == old(v)@.skip(m).to_multiset().insert(x),` |

### Worked combinations

**W1 · R5 + R7:** a shop sells its last item in stock. The goods in stock and the goods sold, as one
multiset, stay the same. One snapshot, one `=~=` about the pop, and the library group.

| Experiment | Verifier |
|---|---|
| off W1 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `final(shop).stock@.to_multiset().add(final(shop).sold@.to_multiset())` |
| off W1 `assert(p =~= shop.stock@.push(e));` | ✗ postcondition `final(shop).stock@.to_multiset().add(final(shop).sold@.to_multiset())` |

**W2 · R8 + R9:** sell again and again, at most `budget` times, and stop early at an item that costs more
than `cash`. The invariant describes the list of sold goods in three clauses: how much it has grown,
that it still starts with the old list, and what holds for the new part.

| Experiment | Verifier |
|---|---|
| off W2 `n <= budget,` | ✗ postcondition `!r ==> final(shop).sold@.skip(old(shop).sold.len() as int).len() == budget,` |
| off W2 `shop.sold.len() == old(shop).sold.len() + n,` | ✗ postcondition `!r ==> final(shop).sold@.skip(old(shop).sold.len() as int).len() == budget,` |
| off W2 `old(shop).sold@.is_prefix_of(shop.sold@),` | ✗ postcondition `old(shop).sold@.is_prefix_of(final(shop).sold@),` · ✗ postcondition `old(shop).sold@.is_prefix_of(final(shop).sold@),` |
| off W2 `forall\|i: int\| old(shop).sold.len() <= i < shop.sold.len() ==> #[trigger] shop.sold[i] <= cash,` | ✗ postcondition `#[trigger] final(shop).sold[i] <= cash,` · ✗ postcondition `#[trigger] final(shop).sold[i] <= cash,` |

The last two rows show the same clause twice, once for each way out (R8).

The exercise adds three ideas that no entry shows: which facts belong in `wf()`, handled events that
create new ones, so that both sides of the equation grow, and numbers for the new ones.

## Traps

- **An invariant that is too strong fails somewhere else.** `new` checks that `wf()` holds for the empty
  simulator, and `schedule` that it survives any allowed event. "Every pending event is later than
  `now`" is too strong: `schedule` allows `t == now`.
- **The same time is not "later".** A new event may have the time of the last logged one. Only its number
  puts it after the log, so `wf()` must also bound the logged numbers (R1).
- **`s.insert(i, x)` in a contract does not say that `i` is a valid index** (R2). `Vec::insert` checks it in
  the queue's code, but a caller sees only the contract.
- **`pop` and `schedule` both fix `now`, but only for one call.** A loop forgets what its invariant does
  not say, so the invariant needs a clause for the clock: `now` compared with the last logged time.
- **Look before you pop.** An event that is popped and then found to be after `t_end` is lost.
- **`run_until` returns `true` when no event is pending**, also when the budget is not used up. Returning
  `false` there breaks the clause `!done ==> …`.
- **`==` between totals behind a spec fn is not compared element by element** (R6). Use the two multiset
  lemmas, or an `=~=` that names an old total.
- **`broadcast use` in a fn body does not reach its loops.** Repeat it inside the loop body, or keep the
  multiset steps in lemmas, as the milestones do.
- **`children` counts with an `int`, and `Ev.seq` is a `u64`.** Write the number as
  `(s0 + c.len()) as u64`. The bound on `next_seq` makes the cast exact.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the invariant of a struct | `requires old(g).ok()`, `ensures final(g).ok()` | R1 |
| every `a` below every `b` | `forall\|i: int, j: int\| 0 <= i < a.len() && 0 <= j < b.len() ==> #[trigger] a[i] < #[trigger] b[j]` | R2 |
| keep it after `b.insert(k, y)` | know `0 <= k <= b.len()` and `a[i] < y` | R2 |
| a bound on a recursive spec fn | a lemma that calls itself on `s.drop_last()` | R3 |
| one more element at the end, spec fn from the front | `assert(s.push(x).drop_first() =~= s.drop_first().push(x));` and a recursive call with the passed-on argument | R4 |
| multiset facts for `push` and `insert` | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | R5 |
| use an equation between totals | `assert(new_total =~= old_total.insert(x));` | R6 |
| undo a pop in a proof | `let ghost p = v@;` … `assert(p =~= v@.push(e));` | R7 |
| exact count after a budgeted loop | `invariant n <= budget` | R8 |
| what was added since length `m` | `v@.skip(m)`, after a push `assert(v@.skip(m) =~= old_part.push(x));` | R9 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
