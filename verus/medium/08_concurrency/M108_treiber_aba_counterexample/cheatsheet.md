# M108 · ABA: a bad interleaving as a proof: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there (and **Wn**
is **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `requires`/`ensures`, structs and enums, `int` and `nat`, `spec fn`,
`proof fn`, lists of `&&&` and `|||` lines, recursive spec fns with `decreases`, `Seq` (`s[i]`,
`len`, `update`, `drop_first`), and reading a `forall` and an `exists`. No knowledge of threads in
Verus is needed. **New here:** a run of a transition system as a pair of sequences, states written as
`map![..]`/`seq![..]` literals and struct updates, `reveal_with_fuel`, and naming the witness of an
`exists` (the values that make it true). `#[trigger]` in the statement is explained in R5.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M108` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| assertion failed, on an action such as `pop_cas(s4, s5, 1)` | the new state is not what the action makes of the old one, or the action is not possible there | read the `✘` line: it names the field (R2, R6) |
| assertion failed, on `valid_trace`, with ✘ on `step(..)` | some step of the run is not known to be an action; the tree does not say which one | one assert per action (R6); for push_alloc it is required (R4) |
| assertion failed, on `valid_trace`, with ✘ on `init(..)` | the first state is not known to be a start state | fuel for `list` (R3), then the literals of `s0` (R1) |
| postcondition not satisfied, on the `exists` | no run was named (R5), or the named run does not end in a broken state | assert `valid_trace`; if it is there and verifies, look for another run |
| `reached fuel limit for recursion`, in a tree | a recursive spec fn was not unfolded any further | `reveal_with_fuel` with a larger number (R3) |
| `datatype is opaque here`, in a tree | two sequences, sets or maps were compared and are not known to be equal | build the field in the same form as the action does, or add a `=~=` (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed fact split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `t[k]` as `t.index(k)` and `seq![a, b]` as `[a, b].view()`. For an
`x matches V { h } && ..` it writes `let h = ..`, with both cases of the test.

---

## Part 1 · `aba`

Statement: there is a run of two threads on a Treiber stack that starts in an `init` state, takes only
actions of the model, and ends in a state in which `list(mem, head, abs)` is false. `head` is the
address of the top node (0 for an empty stack), `mem` maps addresses to nodes, `free` is the set of
freed addresses, and `loc[i]` says how far thread `i` has got. `abs` holds the values the stack
should hold, top first. It is ghost: it exists only for the proof, and no action reads it to decide
anything. `list(mem, p, s)` says that following `next` from `p` gives the values `s` and then ends at
0. An `init` state holds any correct stack, with both threads idle and nothing freed, so a run may
start with nodes already in place.

Two pieces of notation in the actions. `s.loc[i] matches Local::PopSeen { h } && P` says that thread
`i` is at `PopSeen`, and `P` may use its `h`. `State { loc: e, ..s }` is `s` with only `loc` changed.

### Writing the states

**R1 · literals: `map![k => v, ..]`, `seq![..]` and `m.insert(k, v)`** change the **context**. A
map literal says which keys the map has and what it holds there. After `m.insert(k, v)` the entry at
`k` is `v` and the others are unchanged, so what is known about `b` depends on whether `b` is `k`.
With addresses that are numbers the verifier decides that by itself. Placeholders: `m: Map<nat, int>`
with the keys 1 and 2, and `a b: nat`.

| Experiment | Verifier |
|---|---|
| off R1 `a == 1 && b == 2,` | ✗ postcondition `m.insert(a, 30)[b] == 20` |
| probe `assert(m[1] == 10 && m.dom().contains(2));` | ✓ known |
| probe `assert(!m.dom().contains(3));` | ✓ known |

**R2 · the next state in the same form as the action** changes the **goal**. The action says
`t == Shelf { hand: s.hand.update(i, ..), ..s }`. For a `t` that is built like that, there is nothing
left to prove (first probe). If `t` has a new literal `seq![..]` in that field, the goal is an
equality of two sequences inside two structs. The verifier does not compare those entry by entry by
itself. `assert(t.hand =~= s.hand.update(..));` makes it do so. Placeholders: `s t: Shelf`, with
`hand: Seq<Hand>`; `grab` and `store` are the two actions.

| Experiment | Verifier |
|---|---|
| probe `assert(grab(s, Shelf { hand: s.hand.update(0, Hand::Full { w: 5 }), ..s }, 0, 5));` | ✓ known |
| probe `assert(!store(s, t, 0));` | ✓ known |
| off R2 `assert(t.hand =~= s.hand.update(0, Hand::Full { w: 5 }));` | ✗ postcondition `grab(s, t, 0, 5)` · ✘ `old(t).hand == old(s).hand.update(0, Full { w: 5 })` |

The second probe is about `matches`: worker 0 holds nothing in `s`, so `store` is false for every `t`.

### Checking the states

**R3 · `reveal_with_fuel(f, k);`** changes the **context**: from this line on the recursive spec fn
`f` is unfolded `k` levels instead of one. A sequence with `n` entries needs `n + 1` levels, one for
each entry and one for the empty rest. Placeholders: `total(s)`, the sum of a sequence.

| Experiment | Verifier |
|---|---|
| probe `assert(total(seq![5, 3]) == 5 + total(seq![5, 3].drop_first()));` | ✓ known |
| probe `reveal_with_fuel(total, 2); assert(total(seq![5, 3]) == 8);` | ✗ unknown |
| off R3 `reveal_with_fuel(total, 3);` | ✗ postcondition `total(seq![5, 3]) == 8` |

**R4 · naming the value that an `exists` hides** changes the **context**. `work(s, t, 1)` contains
`exists|w| grab(s, t, 1, w)`. The verifier does not search for `w`, even when `t` shows it plainly
(first probe). `assert(grab(s, t, 1, 5));` names it, and then the `exists` is known. Placeholders:
`w`, the weight that a worker picks up.

| Experiment | Verifier |
|---|---|
| probe `assert(t.hand[1] == Hand::Full { w: 5 });` | ✓ known |
| probe `assert(grab(s, t, 1, 6));` | ✗ unknown |
| off R4 `assert(grab(s, t, 1, 5));` | ✗ postcondition `work(s, t, 1)` |

**R5 · a run as the witness** meets a **goal** of the form "there is a run that ends like this". It is
an `exists` over two sequences: the states, and who acts. The two values that make it true are its
witness. `assert(day(seq![s0, s1, s2], seq![0, 0]));` names both. The mark `#[trigger]` on `day(h, by)`
is why this is enough: once a term of the marked shape appears, the verifier tries its arguments as
the witness (see "Quantifiers and triggers" in `ANNOTATION_EFFECTS.md`). The verifier then checks the `forall` over the steps one step at a time, since it knows
the lengths, and reads the end of the run off the last state. A step that hides a value (R4) needs its
own assert before this line. Placeholders: `day(h, by)`, a run `h` in which `by[n]` acts between
`h[n]` and `h[n + 1]`.

| Experiment | Verifier |
|---|---|
| off R5 `assert(grab(s0, s1, 0, 5));` | ✗ assertion `assert(day(seq![s0, s1, s2], seq![0, 0]));` · ✘ `work([s0, s1, s2].view().index(n), [s0, s1, s2].view().index(n + 1), [0, 0].view().index(n))` |
| probe `assert(day(seq![s0, s1], seq![0]));` | ✓ known |
| probe `assert(day(seq![s0, s1, s2], seq![0, 1]));` | ✗ unknown |
| off R5 `assert(day(seq![s0, s1, s2], seq![0, 0]));` | ✗ postcondition `day(h, by) && h.last().boxes[1] == 5` |

In the second-to-last row the states are right, but worker 1 is said to do what worker 0 did.

**R6 · one assert per action** changes the **goal list**: many small goals instead of one large one.
The run in the guide has a mistake in its last state. The assert on the whole run fails without
saying where. An assert on `work` names the step, but its tree follows only the last case of the `|||`
list, whichever action you meant. An assert on the action itself names the step, the action and the
field. Placeholders: `s2` and `s3`, where worker 0 holds 5 and 7 is stored.

| Experiment | Verifier |
|---|---|
| probe `assert(day(seq![s0, s1, s2, s3], seq![0, 1, 0]));` | ✗ assertion `assert(day(seq![s0, s1, s2, s3], seq![0, 1, 0]));` · ✘ `work([s0, s1, s2, s3].view().index(n), [s0, s1, s2, s3].view().index(n + 1), [0, 1, 0].view().index(n))` |
| probe `assert(work(s2, s3, 0));` | ✗ assertion `assert(work(s2, s3, 0));` · ✘ `store(s2, s3, 0)` |
| probe `assert(store(s2, s3, 0));` | ✗ assertion `assert(store(s2, s3, 0));` · ✘ `s3.boxes == s2.boxes.insert(1, w)` |

### Worked combination

**W1 · R2 + R3 + R4 + R5:** a lost payment. Two clerks share a cash register that shows one number. A
clerk looks at the number, and later writes that number plus the payment. Both look at 0. Then clerk
0 writes 0 + 5, and clerk 1 writes 0 + 3 over it. The register shows 3, and 8 was paid. The proof is
the five states of this run, the values 5 and 3 that `act` hides, fuel for the sum, and the run as
witness.

| Experiment | Verifier |
|---|---|
| probe `assert(look(s1, s2, 1));` | ✓ known |
| off W1 `assert(enter(s2, s3, 0, 5));` | ✗ assertion `assert(shift(seq![s0, s1, s2, s3, s4], seq![0, 1, 0, 1]));` |
| off W1 `assert(enter(s3, s4, 1, 3));` | ✗ assertion `assert(shift(seq![s0, s1, s2, s3, s4], seq![0, 1, 0, 1]));` |
| probe `assert(s4.shown != total(s4.paid));` | ✗ unknown |
| off W1 `reveal_with_fuel(total, 3);` | ✗ postcondition `h.last().shown != total(h.last().paid)` |
| off W1 `assert(shift(seq![s0, s1, s2, s3, s4], seq![0, 1, 0, 1]));` | ✗ postcondition `h.last().shown != total(h.last().paid)` |

The exercise is the same kind of proof. There, too, one thread acts on something it read before the
other thread's work. The difference is that a CAS checks the value before it writes, and is fooled.

## Traps

- **A valid run is not yet a bad one.** Say thread 0 already holds `h` and `n`. If thread 1 then only
  pops A and pushes the same address again, B is still below it, and thread 0's old `n` is right by
  luck. The run must also change what is below A. (There is a shorter bad run in which thread 0 holds
  only `h` at first, and reads `n` after address A was allocated again but before it was linked. It is
  a correct answer too.)
- **Every address in the run must be allowed.** `push_alloc` takes an address that is in `free` or was
  never used. With one that was never used, thread 0's CAS fails, as it should: reuse is what breaks
  the stack.
- **`push_alloc` is the one action that `step` hides behind an `exists`** (R4). Without its assert the
  whole run is rejected, although every state in it is right.
- **`assert(step(..))` has a misleading tree.** It shows `pop_cas`, the last case, whatever you meant
  (R6). Assert the action itself.
- **A pop reads the memory of a node that may already be free.** The model allows this and returns the
  old content, as a stack with its own free list would. With a general `free` this read is a bug of
  its own.
- **`push_link` changes only `next`.** The node's `val` stays what `push_alloc` wrote.
- **One bad run is enough to refute the design,** even if no test ever hits that schedule. One usual
  repair is a counter stored next to `head`, which every CAS compares and increases. The other is not
  to reuse an address while a thread may still hold it. With hazard pointers, each thread publishes the
  addresses it is using, and those are not freed. With epochs, an address is freed only after every
  operation that was running when its node was taken off has ended.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a memory with two nodes | `map![1 => Node { val: 10, next: 2 }, 2 => Node { val: 20, next: 0 }]` | R1 |
| the empty set of addresses | `Set::empty()` | R1 |
| the next state | `State { loc: s0.loc.update(i, ..), ..s0 }`, in the form the action uses | R2 |
| two sequences are equal entry by entry | `assert(a =~= b);` | R2 |
| unfold a recursive spec fn on `n` entries | `reveal_with_fuel(f, n + 1);` with a number for `n + 1` | R3 |
| a value that an `exists` hides | assert the body at that value | R4 |
| "there is a run that .." | assert the run predicate on two `seq![..]` literals | R5 |
| find the wrong state | one assert per action, naming the action | R6 |
| a race as a theorem | states of the bad run, hidden values, fuel, the run | W1 |
