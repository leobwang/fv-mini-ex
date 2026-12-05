# M227 · Header-only version check tears: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. R3 and R4 have no step, only probes: the solver
handles a `seq!` literal and an `Option` on its own, so there is nothing to toggle. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn`, `requires`/`ensures`, structs and enums, the
spec test `x is V`, `Seq` and its indexing. **Seen before, repeated here** so the sheet stands
alone: a witness assert, which proves an `exists` by stating the fact for one value (M224 R4).
**New here:** a spec-level state machine read as a list of allowed steps, an `exists` over a
whole behavior (two bound variables, a sequence of states and a sequence of steps), the trigger
that the witness assert must mention, struct update syntax `S { f: e, ..s }` in spec code, a
literal `seq![…]` of struct values, and `Option` fields read with `is Some` and `->0`.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected) transport only. An
**RDMA READ** lets one machine copy bytes out of another machine's memory without that machine's
CPU taking part: the remote **NIC** (network interface card) reads the memory by DMA (direct
memory access) and sends the bytes back. Memory moves in **cache lines** of 64 bytes, and a line
is the only unit read atomically: a READ that spans two lines reads them one at a time, in an
order IB does not fix, and a local writer on the remote machine may change memory between them.
The object here has two lines. Line 0 is the **header** `hdr`: a lock bit, the version number
`ver` and one data word `a`. Line 1 holds one data word `b`. Version `v`'s contents are
`hist_a(v)` and `hist_b(v)` (frozen; `hist_b(v) = v`, so two versions never have the same `b`).
The writer updates the object under the header's lock: **Lock** sets the bit, **WriteB** writes
the next version's `b` into line 1, and **Commit**, once line 1 holds that `b`, writes the whole
header at once: unlocked, `ver + 1`, and the next version's `a`. The header is one line, so the
`a` the READ gets always matches the `ver` it gets: only `b` can tear. The reader's check is
*header-only*: it reads both lines with one READ and accepts when the header it got was unlocked,
trusting that header's version for the whole object. This is the check a reader would do if
versions were kept only in the header; FaRM's answer, a version in every line, is H125.

**The state machine.** A state `st: ObjState` is the object (`hdr`, `b`) plus what the READ has
got so far (`got_hdr`, `got_b`: `None` until that line is read). `init` says what the first state
is. Each step is a spec fn `lock(st, st2)`, `write_b(st, st2)`, … that is true when `st2` may
follow `st` by that step: a guard on `st`, and `st2` given as `st` with some fields replaced.
`next_step(st, st2, step)` picks the step's spec fn. A **behavior** is a sequence of states `bh`
with `bh[0]` an initial state and `steps[k]` a step from `bh[k]` to `bh[k + 1]` (`is_behavior`).
Proving that something *can* happen means exhibiting one behavior: it is an `exists`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M227` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied under the `exists`, tree `(exists \|bh, steps\| …)` with no ✔/✘ under it | no known fact names a witness, or the facts you asserted do not mention the trigger `is_behavior(bh, steps)` | one assert of the whole body at your `(bh, steps)` (R1) |
| assertion failed on that assert, tree `!(consistent(bh.last())) ✘` | your behavior is legal and accepted, but the reader got a matching pair: line 1 and the header from the same version | make the `b` the READ gets come from another version than the header it gets (line 1 before Lock and the header after Commit, or the header before Lock and line 1 after WriteB) |
| assertion failed, tree `accepted(bh.last()) ✘` with `!bh.last().got_hdr.0.lock ✘` | the READ got the header while it was locked, so the reader rejects | read the header before Lock or after Commit |
| assertion failed, tree `is_behavior(bh, steps) ✘` with `next_step(bh.index(k), bh.index(k + 1), steps.index(k)) ✘` | some state does not follow from the one before by its step. `k` is not named, and the ✔/✘ marks under it mix all steps | find `k` with one assert per step, `assert(next_step(bh[2], bh[3], steps[2]));` (W1's probe) |
| assertion failed, tree `steps.len() == bh.len() - 1 ✘` | one step too many or too few | `n` states need `n - 1` steps |
| note: automatically chose triggers for this expression … | information about a quantifier, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees Verus writes `s[k]` as `s.index(k)`, `o->0` as `o.0`, and `nat` arithmetic such as
`ver + 1` passed to a `nat` parameter as `clip(nat, ver + 1)`. A struct update `S { f: e, ..s }`
is printed with every field spelled out.

---

## Part 1 · `header_check_tears`

Statement: some behavior of the frozen state machine ends in a state the reader accepts (both
lines read, the header unlocked) whose two data words are not those of the version it got. The
spec cannot be met by a trivial witness: `is_behavior` makes every state follow from the one
before, and `hist_b` is injective, so "not consistent" really means a torn READ.

### Proving an `exists`

**R1 · a witness assert for an `exists`** changes the **context**. The solver never searches for
a value that makes `exists|n| P(n)` true; it proves the `exists` only from a known fact about a
particular value, and only when that fact contains the exists' **trigger**, the term Verus picked
to match on. For `exists|n: nat| 3 < n && even(n)` the trigger is `even(n)`, so `assert(even(6));`
proves it, while `assert(3 < 6);` mentions no `even(..)` and proves nothing about it. In the
exercise the trigger is `is_behavior(bh, steps)`. Placeholders: `even(n) = n % 2 == 0`.

| Experiment | Verifier |
|---|---|
| off R1 `assert(even(6));` | ✗ postcondition `exists\|n: nat\| 3 < n && even(n),` |
| probe `assert(even(3));` | ✗ unknown |

The probe is a wrong witness: `even(3)` is false, so the assert itself fails.

### Building the states

**R2 · struct update syntax `Lift { floor: e, ..l }`** changes the **context**: the value has
`floor == e`, and every field it does not name equal to `l`'s. A step written as
`l2 == Lift { floor: l.floor + 1, ..l }` is therefore met by exactly that literal, and the witness
for "a next state exists" is the step's own right-hand side. Spelling every field out works too,
but one wrong field fails the step. Placeholders: `Lift { floor: nat, open: bool, call:
Option<nat> }`, the step `up(l, l2)` (door shut, one floor up).

| Experiment | Verifier |
|---|---|
| off R2 `assert(up(l, Lift { floor: l.floor + 1, ..l }));` | ✗ postcondition `exists\|l2: Lift\| up(l, l2),` |
| probe `assert(Lift { floor: l.floor + 1, ..l }.call == l.call);` | ✓ known |
| probe `assert(up(l, Lift { floor: l.floor + 1, open: l.open, call: None }));` | ✗ assertion `assert(up(l, Lift { floor: l.floor + 1, open: l.open, call: None }));` · ✘ `None == l.call` |

The last probe spells the fields out and gets `call` wrong: the tree names the one field.

**R3 · a literal `seq![x, y, z]`** changes the **context**: its length, its entry at each literal
index and its `last()` are known, and a `forall` over its indices is proved by trying each index
in turn, with no help (so R3 has no step to toggle, only probes). That is why the solver checks every step of a literal behavior by itself.
An index past the end is an unknown value. Placeholders: `s = seq![4nat, 7, 9]`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.len() == 3 && s[1] == 7 && s.last() == 9);` | ✓ known |
| probe `assert(forall\|k: int\| 0 <= k < 3 ==> s[k] > 3);` | ✓ known |
| probe `assert(s[3] == 0);` | ✗ unknown |

**R4 · an `Option` in spec code: `o is Some`, `o->0`** changes the **context** for a value known
to be `Some`: `Some(5)->0 == 5`, with no help (R4 has no step, only probes). The payload of a `None` is an unknown value, neither 0 nor
anything else. In the exercise `got_hdr->0` and `got_b->0` mean something only once the READ has
got that line, which is why `accepted` asks for `is Some` first. Placeholders:
`a = Some(5)`, `b = None` (both `Option<nat>`).

| Experiment | Verifier |
|---|---|
| probe `assert(a is Some && a->0 == 5 && b is None);` | ✓ known |
| probe `assert(b->0 == 0);` | ✗ unknown |
| probe `assert(b->0 != 0);` | ✗ unknown |

### Worked combination

**W1 · R1 + R2 + R3 + R4:** a lift trip that ends at floor 2 with the door open and the button
pressed: Press(2), Up, Up, Open. Name each state, built from the one before with struct update;
collect states and moves in `seq!` literals; assert the exists body at them, which mentions the
trigger `is_trip(ls, ms)`. When the assert fails, the tree does not say which move is wrong:
assert one move at a time.

| Experiment | Verifier |
|---|---|
| off W1 `assert(is_trip(ls, ms) && ls.last().floor == 2 && ls.last().open && ls.last().call is Some);` | ✗ postcondition `is_trip(ls, ms) && ls.last().floor == 2 && ls.last().open && ls.last().call is Some,` |
| probe `assert(lift_next(ls[2], ls[3], ms[2]));` | ✓ known |
| probe `assert(lift_next(ls[3], ls[4], Move::Up));` | ✗ assertion `assert(lift_next(ls[3], ls[4], Move::Up));` · ✘ `ls.index(4).floor == clip(nat, ls.index(3).floor + 1)` |

The exercise is W1 with the object's five steps in place of the lift's four moves, and with an
end state the reader accepts but that is not consistent.

## Traps

- **Asserting only the end conditions proves nothing.** `assert(accepted(bh.last()))` and
  `assert(!consistent(bh.last()))` both pass on a good witness, but neither mentions the trigger
  `is_behavior(bh, steps)`, so the `exists` stays unproved (R1). Assert the whole body at once.
- **The header must be read while unlocked.** Reading it between Lock and Commit makes the reader
  reject: `accepted` fails, not `consistent`.
- **A tear is a `b` from another version than the header's, not a particular read order.**
  Reading line 1 between WriteB and Commit and the header after Commit is not a tear: the reader
  gets the new `b` and the new header, a matching pair (`!(consistent(bh.last())) ✘`). Reading
  line 1 at the same moment with the header read before Lock is a tear (ReadHdr, Lock, WriteB,
  ReadB, Commit verifies too). For each read, ask which version that line held at that moment.
- **Commit needs WriteB first.** Its guard asks that line 1 already hold `hist_b(ver + 1)`;
  skipping WriteB fails the step, so the tear cannot come from a sloppy writer.
- **The tree's `k` is symbolic.** A failing step shows ✘ under `next_step(bh.index(k), …)` with
  marks for every arm of the `match`; assert `next_step(bh[k], bh[k + 1], steps[k])` for one
  literal `k` at a time to find it (W1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists\|x\| P(x)` | `assert(P(c));` for one value `c`, mentioning the trigger | R1 |
| which term is the trigger | usually the spec fn call on all bound variables, here `is_behavior(bh, steps)` | R1 |
| the next state of a step | `let s2 = S { f: e, ..s1 };` (nested: `S { g: G { h: e, ..s1.g }, ..s1 }`) | R2 |
| a behavior to exhibit | `let bh = seq![s0, s1, …]; let steps = seq![Step::A, …];` | R3 |
| read a field that is an `Option` | `o is Some && o->0 == v` | R4 |
| find the wrong step | `assert(next_step(bh[2], bh[3], steps[2]));`, one `k` at a time | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
