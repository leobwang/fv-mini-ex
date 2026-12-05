# M220 · QP states and flush on error: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, loop
isolation, `u32`/`u64`, `Vec` and its view `v@`, `&mut` parameters with `old`/`final`, `spec fn`,
enums and the spec test `x is V`. **Seen before, repeated here** so the sheet stands alone: a
`bool` result specified with `==` (E135), the "every entry pushed so far is right" invariant of a
loop that builds a `Vec` with `push` (M037), and a sequence equation in an `ensures` proved entry by
entry (M217). **New here:** an exec `match` on a pair of enum values that mirrors a spec `match`,
a whole-struct frame `*final(self) == *old(self)`, assigning fields of `&mut self`, `matches!` (exec
code has no `is`), a struct well-formedness predicate kept by every method, `Seq::map_values` with a
struct-building closure, and a loop invariant that equates a built `Vec` with a map of a prefix.

**The model.** InfiniBand (IB) Architecture Vol 1, RC (reliable connected) transport only. A **queue
pair (QP)** is the NIC's (network interface card's) end of one connection: a send queue and a
receive queue. Software talks to the NIC through **verbs**, the standard IB software interface (the
`ibv_*` calls of libibverbs). It hands the NIC a **work request (WR)** with `ibv_post_send`; the NIC
keeps it on the send queue as a WQE (work queue element) until it is done, and then writes a
**completion queue entry (CQE)** to a completion queue (CQ), carrying the WR's `wr_id` (a 64-bit tag
the caller chose) and a status. Completions of one queue come out in post order. A QP moves through
states with `ibv_modify_qp`: **RESET** (just created, or wiped), **INIT**, **RTR** (ready to
receive), **RTS** (ready to send) and **ERR**. The model keeps the forward path RESET → INIT → RTR →
RTS and "any state → RESET" in `allowed`; it leaves out the states SQD (send queue drained) and SQE
(send queue error) and the attribute-only moves INIT → INIT and RTS → RTS. Moving to RESET drops
every queued WR with no completion. Moving to ERR, which IB allows from any state, is `to_error`:
the QP **flushes**, completing every outstanding WR with status `IBV_WC_WR_FLUSH_ERR`, the verbs
status for a WR that was still outstanding when its QP entered the Error state. So software gets
each `wr_id` back exactly once, in post order. The model accepts `post_send` only in RTS; real IB
also accepts a post in ERR (and in SQD and SQE), and completes a post made in ERR at once with the
same flush status, so it too comes back once. `wf` (well-formed) is the frozen fact that ties the
two fields together: only a QP in RTS has outstanding WRs.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M220` checks that.
To try a step of the exercise on its own, copy `solution.rs` or your `problem.rs` somewhere, edit
the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied under `ok == P` (a `bool` result) | some return gives the wrong value for some input. The ✔/✘ marks in the tree are not reliable for one return: find the input yourself (which pair does your `match` send to the wrong arm?) | an arm for every pair that `P` accepts, in `P`'s order (R1) |
| postcondition not satisfied under `!ok ==> *final(self) == *old(self)`, tree `mut_ref_future(old(self)).f == mut_ref_current(old(self)).f ✘` | a path that returns `false` changed field `f` | decide first, return before the first assignment (R2) |
| postcondition not satisfied under `final(self).wf()` | some path leaves the two fields inconsistent: WRs outstanding in a state other than RTS | the assignment that path is missing (R3), or the guard that keeps it out (W1) |
| postcondition not satisfied under a `Seq` equation, tree `… =~= … ✘` | some entry of the two sides is not known to agree, often because no invariant says what the loop built | the loop invariant (R6) |
| invariant not satisfied at end of loop body | one pass does not keep the invariant: for a pointwise one, usually the missing `r.len() == i` | add the length invariant |
| cannot test variant in exec mode | `x is V` in exec code; `is` exists only in spec code | `matches!(x, V)`, `if let V = x`, or a `match` (R3) |
| struct literals are not allowed here; try surrounding the struct literal with parentheses | `== S { .. }` in an `invariant`, `ensures` or `assert` | write `== (S { .. })` (R5) |
| cannot move out of `self.f` which is behind a mutable reference (E0507) | an exec read of an enum field that is not `Copy` | the exercise's `QpState` derives `Copy`, so this appears only on your own types |
| note: recommendation not met | a spec index such as `self.outstanding[k]` not known to be in range, printed beside a real error | harmless: fix the real error |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v@` as `v.view()`; `old(self)` and
`final(self)` of `&mut self` are `mut_ref_current(old(self))` and `mut_ref_future(old(self))`. A
by-value parameter `to` appears as `old(to)`.

---

## Part 1 · `modify`

Statement: with `wf` holding at the start, return `ok == allowed(old state, to)`. On success the
state is `to`, and `outstanding` is empty after a move to RESET and unchanged otherwise. On
failure the whole struct is unchanged. `wf` holds at the end. The `==` rules out "refuse
everything", and the frame rules out a half-done refused move.

### The decision

**R1 · an exec `match (a, b)` on a pair of enum values** changes the **goal list**: with
`ensures ok == may_turn(a, b)`, each arm proves its result for the pairs it catches, which are the
pairs no earlier arm caught. A missing arm sends its pairs to `_ => false`. Exec and spec matches
work alike: in order, first match wins, so copying the spec's arms in the same order gives the same
answer. Reading an enum field out of `&mut self` into the pair copies it, which needs the type to be
`Copy` (`#[derive(Clone, Copy)]`). Placeholders: the guide's `enum Lamp { Off, Dim, Bright }` and
`spec fn may_turn`.

| Experiment | Verifier |
|---|---|
| probe `(Lamp::Dim, _) => false,` | ✗ postcondition `ok == may_turn(a, b),` |
| off R1 `(Lamp::Dim, Lamp::Bright) => true,` | ✗ postcondition `ok == may_turn(a, b),` |

The probe is a wrong arm placed first: it catches Dim → Off, which `may_turn` allows. The missing
arm sends Dim → Bright to `_ => false`. Both fail the same clause; the tree cannot say which pair is
wrong.

### Refusing without a trace

**R2 · `ensures !done ==> *final(self) == *old(self)`** changes the **goal list**: on every path that
returns `false`, the whole struct, every field, is what it was at the start. So decide first and
return before the first assignment. `final(self)` and `old(self)` are references here: whole-struct
equality needs the `*`. Placeholders: the guide's `struct Room { lamp: Lamp, coats: Vec<u32> }`.

| Experiment | Verifier |
|---|---|
| probe `self.lamp = to;` | ✗ postcondition `!done ==> *final(self) == *old(self),` · ✘ `(mut_ref_future(old(self))).lamp == (mut_ref_current(old(self))).lamp` |
| off R2 `if !ok { return false; }` | ✗ postcondition `done == may_turn(old(self).lamp, to),` |

The probe assigns before the early return. Without the step the function always changes the lamp
and returns `true`, which fails the `==` instead.

### Changing fields

**R3 · assigning a field, `self.coats = Vec::new();`** changes the **context**: afterwards
`self.coats@` is empty, and every other field keeps its value. Exec code cannot test a variant with
`is` ("cannot test variant in exec mode"); `matches!(to, Lamp::Off)` returns a `bool` the verifier
knows is `to is Off`, and `if let Lamp::Off = to` or a `match` works too. Placeholders: `Room`,
`to: Lamp`.

| Experiment | Verifier |
|---|---|
| off R3 `self.coats = Vec::new();` | ✗ postcondition `final(self).coats@ == if to is Off { Seq::<u32>::empty() } else { old(self).coats@ },` |
| probe `assert(self.coats@ == old(self).coats@);` | ✗ unknown |
| probe `assert(to is Off \|\| self.coats@ == old(self).coats@);` | ✓ known |

The first probe fails because `to` may be Off, and then coats were emptied. The second, placed after
`self.lamp = to;`, shows that assigning the lamp left coats alone.

### Keeping the struct well-formed

**R4 · `requires old(self).tidy()` and `ensures final(self).tidy()`** put a well-formedness
predicate into the **context** at the start and onto the **goal list** at every return. A change
that does not touch one field still has to keep the predicate, and often it can only because of
what the predicate said before: here a lamp that is not Bright has no coats, so dimming an Off
lamp keeps `tidy`. Placeholders: `Room` with `tidy`: coats hang only while the lamp is Bright.

| Experiment | Verifier |
|---|---|
| off R4 `old(self).tidy(),` | ✗ postcondition `final(self).tidy(),` |

In the exercise `old(self).wf()` is in every `requires` and `final(self).wf()` in every `ensures`.
`modify` keeps it with no extra code: only RESET is allowed from RTS, and from any other state the
old `wf` says that `outstanding` is empty. The same fact means every accepted move ends with
`outstanding` empty, so emptying it on every accepted move (not only on a move to RESET) also
verifies; the `matches!` test just follows the spec's `if to is Reset`.

## Part 2 · `post_send`

Statement: with `wf` at the start, append `wr_id` to `outstanding` and return `true` exactly when
the state is RTS; otherwise return `false` and change nothing. The state never changes, and `wf`
holds at the end.

### Worked combination

**W1 · R2 + R3 + R4:** hang a coat. Only a Bright room takes coats; otherwise nothing changes.
`tidy` is kept because the room is Bright whenever a tag is pushed.

| Experiment | Verifier |
|---|---|
| off W1 `return false;` | ✗ postcondition `final(self).tidy(),` · ✗ postcondition `done == old(self).lamp is Bright,` · ✘ `(mut_ref_future(old(self))).tidy()` |

Without the step every room takes the coat, which breaks `tidy` for a room that is not Bright and
answers `true` where the `==` wants `false`. `post_send` is the same shape, with RTS for Bright.

## Part 3 · `to_error`

Statement: with `wf` at the start, return the flush CQEs `flushed(old outstanding)`: one
`Cqe { wr_id, status: WrFlushErr }` per outstanding WR, in post order. Afterwards the state is ERR
and nothing is outstanding, so `wf` holds.

### The flush as a spec

**R5 · `s.map_values(|t: u32| Receipt { .. })`** puts into the **context**, wherever it is used,
that the result has `s`'s length and that entry `k` is the struct built from `s[k]`. The closure's
parameter needs its type (`|t: u32|`). A struct literal directly after `==` must be in
parentheses, `x == (Receipt { .. })`, or the parser stops with "struct literals are not allowed
here". Placeholders: the guide's `Receipt { tag, kind }` and `returned(s)`, one `Returned` receipt
per tag.

| Experiment | Verifier |
|---|---|
| probe `assert(returned(s).len() == 2);` | ✓ known |
| probe `assert(returned(s)[1] == (Receipt { tag: s[1], kind: Kind::Returned }));` | ✓ known |
| probe `assert(returned(s)[1] == (Receipt { tag: s[1], kind: Kind::Kept }));` | ✗ assertion `assert(returned(s)[1] == (Receipt { tag: s[1], kind: Kind::Kept }));` · ✘ `returned(s).index(1).kind == Kept` |

### Building the result

**R6 · `invariant r@ == returned(s@.subrange(0, i as int))`** changes the **goal list**: "the part
built so far is the map of the part read so far". One push extends both sides by one entry, so the
verifier keeps the invariant by itself, and at `i == s.len()` the prefix is all of `s`, so the
postcondition follows with no extra step. The pointwise form also works: `r.len() == i` together
with `forall|k: int| 0 <= k < i ==> r[k] == (Receipt { .. s[k] .. })`. Placeholders:
`s: &Vec<u32>`, the result `r: Vec<Receipt>`.

| Experiment | Verifier |
|---|---|
| off R6 `r@ == returned(s@.subrange(0, i as int)),` | ✗ postcondition `r@ == returned(s@),` |

**R7 · a loop that assigns nothing in `self`** leaves `self` in the **context** as it was before
the loop, with no invariant about it. Here the lamp is changed before the loop, and the loop only
reads `self.coats`, so `self.coats` is still `old(self).coats` inside it, but the whole struct is
not `*old(self)`. (A loop that does change a `&mut` value forgets everything about it, even its
length, unless the invariant says it.) Placeholders: `Room`, a counter `n: usize`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.coats.len() == old(self).coats.len() && self.coats@ == old(self).coats@);` | ✓ known |
| probe `assert(*self == *old(self));` | ✗ unknown |

### Worked combination

**W2 · R3 + R6 + R7:** close the cloakroom. Hand back one `Returned` receipt per coat, in the order
the coats came, then empty the room and switch the lamp Off. The loop reads `self.coats`, which it
never assigns, so the invariant mentions `self.coats@` directly.

| Experiment | Verifier |
|---|---|
| off W2 `r@ == returned(self.coats@.subrange(0, i as int)),` | ✗ postcondition `r@ == returned(old(self).coats@),` · ✘ `r.view() =~= returned((mut_ref_current(old(self))).coats.view())` |
| off W2 `self.coats = Vec::new();` | ✗ postcondition `final(self).coats.len() == 0,` |

`to_error` is W2 with CQEs for receipts, `WrFlushErr` for `Returned`, and ERR for Off. Write its
invariant yourself from R6's shape.

## Traps

- **A refused move must leave no trace.** Decide with the `match` first and return `false` before
  any assignment (R2). A state assigned too early also breaks `wf` (a QP in RTS with WRs, moved to
  INIT).
- **Copy `allowed`'s arms in its order.** The first arm that matches wins, in exec code as in spec
  code. A wrong arm placed early, or one missing, fails `ok == allowed(..)`, and the tree does not
  say which pair (R1). Check each move by hand: RTS → INIT is refused, ERR → RESET is allowed.
- **RESET drops the outstanding WRs.** Without that assignment a QP in RTS with WRs, moved to
  RESET, breaks both `wf` and the `outstanding` clause. (Under `wf` the other accepted moves start
  with nothing outstanding, so an unconditional `self.outstanding = Vec::new();` also passes.)
- **`is` is spec only.** In exec code test a variant with `matches!(x, QpState::Reset)`, `if let`,
  or a `match` (R3).
- **`modify` cannot move to ERR.** `allowed(_, Err)` is false, so `modify(Err)` must return `false`.
  The move to ERR is `to_error`, because it has completions to hand back.
- **Build the CQEs before emptying `outstanding`.** After `self.outstanding = Vec::new();` the WRs
  are gone; the postcondition talks about `old(self).outstanding`.
- **A struct literal after `==` needs parentheses** in spec code (R5).
- **A pointwise invariant needs `r.len() == i`** as well; the prefix form `r@ == flushed(..)`
  carries the length by itself (R6).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| exec answer equal to a spec `match` on a pair | `match (a, b) { … same arms, same order …, _ => false }` (enum `Copy`) | R1 |
| a refused call changes nothing | decide, then `if !ok { return false; }` before any assignment; spec `*final(self) == *old(self)` | R2 |
| change one field | `self.f = e;` (other fields keep their values) | R3 |
| test a variant in exec code | `matches!(x, E::V)` or `if let E::V = x` (not `x is V`) | R3 |
| keep a struct predicate | `requires old(self).wf()`, `ensures final(self).wf()`; the old one is a fact | R4 |
| a map of a sequence into structs | `s.map_values(\|t: u32\| S { a: t, b: … })` | R5 |
| compare with a struct literal in spec code | `x == (S { .. })` | R5 |
| a built `Vec` equals a map | `invariant r@ == f(s@.subrange(0, i as int))` | R6 |
| read a field of `self` in a loop | nothing, if the loop does not assign `self` | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
