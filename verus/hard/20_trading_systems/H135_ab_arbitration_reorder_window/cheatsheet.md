# H135 · A/B arbitration with a reorder window: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is the function or method that
carries the `// ◀ Rn` step there (`record`, `cell_of`, `claim`, `drive_to`, `fill`, `r6_mention`,
`jump`), and entry **W1** is `w1_catch_up`. Toggle its step, save, and watch the same errors
appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `if`/`else` and early `return`, `u64`,
`Vec` and its view `v@`, `struct` and `enum`, `spec fn`, `proof { }` blocks, `while` loops with
`invariant` and `decreases`, and `&mut` parameters with `old(x)`/`final(x)`. From M242: a
`&mut self` method that keeps a `wf`, `Ghost<Set<int>>` fields, `set_int_range` and `union`, and
the witness moves for an `exists` (`assert(s[i] == x);`, `choose`, `assert forall … implies …
by`). **New here:** writing the struct invariant yourself; a `Ghost<Map<int, u64>>` field; a
ring of `Option` slots indexed by `seq % 8`; a trigger that must be mentioned; loops around a
`&mut self` call; `=~=` for a ghost field's set, in an invariant and before a return;
`difference`.

**The channel model (frozen).** As in M242: feeds A and B carry the same packets, numbered
`seq = 0, 1, 2, …`; each delivers in increasing order and may drop any; the two interleave in
any order, so `on_packet` accepts any `seq`. Both copies of a `seq` carry the same payload: the
frozen `requires old(self).recv@.dom().contains(seq as int) ==> old(self).recv@[seq as int] ==
payload`. M242 declared a gap lost at once. Here the arbiter **waits**: a reorder window of
`W = 8` seqs `[next, next + 8)` is buffered, and a seq is declared lost only when a packet at
`seq ≥ lost seq + 8` arrives, so the window must slide past it (real arbiters often bound the
wait by a timer too; here only the window size bounds it).
Notation in this file: `[a, b)` is `set_int_range(a, b)`, the ints `k` with `a <= k < b`;
`A \ B` is `A.difference(B)` and `A ∪ B` is `A.union(B)`.

| Field | What it is |
|---|---|
| `next: u64` | the front: every `seq < next` is resolved (passed downstream or lost) |
| `slots: Vec<Option<u64>>` | the ring: slot `s % 8` holds the payload of a buffered `s` in the window |
| `out: Vec<(u64, u64)>` | the `(seq, payload)` pairs passed downstream, in order |
| `recv: Ghost<Map<int, u64>>` | spec only: `seq -> payload` for every packet that arrived |
| `lost: Ghost<Set<int>>` | spec only: every seq declared lost |

| Spec name | Meaning |
|---|---|
| `max(a, b)` | the larger of two ints |
| `emitted(out, k)` | some entry of `out` has seq `k` (an `exists` over the index) |
| `safe()` | `out`'s seqs strictly increase, lie below `next` and carry their received payloads; each seq below `next` is in exactly one of `out` and `lost`; `lost` lies below `next` |

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H135` checks that.
To try a SKELETON checkpoint, copy your file to a scratch file, delete or change the step, and run
`tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `final(self).wf()`, ✘ `(mut_ref_future(old(self))).wf()` and a clause below it | at that return one of wf's conjuncts is not known for the new state | supply that fact: a witness (M242), a stronger wf, a loop invariant |
| precondition not satisfied at `self.advance_front();`, ✘ `(mut_ref_current(tmp%)).wf()` or `….next < 4611686018427387904` | the call's `requires` is not known there; in a loop only the invariant is known | an invariant (R4), or a mention that fires a forall (R6) |
| precondition not satisfied at `self.slots[i]` or `self.slots.set(i, …)`, pointing into `std_specs/vec.rs` | the index may be out of bounds | `self.slots.len() == 8` in wf (R2) |
| invariant not satisfied before loop / at end of loop body, on `self.f@ == …` | `==` with a ghost field's view is not compared element by element | write `=~=` (R5) |
| postcondition not satisfied, ✘ `….lost == ….lost.union(…)` printed with `==` | the two sets are equal only element by element, and nothing compared them | `assert(self.f@ =~= …);` before the return (R7) |
| postcondition not satisfied, every line of the tree `✔`, and "NOTE: Verus failed to prove an assertion even though all of its sub-assertions succeeded … the proof is "flaky"" | the solver had every part but did not put them together; a proof that passes can fail after an unrelated edit | state the missing equality: `assert(self.m@ =~= old(self).m@);` where a map or set comes back unchanged (R7, Traps) |
| decreases not satisfied at end of loop | the measure may not shrink, or may go negative | a bound fixed at entry as an invariant (R4) |
| assertion failed on `assert forall … implies … by {` | the block does not prove the conclusion for an arbitrary value | the per-value witness inside (M242) |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave `u64` | test first: `seq < self.next \|\| …`, `if seq > self.next + 7 { seq - 7 }` |
| note: automatically chose triggers for this expression … | information about a `forall`, not an error | nothing; read it to see which term fires the forall (R6) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

How the trees print this problem's terms: `mut_ref_current(old(self))` is `old(self)` and
`mut_ref_future(old(self))` is `final(self)`; `mut_ref_current(tmp%)` is `self` as passed to a
call (`tmp%` is a temporary); `old(seq)` is `seq` as passed. A ghost field `f` prints as `f` in an
equality, `lost.to_iset().contains(k)` is `lost@.contains(k)`, `recv.dom().to_iset().contains(s)`
is `recv@.dom().contains(s)`, `recv.index(s)` is `recv@[s]`, `out.view().index(i).0` is
`out[i].0`, `spec_vec_len(v)` is `v.len()`, and `4611686018427387904` is `2^62`. A `<==>` prints
as `==`; under a failed `<==>` both directions are marked `✘`, so read only which clause failed.

---

## Part 1 · `wf`

Statement: a `spec fn` of yours. `new` must establish it, `on_packet` (and the helpers) must keep
it, and `safe()` must follow from it (on_packet ensures both). `wf = safe()` alone fails: `safe()`
says nothing about the slots, so the Dup test means nothing and the drain cannot tell which seqs
are buffered. The SKELETON names the five roles: safe itself, the ring's length, two bounds on
received seqs, and what each slot of the window holds.

### A map in a ghost field

**R1 · `self.m = Ghost(self.m@.insert(k as int, v));`** changes the **context**: afterwards
`self.m@.dom().contains(k)` and `self.m@[k] == v` are known, and every other key keeps its entry.
`m.dom()` is the set of keys with an entry, `m[k]` reads one (spec code only; exec code cannot
read a ghost field). Placeholders: `struct Scores { plays, best: Ghost<Map<int, u64>> }` and the
method `record(player, pts)`.

| Experiment | Verifier |
|---|---|
| off R1 `self.best = Ghost(self.best@.insert(player as int, pts));` | ✗ postcondition `final(self).best@ == old(self).best@.insert(player as int, pts),` · ✘ `(mut_ref_future(old(self))).best == (mut_ref_current(old(self))).best.insert(old(player), old(pts))` |
| probe `assert(self.best@[player as int] == pts);` | ✓ known |
| probe `assert(self.best@.dom().contains(player as int + 1));` | ✗ unknown |

### A ring indexed by a remainder

**R2 · `%` by a literal** changes the **context** with no lemma: `k % 8` lies in `[0, 8)`, and two
ints less than 8 apart have different remainders. So `(k % 8) as usize` indexes a `Vec` of 8
slots once its length is known (the index is a goal), and a ring of 8 slots holds a window of 8
consecutive keys without collisions. Placeholders: `cell_of(cells, k)` and `r2_distinct(lo, s, t)`
with `lo <= s < t < lo + 8`.

| Experiment | Verifier |
|---|---|
| off R2 `cells.len() == 8,` | ✗ precondition `cells[(k % 8) as usize]` |
| probe `assert(s % 8 != t % 8);` | ✓ known |
| probe `assert(s % 4 != t % 4);` | ✗ unknown |

The second probe fails: a window wider than the modulus collides. In wf, the ring conjunct is a
forall over the seqs `s` of the window, saying what slot `s % 8` holds. Its index has arithmetic,
so Verus picks `recv@.dom().contains(s)` as its trigger (R6 in Part 5).

## Part 2 · `new`

Statement: `next == 0`, `out` empty, `recv` and `lost` empty, and wf and safe hold. The body is one
struct literal with `vec![None; 8]` for the slots (a `Vec` of length 8, every entry `None`;
ANNOTATION_EFFECTS, Vec). Nothing was received, so wf needs no proof text. While wf is
`true // TODO`, new verifies even with `Vec::new()`: it is done only once wf is written.

## Part 3 · `advance_front` (milestone)

Statement: `next` grows by one; the front seq is passed downstream when it was received, and
declared lost otherwise; `recv` is unchanged; wf is kept.

**R3 · a `Vec<Option<u64>>` of slots**: `let c = v[i];` copies the `Option` out (`c == v@[i]`),
`v.set(i, None)` empties the slot, and `match c { Some(x) => …, None => … }` knows in each arm
which variant `c` is. All three change the **context**; the read and the set add the goal
`i < v.len()`. `v[i].is_some()` is `v@[i] is Some` in exec code. Placeholders: a coat check,
`claim(hooks, i)`.

| Experiment | Verifier |
|---|---|
| probe `assert(c is Some);` | ✗ unknown |
| off R3 `hooks.set(i, None);` | ✗ postcondition `final(hooks)@ == old(hooks)@.update(i as int, None),` · ✘ `(mut_ref_future(old(hooks))).view() =~= (mut_ref_current(old(hooks))).view().update(old(i), None)` |

In the exercise the copy is the front's slot `next % 8`, which must be emptied: after `next += 1`
the same slot belongs to `next + 8`, which wf's window conjunct says was not received. The ring
part of wf then needs no text (R2). The partition part of `safe()` does: it is M242's proof with
`emitted` for `contains` (the witness at the last index of the new `out`, and an `assert forall`
that chooses each old entry's index).

## Part 4 · `slide_to` (milestone)

Statement: `next` becomes the target `f`; every seq in `[old next, f)` was passed downstream or,
when it never arrived, declared lost: `lost` gains `[old next, f) \ old recv`.

### A loop around a `&mut self` call

**R4 · a loop around a `&mut self` call** changes the **goal list**: at each call the method's
`requires` are goals, and inside the loop only the invariant is known about `self` (loop
isolation). So the invariant carries the struct predicate and every bound the call needs, and a
`decreases` measure. Placeholders: `struct Odometer { km, cap }` with `wf` = `km <= cap <=
1000000`, the method `tick()` (requires `km < cap`) and the loop `drive_to(t)`.

| Experiment | Verifier |
|---|---|
| off R4 `self.wf(),` | ✗ precondition `self.tick();` · ✗ postcondition `final(self).wf(),` · ✘ `(mut_ref_current(tmp%)).cap <= 1000000` |
| off R4 `t <= self.cap,` | ✗ precondition `self.tick();` · ✘ `(mut_ref_current(tmp%)).km < (mut_ref_current(tmp%)).cap` |

### Set equality with a ghost field

**R5 · `self.f@ =~= …` in a loop invariant** changes the **goal**: the invariant is then proved
by comparing membership, before the loop and after each pass. With `==` instead, an equality that
has a ghost field's view on one side (`self.f@ == …`) is not proved element by element, in an
invariant, an `ensures` or an `assert`: the two sets stay opaque values. (A simple case, such as
re-inserting an element the set already holds, can still go through, but unreliably: Part 6.)
After the loop the
`=~=` invariant is known as `==`. `a.difference(b)` holds what `a` holds and `b` does not, and its
membership is known by default (**context**). Placeholders: `struct Marks { upto, done:
Ghost<Set<int>> }` and the method `fill(n)`.

| Experiment | Verifier |
|---|---|
| off R5 `self.done@ =~= old(self).done@.union(vstd::set_lib::set_int_range(0, i as int)),` | ✗ postcondition `final(self).done@ == old(self).done@.union(vstd::set_lib::set_int_range(0, n as int)),` |
| probe `self.done@ == old(self).done@.union(vstd::set_lib::set_int_range(0, i as int)),` | ✗ invariant on entry `self.done@ == old(self).done@.union(vstd::set_lib::set_int_range(0, i as int)),` |
| probe `assert(vstd::set_lib::set_int_range(0, 3).difference(set![1int]).contains(2));` | ✓ known |

The second probe is a second invariant line: before the loop it compares `done@` with
`done@ ∪ [0, 0)`, equal only element by element.

In the exercise the loop calls `advance_front` while `self.next < f`. The invariants: wf, the
bounds `old next <= next <= f <= 2^62` (the call needs `next < 2^62`), `recv` unchanged, and
`lost` as `old lost ∪ ([old next, next) \ old recv)` with `=~=`. Each pass adds `next` to `lost`
exactly when `next` was not received, which is what the difference says.

## Part 5 · `drain` (milestone)

Statement: `next` moves forward over received seqs only, and stops at one that was not received;
`recv` and `lost` are unchanged; wf is kept.

**R6 · mention a trigger: `assert(m.dom().contains(k));`** changes the **goal**, then the
**context**. A `forall` in the context is used only where its trigger appears. When one side of
its body has arithmetic (`cells[j - lo]`, or the exercise's `slots@[s % 8]`), Verus picks the
other term (`m.dom().contains(j)`) as the trigger, and a fact about the cell alone fires nothing.
Asserting the trigger term at `k` is a goal the first forall proves, and then every forall with
that trigger fires at `k`. Placeholders: `cells: Seq<Option<u64>>` for keys `[lo, lo + 4)`, a map
`m` of keys below 1000, and a key `k` whose cell is `Some`.

| Experiment | Verifier |
|---|---|
| probe `assert(cells[k - lo] is Some);` | ✓ known |
| off R6 `assert(m.dom().contains(k));` | ✗ postcondition `k < 1000,` |

The probe shows the fact is there; it is the forall that does not fire. In the exercise the loop
test is about the slot `next % 8`, and the call needs `next < 2^62`, which wf's range conjunct
gives for a received seq. Mention `self.recv@.dom().contains(self.next as int)` before the call.
The other invariants: wf, `recv` and `lost` unchanged, every seq in `[old next, next)` received,
and a bound fixed at entry, every received seq below `old next + 8`, which keeps `next <= old
next + 8` and the measure `old next + 8 - next` (R4).

## Part 6 · `on_packet`

Statement: as in the GOAL. Dup when `seq < next` or `seq` was received; otherwise slide to
`max(next, seq - 7)`, buffer `seq`, drain. `recv` gains `seq -> payload` in every case.

**R7 · `assert(a =~= b);` before the return** changes the **goal**: it proves `a == b` by
comparing membership, and then `a == b` is known (**context**). An `ensures` `self.f@ == …` (a
ghost field's view, R5) whose two sides are built differently needs it. Placeholders: `Marks` and
`jump(goal)`, which unites `[upto, max(upto, goal))` while the ensures says `[upto, goal)`: the
same set, since both are empty when `goal <= upto`.

| Experiment | Verifier |
|---|---|
| off R7 `assert(self.done@ =~= old(self).done@.union(vstd::set_lib::set_int_range(old(self).upto as int, goal as int)));` | ✗ postcondition `final(self).done@ == old(self).done@.union(vstd::set_lib::set_int_range(old(self).upto as int, goal as int)),` |

### Worked combination

**W1 · R4 + R5 + R7:** mark days up to `max(upto, goal)` by a loop around the call `mark()`. The
invariant carries the bound the call needs (R4) and what `done` is so far, with `=~=` (R5); after
the loop the `ensures` writes the range with `goal`, so one `=~=` assert finishes it (R7).

| Experiment | Verifier |
|---|---|
| off W1 `self.done@ =~= old(self).done@.union(vstd::set_lib::set_int_range(old(self).upto as int, self.upto as int)),` | ✗ assertion `assert(self.done@ =~= old(self).done@.union(vstd::set_lib::set_int_range(old(self).upto as int, goal as int)));` |
| off W1 `assert(self.done@ =~= old(self).done@.union(vstd::set_lib::set_int_range(old(self).upto as int, goal as int)));` | ✗ postcondition `final(self).done@ == old(self).done@.union(vstd::set_lib::set_int_range(old(self).upto as int, goal as int)),` |

The exercise is W1 with `slide_to(f)` for the loop (its own invariant is R5's, in Part 4), `lost`
for `done`, `[old next, f) \ old recv` for `[upto, t)`, and `seq - 7` for `goal`: before
`Action::Accept`, assert that `self.lost@` `=~=` the ensures' `old lost ∪ ([old next, seq - 7) \
old recv)`. Between the slide and the drain, buffer `seq` (R3, R1). The Dup test comes first and
reads only exec fields: `seq < self.next`, then `seq < self.next + 8` and the slot `seq % 8`
(R2, R3).

The Dup branch is R1, then R7 on the map. When `seq` was received already, the insert puts back
the payload it had (the frozen `requires`), so `recv` is unchanged, but the solver has to see that
key by key, with wf's foralls over `recv` around. The proof usually passes without help, and is
flaky: one learner's file verified, then failed on `final(self).wf()` at a Dup return after an
unrelated edit in `drain`, every line of the tree `✔`. Stating the equality makes it stable:
`proof { if old(self).recv@.dom().contains(seq as int) { assert(self.recv@ =~= old(self).recv@); } }`
after the insert.

## Traps

- **`wf = safe()` is not inductive.** It holds in every reachable state, but nothing in it ties the
  slots to `recv`: the Dup test and the drain need the ring conjunct, and freeing a slot needs the
  window bound.
- **The slot alone does not name the seq.** `seq` and `seq + 8` share slot `seq % 8`. Testing only
  `self.slots[(seq % 8) as usize].is_some()` calls a packet beyond the window a Dup: "postcondition
  not satisfied" on `final(self).wf()` and on the Accept clause. Test `seq < self.next + 8` first.
- **The window has 8 seqs, `[next, next + 8)`.** Sliding to `seq - 8` leaves `seq` outside it:
  "precondition not satisfied" at `self.drain();` (wf fails at `seq`).
- **Exec arithmetic can overflow or underflow.** `self.next + 8` is safe only once `seq < self.next`
  is false (then `self.next <= seq < 2^62`); `seq - 7` only under `seq > self.next + 7`. Each
  shortcut is "possible arithmetic underflow/overflow".
- **An unassigned field keeps its old value**, a ghost field too: the Dup branch must still record
  `seq -> payload` in `recv`.
- **"Always Dup" or "declare everything lost" fails the pinned ensures.** next, lost and the
  drained front are pinned, and `safe()` then fixes `out`.
- **Ghost fields cannot be read in exec code.** Branch on `self.next` and the slots; `self.recv@`
  in an `if` is "The Verus types 'nat' and 'int' can only be used in ghost code".
- **`==` with a ghost field's view is not reliably extensional.** In an invariant write `=~=`; before a
  return, `assert(… =~= …);` (R5, R7).
- **Re-inserting a key a ghost map already holds gives a flaky proof.** The Dup branch inserts
  `seq -> payload` even when `seq` was received, with the same payload: the same map, but only key
  by key. `./check` can pass and a later edit elsewhere then shows "postcondition not satisfied" on
  `final(self).wf()` with every tree line `✔` and a note that the proof is "flaky". Add
  `assert(self.recv@ =~= old(self).recv@);` in that case (R7).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| record a key in a ghost map field | `self.m = Ghost(self.m@.insert(k as int, v));` | R1 |
| "k has an entry", "the entry at k" | `self.m@.dom().contains(k)`, `self.m@[k]` | R1 |
| index a ring of 8 slots | `self.slots[(k % 8) as usize]`, with `self.slots.len() == 8` known | R2 |
| copy a slot out, then empty it | `let c = self.slots[i]; self.slots.set(i, None); match c { Some(p) => …, None => … }` | R3 |
| test a slot in exec code | `self.slots[i].is_some()` | R3 |
| loop around a `&mut self` call | `while … invariant self.wf(), <bounds the call needs>, … decreases … { self.step(); }` | R4 |
| a ghost set field in an invariant | `self.f@ =~= old(self).f@.union(vstd::set_lib::set_int_range(a, b).difference(s))` | R5 |
| fire a forall whose trigger is `m.dom().contains(k)` | `assert(m.dom().contains(k));` | R6 |
| finish an ensures `self.f@ == …` | `assert(self.f@ =~= …);` before the return | R7 |
| keep wf stable after re-inserting a key with its old value | `proof { if old(self).m@.dom().contains(k) { assert(self.m@ =~= old(self).m@); } }` | R7 |
| loop, then a differently written ensures | `=~=` invariant in the loop, one `=~=` assert after it | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
