# H023 · Editor with an undo log: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is the guide item marked **Rn** there:
the spec fn `wf` of `Lift` for R2, function **rn_…** for the others (R2 also uses `r2_up`). Toggle
its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, structs and enums, `Vec` and `v@`, `Seq`,
`spec fn`, `proof fn`, `proof { }` blocks, `&mut self` with `old(self)`/`final(self)`, `forall`;
`impl View` and `self@` (E088); Rust modules (`mod m { pub … }`, private fields). **New here:** a
`Ghost<T>` field that records history, a well-formedness spec fn (`well_formed`) over the whole
history, how a `forall`'s trigger decides where it is used, `=~=` for an equality inside a spec fn,
`match` on `Vec::pop` and on an enum with fields.

Words used below. A **version** is one state of the text, a `Seq<u8>`. The **history** is the
undo stack of versions: the `Seq` of versions that `undo` can still go back to, oldest first, with
the current text last. Each edit pushes the new version and `undo` drops the newest one, so it is
not a record of every version ever seen. The **log** holds one `Edit` per step; an `Edit` stores
the **inverse** of its step, the information that turns the newer version back into the older one.
**Style W** means the invariant is a plain spec fn that every method requires (`old(self)…`) and
ensures (`final(self)…`), with no `#[verifier::type_invariant]`. That is what lets methods call
`self.text.push(…)` and `self.log.pop()` on fields: under a type invariant Verus rejects a call that
takes `&mut` of a field unless the callee is marked `no_unwind`, and `Vec::push`/`pop` are not.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H023` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under `final(self).well_formed()`) | after the method, the invariant is not known; the ✘ marks the conjunct | for a ✘ on the history-length conjunct: a missing ghost update (R1). For a ✘ on the undo conjunct: a missing `=~=` (R4) |
| postcondition not satisfied (in a `proof fn`) | the lemma's body does not give that `ensures` clause | an `assert` that fires the right `forall` (R3) |
| precondition not satisfied (at a call to your own fn) | the callee's `requires` is not known at the call; the ✘ marks the part | a lemma call or `assert` before the call (R3, R6) |
| assertion failed | the asserted fact is not known there | the step that would supply it; or the fact is false (a byte read after it was overwritten) |
| unexpected ghost block attribute None | `seq![…]` written inside `Ghost(…)` in exec code | build the Seq with `Seq::empty().push(…)` |
| cannot call function `vstd::seq::Seq::len` with mode spec | exec code used the ghost history (`self.hist@.len()`) | compute from exec state (the log's `pop`, the text's `len()`), or move the line into `proof { }` |
| note: automatically chose triggers for this expression … low confidence | information about a `forall` without `#[trigger]`, not an error; for the exercise's foralls Verus printed nothing unless run with `--triggers` | mark the term you want with `#[trigger]` (R3) |

In the trees Verus writes `final(self)` as `mut_ref_future(old(self))` and the current value of a
`&mut` argument as `mut_ref_current(…)`. A `Ghost` field's `@` disappears: `self.hist@[k]` is
`self.hist.index(k)`. `e as nat` is `clip(nat, e)`, and a failed `==` between sequences shows as
`=~=` followed by "datatype is opaque here".

The ✔/✘ tree is reliable for the ✘ it marks, not for every ✔ beside it. On the untouched stub the
tree under `new`'s `d.well_formed()` marks `d.history() =~= empty().push(empty()) ✔`, while that
same clause is reported as its own "postcondition not satisfied" just above. When a ✔ and an error
disagree, trust the error.

---

## Part 1 · `well_formed`

Statement: write the invariant of `Doc` (stub: `false`). `new` must establish it, every method
requires it and gives it back, and it must be strong enough that `undo` can rebuild the previous
version from the log alone.

### The ghost history

**R1 · a `Ghost<T>` field** changes the **context** only when you assign it: `self.g = Ghost(e)`
makes `self.g@ == e` known, and until then `self.g@` keeps its old value. `e` is spec code: it may
use `@`, `old(self)` and `int`, and none of it is compiled. Exec code can neither read it nor
branch on it, so the exec state alone must carry everything a method computes. Placeholders: a
`Lift` with `floor: u8` and the ghost record `stops: Ghost<Seq<u8>>`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.stops@ == old(self).stops@);` | ✓ known |
| off R1 `self.stops = Ghost(self.stops@.push(f));` | ✗ postcondition `final(self).stops@ == old(self).stops@.push(f)` · ✘ `(mut_ref_future(old(self))).stops == (mut_ref_current(old(self))).stops.push(old(f))` |

In the exercise the history holds versions, so it is a `Ghost<Seq<Seq<u8>>>`: `self.hist@[k]` is
version `k`, and `self.hist@.last()` the newest.

### An invariant over the whole history

**R2 · a well-formedness spec fn `wf`**, required as `old(self).wf()` and ensured as
`final(self).wf()`, changes the **goal list** of every method: give `wf` back at the end. Its
conjuncts tie the ghost record to the exec fields. A `forall` over the record (`climbs`: every two
neighbouring stops are adjacent floors) survives a `push` for the old entries without help, since
`h.push(v)[k] == h[k]` for the old indices is known. The one new pair needs a fact that links the
record to the exec state: "the last stop is the floor". Placeholders: `Lift::wf`, used by `r2_up`.

| Experiment | Verifier |
|---|---|
| off R2 `&&& self.stops@.last() == self.floor` | ✗ postcondition `final(self).wf()` · ✘ `climbs((mut_ref_future(old(self))).stops)` |
| probe `assert(self.stops@[0] == old(self).stops@[0]);` | ✓ known |

The exercise's invariant has four roles (the SKELETON lists them): the counts of history and log
line up, the newest version is the text (R2's link), and two `forall`s over the log, one saying
each entry can be applied to the version after it, the other saying applying it gives the version
before. Too weak, and `undo` cannot prove its `pop`/`set` in range or its result; too strong, and
`new` (one version, an empty log) fails.

### Where a forall is used: its trigger

**R3 · a `forall`'s trigger** decides where the verifier uses it, which changes the **context**: the
body becomes known only at a `k` for which a term of the trigger's shape appears. `climbs`'s
trigger is `h[k + 1]`, so neither `h.last()` nor `h[h.len() - 1]` fires it. Naming the index and
writing `h[k + 1]` does. Placeholders: `h: Seq<u8>` with `climbs(h)` and `h.len() >= 2`.

| Experiment | Verifier |
|---|---|
| probe `assert(adjacent(h[h.len() - 2], h.last()));` | ✗ unknown |
| off R3 `assert(h[k + 1] == h.last());` | ✗ postcondition `adjacent(h[h.len() - 2], h.last())` |

Pick the trigger when you write the `forall`: mark one term `#[trigger]`. With the history entry
`hist[k + 1]` marked, `undo` needs the milestone `lemma_last_entry`, one `assert` in that shape at
`k = log.len() - 1`. With the log entry `log[k]` marked, `log.last()` fires it directly and the
lemma can be deleted. Writing no `#[trigger]` gives that second case too: for the exercise's two
`forall`s Verus picks `self.log@[k]` by itself and says nothing (run with `--triggers` to see its
choice). Both versions verify; the `hist[k + 1]` one is where R3's lesson shows.

## Part 2 · `new`

Statement: an empty text whose history is one version, the empty text.

A struct literal sets the ghost field too: `hist: Ghost(e)` (R1). Build the one-element `Seq` with
`Seq::empty().push(Seq::empty())`; `seq![…]` inside `Ghost(…)` is rejected before verification
("unexpected ghost block attribute None"), although `seq![…]` is fine in `ensures`.

## Part 3 · `append`

Statement: push `c`; the new version `final(self)@` is appended to the history.

### Telling the verifier that the inverse works

**R4 · `assert(a =~= b);`** changes the **context**: `a == b` becomes known, compared element by
element (extensionality). A `==` between sequences written directly in an `ensures` or `assert` gets
that comparison by itself. One that sits inside a spec fn does not: `undone` here, and a
`well_formed` conjunct in the exercise. Placeholders: `s: Seq<u8>`, `c: u8`, and
`undone(now, before)`: taking the top cup off `now` gives `before`.

| Experiment | Verifier |
|---|---|
| probe `assert(tidied(s.push(c), Tidy::TakeTop) == s);` | ✓ known |
| off R4 `assert(s.push(c).drop_last() =~= s);` | ✗ postcondition `undone(s.push(c), s)` |

The probe works for the same reason: it writes the `==` directly, so the verifier compares element
by element there, and afterwards `undone` follows.

### Worked combination

**W1 · R1 + R2 + R4:** a `Tray` remembers, as ghost state, how it looked before its newest cup went
on; its `wf` says taking the top cup off gives that. To put a cup on: change the exec state, show
with `=~=` that undoing the change gives the old state (`old(self)` names it), then assign the ghost
field.

| Experiment | Verifier |
|---|---|
| off W1 `proof { assert(self.cups@.drop_last() =~= old(self).cups@); }` | ✗ postcondition `final(self).wf()` |
| off W1 `self.before = Ghost(old(self).cups@);` | ✗ postcondition `final(self).wf()` · ✗ postcondition `final(self).before@ == old(self).cups@` |

`append`, `delete_last` and `set` are each this order: change the text, push the inverse onto the
log, one `=~=` between "the inverse applied to the new text" and `old(self).text@`, then push the
new text onto the ghost history.

## Part 4 · `delete_last`

Statement: on an empty text return `None` and change nothing; otherwise remove the last byte, return
it, and append the new version to the history.

### What `pop` tells you

**R5 · `match v.pop() { None => …, Some(x) => … }`** changes the **context** in each arm. In `None`,
`v` was empty. In `Some(x)`, `x` is the old last element and `v@` is the old `v@.drop_last()`.
Placeholders: `v: &mut Vec<u8>`, the result `r: u8`.

| Experiment | Verifier |
|---|---|
| probe `assert(old(v)@.len() == 0);` | ✓ known |
| off R5 `r = x;` | ✗ postcondition `old(v)@.len() > 0 ==> r == old(v)@.last()` · ✘ `r == (mut_ref_current(old(v))).view().last()` |

In `delete_last` the `None` arm must leave the log alone too: a log entry pushed there breaks the
counts conjunct. In the `Some(c)` arm the `=~=` step is `self.text@.push(c) =~= old(self).text@`:
pushing the removed byte back onto the new text gives the old text.

## Part 5 · `set`

Statement: write `c` at index `i < len`; append the new version to the history.

No new construct: W1's order again, with one trap. The log entry must put back the **old** byte, so
read `self.text[i]` before `self.text.set(i, c)`. The `=~=` step is then
`self.text@.update(i as int, b) =~= old(self).text@`, with `b` the byte you read. Read after the
write and that `assert` fails, because it is false.

## Part 6 · `undo`

Statement: with a non-empty log, restore exactly the previous version (`history[len - 2]`), drop
the newest version and return `true`. With an empty log return `false` and change nothing.

### Applying an inverse

**R6 · `match t { … }` on an enum value** changes the **context** of each arm: `t` is that variant,
with its fields bound to names. A `requires` stated through a `match` spec fn (`fits`) then becomes
each arm's own fact, so each arm's `Vec` call meets its precondition. Placeholders: a `Tidy` is
`TakeTop` or `Empty(i)` (cup `i`'s size becomes 0); `fits(s, t)` says `t` can be done to tray `s`,
and `tidied(s, t)` is the tray afterwards.

| Experiment | Verifier |
|---|---|
| off R6 `fits(old(v)@, t),` | ✗ precondition `v.set(i, 0);` · ✗ postcondition `final(v)@ == tidied(old(v)@, t)` |
| probe `assert(i < v.len());` | ✓ known |

The milestone `apply_inverse` is R6 for `Edit`: three arms, one `Vec` call each (`pop`, `push`,
`set`). A bare `text.pop();` is accepted: the dropped `Option` raises nothing.

### Worked combination

**W2 · R5 + R6:** pop the newest job off a list and do it to the tray. The `requires` says the
newest job fits; the `Some(t)` arm knows `t` is that job (R5), so the call's precondition holds.

| Experiment | Verifier |
|---|---|
| probe `assert(false);` | ✓ known |
| probe `assert(t == old(jobs)@.last());` | ✓ known |
| off W2 `r6_tidy(v, t);` | ✗ postcondition `final(v)@ == tidied(old(v)@, old(jobs)@.last())` · ✘ `(mut_ref_future(old(v))).view() =~= tidied((mut_ref_current(old(v))).view(), (mut_ref_current(old(jobs))).view().last())` |

`assert(false)` is known in the `None` arm: the `requires` rules that arm out. In `undo` nothing
rules it out; there `None` means an empty log, so a history of one version, and the answer `false`.
Between W2's two steps `undo` puts the facts about the popped entry: call `lemma_last_entry` on
`old(self)`, since `self`'s log is already one shorter and no longer satisfies `well_formed`.
Finally drop the newest version from the ghost history (R1).

## Traps

- **The stub's `false` hides every other hole.** With `well_formed` false, every method's
  `requires` is false and they all "verify"; only `new` fails (its `well_formed` clause, and its
  history clause while its body is the stub), plus `apply_inverse` while its body is empty, since
  its `requires` does not use `well_formed`. Write `well_formed` first.
- **Exec code cannot read the ghost history** (R1). `undo` finds the previous version only through
  the log; that is why each log entry stores the inverse (the deleted byte, the overwritten byte).
- **Read before you overwrite.** In `set`, take `self.text[i]` before `self.text.set(i, c)`.
- **An equality inside `well_formed` is not compared element by element** (R4). Without the
  `=~=` step the ✘ lands on the undo conjunct, though the code is right.
- **A forall fires only on its trigger's shape** (R3). `hist.last()` and `hist[log.len()]` do not
  fire a forall triggered on `hist[k + 1]`; `let k = log.len() - 1;` and `hist[k + 1]` do. Leave
  `#[trigger]` out and Verus silently picks `log[k]`, which `log.last()` fires: then no lemma is
  needed, and nothing tells you a trigger was chosen.
- **`old(self)` after a mutation.** Facts about the state before `pop` (the lemma's `requires`)
  hold for `old(self)`, not `self`.
- **`seq![…]` inside `Ghost(…)`** is rejected in exec code; use `Seq::empty().push(…)`.
- **Style W, not a type invariant.** `well_formed` is a plain spec fn, so field calls such as
  `self.log.push(e)` are allowed. Under `#[verifier::type_invariant]` Verus rejects them ("this
  function call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus,
  this function should be marked no_unwind"), since `Vec::push` is not marked `no_unwind`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| record a new version | `self.hist = Ghost(self.hist@.push(self.text@));` | R1 |
| drop the newest version | `self.hist = Ghost(self.hist@.drop_last());` | R1 |
| a ghost field in a literal | `hist: Ghost(Seq::empty().push(Seq::empty()))` | R1 |
| an invariant the methods share (Style W) | `requires old(self).well_formed()`, `ensures final(self).well_formed()` | R2 |
| a forall over the history, triggered on the newer version | `forall\|k: int\| 0 <= k < n ==> P(#[trigger] h[k + 1], …)` | R3 |
| use it at the last index | `let k = n - 1; assert(h[k + 1] == …);` | R3 |
| an equality inside a spec fn | `assert(s.push(c).drop_last() =~= s);` | R4 |
| the value before the method | `old(self).text@` (in `proof { }` and `ensures`) | W1 |
| pop with both cases | `match v.pop() { None => …, Some(x) => { … } }` | R5 |
| an enum with fields | `match e { E::A => { … }, E::B(c) => { … }, E::C(i, c) => { … } }` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
