# M268 · ROS 2 KEEP_LAST(depth) queue with a lost-message count: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `Vec` and its view `v@`, `Seq`, `Option`,
`spec fn`, a struct with a `wf` predicate. **New here:** ghost fields that keep the books of an exec
struct, ring indices without `%`, a view built with `Seq::new`, and proving that such a view is a
`subrange` of a ghost history after `&mut self` changed it.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M268` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing at `final(self).wf()` | one clause of `wf` is not known at that return; the ✔/✘ tree marks which with `✘` | ✘ on the queue clause: the `=~=` step (R5). ✘ on the clause about `lost`: a ghost field or the counter moved alone (R1). ✘ on `head < depth()`: `head` was moved without going round the ring (R2) |
| postcondition not satisfied, pointing at the `match r` clause, with ✘ on `m == …` | the message just read is not linked to the history | relate it to entry 0 of the old view (R6) |
| assertion failed, on an `=~=` | some entry, or the length, of the two sequences is not known to agree | say where each entry comes from (R4), and the old length (R3) |
| assertion failed, on an `assert forall` | the claim cannot be proved at some index of its range (it is false there, or the old view has no such entry), or the old view's length is not known | check the first and last index of the range (R4), then the length (R3) |
| note: recommendation not met, at `q0[i + 1]` | not an error: it is printed only beside a real one. The index is not known to be below the sequence's length, and outside it the value of `s[i]` is unspecified | make the range smaller (R4), or state the length (R3) |
| precondition not satisfied, at `set` or at an index | the slot is not known to be below the ring's length | wrap the index (R2) |
| note: function body check: not all errors may have been reported; rerun with a higher value for --multiple-errors | Verus listed only the first failures of that function | fix the listed ones and rerun |

In the trees, `mut_ref_current(old(self))` is `old(self)`, `mut_ref_future(old(self))` is
`final(self)`, `s.index(i)` is `s[i]`, `tmp%%` is an
unnamed value (a chain `a <= b <= c` splits into `let`s of them), and `4611686018427387904` is the
bound `0x4000_0000_0000_0000`, that is 2^62.

---

## Part 1 · `publish`

Statement: append the message `m` to the queue. With a free slot it goes after the newest message.
With all `depth` slots in use it overwrites the oldest message, which is lost and must be counted.
Afterwards `wf` holds again, the history `hist` has grown by `m`, and `next`, the history index of the
oldest queued message, is the larger of its old value and `hist.len() - depth`.

### Fields and slots

**R1 · a `Ghost<T>` field, `self.g = Ghost(e);`** changes the **context**: afterwards `self.g@ == e`.
Inside `Ghost(…)` you write spec code on `int`s and `Seq`s, such as `self.g@ + 1` or `self.g@.push(x)`.
A ghost field costs nothing at run time, and nothing updates it for you. An invariant that ties an exec
counter to ghost fields breaks when only one side moves. That is allowed in the middle of a function;
it must be repaired by the return. Placeholders: a turnstile whose exec counter `inside` equals the
ghost `came@ - left@`; one visitor leaves.

| Experiment | Verifier |
|---|---|
| off R1 `t.inside = t.inside - 1;` | ✗ postcondition `final(t).books()` · ✘ `(mut_ref_future(old(t))).inside == (mut_ref_future(old(t))).came - (mut_ref_future(old(t))).left` |
| probe `assert(t.books());` | ✗ unknown |
| off R1 `t.left = Ghost(t.left@ + 1);` | ✗ postcondition `final(t).books()` · ✘ `(mut_ref_future(old(t))).inside == (mut_ref_future(old(t))).came - (mut_ref_future(old(t))).left` |
| probe `assert(t.left@ == old(t).left@ + 1);` | ✓ known |

**R2 · going round a ring: add, then subtract the size once** changes the **goal**: with an `if`, each
branch is linear arithmetic, which the verifier does alone. `x % n` with a variable `n` computes the
same slot, but the verifier knows only `0 <= x % n < n` about it. Placeholders: seat `s` and an offset
`k`, at a round table of `n` seats.

| Experiment | Verifier |
|---|---|
| off R2 `if t >= n { t = t - n; }` | ✗ postcondition `t < n,` · ✘ `t < old(n)` |
| probe `assert(t == (s + k) % (n as int));` | ✗ unknown |

The probe is true. It is unknown because the modulus is a variable.

### The view after a change

The guide's view is `top_down(v)`, a pile stored bottom first and listed from the top. It is built with
`Seq::new(n, |i: int| …)`, which has `n` entries and whose entry `i` is the closure's value at `i`. The
known fact is always "the view equals a slice of a longer sequence `p`".

**R3 · mention the length of a view** changes the **context**. Equal sequences have equal lengths, but
the verifier uses that only when a line contains the view's `.len()`. One trivial-looking assert is
enough. Placeholders: `v: &Vec<u8>`, `p: Seq<u8>`, `a: int` with
`top_down(v@) == p.subrange(a, p.len() as int)`.

| Experiment | Verifier |
|---|---|
| probe `assert(v.len() == p.len() - a);` | ✗ unknown |
| off R3 `assert(top_down(v@).len() == v.len());` | ✗ postcondition `n == p.len() - a,` |

**R4 · `let ghost p0 = …;` and `assert forall|i: int| R(i) implies Q(i) by {}`** change the
**context**. The first names the view before the code changes the data. The second relates each entry of
the new view to an entry of `p0`, usually at a shifted index. What was known about `p0`'s entries then
carries over to the new view. The range `R` matters: an entry that did not exist before has no partner
in `p0`. The same relation can be one fact about whole sequences, `assert(new =~= …);` (R5), built from
`p0` with `p0.push(x)` (`x` added at the end) or `p0.drop_first()` (all entries but the first). That form
needs neither a range nor `p0`'s length stated first (R3). Placeholders: `v` gets `x` pushed on top, so
old entry `i - 1` is new entry `i`.

| Experiment | Verifier |
|---|---|
| probe `assert(top_down(v@)[0] == x);` | ✓ known |
| probe `assert forall\|i: int\| 0 <= i < p0.len() implies top_down(v@)[i] == p0[i] by {}` | ✗ unknown |
| off R4 `assert forall\|i: int\| 1 <= i <= p0.len() implies top_down(v@)[i] == p0[i - 1] by {}` | ✗ postcondition `forall\|i: int\| 1 <= i <= p.len() - a ==> #[trigger] top_down(final(v)@)[i] == p[a + i - 1],` |

**R5 · `assert(s =~= t);`** changes the **context**: it compares the lengths and then the entries, and
afterwards `s == t` is known. An `==` that sits inside a predicate (the guide's `ok`, the exercise's
`wf`) is not compared entry by entry on its own, not even when both sides are empty. Placeholders: an
empty pile and an empty slice.

| Experiment | Verifier |
|---|---|
| off R5 `assert(top_down(q.v@) =~= q.menu@.subrange(0, q.menu@.len() as int));` | ✗ postcondition `q.ok(),` · ✘ `top_down(q.v.view()) == q.menu.subrange(q.done, q.menu.len())` |

The given function `new` in the exercise has the same step.

---

## Part 2 · `take`

Statement: with nothing queued, return `None` and change nothing. Otherwise remove the oldest message
and return it with the number of messages lost so far. It is `hist[next]`, and both `next` and `taken`
grow by one, so `lost` stays the same.

**R6 · mention one entry of a view** changes the **context**, as the length does (R3). The code reads a
cell of the `Vec`; the known equality is about entries of the view. One assert says which entry the cell
is, and then the equality gives its value. Placeholders: the plate on top is the last cell of `v` and
entry 0 of `top_down(v@)`.

| Experiment | Verifier |
|---|---|
| probe `assert(x == p[a]);` | ✗ unknown |
| off R6 `assert(x == top_down(v@)[0]);` | ✗ postcondition `x == p[a],` |

### Worked combination

**W1 · R1 + R3 + R4 + R5 + R6:** take the top plate off a pile. The ghost `menu` is the order in which
all plates come off, `done` says how many are off, and the pile, top first, is the rest of the menu.
Old length (R3), which entry was read (R6), the ledger (R1), old and new entries (R4), and the
comparison with the shorter slice (R5).

| Experiment | Verifier |
|---|---|
| off W1 `assert(p0.len() == s.v.len());` | ✗ precondition `let x = s.v.pop().unwrap();` · ✗ assertion `assert(x == p0[0]);` · ✗ assertion `assert(top_down(s.v@) =~= s.menu@.subrange(s.done@, s.menu@.len() as int));` |
| off W1 `assert(x == p0[0]);` | ✗ postcondition `x == old(s).menu@[old(s).done@],` |
| off W1 `s.done = Ghost(s.done@ + 1);` | ✗ assertion `assert(top_down(s.v@) =~= s.menu@.subrange(s.done@, s.menu@.len() as int));` |
| off W1 `assert forall\|i: int\| 0 <= i < s.v.len() implies top_down(s.v@)[i] == p0[i + 1] by {}` | ✗ assertion `assert(top_down(s.v@) =~= s.menu@.subrange(s.done@, s.menu@.len() as int));` |
| probe `assert(top_down(s.v@) =~= p0.drop_first());` | ✓ known |
| off W1 `assert(top_down(s.v@) =~= s.menu@.subrange(s.done@, s.menu@.len() as int));` | ✗ postcondition `final(s).ok(),` · ✘ `top_down((mut_ref_future(old(s))).v.view()) == (mut_ref_future(old(s))).menu.subrange((mut_ref_future(old(s))).done, (mut_ref_future(old(s))).menu.len())` |

The probe is the whole-sequence form of the `assert forall` step, and can replace it.

`take` is this with a ring (R2) and one more counter. The full branch of `publish` is not worked out
here: there the queue loses its oldest entry and gains a newest one in the same step.

## Traps

- **`%` for the slot.** `(self.head + self.len) % d` runs correctly, but the verifier cannot match it
  with `slot`: "assertion failed" on the first step 5 assert. `(self.head + 1) % d` in the full branch
  fails the first one too, and with the per-index form also the second. Use an `if` (R2).
- **The clause that breaks can hide in `next`.** Without the old queue's length (R3) the verifier does
  not know that `len == depth` means `next == hist.len() - depth`, so even the postcondition about
  `next` fails when no proof step is present.
- **In the full branch the last entry of the new queue is `m`,** not an entry of the old queue. An
  `assert forall` over all of `0 <= i < self.len` cannot be proved: at the last `i`, `q0[i + 1]` is past
  the end of `q0`, so its value is unspecified. Verus says "assertion failed", with "note:
  recommendation not met" at `q0[i + 1]` (R4).
- **Name the old queue before the first `set`.** Named after the write in the full branch, it already
  holds `m` in place of the oldest message, and the step 5 asserts fail.
- **`queued` is a spec fn,** so the name needs `let ghost`. A plain `let q0 = self.queued();` is
  rejected: "cannot call function … with mode spec".
- **`lost` moves only when a message is overwritten.** In `take`, `next` and `taken` both grow, so
  their difference stays (R1).
- **Ghost fields need the wrapper on assignment.** `self.next = self.next + 1;` is rustc error E0369:
  write `self.next = Ghost(self.next@ + 1);` (R1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| update a ghost field | `self.g = Ghost(self.g@ + 1);`, `self.g = Ghost(self.g@.push(x));` | R1 |
| an exec counter tied to ghost ones | move both sides before the return | R1 |
| the slot `k` places round a ring of `n` | `let mut t = s + k; if t >= n { t = t - n; }` | R2 |
| the old value of a view, for the proof | `let ghost p0 = …;` before the first change | R4 |
| use that two equal sequences have equal lengths | `assert(p0.len() == …);` | R3 |
| "every new entry is an old one, shifted" | `assert forall\|i: int\| … implies new[i] == p0[i + 1] by {}` | R4 |
| the same for whole sequences | `assert(new =~= p0.drop_first());`, `assert(new =~= p0.push(x));` | R4, R5 |
| an `==` of sequences inside a predicate | `assert(s =~= t);` before the return | R5 |
| the cell just read is entry 0 of the view | `assert(x == p0[0]);` | R6 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
