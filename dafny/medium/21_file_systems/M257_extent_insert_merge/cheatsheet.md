# M257 · Extent map insert with merge: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, sequences and slices `s[1..]`,
datatypes, `if`, `forall` and `exists`. **New here:** the extent model of this topic, a recursive
function with a `requires` and stop cases, induction lemmas with `{:induction false}` and an
explicit recursive call, a `forall` postcondition proved pointwise by one call, and an `exists`
requires handled by an early `return`.

**The model.** An ext4 file maps its logical blocks (block 0, 1, 2, … of the file's contents) to
physical blocks on the disk through extents, kept in a leaf of the extent tree. This problem keeps
one leaf, with no tree above it, no cap on an extent's length (ext4 caps it at 32768 blocks) and no
"unwritten" flag. `Extent(lstart, len, pstart)` maps logical `lstart + k` to physical `pstart + k`
for `0 <= k < len`. `Sorted(es)` says every `len > 0` and, for `i < j`,
`es[i].lstart + es[i].len <= es[j].lstart`: the extents are in logical order and do not overlap.
`datatype Option<T> = None | Some(v: T)`: Dafny's standard library is not available here, so the
problem defines its own. `MapOf(es, l)` looks for the extent covering `l` from the front and gives
`Some(physical block)`, or `None` for a hole (a logical block with no disk block yet). When a
file system fills a hole at `L` with the free physical block `P`, it inserts a one-block mapping.
If an extent `e` already ends right before both (`EndsAt(e, L, P)`: `e.lstart + e.len == L` and
`e.pstart + e.len == P`), it grows `e` by one block instead of adding an extent: that merge is
what keeps extent lists short when a file is written sequentially.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M257` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" inside a predicate such as `Sorted`) | on that path the known facts do not give the `ensures`; a related location inside `Sorted` names the half that fails | in a lemma: the recursive call (R2). If the lemma has its call, the function it is about is wrong in some case (Part 1's checkpoints) |
| a precondition for this call could not be proved (+ related location: the `requires`) | a lemma call whose `requires` is not known at its arguments | put the call only where its requires holds: after an early `return` or under a test (R3) |
| function precondition could not be proved | a function is applied, in code or in a spec, where its `requires` is not known: a recursive call whose requires its branch does not give (the guide's `R1_wait` without its stop case; `Insert`'s recursive call always meets its requires), or a helper lemma that mentions `Insert` without Insert's requires | the stop case (R1), or copy the requires into the helper lemma |
| lower bound out of range | `es[1..]` where `es` may be empty | put the call under `if \|es\| > 0` |
| a call to a ghost predicate is allowed only in specification contexts | compiled code (`Insert`'s body) calls a `ghost predicate` such as `Sorted` (rejected before verification) | test with compiled things only: `EndsAt`, `MapOf`, the fields |

---

## Part 1 · `Insert`

Statement: write the body of `Insert(es, L, P)`, which maps the hole `L` to the physical block
`P`. It may assume `Sorted(es)` and `MapOf(es, L) == None`. It has no `ensures`: the lemmas
`InsertOK` and `MergeNoLonger` are its spec, so a wrong case shows up as an error in one of
them. `Insert` is compiled, so its body may use `EndsAt` and `MapOf` (not ghost) but not `Sorted`
(ghost).

### A recursive function with a requires

**R1 · a `requires` on a recursive function** changes the **goal list**. Every recursive call
must meet the requires at its own arguments, and the verifier proves that from the requires and
the conditions of the branch the call sits in. The requires is also known in the body: in the
guide, an owner with a job means the queue is not empty, so `q[0]` is defined. The case where the
call's requires could fail is answered without recursing: a **stop case**. In `R1_wait` the stop
case is "the front job is `o`'s"; without it, the call on `q[1..]` would need a job of `o` there,
and `o`'s only job may be `q[0]`. In the exercise, `Insert`'s stop cases are "no extents", the
merge, and "`L` comes before the front extent"; its recursive call needs `Sorted(es[1..])` and
`MapOf(es[1..], L) == None`, which hold by themselves once the front extent does not cover `L`.
Placeholders: the print queue `q: seq<Job>`, the owner `o`, `Has(q, o)` (some job of `q` is
`o`'s).

| Experiment | Verifier |
|---|---|
| probe `assert \|q\| > 0;` | ✓ known |
| off R1 `if q[0].owner == o then 0 else` | ✗ precondition `requires Has(q, o)` |
| probe `assert q[0].owner != o && Has(q[1..], o);` | ✓ known |

The step and its probes sit inside a function body: `assert F; e` is an expression, so a probe
line before the rest of the body is legal Dafny.

## Part 2 · `InsertOK`

Statement: the result of `Insert` is `Sorted`, maps `L` to `P`, and maps every other logical
block `l` exactly as `es` did: `MapOf(Insert(es, L, P), l)` is `Some(P)` when `l == L` and
`MapOf(es, l)` otherwise. The second `ensures` is a `forall` over every block.

### Induction with an explicit call

**R2 · a recursive lemma call `L(q[1..], o);` under `{:induction false}`** changes the
**context**: the lemma's `ensures` at `q[1..]` becomes known, which is the induction hypothesis.
When that `ensures` is a `forall o2 ::`, so is the hypothesis, and the verifier uses it at every
`o2` it needs: the probe before the call is unknown, the one after it is an instance of the
hypothesis. With the hypothesis, the functions (`Count`, `Drop`; in the exercise `Insert`,
`MapOf`, and the two halves of `Sorted`) unfold one element by themselves on each branch, so the
call is the whole proof. `{:induction false}` turns off Dafny's automatic induction, which would
otherwise supply the call by itself: without the attribute, the exercise's two lemmas verify with
empty bodies once `Insert` is written. Placeholders: `q`, `o`, `Count(q, o2)` (how many jobs of
`q` are `o2`'s), `Drop(q, o)` (`q` without `o`'s jobs).

| Experiment | Verifier |
|---|---|
| probe `assert Count(Drop(q[1..], o), o) == 0;` | ✗ unknown |
| off R2 `R2_drop(q[1..], o);` | ✗ postcondition `ensures forall o2: int :: Count(Drop(q, o), o2) == if o2 == o then 0 else Count(q, o2)` |
| probe `assert Count(Drop(q[1..], o), o + 1) == Count(q[1..], o + 1);` | ✓ known |

`Drop` recurses on every nonempty queue, so the call sits under `if |q| > 0` and nothing else.
The same holds for `InsertOK`: in the merge and "before" cases `Insert` does not recurse and the
call is not needed, but it does no harm.

## Part 3 · `MergeNoLonger`

Statement: if some extent of `es` `EndsAt` `L` and `P`, then `Insert` does not make the list
longer: it merged instead of adding an extent. The `ensures` is `<=`, not `==`, so that a
three-way merge (see Traps), which makes the list one shorter, passes too. The requires is an
`exists` over the index of that extent.

### An exists requires and an early return

**R3 · an early `return;` in a lemma** changes the **goal list**: on that path every `ensures`
is a goal right there, and the code after it knows the test was false. With an `exists` in the
requires, it splits the witness: either it is at the front, where the function stops and the
goal needs no step, or it is further on. After the `return`, the verifier finds the witness in
the tail (one index lower) by itself, so the recursive call's `exists` requires holds (the probe
after the `return`; the same fact is unknown before it). Naming the witness with `var k :| …` is
possible too, but not needed. Placeholders: `q`, `o`, `Cancel(q, o)` (`q` without `o`'s first
job; it stops at that job).

| Experiment | Verifier |
|---|---|
| probe `assert q[0].owner != o;` | ✗ unknown |
| off R3 `if q[0].owner == o { return; }` | ✗ precondition `requires Has(q, o)` |
| probe `assert Has(q[1..], o);` | ✓ known |
| probe `var k: nat :\| k < \|q\| && q[k].owner == o;` | ✓ known |

In the exercise the front case is "`es[0]` is the extent that ends at `L`": `Insert` merges
there and stops (Part 1's case 2), so the `ensures` holds with no step.

### Worked combination

**W1 · R1 + R2 + R3:** cancelling `o`'s first job lowers `o`'s count by one and leaves every
other owner's count alone, for every owner `o2` at once (R2's `forall`). `Cancel` needs a job of
`o` and stops at it (R1), so the call goes only where `Cancel` itself recurses (R3). Here the
test guards the call instead of returning early; both forms work. The probe after the `if` is
the `ensures` at `o2 = o`.

| Experiment | Verifier |
|---|---|
| off W1 `W1_cancel(q[1..], o);` | ✗ postcondition `ensures forall o2: int :: Count(Cancel(q, o), o2) + (if o2 == o then 1 else 0) == Count(q, o2)` |
| probe `assert Count(Cancel(q, o), o) + 1 == Count(q, o);` | ✓ known |

The exercise splits these: `InsertOK` has the `forall` but needs no guard, and
`MergeNoLonger` needs the guard but has no `forall`.

## Traps

- **`{:induction false}` is on purpose.** Without it, Dafny proves both lemmas with empty bodies
  once `Insert` is written. With it, each lemma needs its recursive call (R2).
- **`Insert` has no `ensures`.** Its mistakes are reported in the lemmas. With both lemmas
  proved: no merge case gives a postcondition error in `MergeNoLonger` only; a merge that
  checks only the logical end gives one on `InsertOK`'s second `ensures`; no "before" case gives
  one on the first `ensures`, at the ordering half of `Sorted`.
- **The merge needs both ends.** `es[0].lstart + es[0].len == L` alone is not enough: the grown
  extent would map `L` to `es[0].pstart + es[0].len`, which need not be `P`. Use `EndsAt`.
- **The merge adds one to `len`** and keeps `lstart` and `pstart`. The rest of the list is kept
  as it is: no recursive call after a merge.
- **"Before" means in front.** When `L < es[0].lstart`, the new extent goes first. Appending it
  at the end, or recursing anyway, breaks the ordering half of `Sorted`.
- **A three-way merge is allowed, not required.** When the extent after the one that ends at
  `L` starts at `L + 1` and `P + 1`, ext4 joins all three into one extent. That `Insert`
  verifies with the same lemma proofs, and it is why `MergeNoLonger` says `<=`: the list gets one
  shorter. A case that grows the front extent backwards when it starts at `L + 1` and `P + 1`
  also verifies. Such a case *instead of* case 2 does not: `MergeNoLonger` fails.
- **The stub hides two goals.** With the placeholder `es`, `Sorted(es)` and `|es| <= |es|` hold,
  so `InsertOK`'s first `ensures` and `MergeNoLonger` verify with empty bodies until `Insert` is
  written. Write `Insert` first, then the lemmas.
- **The call in `MergeNoLonger` needs the front test.** Under `if |es| > 0` alone it fails with
  "a precondition for this call could not be proved" at the `exists` requires: when `es[0]` is
  the extent that ends at `L`, no later extent ends there.
- **`InsertOK`'s call needs `|es| > 0`.** Without the test, `es[1..]` gives "lower bound out of
  range".
- **`Sorted` is ghost.** Testing it in `Insert`'s body is rejected before verification ("a call
  to a ghost predicate is allowed only in specification contexts"). It is already a requires.
- **A helper lemma about `Insert` carries Insert's requires.** Without
  `requires Sorted(es) && MapOf(es, L) == None`, every `Insert(es, L, P)` in its `ensures` gives
  "function precondition could not be proved".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a recursive function that may stop early | `if <stop test> then <answer> else … F(s[1..], x)` | R1 |
| what a recursive call must meet | the function's `requires` at the call's arguments, from the requires and the branch | R1 |
| keep the rest unchanged after a stop case | `[new front] + es[1..]` or `[new] + es` | R1 |
| the induction hypothesis on the tail | `if \|s\| > 0 { L(s[1..], x); }` | R2 |
| prove a `forall l ::` postcondition by induction | the same one call: the hypothesis is a `forall` too | R2 |
| make Dafny wait for your call | `lemma {:induction false} L(…)` (frozen in this problem) | R2 |
| use an `exists` requires on the tail | `if <witness is at the front> { return; }` then `L(s[1..], x);` | R3 |
| name the witness of an `exists` | `var k: nat :\| k < \|s\| && P(s[k]);` | R3 |
| guard the call instead of returning | `if !<front test> { L(s[1..], x); }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
