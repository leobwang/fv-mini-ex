# M133 · G-counter replicas never overcount: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences and slices `s[1..]`, sets, `exists` and `forall`. A protocol as a ghost
state machine (`Init`, named steps, `Next`) and the three obligations of an inductive invariant
(`InitInv`, `InvStep`, `InvSafe`), as in M127. **New here:** a CRDT as a state machine, an
invariant that is a `forall` bound (so the verifier keeps most of it by itself), a lemma proved by
induction under `{:induction false}`, and a lemma call that carries a bound from the old state to
the new one.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the conjunct of a predicate that failed. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M133` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a lemma call that supplies the missing fact: the recursive call (R1), or a bound (R2) |
| a postcondition could not be proved, reported at an `if` or `} else if` line (+ related location at one conjunct of `Inv`) | that branch's path ends without that conjunct of `Inv(s')` | the lemma call that branch is missing |
| lower bound out of range | a slice `a[1..]` where `a` may be empty | put the call under `if \|a\| > 0` |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` asks for a step's parameter before the split on `Next` | split first: `if exists i: Node :: Query(s, s', i) { var i: Node :\| …; … }` (W1) |

---

## Part 1 · `SumMono`

Statement: for two sequences of nats of the same length, entrywise `a[k] <= b[k]` gives
`Sum(a) <= Sum(b)`. `Sum` peels off the first element, `Sum(x) = x[0] + Sum(x[1..])`, so the proof
is an induction on the length: the tails satisfy the same `requires`, and the hypothesis for the
tails plus `a[0] <= b[0]` gives the claim. Dafny would find that induction by itself, so the lemma
carries `{:induction false}`: you write the recursive call.

**R1 · `{:induction false}` with a recursive call `R1_len(s[1..]);`** changes the **context**.
The attribute turns off Dafny's own induction, so the lemma's `ensures` at the tail (the induction
hypothesis) is known only after the call. `Count(s)` unfolds one level by itself (the first probe);
the hypothesis about the tail does not (the second). The guard `|s| > 0` keeps the slice `s[1..]` in
range. Placeholders: `Count(s)`, the number of positive elements of `s`, defined from `s[0]` and
`Count(s[1..])`; the lemma `ensures Count(s) <= |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert Count(s) == (if s[0] > 0 then 1 else 0) + Count(s[1..]);` | ✓ known |
| probe `assert Count(s[1..]) <= \|s[1..]\|;` | ✗ unknown |
| off R1 `R1_len(s[1..]);` | ✗ postcondition `ensures Count(s) <= \|s\|` |

`SumMono` is the same move on two sequences at once: one call on `a[1..]` and `b[1..]`. Its
`requires` for the tails hold by themselves (equal lengths, and the entrywise bound shifted by one).

## Part 2 · `InvStep`

Statement: from `Inv(s)` and one `Next` step from `s` to `s'`, prove `Inv(s')`. `Inv` is a
conjunction of `forall` bounds against the ghost count `incs` of increments really made, so for
most steps the verifier proves it alone: `Send` adds a snapshot that is already below `incs`, and
`Merge` takes an entrywise max of two vectors below `incs`, which is again below `incs`; neither
changes `incs` (the empty body fails only at the conjunct about answers). The two steps that touch that conjunct need a fact about `Sum`, and `Sum` facts need
induction: that is `SumMono`, called once in each of those branches.

**R2 · a lemma call `R1_len(s);`** changes the **context**: its `ensures` at `s`,
`Count(s) <= |s|`, is known after it. A `forall` fact that bounds every member of a set by
`Count(s)` then bounds them by `|s|` as well: the verifier chains the two inequalities by itself,
for every member at once. It never finds the middle fact alone, because that needs induction. In
the exercise the set is `answers`, the old bound is `Sum(s.incs)` and the new one
`Sum(s'.incs)`. Placeholders: `seen: set<nat>`, `s: seq<int>`,
`requires forall r :: r in seen ==> r <= Count(s)`.

| Experiment | Verifier |
|---|---|
| probe `assert Count(s) <= \|s\|;` | ✗ unknown |
| off R2 `R1_len(s);` | ✗ postcondition `ensures forall r :: r in seen ==> r <= \|s\|` |

### Worked combination

**W1 · R1 + R2:** `Step` keeps `BoxInv` on the guide's machine. A `Box` has `items` and a ghost
set `seen` of every count ever noted. `Grow` appends a `0`, and `Note(k)` adds
`Count(items[..k])` to `seen`. `BoxInv` says every noted count is at most `|items|`. Split `Step`
on its parameterised kind and name `k` with `:|` inside that branch (before the split there is
only a disjunction, and the `:|` fails). The `Note` branch needs one lemma call to bound the new
member; the `Grow` branch needs nothing, because a longer list keeps the old bounds.

| Experiment | Verifier |
|---|---|
| probe `assert Count(b.items[..k]) <= \|b.items\|;` | ✗ unknown |
| off W1 `R1_len(b.items[..k]);` | ✗ postcondition `if exists k: nat :: Note(b, b', k) {` |
| probe `assert Grow(b, b');` | ✓ known |

A missing call is reported at the branch whose path ends without it (the `if` line), with the
conjunct it breaks as related location. In the exercise, `InvStep` has the same shape with two
branches that need a call (`Increment`: from the old total to the new; `Query(i)`: the new answer
`Sum(s.v[i])` below the total) and the other steps falling through.

## Traps

- **`SumMono` has `{:induction false}`.** Without it Dafny proves the lemma with an empty body by
  its own induction, and there would be nothing to write. With it, the recursive call is how you
  get the hypothesis for the tails (a helper lemma with the same statement but no attribute would
  let Dafny do the induction again, which skips the exercise).
- **Guard the recursive call.** `SumMono(a[1..], b[1..]);` with no `if |a| > 0` fails with
  "lower bound out of range": `a` may be empty.
- **The total grows, so old bounds must be lifted.** After `Increment`, an old answer is still at
  most the old total `Sum(s.incs)`, but `Inv(s')` speaks of the new total `Sum(s'.incs)`. The
  verifier does not compare the two sums by itself: call `SumMono` on `s.incs` and `s'.incs`.
- **Name the step's replica inside its branch.** A `:|` for `Query`'s `i` before the split fails
  with "cannot establish the existence of LHS values that satisfy the such-that predicate".
- **Do not change `InitInv` or `InvSafe`.** They are frozen and already proved; the work is
  `SumMono` and `InvStep`.
- **Duplicates and reordering are harmless here by design.** Merging the same snapshot twice, or
  two snapshots in either order, gives the same vector, because entrywise max is associative,
  commutative and idempotent (a join-semilattice). That is why the proof never looks at message order.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a front-recursive function | `if \|s\| > 0 { L(s[1..]); }` in a `{:induction false}` lemma | R1 |
| the same on two sequences | `if \|a\| > 0 { L(a[1..], b[1..]); }` | R1 |
| carry a `forall` bound from one value to a bigger one | call the lemma that gives `old <= new` | R2 |
| one goal per kind of step that needs help | `if exists i: Node :: StepA(s, s', i) { … } else if exists i: Node :: StepB(s, s', i) { var i: Node :\| …; … }` | W1 |
| name a step's parameter | `:\|` only inside the branch whose condition is that step's `exists` | W1 |
| steps that need nothing | leave them to the final `else` (or no branch at all) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
