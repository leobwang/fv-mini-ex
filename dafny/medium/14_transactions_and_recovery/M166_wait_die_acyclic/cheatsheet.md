# M166 · Wait-die has no deadlock cycle: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `if`, sequences and slices `s[1..]`,
sets of pairs, maps and `k in m`, tuples `.0`/`.1`, ghost predicates. **New here:** a recursive
lemma call as the induction hypothesis on `s[1..]`, strengthening a statement so the induction
goes through, mentioning a term so a forall fact is used at it, and the `forall` statement that
turns a lemma about one value into a fact about all of them.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M166` checks that. To try a SKELETON
checkpoint, copy `problem.dfy`, edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows on that path (the `if` branch it points at) does not imply that `ensures` | the induction hypothesis (R1), a stronger statement (R2), or a mentioned term (R3) |
| related location: this proposition could not be proved (at the `forall` of a ghost predicate such as `NoDeadlock`) | the predicate's body is the part of the goal that failed: here "for every path" | a `forall` statement that proves it for each path (R4) |
| possible violation of postcondition of forall statement | a `forall` statement with its own `ensures` (`forall p \| IsPath(W, p) ensures p[0] != p[\|p\| - 1] { … }`) whose body does not prove that `ensures` for an arbitrary `p` | call the strong helper at `p` in the body (R4, W1); the `ensures` can then stay or go |
| a precondition for this call could not be proved (+ related location: the lemma's `requires`, and the part of `IsPath` that failed) | a recursive call at an argument where the `requires` is not known, such as `p[1..]` when `p` has only two elements (`\|p\| >= 2` fails) | guard the call with `if \|p\| > 2` |
| element might not be in domain | a map lookup `ts[k]` (in an `ensures`, say) where `k in ts` is not known there | put `k in ts &&` before the lookup, in the same clause or an earlier one |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `InvSafe`

The domain. A lock manager makes a transaction that requests a lock another one holds wait. The
**waits-for graph** `W` has an edge `(a, b)` when `a` waits for `b`. A **deadlock** is a cycle in
`W`: every transaction on it waits for the next one, so none of them ever runs again. Databases
handle it in two ways: detect a cycle and abort a victim, or prevent cycles. **Wait-die** prevents
them with timestamps. Each transaction gets a timestamp `ts[t]` when it starts (smaller is older).
When `a` requests a lock that `b` holds, an older `a` waits, and a younger `a` dies: it aborts, and
it is restarted later with its old timestamp. So every edge goes from older to younger, `Inv`, and
timestamps strictly increase along any path, so a path can never return to where it started. (The
mirror scheme, wound-wait, lets an older requester abort the younger holder instead; its edges all
go from younger to older.) The model's `Release(b)` drops only the edges into `b`; `b`'s own waits
stay, which only keeps extra edges, all still older-to-younger. This is safety only: that a waiting
transaction eventually gets its lock is a liveness property, not stated here.

Statement: from `Inv(ts, W)` prove `NoDeadlock(W)`: for every path `p` of `W` (`IsPath(W, p)`: at
least two transaction ids, each with an edge in `W` to the next), `p[0] != p[|p| - 1]`. `InitInv`
and `InvStep` are the other two obligations of an inductive invariant, given and proved, so `Inv`
holds in every reachable state and `InvSafe` makes that "no deadlock, ever". The proof is a helper
lemma of your own, after `END SPEC`, and a `forall` statement in `InvSafe`.

### Induction on a path

**R1 · a recursive lemma call `L(s[1..]);`** changes the **context**: it is the induction
hypothesis. `L`'s `ensures` becomes known at `s[1..]`, the sequence without its first element.
`s[1..][0]` is `s[1]`, and its last element is `s`'s last, so the verifier knows the `ensures`
from `s[1]` to the last element. The call must satisfy the `requires` at `s[1..]` (the guard
`|s| > 2` keeps it long enough), and its argument must get smaller (`s[1..]` is a slice of `s`, so
the default measure accepts it). `{:induction false}` turns off Dafny's own induction, so the
hypothesis comes only from the call. Placeholders: `s: seq<int>`, `Chain(s)` (at least two numbers,
each smaller than the next), the lemma `R1_rise` ensuring `s[0] < s[|s| - 1]`.

| Experiment | Verifier |
|---|---|
| off R1 `R1_rise(s[1..]);` | ✗ postcondition `ensures s[0] < s[\|s\| - 1]` |
| probe `assert s[1] < s[\|s\| - 1];` | ✓ known |

The probe is what the call gave: the statement from `s[1]` on. `Chain(s)` supplies
`s[0] < s[1]`, and the two together are the `ensures`. In the exercise the path `p` plays `s`, and
the helper calls itself at `p[1..]`.

**R2 · strengthening** changes the **goal**. Some statements cannot be proved by induction as
they are, because the hypothesis for `s[1..]` is too weak to give the statement for `s`. "The ends
differ" is one: the hypothesis says `s[1] != s[|s| - 1]`, and with `s[0] < s[1]` that says nothing
about `s[0]` against the last element. A stronger statement, "the first is smaller than the
last" (R1), carries itself through the induction, and implies the weak one. So prove the strong
one, and get the weak one from one call. In R2's lemma the recursive call is the weak statement's
own hypothesis, kept so the probes can show what it gives. Placeholders: as R1; `R2_ends_differ`
ensures `s[0] != s[|s| - 1]`.

| Experiment | Verifier |
|---|---|
| probe `assert s[1] != s[\|s\| - 1];` | ✓ known |
| probe `assert s[0] != s[\|s\| - 1];` | ✗ unknown |
| off R2 `R1_rise(s);` | ✗ postcondition `ensures s[0] != s[\|s\| - 1]` |

In the exercise the weak statement is `NoDeadlock`'s `p[0] != p[|p| - 1]`; the strong one is
"`ts` goes up from `p[0]` to `p[|p| - 1]`", which `Inv` gives edge by edge.

### Using the invariant at one edge

**R3 · mentioning a term (`assert (hs[0], hs[1]) in D;`)** changes the **context**. A `forall`
fact (a `requires`, or a predicate such as `Linked` or `Descending` that unfolds to one) is used
only at terms already in the proof that match its **trigger**: the term pattern the verifier picks
from the body; for `Linked` it is the two terms `hs[i]` and `hs[i + 1]` together (see
*Quantifiers and triggers* in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md)). So
`Linked` at `i = 0` needs both `hs[0]` and `hs[1]` in the proof, as in the pair
`(hs[0], hs[1])`. If the goal mentions only `hs[0]`, or `hs[|hs| - 1]` (a different term from
`hs[1]`, even where `|hs| == 2` makes them equal), `Linked` is never used at `i = 0`, and so
`Descending` is never used at that trail either. The assert puts the pair into the proof: `Linked`
proves it, and `Descending` then applies to the trail. Placeholders: `alt: map<nat, int>` (hut
altitudes), `D: set<(nat, nat)>` (trails `(x, y)` from hut `x` down to hut `y`), `Descending(alt,
D)` (every trail joins two huts in `alt` and goes down), `Linked(D, hs)` (each hut in `hs` has a
trail to the next).

| Experiment | Verifier |
|---|---|
| off R3 `assert (hs[0], hs[1]) in D;` | ✗ postcondition `ensures hs[0] in alt` |
| probe `assert hs[1] in alt && alt[hs[0]] > alt[hs[1]];` | ✓ known |

In the exercise the helper's base case (`p` is one edge) needs this step. The inductive case does
not: the recursive call's `requires` at `p[1..]` already brings `p[1]` and the edges into the proof.

### From one path to every path

**R4 · `forall x | R(x) { L(x); }` (a forall statement)** changes the **context**: it proves `L`'s
`ensures` for an arbitrary `x` with `R(x)`, then knows `forall x :: R(x) ==> (L's ensures at x)`.
When the body is a single lemma call, Dafny takes that lemma's `ensures` as the conclusion, and
`R(x)` must give the call's `requires`. A goal written as a ghost predicate (`NoDeadlock(W)`)
unfolds to its `forall` by itself, so the statement's conclusion meets it. Placeholders: as R1,
the lemma `R2_ends_differ`.

| Experiment | Verifier |
|---|---|
| off R4 `forall s \| Chain(s) { R2_ends_differ(s); }` | ✗ postcondition `ensures forall s :: Chain(s) ==> s[0] != s[\|s\| - 1]` |

### Worked combination

**W1 · R2 + R4:** the forall statement calls the **strong** lemma directly. Its conclusion is
"first < last" for every chain, and the weaker `ensures` (the ends differ) follows from that with
no lemma for the weak statement at all. That is the shape of `InvSafe`: one forall statement whose
body calls the strong helper.

| Experiment | Verifier |
|---|---|
| off W1 `forall s \| Chain(s) { R1_rise(s); }` | ✗ postcondition `ensures forall s :: Chain(s) ==> s[0] != s[\|s\| - 1]` |

The exercise combines all four: a strong helper (R2) proved by induction on the path (R1), with
the first edge mentioned in its base case (R3), lifted to every path by a forall statement (R4, W1).

## Traps

- **"No cycle" is not inductive.** A helper that ensures `p[0] != p[|p| - 1]` and calls itself at
  `p[1..]` fails ("a postcondition could not be proved", at the `if`): the hypothesis is about
  `p[1]`, not `p[0]`. Prove that `ts` goes up along the path (R2).
- **Map lookups in an `ensures` need their keys.** `ensures ts[p[0]] < ts[p[|p| - 1]]` alone is
  "element might not be in domain", twice: the `requires` alone does not say the ends are in `ts`.
  Write `ensures p[0] in ts && p[|p| - 1] in ts && ts[p[0]] < ts[p[|p| - 1]]`; the body then proves
  the membership too.
- **Guard the recursive call.** At `|p| == 2`, `p[1..]` has one element and is not a path:
  calling the helper there is "a precondition for this call could not be proved", related location
  `|p| >= 2` in `IsPath`. Recurse only when `|p| > 2`; the one-edge case is the base case.
- **The base case needs the edge mentioned** (R3). Without `assert (p[0], p[1]) in W;` the
  error is a postcondition at the `} else {` branch, on `p[0] in ts`, although `Inv` says it.
- **A forall statement's body must prove its `ensures` for every path.** `forall p | IsPath(W, p)
  ensures p[0] != p[|p| - 1] { assert (p[0], p[1]) in W; }` (or an empty body) is "possible
  violation of postcondition of forall statement": one edge says nothing about a longer path. Call
  the strong helper at `p` in the body (R4, W1).
- **`{:induction false}` is optional on your helper.** Dafny's own induction does not find this
  proof (an empty helper body fails), so the recursive call is needed with or without the
  attribute. The guide's lemmas carry it so that their recursive calls are needed steps.
- **Peeling the last edge works too.** `p[..|p| - 1]` is also a slice of `p`. A helper that
  recurses on it, with the same base case, verifies with no assert about the last edge: as with
  `p[1..]`, only the one-edge base case needs its edge mentioned.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a sequence | `if \|s\| > 2 { L(s[1..]); }` in the lemma's body | R1 |
| turn off Dafny's own induction (guide lemmas) | `lemma {:induction false} L(…)` | R1 |
| a statement too weak to induct on | prove a stronger helper, then call it | R2 |
| use a `forall` fact at one position | mention the term: `assert (p[0], p[1]) in W;` | R3 |
| a map lookup in an `ensures` | `ensures k in m && … m[k] …` | Traps |
| prove "for every x" from a lemma about one x | `forall x \| R(x) { L(x); }` | R4 |
| a weak "for every x" from a strong lemma | `forall x \| R(x) { Strong(x); }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
