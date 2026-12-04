# M072 · Long walks repeat a vertex: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, sequences and slices `s[..k]`, sets
(`{}`, `{x}`, `+`, `-`, `in`), ghost predicates and functions, and induction with
`{:induction false}`: on a natural number (E017) and on a sequence prefix (E093). **New here:** a recursive function that builds a set, the size
`|S|` of a set and which size facts the verifier knows by itself, induction on the width of a range
of values, proof by contradiction (a branch that cannot happen), and segments `p[i..j + 1]`.

**The walk model** (as in E093). The vertices of the graph `g: seq<seq<nat>>` are `0 .. n - 1` with
`n = |g|`, and `g[u]` lists the successors of `u`. A **walk** is a nonempty sequence of vertices `p`
in which every `p[i]` is a vertex and every `p[i + 1]` is a successor of `p[i]` (`IsWalk(g, p)`). It
has `|p|` vertices and `|p| - 1` edges. The definition is a `forall` over positions, not a recursion.
A **cycle** is a walk of at least two vertices that ends where it starts. `p[i..j + 1]` is the
**segment** from position `i` to position `j`, both included.

**Pigeonhole.** If `m` values are all taken from a range of `n` values and `m > n`, two of them are
equal. Dafny has no such lemma. The proof counts with a set: the values of `p` form a set
`Elems(p)`; with no repeat it has `|p|` members, and inside `0 .. n - 1` at most `n`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M072` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of that path does not imply that `ensures` | the lemma call that supplies the missing fact: the induction hypothesis (R1, R3), or, in a branch that should be impossible, the call that makes the facts clash (R4) |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | the caller does not know the callee's `requires` at the call | call the lemma that gives it first (W2), or move the call into the branch where it holds (R4) |
| Related location: this proposition could not be proved (pointing into a predicate's body) | the failing `requires` is a predicate, and the part shown is the clause that is not known | the same as the line above |
| decreases clause might not decrease | a recursive call's argument is not smaller under the written `decreases` | call on a smaller argument: the prefix, or the narrower range (R3) |
| cannot prove termination; try supplying a decreases clause | the same, for a lemma with no written `decreases` | call on a smaller argument (`n - 1`, not `n`) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `LongWalkRepeats`

Statement: for a walk `p` in `g` with more than `|g|` vertices, there are positions `i < j` with
`p[i] == p[j]`, and the segment `p[i..j + 1]` is a walk (a cycle). The lemma carries
`{:induction false}`, so Dafny's automatic induction is off for it; the lemmas you write keep it.
Its `decreases |p|` is the topic's convention for frozen lemmas: the proof never calls
`LongWalkRepeats` itself, so the clause plays no part (a call on `p` itself is still rejected).

### Collecting values into a set

**R1 · a recursive function that builds a set** (`Sources(e)`, the sources of a flat edge list
`e`, peeling off the last pair) changes the **context** one level at a time. The verifier unfolds
`Sources(e)` once by itself, so the last pair's source is known to be a member. A fact for every
length, such as "every member is the source of some pair", needs an induction: a lemma that calls
itself on the prefix `e[..|e| - 1]`. Here `{:induction false}` makes that call necessary: the
`R1_auto` probe shows that, without the attribute, Dafny proves this lemma with an empty body.
So does the exercise's "every member of `Elems(p)` occurs in `p`", a lemma you write without the
attribute. Placeholders: `e: seq<(nat, nat)>`, `Sources(e): set<nat>`.

| Experiment | Verifier |
|---|---|
| probe `assert e[\|e\| - 1].0 in Sources(e);` | ✓ known |
| probe `assert forall x :: x in Sources(e[..\|e\| - 1]) ==> exists k :: 0 <= k < \|e\| - 1 && e[k].0 == x;` | ✗ unknown |
| off R1 `R1_members(e[..\|e\| - 1]);` | ✗ postcondition `ensures forall x :: x in Sources(e) ==> exists k :: 0 <= k < \|e\| && e[k].0 == x` |
| probe `lemma R1_auto(e: seq<(nat, nat)>) ensures forall x :: x in Sources(e) ==> exists k :: 0 <= k < \|e\| && e[k].0 == x { }` | ✓ known |

The second probe is the induction hypothesis: it is not known until the call states it.

### Counting with sets

**R2 · the size `|S|` of a set** is a `nat`. The **context** has a few size facts with no step:
adding a value that is absent adds one, and removing a value that is present removes one. It never
derives a size from where the members lie: "every member is below `n`" does not give `|S| <= n`
(that needs R3). Even "adding a present value changes nothing" is not known, because it needs
`S + {y} == S` first. Placeholders: `S: set<nat>`, `x !in S`, `y in S`, every member `< n`.

| Experiment | Verifier |
|---|---|
| probe `assert \|S + {x}\| == \|S\| + 1;` | ✓ known |
| probe `assert \|S - {y}\| == \|S\| - 1;` | ✓ known |
| probe `assert \|S + {y}\| == \|S\|;` | ✗ unknown |
| probe `assert \|S\| <= n;` | ✗ unknown |

**R3 · induction on the width of a range** changes the **context**: to bound a set whose members
lie in `lo .. hi - 1`, remove one end value (`S - {lo}`), call the lemma on the rest with the
narrower range `lo + 1 .. hi`, and add the value back; R2's "removing a present value removes one"
(or nothing, when `lo` is absent) closes the step. The measure is the width `hi - lo`, not the set.
The base case `lo == hi` needs no step: no member fits, so the set is empty. Dafny's automatic
induction does not invent `S - {lo}`, so the exercise's bound lemma needs this call even without
the attribute. Placeholders: `S: set<nat>`, `lo hi: nat` with `lo <= hi`.

| Experiment | Verifier |
|---|---|
| probe `R3_range(S - {lo}, lo, hi);` | ✗ termination `R3_range(S - {lo}, lo, hi);` |
| off R3 `R3_range(S - {lo}, lo + 1, hi);` | ✗ postcondition `ensures \|S\| <= hi - lo` |

The probe calls the lemma on a smaller set but the same range: the width does not go down, so the
call is rejected ("decreases clause might not decrease").

### The contradiction and the cycle

**R4 · a branch that cannot happen** changes the **goal list**. To prove `exists z :: P(z)`, split
on its negation, `if forall z :: !P(z) { … }`. In that branch, call lemmas until the facts clash;
then the verifier knows `false`, and every goal of that path holds. On the other path the
condition is false, which is exactly `exists z :: P(z)`: the verifier turns a negated `forall` into
an `exists` by itself. So no `var z :| …` is needed. Placeholders: `S: set<nat>` with more than
`hi - lo` members.

| Experiment | Verifier |
|---|---|
| probe `assert false;` | ✗ unknown |
| off R4 `R3_range(S, lo, hi);` | ✗ postcondition `ensures exists z :: z in S && (z < lo \|\| z >= hi)` |
| probe `assert \|S\| <= hi - lo < \|S\|;` | ✓ known |

The first probe sits before the call: the branch is not yet known to be impossible. After the call
the clash is known (the last probe).

**R5 · a segment `p[i..j + 1]`** changes the **context** with no step: its length is `j - i + 1`,
its first element is `p[i]`, its last is `p[j]`, and a property defined by a `forall` over
neighbouring positions (`Linked` here, `IsWalk` in the exercise) holds for it by itself. That is
why the exercise's cycle clause needs no work once the repeat is known. Placeholders:
`E: set<(int, int)>`, `p: seq<int>` with `Linked(E, p)`, `i < j < |p|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|p[i..j + 1]\| == j - i + 1;` | ✓ known |
| probe `assert p[i..j + 1][0] == p[i] && p[i..j + 1][j - i] == p[j];` | ✓ known |
| probe `assert Linked(E, p[i..j + 1]);` | ✓ known |

### Worked combinations

**W1 · R1 + R2: one member per pair.** When no two pairs of `e` share a source, `Sources(e)` has
`|e|` members. Induct on the prefix (R1's shape). The last pair's source is new: R1's lemma on the
prefix says every member of `Sources(e[..|e| - 1])` is an earlier pair's source, and those all
differ from it. Then R2's "adding an absent value adds one" gives the size.

| Experiment | Verifier |
|---|---|
| off W1 `W1_one_each(e[..\|e\| - 1]);` | ✗ postcondition `ensures \|Sources(e)\| == \|e\|` |
| probe `assert e[\|e\| - 1].0 !in Sources(e[..\|e\| - 1]);` | ✗ unknown |
| off W1 `R1_members(e[..\|e\| - 1]);` | ✗ postcondition `ensures \|Sources(e)\| == \|e\|` |
| probe `assert \|Sources(e)\| == \|Sources(e[..\|e\| - 1])\| + 1;` | ✓ known |

The first probe sits before R1's call and fails; the second, after it, verifies. The exercise's
"no repeat ==> `|Elems(p)| == |p|`" is W1 with `p[k]` for `e[k].0`.

**W2 · R1 + R3: at most `n` members.** When every source is below `n`, `Sources(e)` has at most
`n` members. R1's lemma moves the bound from the pairs to the members of the set; then R3 with the
range `0 .. n`.

| Experiment | Verifier |
|---|---|
| off W2 `R1_members(e);` | ✗ precondition `requires forall z :: z in S ==> lo <= z < hi` |
| off W2 `R3_range(Sources(e), 0, n);` | ✗ postcondition `ensures \|Sources(e)\| <= n` |

The exercise combines them with R4: in the branch "no value repeats", W1's count and W2's bound
give `|p| <= |g|`, which clashes with `|p| > |g|`. After the branch the repeat is known, and R5
makes the cycle clause free.

## Traps

- **Search for the repeat and you need a loop.** The proof never finds `i` and `j`: it shows that
  "no repeat" is impossible (R4). After the split, the `exists` in the `ensures` is already known.
- **The membership lemma comes first, twice.** `|Elems(p)| == |p|` needs "the last value is not in
  `Elems` of the prefix", and the bound needs "every member is below `|g|`". Both come from the
  lemma "every member of `Elems(p)` occurs in `p`" (W1, W2). Without it in LongWalkRepeats, the
  bound lemma's call fails: "a precondition for this call could not be proved".
- **The calls belong inside the branch.** Outside it, "no value repeats" is not known, and the call
  of the counting lemma fails: "a precondition for this call could not be proved", pointing at
  `Distinct`.
- **Size facts are few** (R2). `|S| <= n` from "all members below `n`" needs the induction of R3,
  and the subset rule `A <= B ==> |A| <= |B|` is not known either (it needs a lemma, or
  `assert B == A + (B - A);`).
- **Recurse on the bound, not only the set.** `CardBelow` has no written `decreases`, so Dafny
  uses its parameters in order, `S` then `n`: a call must make `S` a strict subset, or keep `S`
  and make `n` smaller. `CardBelow(S - {n - 1}, n)` keeps `n`, and `S - {n - 1}` is a strict
  subset only when `n - 1` is in `S`, so nothing is known to go down: "cannot prove termination;
  try supplying a decreases clause". With `n - 1` as the second argument one of the two always
  goes down (R3 writes its measure, the width `hi - lo`, explicitly).
- **`{:induction false}` on LongWalkRepeats.** It turns Dafny's automatic induction off for the
  frozen lemma, as on every frozen lemma of this topic. Here it changes nothing (that induction
  would not find the proof), but your own lemmas keep it: the membership lemma verifies with an
  empty body, and the counting lemma needs only the membership call. The bound lemma needs its
  recursive call either way.
- **`set x | x in p` is a shortcut that is not one.** Its size is not known either. The counting
  lemma over it with the call on the prefix fails ("a postcondition could not be proved"), and the
  set equation `(set x | x in p) == (set x | x in p[..|p| - 1]) + {p[|p| - 1]}` helps neither:
  as an assert it is proved, but it draws "Could not find a trigger for this quantifier" (an
  error under the checker), and the counting lemma with it added still fails ("a postcondition
  could not be proved"). The recursive `Elems` unfolds one value at a time, which is what the induction needs.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the set of the values of a sequence | a `ghost function` returning `set<…>` that peels off the last element: `F(s[..\|s\| - 1]) + {last}` | R1 |
| "every member occurs in `p`" | a lemma `ensures forall x :: x in Elems(p) ==> x in p`, induction on the prefix | R1 |
| size facts known with no step | `\|S + {x}\| == \|S\| + 1` (`x !in S`), `\|S - {y}\| == \|S\| - 1` (`y in S`) | R2 |
| size from a bound on the members | induction: `if n > 0 { L(S - {n - 1}, n - 1); }` | R3 |
| no repeats | `forall i, j :: 0 <= i < j < \|p\| ==> p[i] != p[j]` (`Distinct(p)`) | W1 |
| distinct ⇒ one member per position | induction on the prefix + the membership lemma on the prefix | W1 |
| all values below `n` ⇒ at most `n` members | the membership lemma, then the bound lemma | W2 |
| prove `exists` by contradiction | `if forall … ==> !P { lemma calls that clash }`, nothing after | R4 |
| a segment of a walk is a walk | nothing: `forall`-defined predicates carry to `p[i..j + 1]` | R5 |
| pigeonhole | `\|p\| == \|Elems(p)\| <= n < \|p\|` in the no-repeat branch | R4, W1, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
