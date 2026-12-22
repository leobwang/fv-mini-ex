# H153 · Sensor timestamp pairing: valid, injective, maximal: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods and lemmas, `requires`/`ensures`, `while` and `for` loops with
invariants, sequences and tuples (`p.0`, `p.1`), `forall` and `exists` in specs, ghost predicates.
**New here:** induction on a distance to turn a neighbour-by-neighbour fact into a fact about any
two positions, naming the witness of an `exists` with `:|`, supplying a witness term for a new
`exists`, forall statements that call a lemma, a bound invariant on what a loop appended, and a
two-pointer loop with a cross invariant over pairs of indices.

**The domain in one paragraph.** A robot that fuses two sensors (a camera and a lidar, say) must
decide which camera frame goes with which lidar scan. Each sensor stamps its messages with the time
they were taken, in microseconds, and each stream is strictly increasing. Two messages may be fused
when their stamps are at most `tol` microseconds apart (`Close`). A pairing is a list of index
pairs `(i, j)`: camera message `i` goes with lidar message `j`. It is *valid* when every pair is in
range and Close, *injective* when no message is used twice, and order-keeping when both indices
increase along the list (`Matching` says all three, since strictly increasing indices are never
repeated). It is *maximal* when no unused camera message is Close to an unused lidar message, so
the robot drops no message it could have fused. The greedy algorithm walks both streams once with
two pointers: pair the two current messages when they are Close, otherwise drop the earlier one,
which can match nothing later. The model: integer stamps, two streams, one fixed tolerance. ROS's
`message_filters` ApproximateTime policy (queues, more than two topics, a best-match search) is not
modelled, nor are clocks, delays or message contents.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H153` checks that. To try a step on the
exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, or the part of a predicate's body that fails) | at that return, or at the `{` of a body with no `return`, what the verifier knows does not imply that `ensures` | an invariant (W2, R5), a lemma call, or a witness term (R2, R4) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | a lemma call in the branch that breaks it (W1), or a stronger invariant (R5) |
| assertion might not hold | the asserted fact is not known there (a probe that fails) | the step that would supply it |
| possible violation of postcondition of forall statement | the body of a `forall x \| R(x) ensures Q(x) { … }` does not prove `Q(x)` | the witness step inside the body (R2) |
| Verification out of resource (Sync) | the verifier gave up on the method within its resource limit. Here it means a fact is missing and the search for a proof wandered | the missing lemma call or invariant, as for the two rows above |
| Warning: unusual indentation in left-hand operand of ==> (…); do you perhaps need parentheses? | a quantifier body split over two lines, with `==>` on the second line; warnings are errors here | keep the formula on one line, or put parentheses around the left operand |

---

## Part 1 · `Sync` and its milestones

Statement: return `m`, a `Matching` (every pair in range and Close, both indices strictly
increasing) that is `Maximal` (no unused `a[i]` is Close to an unused `b[j]`). `Maximal` is what
rules out returning `[]`: an empty pairing is a Matching but leaves every Close pair unused.
`UsedA` and `UsedB` are ghost predicates whose bodies are an `exists` over the positions of `m`;
the code never evaluates them, so they appear only in invariants and lemmas. The four milestones
(`IncrLe`, `UsedAppend`, `SkipA`, `SkipB`) are one way to split the proof; you may change or
delete them.

### Later is larger (`IncrLe`)

**R1 · a recursive lemma call** changes the **context**: the lemma's `ensures` at the smaller
argument becomes known (the induction hypothesis). A predicate stated pair by pair, like `NonDec`
(or the exercise's `Incr`), tells the verifier only about neighbours; a fact about two readings
far apart is an induction on the distance `y - x`. The call at `(x, y - 1)` gives
`s[x] <= s[y - 1]`, and the predicate at `k = y - 1` gives the last link. `decreases y - x` is the
measure the call lowers. Dafny's automatic induction does not find this proof: without the call
the lemma fails. Placeholders: `s: seq<int>` with `NonDec(s)`, `x <= y < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert s[y - 1] <= s[y];` | ✓ known |
| probe `assert s[x] <= s[y - 1];` | ✗ unknown |
| off R1 `R1_chain(s, x, y - 1);` | ✗ postcondition `ensures s[x] <= s[y]` |

The first probe is the neighbour fact the predicate gives; the second is the induction hypothesis,
unknown until the call. In the exercise, `IncrLe` is this lemma for `Incr` (with `<` between
neighbours, and `<=` in the conclusion so that `x == y` is allowed).

### Used indices under append (`UsedAppend`)

**R2 · `var k :| P(k);`** changes the **context**: a known `exists k :: P(k)` (here the body of
`Logged(s, v)`, from the `requires`) becomes a name `k` with `P(k)` known. The goal
`Logged(s + [w], v)` is another `exists`, and the verifier never invents a witness for it. The
line `assert (s + [w])[k] == s[k];` puts the term `(s + [w])[k]` into the proof, and the goal's
body is matched at it. Placeholders: `s: seq<int>`, the appended `w`, a logged value `v`.

| Experiment | Verifier |
|---|---|
| probe `assert Logged(s + [w], v);` | ✗ unknown |
| off R2 `assert (s + [w])[k] == s[k];` | ✗ postcondition `ensures Logged(s + [w], v)` |

The probe sits after the `:|` line and before the step: naming `k` alone is not enough.

**R3 · `forall v | R(v) { L(v); }`** changes the **context**: when the body is one lemma call,
Dafny takes the lemma's `ensures` as the conclusion, so `forall v :: R(v) ==> (L's ensures at v)`
is known afterwards. Here it lifts R2 from one logged value to all of them. In the exercise, write
the forall statement with an `ensures` and put R2's two lines inside it, as H3 shows:
`forall x | UsedA(m, x) ensures UsedA(m + [p], x) { … }`. Placeholders as in R2.

| Experiment | Verifier |
|---|---|
| off R3 `forall v \| Logged(s, v) { R2_keep(s, w, v); }` | ✗ postcondition `ensures forall v :: Logged(s, v) ==> Logged(s + [w], v)` |

**R4 · a witness for the new last element** changes the **context**. `Logged(s + [w], w)` is true
at position `|s|`, but the verifier needs the term `(s + [w])[|s|]` to try it.

| Experiment | Verifier |
|---|---|
| off R4 `assert (s + [w])[\|s\|] == w;` | ✗ postcondition `ensures Logged(s + [w], w)` |

`UsedAppend` is R2 + R3 twice (once for `UsedA`, once for `UsedB`) and R4 once, with `m[k].0` and
`m[k].1` in place of `s[k]`. Its first two `ensures` read, turned around, "an index unused after
the append was unused before": exactly what the cross invariant needs after a pair is added.

### Skipping a timestamp (`SkipA`, `SkipB`)

**W1 · R1 + R3:** a skip fact. `p[i] < q[j]` and `q` never goes down, so `p[i]` equals no reading
of `q` from `j` on. A forall statement whose body is the R1 lemma from `j` to `y` gives every `y`
at once. `SkipA` is the same with `!Close` for `!=`: `a[i]` is earlier than `b[j]` by more than
`tol`, and every later `b[y]` is at least `b[j]`, so it is even further away. `SkipB` swaps the
roles of the two streams.

| Experiment | Verifier |
|---|---|
| off W1 `forall y \| j <= y < \|q\| { R1_chain(q, j, y); }` | ✗ postcondition `ensures forall y :: j <= y < \|q\| ==> p[i] != q[y]` |

### The two-pointer loop (`Sync`)

**R5 · a bound invariant on what was appended** changes the **goal list**. To keep "the indices
in `r` strictly increase" when `i` is appended, the verifier must know that every index already in
`r` is below `i`. Nothing else says so: across a loop the verifier keeps only the invariants (and
the facts it infers about the loop counter). In the exercise, the same role is played by "every
pair in `m` has its a-index below `i` and its b-index below `j`", which keeps `Matching`'s index
order when `(i, j)` is appended. Placeholders: `s: seq<int>`, the result `r: seq<nat>` of the
indices of even elements.

| Experiment | Verifier |
|---|---|
| off R5 `invariant forall k :: 0 <= k < \|r\| ==> r[k] < i` | ✗ invariant maintained `invariant forall k :: 0 <= k < \|r\| - 1 ==> r[k] < r[k + 1]` |

**W2 · two pointers with a cross invariant.** Do two non-decreasing logs `p` and `q` share no
reading? One pointer per log. When the two current readings are equal, return `false`. Otherwise
the smaller one equals nothing later in the other log (W1), so its pointer moves on. The invariant
covers every pair of indices of which at least one is already passed:
`forall x, y :: 0 <= x < |p| && 0 <= y < |q| && (x < i || y < j) ==> p[x] != q[y]`. A pass that
moves `i` adds the pairs `(i, y)`: those with `y < j` were covered already, and W1 covers those
with `y >= j`. When the loop stops, one pointer is at the end of its log, so every pair in range
has `x < i` or `y < j`, and the invariant is the postcondition. The loop needs no `decreases`:
Dafny's guessed measure works for this guard.

| Experiment | Verifier |
|---|---|
| off W2 `invariant forall x, y :: 0 <= x < \|p\| && 0 <= y < \|q\| && (x < i \|\| y < j) ==> p[x] != q[y]` | ✗ postcondition `return true;` |
| probe `assert forall y :: j <= y < \|q\| ==> p[i] != q[y];` | ✗ unknown |
| off W2 `W1_skip(p, q, i, j);` | ✗ invariant maintained `invariant forall x, y :: 0 <= x < \|p\| && 0 <= y < \|q\| && (x < i \|\| y < j) ==> p[x] != q[y]` |
| off W2 `W1_skip(q, p, j, i);` | ✗ invariant maintained `invariant forall x, y :: 0 <= x < \|p\| && 0 <= y < \|q\| && (x < i \|\| y < j) ==> p[x] != q[y]` |

The probe sits in the `p[i] < q[j]` branch before the W1 call: the skip fact is unknown there.

The exercise is W2 with three changes. `Close` replaces equality, and a Close pair is not an exit
but a match: append `(i, j)` and move both pointers. The cross invariant speaks only about
*unused* indices (`!UsedA(m, x) && !UsedB(m, y)`), because a paired `a[x]` and `b[y]` are Close.
After a pair is added, `UsedAppend` (called on the `m` before the append) says that the indices
still unused were unused before, and `(i, j)` itself is used; together with `Matching` and the R5
bound this keeps every invariant. When the loop stops, the cross invariant is `Maximal`.

## Traps

- **`Incr` is stated between neighbours.** The verifier knows `a[k] < a[k + 1]`, not `a[i] < a[j]`
  for any `i < j`. Writing the skip fact as an `assert` in the loop, in place of the `SkipA` call,
  gives "assertion might not hold". Prove the general fact once by induction (`IncrLe`, R1).
- **The verifier never invents a witness for an `exists`.** `UsedA(m + [p], x)` from
  `UsedA(m, x)` needs the position named (`:|`, R2) and the term `(m + [p])[k]` mentioned. The
  same for the new pair at position `|m|` (R4).
- **Call `UsedAppend` on the `m` before the append.** After `m := m + [(i, j)]` the old `m` has no
  name, unless you keep it in a `ghost var`.
- **The cross invariant must skip used indices.** A paired `a[x]` and `b[y]` are Close, so "no
  passed `a[x]` is Close to any `b[y]`" is false after the first pair.
- **Keep a long quantifier on one line.** Splitting
  `forall x, y :: … && (x < i || y < j) && !UsedA(m, x) && … ==> !Close(…)` before the
  `!UsedA` part gives "unusual indentation in left-hand operand of ==>", a warning, which the
  checker treats as an error.
- **`var i, j := 0, 0;` makes `int` locals, not `nat`.** Appending `(i, j)` to
  `m: seq<(nat, nat)>` and passing `i` to `SkipA`'s `nat` parameter need `0 <= i`. Dafny infers it
  at the loop head because the pointers only grow. A pointer that could go down would need
  `0 <= i` as an invariant, or `var i: nat`.
- **Write invariants in index form** (`forall k :: 0 <= k < |m| ==> …`), not with slices such as
  `m[..k]`: they then match the index-form `ensures` and predicates directly, with the bound
  replaced by the loop's.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a neighbour fact for any two positions | lemma with `decreases y - x`, body `if x < y { L(s, x, y - 1); }` | R1 |
| use a known `exists` | `var k :\| 0 <= k < \|m\| && m[k].0 == x;` | R2 |
| prove an `exists` about `m + [p]` | `assert (m + [p])[k] == m[k];` (old position) or `assert (m + [p])[\|m\|] == p;` (new one) | R2, R4 |
| a lemma for every `x` at once | `forall x \| R(x) ensures Q(x) { … }`, or `forall x \| R(x) { L(x); }` | R3 |
| "the indices in the result increase" across appends | `invariant forall k :: 0 <= k < \|r\| ==> r[k] < i` | R5 |
| "this element matches nothing later" | `forall y \| j <= y < \|q\| { IncrLe(q, j, y); }` | W1 |
| a loop over two sorted sequences | `while i < \|a\| && j < \|b\|`, move the pointer of the smaller element | W2 |
| "every pair with a passed index is fine" | `invariant forall x, y :: 0 <= x < \|a\| && 0 <= y < \|b\| && (x < i \|\| y < j) && … ==> …` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
