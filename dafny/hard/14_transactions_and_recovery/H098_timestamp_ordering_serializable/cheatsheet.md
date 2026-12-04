# H098 · Basic timestamp ordering: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `if`, sequences and slices `s[..k]`, maps
(`k in m`, `m[k]`, `m[k := v]`), datatypes with destructors (`h[i].t`) and discriminators
(`op.Read?`), tuples `e.0`/`e.1`, set comprehensions. M161 (the precedence graph) helps but is not
required.
**New here:** a state replayed from a prefix by a last-element recursion, induction on the prefix
length, a lemma call at a chosen prefix, a position picked from a membership with `:|`, a
`forall` statement over a per-element lemma, goals about every member of a set comprehension,
seeing `s[..|s|]` as `s` to use a prefix lemma for the whole sequence, and an `exists` goal proved
at a witness.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H098` checks that. To try a SKELETON
checkpoint, copy `problem.dfy`, edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, at `if n > 0 {` or `if m > 0 {` (related location: an `ensures`) | the induction step does not get from the prefix of length `n - 1` to length `n` | the call at `n - 1` (R2), or the unfold step (R1) |
| a postcondition could not be proved on this return path, at a lemma's `{` | the facts in the body do not give the `ensures` | the lemma call that supplies them (R3), or the R7 step, or the set-level lemma at the end (W1) |
| possible violation of postcondition of forall statement | the body of a `forall p \| … ensures Q { … }` does not prove `Q` for an arbitrary `p` | the per-element lemma call in the body (R5) |
| a precondition for this call could not be proved (related location: `requires forall e :: e in E ==> e.0 < e.1`) | at the `RankedAcyclic` call, "every edge goes up" is not known | the prefix lemma at `\|h\|` and the R7 step before it (W1) |
| a precondition for this call could not be proved (related location: `requires !Obsolete(Run(h[..j]), h[j])`) | `EdgeIncreasing` is called at a position whose operation may be an obsolete write | call it only where `h[m - 1]` is not obsolete: an `if` around the `forall` |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `var i :\| P(i);` whose `exists i :: P(i)` is not known | the membership `assert x in h[..m];` before it (R4), and the lemma that puts `x` in `h[..m]` |
| assertion might not hold, at `assert x in h[..m];` | nothing says that `x` is in `h[..m]` | call the lemma whose `ensures` says so (`EffIn` in the exercise) before the assert |
| Could not find a trigger for this quantifier (a warning; warnings fail) | a `forall` statement indexes a function call such as `Eff(h[..m - 1])[p]` | name the sequence first: `var e' := Eff(h[..m - 1]);`, then write `e'[p]` |
| upper bound below lower bound or above length of sequence | a slice `h[..n]` with `n <= \|h\|` not known; it comes with other errors in the same lemma | keep `requires n <= \|h\|` in a prefix lemma |

---

## Part 1 · `TOSerializable`

The domain. Basic timestamp ordering is a concurrency-control scheme without locks. Each
transaction gets a timestamp when it starts (here its id `t`), and the scheduler lets the
operations run only in an order that agrees with the timestamps: an operation arriving "too late"
(after a conflicting operation of a younger transaction) is rejected, and in a real system its
transaction aborts and restarts with a new timestamp. The history `h` in this exercise is what the
scheduler admitted; rejected operations are not in it. To decide, the scheduler remembers per key
the largest timestamp that read it (`rts`) and the timestamp of the last write that took effect
(`wts`). A read by `t` is too late if a younger transaction already wrote the key (`wts[k] > t`); a
write is too late if a younger one already read it (`rts[k] > t`). A write that comes after a
younger write but after no younger read is **obsolete**: no one will ever read its value, since
the younger write overwrote it in timestamp order. The **Thomas write rule** admits it and skips
it, instead of aborting its transaction. The price: `h` itself need not be conflict-serializable
(Part 2 builds one with a cycle), but the **effective history** `Eff(h)`, `h` without its
obsolete writes, is, in timestamp order. Textbooks say this as "Thomas's rule gives
view-serializable histories".

Statement: given `Accepted(h)`, prove that `PrecEdges(Eff(h))` has no `Cycle`. The proof: two
facts about the replayed state (what `rts` and `wts` say about the operations so far), by
induction on the prefix length; the test at `j` against those facts, which orders every
conflicting pair `i < j` whose later operation is not obsolete; an induction on the prefix that
carries this to the pairs of `Eff(h[..m])`; then the given `RankedAcyclic` ("edges that all go up
make no cycle").

### Replaying a prefix

**R1 · `assert s[..n][..n - 1] == s[..n - 1];`** changes the **context**. A replay such as `Play`
(guide), or `Run` and `Eff` (exercise), peels off the last element: `Play(s[..n])` is defined from
`Play(s[..n][..n - 1])`, the prefix of the prefix. The verifier knows the last element
`s[..n][n - 1]` by itself, but not that the prefix of the prefix is `s[..n - 1]`. The assert makes it
compare the two sequences element by element (extensionality); afterwards `Play(s[..n])` unfolds
to `Post(Play(s[..n - 1]), s[n - 1])`. This is the same step as M020's `Sum`, and unlike M161's set
comprehensions, which need none. Placeholders: `s: seq<(nat, nat)>` (player, score events),
`0 < n <= |s|`; in the exercise `h`, `Run(h[..n])` and `Eff(h[..m])`, and in `RawCycle` the
literal history.

| Experiment | Verifier |
|---|---|
| probe `assert s[..n][n - 1] == s[n - 1];` | ✓ known |
| off R1 `assert s[..n][..n - 1] == s[..n - 1];` | ✗ postcondition `ensures Play(s[..n]) == Post(Play(s[..n - 1]), s[n - 1])` |

**R2 · the lemma's own call at `n - 1`** in a `{:induction false}` lemma changes the **context**:
it is the induction hypothesis, the lemma's `ensures` at the shorter prefix. A fact "every event
among the first `n` is covered by the board after `s[..n]`" follows from the same fact after
`s[..n - 1]`, one `Post`, and the R1 step. `best` takes the larger value, so the fact holds for
every `s`, with no other requires. The guide marks the lemma `{:induction false}` so the call is
necessary; in the exercise Dafny does not find these inductions by itself either (measured: the
milestones fail without the call). Placeholders: `R2_best(s, n)` with `requires n <= |s|`; in
the exercise `Bounds(h, n)` (a Read takes the larger value, and a Write that takes effect is not
below `wts[k]`, or it would be obsolete, so neither map goes down), `EffIn(h, m)` and
`EffOrdered(h, m)`.

| Experiment | Verifier |
|---|---|
| probe `assert forall i :: 0 <= i < n - 1 ==> s[i].0 in Play(s[..n - 1]);` | ✗ unknown |
| off R2 `R2_best(s, n - 1);` | ✗ postcondition `ensures forall i :: 0 <= i < n ==> s[i].0 in Play(s[..n]) && Play(s[..n])[s[i].0] >= s[i].1` |

The probe sits before the call: the fact about the shorter prefix is exactly what the call adds.

### One conflicting pair

**R3 · a lemma call at the prefix before `j`** (`R2_best(s, j);`) changes the **context**: it
describes `Play(s[..j])`, the board event `j` met, so every earlier score of the player is at most
its best (before the call, the probe fails). With "`s[j]` is not `Low` there" the two scores are
ordered. In the exercise this is `EdgeIncreasing`: `Bounds` at `j`; `Admits(Run(h[..j]), h[j])`
(known from `Accepted(h)` with no step) and `!Obsolete(Run(h[..j]), h[j])` then settle the W-R,
R-W and W-W cases with no case split written, and `Conflict`'s `a.t != b.t` makes `<=` strict. A
bound at `i` or `j + 1` describes the wrong state and fails. Placeholders: `R3_order(s, i, j)` with
`i < j < |s|` and the same player.

| Experiment | Verifier |
|---|---|
| probe `assert s[i].0 in Play(s[..j]);` | ✗ unknown |
| off R3 `R2_best(s, j);` | ✗ postcondition `ensures s[i].1 <= s[j].1` |

### From the effective history back to the history

**R4 · `assert x in s[..j];`** before `var i :| 0 <= i < j && s[i] == x;` changes the **context**.
A requires (or an earlier lemma's `ensures`) such as `forall x :: x in r ==> x in s[..j]` is a fact
about every member; the assert names the member `r[p]`, so that fact is used at it, and membership
in the slice gives a position: `exists i :: 0 <= i < j && s[i] == r[p]` (the probe, before the
step, fails). That `exists` is what `:|` needs to pick `i`; then the per-position lemma is called
at `i` (the second step). Without the membership step, a `:|` reports "cannot establish the
existence of LHS values that satisfy the such-that predicate". Placeholders: `R4_pos`, `R4_pick`
with `r` a list whose members all occur in `s[..j]`; in the exercise `e' = Eff(h[..m - 1])`, the
fact from `EffIn(h, m - 1)`, and `EdgeIncreasing(h, i, m - 1)` at the picked `i`.

| Experiment | Verifier |
|---|---|
| probe `assert exists i :: 0 <= i < j && s[i] == r[p];` | ✗ unknown |
| off R4 `assert r[p] in s[..j];` | ✗ postcondition `ensures exists i :: 0 <= i < j && s[i] == r[p]` |
| off R4 `R3_order(s, i, j);` | ✗ postcondition `ensures r[p].1 <= s[j].1` |

**R5 · `forall i, j | R(i, j) ensures Q(i, j) { L(i, j); }`** changes the **context**: it proves
`Q` for arbitrary `i, j` with `R` (the body calls the per-pair lemma there), and afterwards
`forall i, j :: R(i, j) ==> Q(i, j)` is known. Without the statement a per-pair lemma gives
nothing about all pairs. The same works with one variable. Placeholders: `R5_all(s)`; in the
exercise, in `EffOrdered`, a `forall p | 0 <= p < |e'| && Conflict(e'[p], h[m - 1]) ensures …`
over the new pairs, whose body is R4. Name `e'` first: written with `Eff(h[..m - 1])[p]` instead,
the statement gets "Could not find a trigger for this quantifier", a warning, and warnings fail.

| Experiment | Verifier |
|---|---|
| off R5 `R3_order(s, i, j);` | ✗ forall postcondition `forall i, j \| 0 <= i < j < \|s\| && s[i].0 == s[j].0 ensures s[i].1 <= s[j].1 {` |

### All pairs, then the graph

**R6 · a goal about every member of a set comprehension** (`forall e :: e in Ups(s) ==> P(e)`)
changes the **goal**. Membership `e in Ups(s)` gives the positions `i, j` behind `e` by itself
(the probe), so the goal becomes `P((s[i].1, s[j].1))` at those positions. The one step is to put
the fact about all pairs in the context, here by calling the R5 lemma; after it nothing more is
needed: no `var i, j :| …` and no step per member. Placeholders: `Ups(s)`, the score pairs
(earlier, later) of one player; in the exercise `PrecEdges(Eff(h))` and "every edge goes up", the
requires of `RankedAcyclic`.

| Experiment | Verifier |
|---|---|
| probe `assert forall e :: e in Ups(s) ==> exists i, j :: 0 <= i < j < \|s\| && e == (s[i].1, s[j].1);` | ✓ known |
| off R6 `R5_all(s);` | ✗ postcondition `ensures forall e :: e in Ups(s) ==> e.0 <= e.1` |

**R7 · `assert s[..|s|] == s;`** changes the **context**. A lemma stated for prefixes `s[..n]`,
called at `n = |s|`, speaks of `Highs(s[..|s|])`; a goal about `Highs(s)` matches it only once the
verifier sees that the slice is `s`, so that the two calls are the same term (the probe, before
the step, fails). A fact about single elements, such as `s[i].0 in Play(s[..|s|])`, the verifier
often relates by itself; facts quantified over the positions of a function of the prefix it does
not. Placeholders: `R7_whole(s)` with the helper `HighsUp(s, n)` (pairs of one player in
`Highs(s[..n])` never go down); in the exercise `EffOrdered(h, |h|)`, which speaks of
`Eff(h[..|h|])`, before the `RankedAcyclic` call about `PrecEdges(Eff(h))`.

| Experiment | Verifier |
|---|---|
| probe `assert forall e :: e in Ups(Highs(s)) ==> e.0 <= e.1;` | ✗ unknown |
| off R7 `assert s[..\|s\|] == s;` | ✗ postcondition `ensures forall e :: e in Ups(Highs(s)) ==> e.0 <= e.1` |

### Worked combination

**W1 · R7 + R6:** a walk along `Ups(Highs(s))` never goes down. The prefix lemma `HighsUp` at
`|s|`, the R7 step that turns `Highs(s[..|s|])` into `Highs(s)`, and then every member of
`Ups(Highs(s))` goes up with no step of its own (R6: the probe), which is the requires of the
set-level lemma `UpWalk`. Placeholders: `W1_walk(s, c)` with `Walk(Ups(Highs(s)), c)`.

| Experiment | Verifier |
|---|---|
| off W1 `HighsUp(s, \|s\|);` | ✗ precondition `requires forall e :: e in E ==> e.0 <= e.1` |
| off W1 `assert s[..\|s\|] == s;` | ✗ precondition `requires forall e :: e in E ==> e.0 <= e.1` |
| probe `assert forall e \| e in Ups(Highs(s)) :: e.0 <= e.1;` | ✓ known |
| off W1 `UpWalk(Ups(Highs(s)), c);` | ✗ postcondition `ensures c[0] <= c[\|c\| - 1]` |

The exercise's `TOSerializable` is W1 with `EffOrdered` for `HighsUp`, `PrecEdges(Eff(h))` for
`Ups(Highs(s))`, and the given `RankedAcyclic` for `UpWalk`.

## Part 2 · `RawCycle`

Why the theorem is about `Eff(h)` and not `h`: under the Thomas write rule `h` can have a
precedence cycle. Two keys, each written by transactions 1 and 2 in opposite orders, give the
edges `(2, 1)` and `(1, 2)`; with no Reads every Write is admitted, and the late write of 1 on key
0 is obsolete, so it is not in `Eff(h)` and that edge is gone there.

**R8 · `assert A(w) && B(w);`, the body of an `exists` goal at a witness `w`,** changes the
**context**: the verifier evaluates the body's terms at `w` (here `Play` on a literal) and so has
an instance of the `exists`. Before it there is no candidate (the probe). An assert at `w` that
never mentions those terms (in the guide, `|s| == 2` alone) is not enough; the whole body is the
sure form. In the exercise the body is `Accepted(h) && Cycle(PrecEdges(h), c)`; `Run` of the
literal's prefixes needs R1 steps at some of them (measured: at `h[..2]` and `h[..3]`, not at
`h[..1]`). Placeholders: `R8_witness()`; in the exercise `RawCycle()`.

| Experiment | Verifier |
|---|---|
| probe `assert exists s :: \|s\| == 2 && 1 in Play(s) && Play(s)[1] == 9;` | ✗ unknown |
| off R8 `assert \|s\| == 2 && 1 in Play(s) && Play(s)[1] == 9;` | ✗ postcondition `ensures exists s :: \|s\| == 2 && 1 in Play(s) && Play(s)[1] == 9` |

## Traps

- **`Bounds` needs no `Accepted(h)`.** A Read takes the larger of `rts[k]` and `t`, and a Write
  either is obsolete (and changes nothing) or has `t >= wts[k]`, so neither map ever goes down.
  `Accepted(h)` is used once, in `EdgeIncreasing`, for the test at `j`.
- **`Run(h[..n])` and `Eff(h[..m])` do not unfold by themselves.** Both peel off the last
  operation, so each prefix induction needs the R1 step. Without it the error is the
  postcondition error on the `if n > 0 {` (or `if m > 0 {`) line.
- **Dafny does not do the prefix inductions by itself.** The milestones need the explicit call at
  `n - 1` (R2); an empty body or a body without it fails.
- **State the bounds at the state `h[j]` was tested in.** That is `Run(h[..j])`, so call `Bounds`
  at `j`: at `i` or `j + 1` it describes another state and `EdgeIncreasing` fails.
- **Induct on prefixes of ONE `h`, not on `h` itself.** `EffOrdered(h, m)` keeps `Accepted(h)` as
  its requires at every `m`. A lemma about `Eff(h)` that called itself on `h[..|h| - 1]` would need
  `Accepted(h[..|h| - 1])`, which is about `Run(h[..|h| - 1][..n])` and needs another
  extensionality argument for every `n`.
- **An obsolete `h[m - 1]` adds no pair.** It is not in `Eff(h[..m])`, and `EdgeIncreasing` cannot
  be called at it (its order really is reversed). Put the `forall` statement inside
  `if !Obsolete(Run(h[..m - 1]), h[m - 1])`; without the `if`, the call fails its
  `requires !Obsolete(…)`.
- **`:|` needs a known `exists`.** Before `var i :| 0 <= i < m - 1 && h[i] == e'[p];` call `EffIn`
  and assert the membership `e'[p] in h[..m - 1]` (R4). Without the assert: "cannot establish the
  existence of LHS values that satisfy the such-that predicate"; without the `EffIn` call the
  assert itself fails.
- **Name `Eff(h[..m - 1])` before the `forall` statement.** Indexing the call directly gives "Could
  not find a trigger for this quantifier", and Dafny's warnings are errors here.
- **`EffOrdered(h, |h|)` is about `Eff(h[..|h|])`.** The goal is about `Eff(h)`: assert
  `h[..|h|] == h` (R7) before `RankedAcyclic`, or its requires is not proved.
- **No case split is needed.** `EdgeIncreasing` is one call; the three conflict cases and the
  strictness follow by themselves. If something fails, a lemma call is missing, not a `match`.
- **Keep `requires n <= |h|` in a prefix lemma.** Without it `Bounds` shows 9 errors at once
  (measured), among them "index out of range", "upper bound below lower bound or above length of
  sequence" at the slices, "assertion might not hold" at the R1 step and the postcondition error.
  They are one cause: put the requires back first.
- **Your own lemmas go after END SPEC.** `./check` accepts declarations outside the spec regions:
  change the milestones, delete them, or add helpers. `RankedAcyclic` and `Climb` are inside the
  spec: call them, do not change them.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a last-element replay at a prefix | `assert h[..n][..n - 1] == h[..n - 1];` | R1 |
| induction on the prefix length | `if n > 0 { L(h, n - 1); … }` | R2 |
| facts about the state operation `j` was tested in | call the bound lemma at `j` | R3 |
| the position of a member of a sub-list | `assert x in h[..m]; var i :\| 0 <= i < m && h[i] == x;` | R4 |
| a fact for all elements or pairs from a per-element lemma | `forall p \| R(p) ensures Q(p) { L(p); }` | R5 |
| a fact about every member of a comprehension | nothing: membership names its positions; state the all-pairs fact first | R6 |
| a prefix lemma for the whole sequence | call it at `\|h\|`, then `assert h[..\|h\|] == h;` | R7 |
| use a set-level lemma | establish its `forall e :: e in E ==> …` requires, then call it | W1 |
| prove `exists w :: A(w) && B(w)` | `var w := …; assert A(w) && B(w);` | R8 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
