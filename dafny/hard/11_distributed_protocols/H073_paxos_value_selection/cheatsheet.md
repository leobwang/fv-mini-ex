# H073 · Paxos picks a safe value: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, sets and their size `|A|`, tuples,
`exists` and `forall`; naming a known `exists` with `:|` and splitting with
`if exists … { … } else { … }` (M127); SubsetCard on a union and `:|` to pick a shared member
(E110). **New here:** a goal that is a `forall` whose body is an `exists` (two quantifiers deep),
proved with a forall statement and a witness from a lemma that returns it; using a `forall`
hypothesis by mentioning its trigger term, including by asserting a negation; and a case split
where one case needs no proof.

**Symbols.** `Node`: an acceptor, `0`, `1` or `2`. `Ballot`: a `nat`. `Value`: an `int`. A vote
`(a, k, w)`: acceptor `a` voted value `w` at ballot `k`. `s.votes`: every vote cast so far.
`s.maxBal[a]`: the highest ballot `a` has promised; it never votes below it. `IsMajority(q)`:
`2 * |q| > 3`, so at least 2 acceptors. `WF(s)`: `|s.maxBal| == 3`. `Blocks(s, a, bb, w)`: `WF(s)`,
`maxBal[a] > bb`, and `a` did not vote `(bb, w)`, so it never will. `NoneChoosable(s, bb, w)`: every
majority contains a blocker of `(bb, w)`: `w` can never be **chosen** (voted by a majority) at `bb`.
`SafeAt(s, b, v)`: `NoneChoosable(s, bb, w)` for every `bb < b` and `w != v`. `History(s)`: `WF(s)`,
one value per ballot, and every vote `(a, k, w)` is `SafeAt(s, k, w)`. `Reported(s, q, b, a, k, w)`:
`a` is in `q` and voted `(k, w)` with `k < b` (phase 1 of ballot `b`). `Highest(s, q, b, k)`: no
report is above `k`. `Picked(s, q, b, v)`: no reports at all, or `v` is the value of a report at a
highest ballot.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H073` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location "this proposition could not be proved" at a `forall` line) | the `ensures` is a predicate whose body is a `forall`, and nothing proves it for an arbitrary instance | a forall statement whose body proves one instance (R3) |
| possible violation of postcondition of forall statement | the body of `forall x \| R(x) ensures Q(x) { … }` does not prove `Q(x)` for an arbitrary `x`; with a related location, that is the part of `Q` that fails | the lemma call (R3), the witness (R2) or the mention (R4, R5) in the body |
| a precondition for this call could not be proved (related location: a `requires forall …`) | the caller does not know the callee's `forall` hypothesis | a forall statement before the call that proves it |
| assertion might not hold | the asserted fact is not known there; for a mention line, the case it is in may really allow the term | split off that case first (W2) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` asks for a value the context does not say exists | the fact it needs, here SubsetCard on the union (R1) |
| a postcondition could not be proved, reported at an `if` or `} else {` line | that branch's path ends without the `ensures` | the missing call or statement in that branch |

---

## Part 1 · `ValueSelection`

Statement: from `History(s)`, a majority `q` whose members have all promised `b`, and a value `v`
that `Picked` allows, prove `SafeAt(s, b, v)`. `SafeAt` is a `forall` over pairs `(bb, w)`, and
for each pair `NoneChoosable` is a `forall` over majorities `Q` whose body is an `exists` (a
blocker in `Q`). So the proof works from the outside in: one pair at a time (R3), one majority
`Q` at a time with a witness (R2, W1), and for one pair a case split on where `bb` lies (W2). The
milestones `QuorumsIntersect`, `QuorumBlocks` and `SafeAtOne` are those three layers. The sizes
of sets come from R1.

### Two majorities meet

**R1 · `CardLe(A + B, {0, 1, 2, 3, 4, 5});`** changes the **context**: `|A + B| <= 6`. The
verifier knows `|A + B| + |A * B| == |A| + |B|` by itself, but not that a set of faces has at
most 6 members. With both, `A` and `B` share at least `4 + 3 - 6 = 1` face. Call the subset lemma
on the union, not on each set. In the exercise this is SubsetCard on `q1 + q2` and `{0, 1, 2}`, as
in E110. Placeholders: `Face` (`0 .. 5`), `Tall(A)` (`|A| >= 4`), `Big(B)` (`|B| >= 3`), the
guide's `CardLe` (SubsetCard under another name).

| Experiment | Verifier |
|---|---|
| probe `assert \|A + B\| + \|A * B\| == \|A\| + \|B\|;` | ✓ known |
| probe `assert \|A + B\| <= 6;` | ✗ unknown |
| off R1 `CardLe(A + B, {0, 1, 2, 3, 4, 5});` | ✗ postcondition `ensures A * B != {}` |

### A witness from a lemma

**R2 · `var f := Pick(A, B);`** changes the **context**. `Pick` is a lemma that *returns* a value
(`returns (f: Face)`); after the call its `ensures` hold of the new name `f`, and `f` is a term in
the proof. The verifier never invents a witness for an `exists` goal, but it tries the terms it
has, so `exists f :: f in B && f != 5` follows from `f in A`, `f in B` and the hypothesis about
`A`'s members. Before the call, even the plain `exists` of a shared face is unknown (the probe).
Placeholders: `Pick(A, B)`, which returns a face in both (R1, then `:|`).

| Experiment | Verifier |
|---|---|
| probe `assert exists f: Face :: f in B && f in A;` | ✗ unknown |
| off R2 `var f := Pick(A, B);` | ✗ postcondition `ensures exists f: Face :: f in B && f != 5` |

### One instance at a time

**R3 · `forall A, B | R(A, B) ensures Q(A, B) { L(A, B); }`** changes the **context**. The body
proves `Q` for one arbitrary pair, here by calling a lemma at it; afterwards
`forall A, B :: R(A, B) ==> Q(A, B)` is known, and so is a predicate whose body is that `forall`
(`AllMeet`). Inside the body, before the call, `Q` is unknown (the probe). Several bound
variables are fine, each with its type. Placeholders: `AllMeet()`, R1's lemma as `L`.

| Experiment | Verifier |
|---|---|
| probe `assert A * B != {};` | ✗ unknown |
| off R3 `R1_overlap(A, B);` | ✗ forall postcondition `ensures A * B != {}` |

### Using a forall hypothesis: mention its term

**R4 · `assert !Low(A, f);`** changes the **context**. A `forall` hypothesis is used only at
terms already in the proof that match its trigger, and the trigger of
`forall g: Face :: !Low(A, g)` is `Low(A, g)`. The goal `f !in A` never mentions `Low`, so the
hypothesis stays unused. The assert mentions `Low(A, f)`: the hypothesis fires at `f`, and `Low`'s
body (`f in A && f < 3`, with `f < 3` known) gives `f !in A`. In the exercise the hypothesis is
`Picked`'s first case, a `forall` over `!Reported(…)`, and the goal is the "did not vote"
conjunct of `Blocks`. Placeholders: `Low(A, f)`: `f` is in `A` and below 3.

| Experiment | Verifier |
|---|---|
| off R4 `assert !Low(A, f);` | ✗ postcondition `ensures f !in A` |

**R5 · `assert !Low(A, f);` against an implication** changes the **context** too. `Top(A, m)` is
`forall g :: Low(A, g) ==> g <= m`: it speaks only where `Low(A, t)` holds. To prove
`!Low(A, f)` the verifier assumes `Low(A, f)` and looks for a contradiction. That puts the term
in, `Top` fires at `f` and gives `f <= m`, which contradicts `m < f`. Asserting a negation is how
you use a hypothesis by contradiction. In the exercise, `Highest` and History's one value per
ballot are used this way. Placeholders: `Top(A, m)`: no low face of `A` is above `m`.

| Experiment | Verifier |
|---|---|
| off R5 `assert !Low(A, f);` | ✗ postcondition `ensures f !in A` |

### Worked combinations

**W1 · R3 + R2:** every `Big` set of faces contains a lit face, when every face of a `Tall` set
`A` is lit. The goal `EveryBigLit(c)` is a `forall` over `B` whose body is an `exists`. A forall
statement takes one `Big` `B` (R3); in its body `Pick(A, B)` names a face of `A` in `B` (R2),
which is lit, and that is the witness. This is `QuorumBlocks`'s shape. Placeholders: a colouring
`c: seq<int>`, `Lit(c, f)` (`c[f] > 0`).

| Experiment | Verifier |
|---|---|
| off W1 `var f := Pick(A, B);` | ✗ forall postcondition `ensures exists f: Face :: f in B && Lit(c, f)` |

**W2 · case split + R3 + R4/R5:** every low face `m` of `A` lights every face up to `m`, and `A`
has no low face or a highest one. Then face `t` is lit, or no face from `t` up to 2 is in `A`.
Split on "some highest low face `m` is at or above `t`". In that case `t` is lit through `m` and
there is nothing to write (the first probe: the hypothesis about `m` fires by itself, because the
goal mentions `Lit(c, t)`). Otherwise `A` has no low face, or its highest low face is below `t`.
A forall statement shows that each face `g` from `t` up is not in `A`. Its body needs the mention
of `Low(A, g)`, which serves both cases: R4's for "no low face", R5's for "highest below `t`".
This is `SafeAtOne`'s shape. The split must put the case that needs a different argument (here:
`t` lit) in its own branch. Without it, the mention would have to refute `Low(A, g)` where it can
hold. Placeholders: `LitUpTo(c, m)`: every face up to `m` is lit.

| Experiment | Verifier |
|---|---|
| probe `assert Lit(c, t);` | ✓ known |
| probe `assert g !in A;` | ✗ unknown |
| off W2 `assert !Low(A, g);` | ✗ forall postcondition `ensures g !in A` |

In the exercise the three cases of Paxos become two branches. `bb` below the highest reported
ballot `k` is covered by `History` (the reported vote is `SafeAt(s, k, v)`, and that is
`NoneChoosable(s, bb, w)`), with nothing to write. Every other case says that no member of `q`
voted `(bb, w)`, and one `assert !Reported(s, q, b, a, bb, w);` refutes it: `Picked`'s first case
(no reports), `Highest` (`bb > k`), or one value per ballot (`bb == k`, `w != v`).

## Traps

- **The verifier does not count.** Without SubsetCard on the union, `n :| n in q1 && n in q2`
  fails with "cannot establish the existence of LHS values that satisfy the such-that predicate".
  SubsetCard on `q1` and on `q2` separately gives the same error: the bound must be on `q1 + q2`.
- **Mention `Reported`, not the vote.** `assert (a, bb, w) !in s.votes;` in the forall statement
  fails ("assertion might not hold"): `Highest` and `Picked` speak only about `Reported` terms. The
  form `if (a, bb, w) in s.votes { assert Reported(s, q, b, a, bb, w); }` also verifies; it is
  the same mention.
- **Split off `bb < k` first.** Used for every case, the forall statement fails at the mention
  ("assertion might not hold"): below `k` a member of `q` may well have voted `(bb, w)`. The safety
  of that case comes from History, not from `q`. An `if` without `bb < k` in its condition leaves
  its empty branch to prove `bb >= k` cases too: the postcondition error at the `if exists` line.
- **A forall statement needs its `ensures`.** Without `ensures Blocks(s, a, bb, w)` the body is
  not a single lemma call (it is an `assert`), so Dafny warns that its conclusion will not be
  known outside the forall statement (warnings fail the checker), and the `QuorumBlocks` call
  that follows fails its precondition.
- **Missing a call in a branch** shows at the branch: the postcondition error at `} else {` when
  that branch ends without `QuorumBlocks`.
- **The witness of `NoneChoosable` comes from a call.** A forall statement over majorities `Q`
  with an empty body fails ("possible violation of postcondition of forall statement"): nothing
  names a blocker in `Q`. `var n := QuorumsIntersect(q, Q);` names one; no `assert` about it is
  needed.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Here the missing fact is usually a term: a witness or a mention.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| two sets inside a finite set of size n meet | `SubsetCard(A + B, All);` then `x :\| x in A && x in B;` | R1 |
| a witness from a lemma | `var x := L(…);` with `lemma L(…) returns (x: T) ensures P(x)` | R2 |
| prove a `forall` (or a predicate whose body is one) | `forall x: T, y: U \| R(x, y) ensures Q(x, y) { L(x, y); }` | R3 |
| prove `forall Q :: R(Q) ==> exists a :: …` | a forall statement over `Q`; in its body a call that names `a` | W1 |
| use `forall x :: !P(x)` at `t` | `assert !P(t);` | R4 |
| use `forall x :: P(x) ==> F(x)` by contradiction | `assert !P(t);` (or `if … { assert P(t); }`) | R5 |
| a case covered by a different argument | `if exists m :: … && t <= m { } else { … }` | W2 |
| Paxos: one pair `(bb, w)` | below the highest report: History; otherwise no member of `q` voted it | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
