# M130 · Two-phase commit: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequence update `s[i := v]`, maps, sets, `exists` and `forall`; a protocol as a ghost
state machine (`Init`, named steps, `Next`) and the three obligations of an inductive invariant
(M127). **New here:** an invariant whose witness is an `Option` (a decision that every decision
so far agrees with), a new witness that depends on which of six steps happened, given as one
disjunction of candidates instead of a split on `Next`, and the case split of a nested datatype
(`Option<Decision>`) that the verifier does not make by itself.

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
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M130` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location "this proposition could not be proved" at an `exists` line) | the `ensures` is an `exists` and no witness term is in the proof | `assert P(t);` at a concrete witness `t` (R1) |
| the same, reported at an `if` or `} else {` line (if you split `Next`) | that branch's path ends without the `ensures` | the missing witness assert in that branch |
| assertion might not hold (+ related location at one conjunct of a predicate) | the asserted predicate fails at that conjunct for the arguments you gave; one error per failing conjunct | change the witness so that conjunct holds |
| assertion might not hold, with no related location, at an assert `P(t1) \|\| P(t2) \|\| …` | for some case (a step, or a value of the old witness) no disjunct holds; the error does not say which | add the missing candidate (R4), or make the verifier split the old witness (R3) |
| assertion might not hold at a conjunct `x == None \|\| x == out`, although every value `out` can have makes it true | the verifier did not split `out` into its values (`None`, `Some(Commit)`, `Some(Abort)`) | mention `out.val`: `assert out.Some? ==> out.val == Commit \|\| out.val == Abort;` (R3) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` asks for a value the context does not say exists, such as a step's parameter before a split on `Next` | split first, then `:\|` inside the branch (see Traps) |

---

## Part 1 · `InitInv`

Statement: a state has the fixed preferences `prefs`, the coordinator's recorded votes
`coordVotes` (a map) and decision `coordDec`, each participant's decision `partDec[i]`, and `net`,
the set of every message ever sent. `WF` says `prefs` and `partDec` have length 3. A decision is
an `Option<Decision>`: `None` (not yet), `Some(Commit)` or `Some(Abort)`. The frozen invariant is
`Inv(s)`: some `out` has `DecidedAs(s, out)`, where `out` is a decision that every decision made
so far agrees with (`None` fits while nobody has decided; when nobody has decided and some
preference is No, `Some(Abort)` fits too). Its conjuncts say the recorded votes and the vote
messages are truthful, every decision anywhere (coordinator, participants, decision messages) is
`out` or not made yet, a Commit is the coordinator's and needs all Yes, and an Abort the
coordinator has not made is a No voter's own. `InvSafe` verifies with an empty body. `InitInv` has an `exists` as its **goal**: the verifier
needs the witness.

**R1 · `assert P(t);` before an `exists x :: P(x)` goal** changes the **context**. The verifier
never invents a witness: it only tries terms already in the proof. Asserting `P` at a concrete `t`
puts the term `P(t)` in, and the `exists` follows. A wrong witness fails, and the related location
is the conjunct of `P` that fails at `t`; that tells you what to change. Placeholders: the guide's
`Box(top, side, n)` with two faces, each `Nothing` or `Just(c)` for a `Color` `c`; `Tint(b, k)`
(both faces show `k` or nothing, Red only once the top is Red, Green only once the side is Green);
`OneTint(b)` (some `k` has `Tint(b, k)`).

| Experiment | Verifier |
|---|---|
| probe `assert OneTint(b);` | ✗ unknown |
| probe `assert Tint(b, Nothing);` | ✗ assertion `&& (b.top == Nothing \|\| b.top == k)` |
| off R1 `assert Tint(b, Just(Red));` | ✗ postcondition `exists k: Maybe<Color> :: Tint(b, k)` |

The first probe is the stub's situation: the `exists` is true, but nothing names a `k`. The second
is a wrong witness: the top is Red, so "nothing yet" fails at the top's conjunct.

## Part 2 · `InvStep`

Statement: from `Inv(s)` and one `Next` step from `s` to `s'`, prove `Inv(s')`. Name the witness
`Inv(s)` already has (R2), make the verifier split it into its three values (R3), and give the
new witness (R1). Which new witness depends on the step, but you need not split `Next` to say
so: one disjunction of the candidates lets the verifier make that split itself (R4). W1 does all
of this on the guide's box.

**R2 · `var k: Maybe<Color> :| Tint(b, k);`** changes the **context**. From a known `exists` (a
`requires`, or an earlier fact) it takes a name `k` with `Tint(b, k)` known, and nothing else about
`k`. The name is what you build the next witness from. In the guide `k` is declared first (as
`Nothing`) only so that the file still resolves with the step commented out; the line after the
step, `assert Tint(b.(top := b.side), k);`, is an R1 step built from the name. Placeholders: `b`
with `OneTint(b)` and an unpainted top, `ensures OneTint(b.(top := b.side))`.

| Experiment | Verifier |
|---|---|
| probe `assert Tint(b, k);` | ✗ assertion `&& (b.side == Nothing \|\| b.side == k)` |
| off R2 `k :\| Tint(b, k);` | ✗ assertion `&& (b.top == Nothing \|\| b.top == k)` · ✗ assertion `&& (b.side == Nothing \|\| b.side == k)` |
| probe `assert b.side != Nothing ==> b.side == k;` | ✓ known |

Before the step `k` is still `Nothing`, so the first probe fails wherever the side is painted.
Without the step the R1 line after it is checked at `k == Nothing` and fails at both faces. After
the step, the side shows `k` if it shows anything. In the exercise, `var out: Option<Decision> :|
DecidedAs(s, out);` with the type written; leaving the type out also works there, since
`DecidedAs` fixes it.

**R3 · `assert o.Just? ==> o.get == Red || o.get == Green;`** changes the **context**. The
verifier splits a value of a datatype into its constructors only when it sees the right term:
here, a `Color` into `Red` and `Green` only for a term such as `o.get`. Without that term it does
not even know `o == Nothing || o == Just(Red) || o == Just(Green)` (the first probe), so from
`o != Just(Green)` it cannot conclude `o == Nothing || o == Just(Red)`. The step is true for every
`o`, so it verifies at once; what it adds is the term `o.get`, and after it `o` is split into its
three values (the last probe). Placeholders: `o` and `c` of type `Maybe<Color>` with `o !=
Just(Green)` and `c == Nothing || c == o`, `ensures c == Nothing || c == Just(Red)`.

| Experiment | Verifier |
|---|---|
| probe `assert o == Nothing \|\| o == Just(Red) \|\| o == Just(Green);` | ✗ unknown |
| off R3 `assert o.Just? ==> o.get == Red \|\| o.get == Green;` | ✗ postcondition `ensures c == Nothing \|\| c == Just(Red)` |
| probe `assert o == Nothing \|\| o == Just(Red);` | ✓ known |

In the exercise the old `out` is an `Option<Decision>`, and the step is `assert out.Some? ==>
out.val == Commit || out.val == Abort;`. Writing the three values out instead, `assert out == None
|| out == Some(Commit) || out == Some(Abort);`, fails itself, like the first probe.

**R4 · `assert P(t1) || P(t2) || P(t3);` before an `exists x :: P(x)` goal** changes the
**context**. When the right witness depends on which step happened, you need not pick it: list
every candidate in one disjunction. The verifier splits `Step` into its kinds of step (and the
`if` inside `Side`) by itself, and for each case finds a disjunct that holds; the `exists` then
follows as in R1. Every candidate some case needs must be in the list: drop one and the assert
fails (the probes). A failing disjunction is reported only as "assertion might not hold" at the
assert, with no conjunct to point at. Placeholders: a `Step(b, b')` from a box with no face
painted (`Tint(b, Nothing)`): `Top` paints the top Red, `Side(b, b', x)` paints the side Green when
`x > 0` and otherwise changes only `n`.

| Experiment | Verifier |
|---|---|
| probe `assert Tint(b', Nothing) \|\| Tint(b', Just(Red));` | ✗ unknown |
| probe `assert Tint(b', Nothing) \|\| Tint(b', Just(Green));` | ✗ unknown |
| off R4 `assert Tint(b', Nothing) \|\| Tint(b', Just(Red)) \|\| Tint(b', Just(Green));` | ✗ postcondition `exists k: Maybe<Color> :: Tint(b, k)` |

In the exercise three candidates cover all six steps: the old `out` (`CoordStart`, `CoordRecv`,
`PartLearn`, and `PartVote` by a Yes voter decide nothing), `Some(Commit)` (`CoordCommit`) and
`Some(Abort)` (`CoordAbort`, and `PartVote` by a No voter). `None` in place of `out` also works,
since after R3 the old `out` is one of the three values anyway.

The other route is M127's: split `Next` with `if CoordCommit(s, s') { … } else if …`, name
`PartVote`'s `i` with `:|` and split again on `s.prefs[i] == No`, with one witness per branch and
the R3 fact in each branch that decides. It verifies too, and it is longer. Its one advantage: a
wrong or missing fact in a branch is reported at the conjunct of `DecidedAs` that fails, so when a
disjunction fails and you cannot see why, splitting `Next` shows which step breaks it. You need
the split when a witness depends on a step's parameter from an unbounded type (M127's `Accept(m)`
gives the lock to `m.dst` at `m.epoch`): there is no finite list of candidates to write.

### Worked combination

**W1 · R2 + R3 + R4:** `Step` keeps `OneTint`. Name the old witness `k` (R2), make the verifier
split `k` (R3), then give the candidates (R4): the colour stays `k`, or the top turns Red, or the
side turns Green. Without the R3 fact the disjunction fails although every candidate is there: the
case "`k` is a `Just`" is never split into Red and Green.

| Experiment | Verifier |
|---|---|
| probe `assert Tint(b', k) \|\| Tint(b', Just(Red));` | ✗ unknown |
| off W1 `assert k.Just? ==> k.get == Red \|\| k.get == Green;` | ✗ assertion `assert Tint(b', k) \|\| Tint(b', Just(Red)) \|\| Tint(b', Just(Green));` |
| off W1 `assert Tint(b', k) \|\| Tint(b', Just(Red)) \|\| Tint(b', Just(Green));` | ✗ postcondition `exists k: Maybe<Color> :: Tint(b, k)` |

In the exercise it is the same: without the `out.val` fact, "assertion might not hold" at the
disjunction, once, with no related location.

## Traps

- **`out != Some(Abort)` is known, yet the error stays.** The verifier does not split an
  `Option<Decision>` into `None`, `Some(Commit)` and `Some(Abort)` by itself, so it cannot use
  that one value is ruled out, and it does not even know that `out` is one of the three. Mention
  `out.val`: `assert out.Some? ==> out.val == Commit || out.val == Abort;` (R3), or `match` on
  `out` and assert the disjunction in each case (a `match` with empty cases and the assert
  after it does not help).
- **Empty bodies fail even though every fact is easy.** Without a witness term the verifier has
  nothing to check: the error points at the `exists` line of `Inv`.
- **A failing disjunction does not say which case breaks.** Check each candidate against each
  step on paper (the R4 paragraph lists them), or split `Next` for a moment: each branch's error
  then names the conjunct of `DecidedAs` that fails.
- **A `:|` before a split on `Next` fails.** If you take M127's route, `var i: Node :|
  PartVote(s, s', i);` needs a known `exists`: put it inside `if exists i: Node :: PartVote(s,
  s', i) { … }`. Before that, `Next` is only a disjunction ("cannot establish the existence of LHS
  values that satisfy the such-that predicate").
- **Do not change `InvSafe`.** It is frozen and already proved; the work is the two lemmas after it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Here the usual missing facts are a witness or the split of `out`.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists x :: P(x)` | `assert P(t);` at a concrete `t` | R1 |
| find which part of a wrong witness fails | read the related location: the conjunct of `P` | R1 |
| use a known `exists x :: P(x)` by name | `var x: T :\| P(x);` | R2 |
| split an `Option<D>` value `o` into its values | `assert o.Some? ==> o.val == d1 \|\| o.val == d2;` (true for every `o`) | R3 |
| prove `exists x :: P(x)` when the witness depends on the step | `assert P(t1) \|\| P(t2) \|\| P(t3);`, one disjunct per candidate | R4 |
| prove `Inv && Next ==> Inv'` for an `exists` invariant over a small type | name the old witness, split it, list the candidates | W1 |
| find which step breaks a disjunction | split `Next` (M127): one witness assert per branch | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
