# M103 · Subset construction: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is ghost method **Rn** there (R1 has
two, `R1_member` and `R1_from`). Toggle its step and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

The guide's proofs are ghost methods, not lemmas: the problem bans the word lemma outside its spec
regions, and the ban covers the guide. A ghost method states and proves its contract exactly as a
lemma under `{:induction false}` does: Dafny never applies automatic induction to it. (A lemma may
call only lemmas, so a ghost method cannot stand in for a helper lemma in the exercise.)

**Assumed:** Dafny basics: functions, predicates, lemmas, `requires`/`ensures`, sets (`in`, `*`,
`<=`), sequences and slices `w[1..]`; E101 (an induction on a word whose hypothesis starts from a
new state, under `{:induction false}`). **New here:** a set comprehension over two bound variables,
naming a witness with `:|`, giving the verifier a witness through a membership term, showing a set
non-empty by a member, and an induction whose hypothesis starts from a new **set** of states.

**Words.** A **nondeterministic finite automaton (NFA)** may have several next states for one
state and character: `delta(q, c)` is a set, and there may be several start states. It **accepts**
a word `w` when *some* choice of moves (a **path**) reads `w` from a start state to an accepting
state. A **deterministic finite automaton (DFA)** has exactly one next state. The **subset
construction** (also called determinization) turns an NFA into a DFA whose states are **sets** of
NFA states: from the set `Q`, the character `c` leads to the set of every state some member of `Q`
may move to (`StepSet`). Running this DFA (`DRun`) follows all paths at once, and it accepts when
the set it reaches contains an accepting state. The theorem says the two accept the same words.
**The modeling rules:** states are `nat` and every set of them is a finite Dafny `set<nat>`, but
finiteness of the state space is not modeled (a state may be any `nat`, so the subset DFA has no
`2^k` bound on its states) and only acceptance is compared; the language of the NFA is given
declaratively by `Path` (never through the construction under study); nothing here can fail at run
time.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M103` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, at the opening brace of an `if` | on the path through that `if`'s body, the context does not give the `ensures` | the missing step in that body (a witness, R4/R5, or a call) |
| the same, at the **start** of an `if` line | on the path that **skips** that `if` (its condition false), the `ensures` fails: usually the other direction of an `<==>` | a step before the `if`, often the induction call (R2) |
| a precondition for this call could not be proved (+ related location: this proposition could not be proved, inside `Reach`) | guide only (`R3_far` has a `requires`; no lemma in the exercise does): the call is on a value the context knows nothing about, never chosen with `:\|` | `x :\| P(x);` before the call (R3) |
| assertion might not hold | the asserted fact is not known there | the step that supplies it (a call, or a `:\|`) |
| the result of a set comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'p' | a bound variable of a `set` comprehension has no membership in the range that bounds it (rejected before verification) | bind every variable by a membership: `set q, p \| q in Q && p in F(q) :: p` (R1) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure (here the set argument changes and is not smaller) | `decreases \|w\|` |
| index out of range | `w[0]` where `\|w\| > 0` is not known | put the call inside `if \|w\| > 0` |
| `./check`: `line N: banned for this problem: lemma` | a `lemma` declared outside the spec regions (the checker's message, not Dafny's) | delete the helper lemma and write the induction in `DRunPaths` |
| in a lemma, calls are allowed only to lemmas | a lemma calls a `ghost method` (rejected before verification) | the same: no helper proof, write it in the spec lemma |

---

## Part 1 · `StepSet`

Statement: write the body of `StepSet(n, Q, c)`, the set of every state that some state in `Q` may
move to on `c` (the union of `n.delta(q, c)` over `q` in `Q`). `DRunPaths` (Part 2) pins it: with
any other set, `DRun` does not track exactly the states some path reaches.

### A set comprehension over two variables

**R1 · `set p, r | p in P && r in Moves(p, c) :: r`** changes the **context**: a value `y` is a
member exactly when `y == r` for some `p`, `r` that satisfy the range. Every bound variable needs a
membership in the range (`p in P`, `r in Moves(p, c)`), or Dafny cannot see that the set is finite
and rejects it. Membership the other way round, from a member back to some `p`, is known by itself
(the probe in `R1_from`). To show that a value **is** a member, the inner fact must be a term in
the proof: here `p + 2 in Moves(p, 'R')`. With `s in Moves(p, c)` already in the context (from a
`requires` or a `:|`) nothing more is needed. Placeholders: the frog's `Moves(p: int, c: char):
set<int>`, its image `Image(P, c)` (this comprehension), `P: set<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert p + 2 in Image(P, 'R');` | ✗ unknown |
| off R1 `assert p + 2 in Moves(p, 'R');` | ✗ postcondition `ensures p + 2 in Image(P, 'R')` |
| probe `assert exists p :: p in P && r in Moves(p, c);` | ✓ known |

In the exercise the comprehension collects `p` over `q in Q` and `p in n.delta(q, c)`. The form
`set q <- Q, p <- n.delta(q, c) :: p` means the same and also verifies.

## Part 2 · `DRunPaths`

Statement: `q2 in DRun(n, Q, w) <==> exists q :: q in Q && Path(n, q, w, q2)` for every set `Q`.
This is the **generalized** statement: `SubsetCorrect` needs it only at `Q = n.start`, but
`DRun(n, n.start, w)` unfolds to `DRun` from `StepSet(n, n.start, w[0])`, so an induction needs the
claim for every start set. It carries `{:induction false}`: Dafny's automatic induction would prove
it with an empty body. The empty word needs no step, and neither does the direction "in the set
==> some path" once the induction call is made. The work is the direction "some path ==> in the
set".

### The induction hypothesis from a new set

**R2 · a recursive call from a new set** changes the **context**. `Spread(P, w)` (the
guide's `DRun`) unfolds by itself to a `Spread` on `w[1..]` from `Image(P, w[0])` (the first
probe), so the hypothesis must be about those new sets. The call puts its own `ensures` at
`Image(P, w[0])`, `Image(P2, w[0])` and `w[1..]` into the context. A call with the old sets `P`,
`P2` gives a hypothesis about a `Spread` that never appears in the goal. The proof needs
`decreases |w|`: the set argument changes and is not smaller, so the default measure (the
parameters in order) fails with "cannot prove termination". Placeholders: `R2_mono(P, P2, w)`:
`P <= P2 ==> Spread(P, w) <= Spread(P2, w)`.

| Experiment | Verifier |
|---|---|
| probe `assert Spread(P, w) == Spread(Image(P, w[0]), w[1..]);` | ✓ known |
| probe `assert Image(P, w[0]) <= Image(P2, w[0]);` | ✓ known |
| off R2 `R2_mono(Image(P, w[0]), Image(P2, w[0]), w[1..]);` | ✗ postcondition `ensures Spread(P, w) <= Spread(P2, w)` |

### Naming a witness

**R3 · `s :| P(s);` (assign such that)** changes the **goal**, then the **context**: first the
goal `exists s :: P(s)`, then `P(s)` is known for the chosen `s`, and nothing else about it. It
turns a known `exists` into a name you can pass to a lemma. In the guide the `exists` comes from
unfolding `Reach` in the `requires` (the first probe). In the exercise it comes from an `if` guard
(`if exists q :: … { var q :| …; }`), from unfolding `Path`, from `NAccepts`, and from a
non-empty set (`var q2 :| q2 in A * B;` works where `A * B != {}` is known). One `:|` may name
two values: `var q, q2 :| …;`. The guide declares `s` first only so the step can be toggled; write
`var s :| …;`. Placeholders: `Reach(p, w, r)` (the guide's `Path`), `R3_far(p, w, r)`:
`Reach(p, w, r) ==> r <= p + 2 * |w|`.

| Experiment | Verifier |
|---|---|
| probe `assert exists t :: t in Moves(p, w[0]) && Reach(t, w[1..], r);` | ✓ known |
| probe `assert Reach(s, w[1..], r);` | ✗ unknown |
| off R3 `s :\| s in Moves(p, w[0]) && Reach(s, w[1..], r);` | ✗ precondition `R3_far(s, w[1..], r);` · ✗ precondition `R3_far(s, w[1..], r);` |
| off R3 `R3_far(s, w[1..], r);` | ✗ postcondition `ensures r <= p + 2 * \|w\|` |

Without the `:|`, `s` is just `p`, about which `Reach(s, w[1..], r)` is unknown: the call's
`requires` fails twice, with related locations on two parts of `Reach`'s body.

### Giving the verifier a witness

**R4 · `assert s in Image(P, c);`** changes the **goal** `exists t :: t in Image(P, c) && t > 100`
into a fact about `s`. The verifier never invents a witness: for this `exists` it tries only the
terms `x in Image(P, c)` already in the proof. The assert puts `s` there, and R1 proves it (`s in
Moves(p, c)` is known). In `DRunPaths` the `exists` is the right-hand side of the induction
hypothesis, over `StepSet(n, Q, w[0])`, and the witness is the first move `p`. Placeholders:
`R4_witness(P, c, p, s)` with `p in P && s in Moves(p, c) && s > 100`.

| Experiment | Verifier |
|---|---|
| off R4 `assert s in Image(P, c);` | ✗ postcondition `ensures exists t :: t in Image(P, c) && t > 100` |

## Part 3 · `SubsetCorrect`

Statement: `DAccepts(n, w) <==> NAccepts(n, w)`, where `DAccepts(n, w)` is
`DRun(n, n.start, w) * n.acc != {}`. It follows from `DRunPaths` at `Q = n.start`, with one `if`
per direction, `:|` (R3) to name the states involved, and one more step.

### A set with a member is not empty

**R5 · `assert x in A * B;`** changes the **context**: a set with a member is not empty. The
verifier knows `x in A` and `x in B`, but `A * B != {}` needs the term `x in A * B`. The other way
round, `var y :| y in A * B;` names a member of a set known to be non-empty (R3). Placeholders:
`A B: set<int>`, `x: int`.

| Experiment | Verifier |
|---|---|
| off R5 `assert x in A * B;` | ✗ postcondition `ensures A * B != {}` |

## Worked combinations

**W1 · R3 + R5 (and R1):** one letter, both directions. `Image(P, c) * F != {}` holds exactly when
some `p` in `P` has a jump into `F`. Left to right needs no step (the probe). Right to left: name
`p` and `s` with one `:|` (R3), then assert the member of the intersection (R5; R1 proves that `s`
is in `Image(P, c)`). This is the shape of `SubsetCorrect` for a one-letter word, with no lemma
to call.

| Experiment | Verifier |
|---|---|
| probe `assert exists p, s :: p in P && s in Moves(p, c) && s in F;` | ✓ known |
| off W1 `p, s :\| p in P && s in Moves(p, c) && s in F;` | ✗ assertion `assert s in Image(P, c) * F;` |
| off W1 `assert s in Image(P, c) * F;` | ✗ postcondition `ensures Image(P, c) * F != {} <==> exists p, s :: p in P && s in Moves(p, c) && s in F` |

**W2 · R1 + R2:** `Spread(P + P2, w) == Spread(P, w) + Spread(P2, w)`. Assert that the image of a
union is the union of the images: Dafny proves a set equation member by member from R1 once it is
stated. Then make the call from the two new sets (R2).

| Experiment | Verifier |
|---|---|
| off W2 `assert Image(P + P2, w[0]) == Image(P, w[0]) + Image(P2, w[0]);` | ✗ postcondition `ensures Spread(P + P2, w) == Spread(P, w) + Spread(P2, w)` |
| off W2 `W2_union(Image(P, w[0]), Image(P2, w[0]), w[1..]);` | ✗ postcondition `ensures Spread(P + P2, w) == Spread(P, w) + Spread(P2, w)` |

The exercise combines them: R1 for `StepSet`; R2 + R3 + R4 for `DRunPaths` (the call from the new
set, two `:|`, one witness); W1's shape with a `DRunPaths` call in each branch for
`SubsetCorrect`.

## Traps

- **`{:induction false}` on `DRunPaths`, and `BANNED: lemma`.** Without the attribute, Dafny's
  automatic induction proves `DRunPaths` with an empty body. The attribute covers only the lemma
  it is on: a helper lemma with the same `ensures`, no attribute and an empty body verifies by
  automatic induction, and one call to it would close `DRunPaths`. That is why the header has
  `BANNED: lemma`: `./check` reports `banned for this problem: lemma` at every `lemma` outside
  the spec regions. A `ghost method` helper is no way round it: Dafny rejects the call with "in a
  lemma, calls are allowed only to lemmas". Write the induction in `DRunPaths` itself. A lone
  recursive call is not enough: the "path ==> in the set" direction still needs R3 and R4.
- **Call from the new set.** `DRunPaths(n, Q, w[1..], q2)` verifies as a call but says nothing
  about `DRun(n, StepSet(n, Q, w[0]), w[1..])`, the term the goal unfolds to. The error ("a
  postcondition could not be proved") then appears at the start of the `if exists` line.
- **One bound variable is not enough.** `set p | exists q :: q in Q && p in n.delta(q, c)` is
  rejected before verification: "the result of a set comprehension must be finite …". Put `q`
  among the bound variables: `set q, p | … :: p`.
- **`:|` needs its `exists` known.** Inside `if exists q :: q in Q && Path(n, q, w, q2) { … }` the
  guard supplies it. Before that `if`, the same `:|` fails with "cannot establish the existence
  of LHS values that satisfy the such-that predicate".
- **A witness must be a term.** Knowing `q in Q` and `p in n.delta(q, w[0])` does not by itself
  give `exists p' :: p' in StepSet(n, Q, w[0]) && …`: assert `p in StepSet(n, Q, w[0])` (R4).
  Likewise `q2 in A` and `q2 in B` do not give `A * B != {}` until you assert `q2 in A * B` (R5).
- **`w[0]` needs `|w| > 0`.** The call from the new set goes inside `if |w| > 0`; before it,
  `w[0]` is "index out of range".
- **A probe can see later lines.** The verifier matches quantifiers against terms from the whole
  proof body, not only the lines above the probe. Placed before R4's step, the probe
  `assert exists t :: t in Image(P, c) && t > 100;` verifies, because the step's term
  `s in Image(P, c)` is in the same body. Deleting the step makes the postcondition fail. To
  test whether a step is needed, comment it out; do not probe above it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the image of a set under a set-valued function | `set q, p \| q in Q && p in F(q) :: p` | R1 |
| show a value is in that image | have `p in F(q)` and `q in Q` in the context (a `requires` or `:\|`) | R1 |
| from a member of the image back to its source | nothing: `exists q :: q in Q && p in F(q)` is known | R1 |
| induction when the run changes the start set | `if \|w\| > 0 { L(n, StepSet(n, Q, w[0]), w[1..], q2); … }` | R2 |
| termination when the set argument changes | `decreases \|w\|` | R2 |
| name a value from a known `exists` | `var x :\| P(x);` (or `var x, y :\| …;`) | R3 |
| one direction of an `<==>` | `if A { … }` (the other direction: `if B { … }`) | R3, W1 |
| a witness for `exists t :: t in S && …` | `assert s in S;` | R4 |
| show `A * B != {}` | `assert x in A * B;` | R5 |
| name a member of a non-empty set | `var x :\| x in A * B;` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
