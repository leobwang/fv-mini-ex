# E133 · Find the race in a warp-synchronous tail: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** E013 and E041 (set comprehensions), E016 (asserting a witness for an `exists`), E019
(datatypes) and Dafny basics: lemmas, `ensures`, predicates. **New here:** proving that a
concrete value is in a comprehension whose term is a named function, and refuting a `forall`
over pairs of set members by naming two members. Domain: the GPU race model that the rest of
topic 19 uses (an `Access` datatype, `Conflict`, `RaceFree` over a phase's set of accesses), and
why the pre-Volta warp-synchronous reduction tail is racy.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E133` checks that. To try a step of the
SKELETON on the exercise itself, copy `problem.dfy` to a scratch file and run
`tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the lemma the context does not imply the `ensures`. In a lemma with no `return` it is reported at the body's opening `{` | under `!RaceFree(..)`: put two conflicting accesses into the proof (R2); one is not enough |
| assertion might not hold | the asserted fact is not known there | a membership `v in S` written with plain numbers: write `v` in the comprehension's own form, with the named function (R1) |
| Warning: Could not find a trigger for this quantifier | a comprehension or `forall` you wrote has only arithmetic in its term, such as `Access(t, t + 8, false)`. Warnings fail the checker | name the arithmetic as a function, as the spec does with `Wr` and `Rd` |

---

## Part 1 · `Racy`

Statement: an `Access(tid, addr, write)` is thread `tid` reading (`write == false`) or writing
(`write == true`) shared address `addr`. Two accesses `Conflict` when the threads differ, the
address is the same, and at least one is a write. A phase (the accesses between two barriers) is
`RaceFree` when no two of its accesses conflict. `TailStep8()` is the phase of the warpReduce
line `sdata[tid] += sdata[tid + 8];` for the 32 lanes of one warp: lane `t` writes `Wr(t) = t`
and reads `Rd(t) = t + 8`. It is the union of two comprehensions, the writes and the reads.
Prove that it is not `RaceFree`. The point of the model: on GPUs since Volta, the lanes of a warp
do not run in lockstep, so with no `__syncwarp` one lane may write `sdata[8]` before or after
another lane reads it, and the result depends on the schedule.

### Membership

**R1 · membership in `set k | R(k) :: F(k)`** changes the **context**. The verifier knows that
`y` is a member exactly when `y == F(t)` for some `t` with `R(t)`. It finds that `t` only from a
term `F(t)` already in the proof, so `9 in Squares()` is not known by itself while
`Sq(3) in Squares()` is. Mentioning `Sq(3)` puts the term in. For a datatype value the same holds
for each field that the comprehension computes: `Car(2, Home(2))` is found in `Lot()`, `Car(2, 4)`
is not, although the two are equal. A union `A + B` adds no difficulty: membership in it is
membership in `A` or in `B`. Placeholders: `Sq(k) = k * k`, `Squares()` over `k = 0 .. 4`.

| Experiment | Verifier |
|---|---|
| probe `assert Sq(3) in Squares();` | ✓ known |
| off R1 `assert Sq(3) == 9;` | ✗ postcondition `ensures 9 in Squares()` |

### Refuting a pairwise forall

**R2 · refuting `forall x, y :: x in S && y in S ==> P(x, y)`** changes the **context**. To show
it is false, the verifier needs two members `x`, `y` with `!P(x, y)`. It never searches `S`: it
tries the `forall` only on members already in the proof. Asserting both memberships puts the pair
in, and the `forall` fails there. One member is not enough. `RaceFree` has exactly this shape,
with `!Conflict(a, b)` for `P`. Placeholders: `NoNeighbors(S)` (no two members are consecutive
integers), refuted on `Squares()` by the pair `0, 1`.

| Experiment | Verifier |
|---|---|
| probe `assert 0 in Squares();` | ✗ unknown |
| off R2 `assert Sq(0) in Squares();` | ✗ postcondition `ensures !NoNeighbors(Squares())` |
| off R2 `assert Sq(1) in Squares();` | ✗ postcondition `ensures !NoNeighbors(Squares())` |

The probe is R1 again: `0` is `Sq(0)`, but the verifier does not see that without the term.

### Worked combination

**W1 · R1 + R2 on datatype values:** find the clash in a parking lot. `Car(owner, spot)`;
resident `p` parks at home in `Home(p) = 2p` and as a guest in `Guest(p) = p + 3`; `Lot()` is
the union of both comprehensions for residents `0 .. 3`; two cars `Clash` when different
residents use one spot. Work out the pair on paper (resident 1's guest spot and resident 2's home
spot are both 4), then assert both cars in the comprehension's own form.

| Experiment | Verifier |
|---|---|
| probe `assert Car(2, 4) in Lot();` | ✗ unknown |
| probe `assert Clash(Car(3, Home(3)), Car(3, Guest(3)));` | ✗ unknown |
| off W1 `assert Car(2, Home(2)) in Lot();` | ✗ postcondition `ensures !NoClash(Lot())` |
| off W1 `assert Car(1, Guest(1)) in Lot();` | ✗ postcondition `ensures !NoClash(Lot())` |

The second probe is a pair that shares a spot (`Home(3) == Guest(3) == 6`) but not a clash: both
cars belong to resident 3, and `Clash` asks for different owners. In the exercise, `Conflict`
likewise asks for different threads and at least one write. The exercise is W1 with accesses for
cars: the writes and the reads are the two comprehensions, and the pair is one lane's read and
another lane's write of the same address.

## Traps

- **Write the witness in the comprehension's form.** `Access(0, 8, false)` equals
  `Access(0, Rd(0), false)`, but `assert Access(0, 8, false) in TailStep8();` gives "assertion
  might not hold": without the term `Rd(0)` the verifier does not find lane 0 (R1).
- **A race is a pair.** Asserting one access is in the phase refutes nothing; the postcondition
  error stays until both accesses of a conflicting pair are in the proof (R2).
- **Not every pair conflicts.** Lane 0's write (address 0) and lane 0's read (address 8) are both
  in the phase, but they are one thread at two addresses. Two reads of one address never conflict
  either. With such a pair both asserts hold and the postcondition still fails.
- **One assert also works.** `assert Conflict(a, b);` with both accesses written in the
  comprehension's form mentions both terms at once, and the postcondition follows. The two
  membership asserts say the same thing more plainly.
- **The named address functions are not decoration.** `Wr` and `Rd` exist because
  `set t | 0 <= t < WARP :: Access(t, t + 8, false)` has no trigger ("Could not find a trigger
  for this quantifier"), and warnings fail the checker. Name the arithmetic in any comprehension
  you write yourself.
- **The model is a subset.** One warp, shared memory only, one line of the tail as one phase.
  The real tail also reads `sdata[tid]` (its own address, so never a conflict with itself) and has
  the lines for offsets 32, 16, 4, 2 and 1; this lemma needs only the offset-8 line. The fix in
  real code is `__syncwarp()` between the read and the write, or warp shuffles.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a concrete value is in `set k \| R(k) :: F(k)` | `assert F(t) in S;` with the named function, not its value | R1 |
| the verifier knows `F(t) == v` | `assert F(t) == v;` (mentions the term `F(t)`) | R1 |
| membership in a union `A + B` | as for `A` or for `B`; no extra step | R1 |
| refute `forall x, y :: x in S && y in S ==> P(x, y)` | assert two members `x`, `y` with `!P(x, y)` | R2 |
| refute `RaceFree(ph)` | assert a read and a write by different threads at one address are in `ph` | R2, W1 |
| a conflict | different `tid`, same `addr`, at least one `write` | W1 |
| a comprehension term with arithmetic | name it: `function Rd(t: int): int { t + 8 }`, then `Access(t, Rd(t), false)` | |
| try a SKELETON step on the exercise | copy `problem.dfy`, then `tools/check-file <copy>` | |
