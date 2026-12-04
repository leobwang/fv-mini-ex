# E119 · Write skew under snapshot isolation: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires` and `ensures`, `assert`, `predicate` and
`function`, `if … then … else`, maps `map<K, V>` with literals `map[k := v]`, lookup `m[k]` and
`.Keys`, and subset types `type T = x: X | P(x)`. **New here:** the topic's snapshot-isolation
model (a snapshot read, writes merged at commit, first-committer-wins), proving an `exists` by
giving a witness, which conjuncts make the verifier try the witness, and what it works out by
itself on map literals (merge `+`, disjoint key sets `!!`).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E119` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `exists` in the `ensures`) | the verifier did not try any value that makes the body true | assert the whole body of the `exists` at your witness (R1) |
| assertion might not hold | the asserted fact is false, or not known, at that point; for a witness assert: the witness is wrong | work out the values by hand and pick another witness (R1, W1) |
| value does not satisfy the subset constraints of 'DB' | a literal given the type `DB` lacks key 0 or key 1 | write both keys in the literal (R1's `bad` probe) |

---

## Part 1 · `SkewExists`

Statement: the fixed instance has two doctors and two keys, key 0 "Alice is on call" and key 1
"Bob is on call", with value 1 for yes and 0 for no. `DB` is a `map<nat, int>` that always has keys
0 and 1. `Inv(db)` is the hospital's rule: each value is 0 or 1 and `db[0] + db[1] >= 1`, so at
least one doctor is on call. Transaction `i` (0 is Alice's, 1 is Bob's) reads both keys from the
state `snap` it sees and, if both doctors are on call, writes `i := 0`: `Writes(i, snap)` is that
map of writes (empty when it writes nothing).

- **Serial execution.** `SerialRun(first, db)` runs transaction `first`, merges its writes into
  `db`, and only then runs the other on the result. The given `SerialPreserves` says every serial
  order keeps `Inv`: the second transaction sees one doctor already off call and writes nothing.
- **Snapshot isolation (SI).** Each transaction reads the database as it was when it started (its
  snapshot) and its writes become visible at commit. In `SIRun(db)` both start on the same
  snapshot `db` and both commits are merged: `db + Writes(0, db) + Writes(1, db)`.
- **First-committer-wins (FCW).** SI's commit rule aborts the later of two concurrent
  transactions only if they wrote a common key. `FCWAllows(db)` says the two write sets are
  disjoint, so both commit.

Prove that some `db` satisfies `Inv`, passes `FCWAllows`, and ends with `Inv` false after
`SIRun`. That is **write skew**: each transaction checked the rule on its snapshot, they wrote
different keys, so FCW saw no conflict, and together they broke the rule that every serial order
keeps. The lemma has no parameters, so there is no induction and no `{:induction false}`.

### Proving an `exists`

**R1 · `assert P(t);` before an `exists x :: P(x)` goal** changes the **context**. The verifier
never invents a witness. It tries only values that already occur in the proof, and only inside
the function applications it watches for that `exists` (its *triggers*). Asserting the whole body
at a concrete `r` puts `r` inside all of them, and the `exists` follows. Naming `r` in a `var` is
not enough. Asserting one conjunct may not be either: `Pos(r)` is not watched, because watching
`Pos(x)` would also match `Pos(Dec(r))` and produce `Dec(Dec(r))`, and so on without end. A wrong
witness makes the assert itself fail. A typed local `var r: Reg := …` is checked against the
subset type at once. Placeholders: `Reg` (a store with key 0), `Pos(r)` (`r[0] > 0`), `Dec(r)`
(`r[0]` lowered by one).

| Experiment | Verifier |
|---|---|
| probe `var bad: Reg := map[1 := 1];` | ✗ unknown |
| probe `assert Pos(map[0 := 5]) && !Pos(Dec(map[0 := 5]));` | ✗ assertion `assert Pos(map[0 := 5]) && !Pos(Dec(map[0 := 5]));` |
| off R1 `assert Pos(r) && !Pos(Dec(r));` | ✗ postcondition `ensures exists r: Reg :: Pos(r) && !Pos(Dec(r))` |
| probe `lemma R1_name_only() ensures exists r: Reg :: Pos(r) && !Pos(Dec(r)) { var r: Reg := map[0 := 1]; }` | ✗ postcondition `R1_name_only` |
| probe `lemma R1_one_conjunct() ensures exists r: Reg :: Pos(r) && !Pos(Dec(r)) { var r: Reg := map[0 := 1]; assert Pos(r); }` | ✗ postcondition `R1_one_conjunct` |

The first probe fails with "value does not satisfy the subset constraints of 'Reg'": the literal
has no key 0. The second is a wrong witness: `5 - 1` is still positive. The last two lemmas fail
although `map[0 := 1]` is a correct witness: in `R1_one_conjunct` the assert `Pos(r)` verifies,
and still the verifier never tries `r` for the `exists`.

### Maps on literals

**R2 · map merge `a + b` and disjoint key sets `A !! B`** change nothing by themselves: the
**context** already knows them. `a + b` has the keys of both, and on a shared key the right map
wins. `A !! B` says the sets `A` and `B` have no common member, so `a.Keys !! b.Keys` says two
maps write different keys. On literals, and on functions applied to literals (an `if` included),
the verifier works the values out with no step. This entry has no step; every probe is either
known or false. Placeholders: `r: Reg`, `Halve(r)` (writes `0 := r[0] / 2` when `r[0] >= 2`,
nothing otherwise).

| Experiment | Verifier |
|---|---|
| probe `assert (r + map[0 := 7])[0] == 7;` | ✓ known |
| probe `assert (map[0 := 7] + r)[0] == 7;` | ✗ unknown |
| probe `assert (r + map[])[0] == r[0];` | ✓ known |
| probe `assert map[0 := 1].Keys !! map[1 := 1].Keys;` | ✓ known |
| probe `assert map[0 := 1].Keys !! map[0 := 2].Keys;` | ✗ unknown |
| probe `assert Halve(map[0 := 6]) == map[0 := 3];` | ✓ known |
| probe `assert Halve(map[0 := 1]).Keys == {};` | ✓ known |

The second probe is false in general: `r` already has key 0, and the right map wins. The fifth is
false: both maps write key 0.

### Worked combinations

**W1 · R1 + R2:** computing two writes from one state is not the same as running them one after
the other. On `p = {0: 1, 1: 2}`, `Both` (both writes computed from `p`, then merged) swaps the
registers, while `OneThenOther` (the second write computed from the first one's result) copies
register 1 into both. The values are worked out by themselves (R2); the `exists` needs the assert
(R1). A state with equal registers is no witness: both runs leave it unchanged. Placeholders:
`Pair` (a store with keys 0 and 1), `Both(p)`, `OneThenOther(p)`.

| Experiment | Verifier |
|---|---|
| probe `assert Both(p) == map[0 := 2, 1 := 1];` | ✓ known |
| probe `assert OneThenOther(p) == map[0 := 2, 1 := 2];` | ✓ known |
| off W1 `assert Both(p) != OneThenOther(p);` | ✗ postcondition `ensures exists p: Pair :: Both(p) != OneThenOther(p)` |
| probe `lemma W1_equal_registers() ensures exists p: Pair :: Both(p) != OneThenOther(p) { var p: Pair := map[0 := 3, 1 := 3]; assert Both(p) != OneThenOther(p); }` | ✗ assertion `W1_equal_registers` |

The exercise is W1 with the problem's own runs: find the one starting state where both
transactions write, and assert the `exists` body there.

## Traps

- **The verifier never invents a witness.** An empty body, or `var db: DB := …;` alone, fails
  with "a postcondition could not be proved on this return path" on the `exists`, even with the
  right `db`.
- **Assert the whole body, not one conjunct.** `assert Inv(db);` verifies and still does not make
  the verifier try `db`: `Inv(x)` is not one of the terms it watches, since it would also match
  `Inv(SIRun(db))` and loop (R1's `R1_one_conjunct`). One assert of all three conjuncts at `db`
  works.
- **Not every rule-abiding state is a witness.** If one doctor is already off call, neither
  transaction writes, `SIRun(db) == db`, and the assert fails with "assertion might not hold".
- **Why `Inv` bounds the values.** With `Inv` only `x + y >= 1` over all integers, a serial run
  can break it too (start at `x = 5, y = -3`: both transactions see `x + y >= 2`, and Alice
  writes `x := 0`), so `SerialPreserves` would be false and the anomaly would not be specific to
  SI. That is why each value is 0 or 1.
- **FCW is not the problem here.** The two write sets are `{0}` and `{1}`: they never overlap, so
  `FCWAllows` holds for every `db`. FCW stops lost updates (two writes to one key), not write skew.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `exists x :: P(x)` | `var t: T := …;` then `assert P(t);` with the whole body of the `exists` | R1 |
| a value of a subset type with required keys | `var db: DB := map[0 := 1, 1 := 1];` (checked at once) | R1 |
| check a witness is right | the same `assert`: a wrong witness gives "assertion might not hold" | R1 |
| look up a merge `a + b` | nothing: the right map wins on a shared key | R2 |
| two write maps touch different keys | `a.Keys !! b.Keys` (known on literals) | R2 |
| the value of a function on a literal | nothing: `assert F(map[…]) == map[…];` verifies by itself | R2 |
| snapshot run vs serial run | writes computed from one state and merged, vs computed from the previous result | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
