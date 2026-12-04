# H091 · LSM write path and compaction refine a map: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive ghost functions, sequences and
slices `s[..k]`, `s[k..]`, maps, datatypes and `match`; M155's model: `Apply` lays a run over a
map, `Logical` folds a stack of runs from the oldest, and a `Del` hides every older value.
**New here:** a state machine whose steps are refined by a map, induction on the front part of a
concatenation under `{:induction false}`, reshaping a sequence into `p + t` so a lemma applies,
map equalities the verifier proves alone, stepping-stone asserts for a recursive function on a
literal sequence, `match` in a lemma with a catch-all case, and a witness for an `exists`.

**The LSM write path.** An LSM tree (LevelDB, RocksDB, Cassandra) never updates data in place.
Every write, and every delete, goes into the **memtable**, an in-memory run; a delete writes a
**tombstone** (`Del`) rather than removing anything, since older runs on disk may still hold the
key. A **flush** writes the memtable out as the newest on-disk run (an SSTable) and starts an
empty one. Over time the runs pile up, and reads must look through all of them, so a
**compaction** merges runs into fewer: on a key both runs hold, the newer entry wins. A merged
run may keep its tombstones or drop them. Dropping one is safe only when no older run can hold
the key: otherwise the older value comes back to life. LevelDB drops a deletion marker during
compaction only when `IsBaseLevelForKey` says no deeper level holds the key, and RocksDB drops
tombstones only at the bottommost level. The exercise proves both halves: compaction anywhere
keeps the stored map, garbage collection at the bottom keeps it, and garbage collection with an
older run below can change it.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H091` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that point (the body's `{`, the `if`/`else` or the `case` whose branch ends there) the context does not imply that `ensures` | the lemma call or `assert` that supplies the missing fact: the induction hypothesis, a reshaping, a stepping stone, a milestone |
| a precondition for this call could not be proved (+ related location: the `requires`) | a lemma is called where its `requires` is not known; in `BottomAt`, `Logical(t1) == Logical(t2)` for two short literal stacks | a stepping stone before the call (R4) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| missing case in match statement: Flush (also `Delete(_)`, `Write(_, _)`; before verification) | a `match` on `op` without a case for every constructor and no `case _ =>` | add the catch-all `case _ =>` (R5) |

---

## Part 1 · `StepRefines`

Statement: for every state `s` and every operation `op` that `Enabled` allows, the map that
`Step(s, op)` stores is `AbsStep(Abs(s), op)`: a `Write(k, v)` sets `k` to `v`, a `Delete(k)`
removes `k`, and `Flush`, `Compact(i)` and `CompactBottom` change nothing. That is a refinement:
each step of the LSM tree is a step (or a stutter) of the plain map.

**The model.** `Abs(s)` is `Logical([s.mem] + s.runs)`: the memtable is read as the newest run.
`Merge(s, i, gc)` replaces runs `i` and `i + 1` by the single run `s.runs[i + 1] + s.runs[i]`
(map override: the right operand, the newer run `i`, wins on a shared key), passed through
`Live` (keep only the `Put` entries) when `gc` holds. `Compact(i)` is `Merge(s, i, false)`;
`CompactBottom` is `Merge(s, |s.runs| - 2, true)`, the two oldest runs. The milestones split the
proof:

- **`LogicalFrame`**: `Logical(p + t)` depends on `t` only through `Logical(t)`. Induction on `p`.
- **`CompactAt`**: merging runs `i` and `i + 1` keeps `Abs`. One `LogicalFrame` call, at the part
  of the stack above the pair.
- **`BottomAt`**: merging the two oldest runs with `gc` keeps `Abs`. The same, plus a stepping
  stone.

From those, `StepRefines` is a `match` on `op`.

### Induction on the front part

**R1 · induction on `a` in `a + b`, under `{:induction false}`** changes the **context** twice.
The recursive call at `a[1..]` adds the induction hypothesis about `a[1..] + b`. But
`Total(a + b)` unfolds to `(a + b)[0] + Total((a + b)[1..])`, and the verifier does not see that
`(a + b)[1..]` is `a[1..] + b`: an extensionality assert says so, and only then does the
hypothesis match. When `a` is empty, `a + b` is `b`: one more extensionality assert. The
attribute turns off Dafny's own induction, so the hypothesis is the call you write; without it
the call would be redundant. Placeholders: `a b: seq<int>`, `Total(xs)` = the sum of `xs`,
peeling off the front like `Logical`.

| Experiment | Verifier |
|---|---|
| probe `assert (a + b)[0] == a[0];` | ✓ known |
| off R1 `assert (a + b)[1..] == a[1..] + b;` | ✗ postcondition `ensures Total(a + b) == Total(a) + Total(b)` |
| off R1 `R1_total_append(a[1..], b);` | ✗ postcondition `ensures Total(a + b) == Total(a) + Total(b)` |
| off R1 `assert a + b == b;` | ✗ postcondition `ensures Total(a + b) == Total(a) + Total(b)` |

`LogicalFrame` is this induction with `Logical` for `Total`, run on two stacks at once: the step
for `p + t1` and the step for `p + t2`, in both branches. The first two errors point at
`if |a| > 0 {`, the third at `} else {`.

### Reshaping a stack

**R2 · `assert s == p + t;`** changes the **context**. A lemma about `p + t` says nothing about
`s` until the verifier knows `s` is `p + t`. It never rewrites `s` into that shape by itself,
except for the plain split `s[..i] + s[i..] == s`. After the assert, every fact about
`Total(p + t)` is a fact about `Total(s)`. Placeholders: `s: seq<int>`, `i + 1 < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert s[..i] + s[i..] == s;` | ✓ known |
| probe `assert Total(s) == Total(s[..i]) + Total([s[i], s[i + 1]] + s[i + 2..]);` | ✗ unknown |
| off R2 `assert s == s[..i] + ([s[i], s[i + 1]] + s[i + 2..]);` | ✗ postcondition `ensures Total(s) == Total(s[..i]) + s[i] + s[i + 1] + Total(s[i + 2..])` |

In the exercise both stacks need it: `[s.mem] + Merge(s, i, false).runs` and `[s.mem] + s.runs`,
each written as `p + (its t)` with `p = [s.mem] + s.runs[..i]`.

### Maps compared key by key

**R3 · map equality** changes nothing you write: the verifier checks it key by key, with no step.
A map comprehension such as `Over` (the exercise's `Apply`) says for every key whether it is in
the result and with which value, so two maps built from comprehensions, updates `m[k := v]`,
removals `m - {k}` and overrides `a + b` are compared on their own. Laying two sheets one after
the other is laying their override; changing the newest sheet changes the ledger at that key
only; an empty newest sheet changes nothing; a sheet over the empty ledger ignores its `Vacate`
entries. Placeholders: `m: map<int, int>`, `a b: map<int, Tag>` (change sheets for lockers,
`Tag = Assign(id) | Vacate`), `xs` a pile of sheets, newest first, `Ledger(xs)` its fold.

| Experiment | Verifier |
|---|---|
| probe `assert Over(Over(m, a), b) == Over(m, a + b);` | ✓ known |
| probe `assert Ledger([b + a] + xs) == Ledger([a, b] + xs);` | ✓ known |
| probe `assert Ledger([a[k := Assign(v)]] + xs) == Ledger([a] + xs)[k := v];` | ✓ known |
| probe `assert Ledger([a[k := Vacate]] + xs) == Ledger([a] + xs) - {k};` | ✓ known |
| probe `assert Ledger([map[]] + xs) == Ledger(xs);` | ✓ known |
| probe `assert Over(map[], map[k := Vacate]) == map[];` | ✓ known |

In the exercise these are the `Write`, `Delete` and `Flush` cases of `StepRefines` (no step), and
the pair merge inside `CompactAt`. Runs are stored newest first, so the pair is
`[newer, older]` and the merged run is `older + newer`: `Logical([older + newer] + rest)` equals
`Logical([newer, older] + rest)` with no step, so it can be passed to `LogicalFrame` directly.

### Stepping stones on literal sequences

**R4 · `assert F([y]) == …;`** changes the **context**. A recursive function on a literal
sequence does not always unfold all the way: the verifier does not get from
`Total([xs[0], xs[1]])` to `xs[0] + xs[1]` alone. Asserting the level below, `Total([xs[1]])`,
lets it finish. Build a fact about a longer literal from the bottom up, one level per assert.
Placeholders: `xs: seq<int>` with `|xs| >= 2`.

| Experiment | Verifier |
|---|---|
| probe `assert Total([xs[0], xs[1]]) == xs[0] + xs[1];` | ✗ unknown |
| off R4 `assert Total([xs[1]]) == xs[1];` | ✗ postcondition `ensures Total([xs[0], xs[1]]) == xs[0] + xs[1]` |

In `BottomAt`, with `n = |s.runs|`, `t2` is the two-run literal
`[s.runs[n - 2], s.runs[n - 1]]`, and `Logical(t1) == Logical(t2)` is not known until `Logical([s.runs[n - 1]])` has been asserted
equal to `Apply(map[], s.runs[n - 1])`. Without it the `LogicalFrame` call fails its `requires`.

### One goal per operation

**R5 · `match c` in a lemma** changes the **goal list**: one goal per constructor, each with `c`
equal to that constructor known. A case the verifier proves alone needs an empty body, and
`case _ =>` collects all of those; only the case that needs a lemma gets one. Without the
catch-all, every constructor needs its own case: in `StepRefines`, deleting `case _ =>` gives
"missing case in match statement" for `Flush`, `Delete(_)` and `Write(_, _)`, before
verification.
Placeholders: `Cmd = Push(n) | Clear | Twice`, `Do(xs, c)` the list after `c`, `Effect(t, c)`
what `c` does to the total.

| Experiment | Verifier |
|---|---|
| off R5 `case Twice => R1_total_append(xs, xs);` | ✗ postcondition `ensures Total(Do(xs, c)) == Effect(Total(xs), c)` |
| probe `assert !c.Twice?;` | ✓ known |

The probe sits in `case _ =>`: there the verifier knows that `c` is not a case listed above.

### Worked combination

**W1 · R1 + R2:** merging two neighbours of a list into their sum keeps the total. Name the part
before the pair (`p`) and the part after it (`rest`). R1's lemma at `p`, once for each list,
gives both totals as `Total(p)` plus the total of the tail; two reshaping asserts (R2) say that
each list is `p + (its tail)`.

| Experiment | Verifier |
|---|---|
| off W1 `R1_total_append(p, [s[i] + s[i + 1]] + rest);` | ✗ postcondition `ensures Total(s[..i] + [s[i] + s[i + 1]] + s[i + 2..]) == Total(s)` |
| off W1 `R1_total_append(p, [s[i], s[i + 1]] + rest);` | ✗ postcondition `ensures Total(s[..i] + [s[i] + s[i + 1]] + s[i + 2..]) == Total(s)` |
| off W1 `assert s[..i] + [s[i] + s[i + 1]] + s[i + 2..] == p + ([s[i] + s[i + 1]] + rest);` | ✗ postcondition `ensures Total(s[..i] + [s[i] + s[i + 1]] + s[i + 2..]) == Total(s)` |
| off W1 `assert s == p + ([s[i], s[i + 1]] + rest);` | ✗ postcondition `ensures Total(s[..i] + [s[i] + s[i + 1]] + s[i + 2..]) == Total(s)` |

`CompactAt` has the same shape with one difference: `Total` is additive, so W1 calls R1's lemma
twice and adds, while `Logical` is not, so `CompactAt` calls `LogicalFrame` once with both tails,
whose `Logical`s are equal by R3.

## Part 2 · `MidGCUnsound`

Statement: there is a state `s` and a position `i` with a run older than the pair (`i + 2 <
|s.runs|`) where merging runs `i` and `i + 1` with `gc` changes `Abs`. This is the reason
`CompactBottom` is the only garbage-collecting step.

### A witness for an exists

**R6 · an `exists` in an `ensures`** changes the **goal**: the verifier must find values for the
bound variables, and it tries only terms already in the proof. It never invents a witness. Name
one and assert the body at it; then the `exists` follows. Placeholders: `xs = [1]`, `i = 0`.

| Experiment | Verifier |
|---|---|
| probe `assert Total(xs) == 1;` | ✓ known |
| off R6 `assert Total(xs[..0] + xs[1..]) != Total(xs);` | ✗ postcondition `ensures exists xs: seq<int>, i: nat :: i < \|xs\| && Total(xs[..i] + xs[i + 1..]) != Total(xs)` |

### Worked combination

**W2 · R6 + R4:** a `Vacate` sheet that is not the oldest matters: throwing it away lets the
assignment under it show again. The witness is a `Vacate` for locker 1 over a sheet assigning
locker 1. The asserts name the witness terms (R6) and build the facts from literal piles step by
step (R4): the pile without sheet 0, as a literal, and locker 1's absence from the whole pile.
The probe shows the other fact, locker 1 present in the shorter pile, is then known.

| Experiment | Verifier |
|---|---|
| off W2 `assert sheets[..0] + sheets[1..] == [later];` | ✗ postcondition `ensures exists sheets: seq<map<int, Tag>>, i: nat ::` |
| probe `assert 1 in Ledger([later]);` | ✓ known |
| off W2 `assert 1 !in Ledger(sheets);` | ✗ postcondition `ensures exists sheets: seq<map<int, Tag>>, i: nat ::` |

`MidGCUnsound` needs one more level: with an empty memtable over three runs, the merged state's
runs as a literal (`[map[], oldest]` and the unsimplified `[Live(…), oldest]` both work), the key
present in `Logical` of the oldest run alone, and the key absent from `Logical(s.runs)`, the three
runs **without** the memtable. Each of the three asserts is needed.

A stepping stone must name the term the verifier unfolds to. `Abs(s)` unfolds one level to
`Apply(Logical(([s.mem] + s.runs)[1..]), s.mem)`, and the verifier does not rewrite
`([s.mem] + s.runs)[1..]` into `s.runs` by itself. So the usable fact is about `Logical(s.runs)`,
one level below the stack you first think of. Measured on the solution:

| Absence stone | Verifier |
|---|---|
| `assert 1 !in Logical(s.runs);` | ✓ lemma verifies |
| `assert 1 !in Logical([s.mem] + s.runs);` | the assert ✓, the lemma ✗ postcondition `ensures exists s: LSM, i: nat :: …` |
| `assert 1 !in Abs(s);` | ✗ assertion might not hold, and ✗ the same postcondition |
| none | ✗ the same postcondition |

A missing stone and a misplaced one give the same error, and a misplaced one still passes as an
assert. When the lemma fails with all stones passing, check each one's depth.

## Traps

- **Garbage collection is not compaction.** `Merge(s, i, true)` with an older run below drops a
  tombstone that was hiding an older value, which comes back: that is `MidGCUnsound`. Only
  `CompactBottom` collects garbage. A two-run witness for `MidGCUnsound` fails twice over: it
  breaks `i + 2 < |s.runs|`, and with no older run the merge is safe (`BottomAt`).
- **Which run wins.** `s.runs[i + 1] + s.runs[i]`: the right operand of a map override wins, and
  run `i` is the newer one. The spec fixes this. In a helper of your own, the reversed override
  is a different run: `Logical([r0 + r1] + rest) == Logical([r0, r1] + rest)` (older `r1` on the
  right) fails with "assertion might not hold", because it is false when both runs hold a key.
- **The reshaping asserts are needed even though they look trivial.** Without either of them in
  `CompactAt` or `BottomAt`, `LogicalFrame`'s conclusion speaks about `p + t`, which the verifier
  does not match with `[s.mem] + …` (R2): the postcondition error at the opening brace.
- **`BottomAt` needs a stepping stone that `CompactAt` does not.** In `CompactAt` both stacks end
  in `rest`, and the verifier relates them with no step. In `BottomAt`, `t2` is a bare two-run
  literal, and its `Logical` does not unfold far enough by itself (R4). The symptom is "a
  precondition for this call could not be proved" at `LogicalFrame`, not a postcondition error.
- **A stepping stone at the wrong depth passes and does not help.** In `MidGCUnsound`,
  `assert 1 !in Logical([s.mem] + s.runs);` verifies, yet the lemma fails with the postcondition
  error, exactly as with no stone. The fact the unfolding of `Abs(s)` uses is about
  `Logical(s.runs)`: the verifier does not turn `([s.mem] + s.runs)[1..]` into `s.runs` alone.
- **`{:induction false}` is on `LogicalFrame`** so that its stub fails and its induction
  hypothesis is a call you write. Without the attribute, Dafny's automatic induction proves it
  from the four extensionality asserts alone, and the recursive call is redundant.
- **`Write`, `Delete` and `Flush` need no step.** It is tempting to prove a lemma per operation.
  The verifier unfolds `Abs` one level and compares the maps key by key by itself (R3): leave
  them to `case _ =>`.
- **`Apply`, `Logical` and `Abs` are ghost.** They may appear in lemmas, asserts and specs, never
  in compiled functions like `Step`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on the front part of `p + t` | `if \|p\| > 0 { assert (p + t)[1..] == p[1..] + t; L(p[1..], t); } else { assert p + t == t; }` | R1 |
| the hypothesis as a call you write | `lemma {:induction false} L(…) … decreases \|p\|` | R1 |
| use a lemma about `p + t` on a stack `s` | `assert s == p + t;` | R2 |
| map update, removal, override, two runs laid in turn | nothing: compared key by key | R3 |
| a recursive function on a short literal | `assert F([y]) == …;` first, then the longer one | R4 |
| a case split over operations | `match op case A(x) => L(x); case _ =>` | R5 |
| prove an `exists` | name a witness, `assert` the body at it | R6 |
| `Logical` of a stack is fixed by the part below a point | `LogicalFrame(p, t1, t2)` with `Logical(t1) == Logical(t2)` | W1 |
| a fact about a literal witness | stepping stones from the bottom up | W2 |
| a stone the unfolding of `Abs(s)` can use | `assert … Logical(s.runs) …;`, not `Logical([s.mem] + s.runs)` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
