# E112 · Read through a memtable: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions with `requires`/`ensures`, `if-then-else` expressions,
datatypes, maps and map literals `map[k := v]`. **New here:** the map lookup `m[k]` and the
membership test `k in m` that guards it, a `match` expression on a looked-up datatype value (and
the field read `s.room` it replaces), a user-defined option type, a chain of tests whose order is
a priority, and the storage-engine model that every problem of this topic shares: int keys and
values, `Entry = Put(v) | Del` with `Del` a tombstone, and a newer layer that shadows an older one.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the error it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E112` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the value on the branch the error points to breaks that `ensures` | the right value on that branch, or a case or test of its own for that situation (R2, R3) |
| element might not be in domain | a lookup `m[k]` where `k in m` is not known | put the lookup behind the test: `if k in m then … m[k] … else …` (R1) |
| destructor 'v' can only be applied to datatype values constructed by 'Put' | a field read `e.v` where `e.Put?` is not known | a `match` with `case Put(v) =>` (R2), or a test `e.Put?` first |
| missing case in match expression: Del | the `match` has no case for that constructor | add `case Del => …`, or a `case _ => …` last (R2) |
| assertion might not hold | the asserted fact is not known there (or is false) | the step that would supply it |

---

## Part 1 · `Read`

Statement: a key-value store with int keys and int values keeps its newest writes in memory and
its older data on disk, as a log-structured merge (LSM) store such as LevelDB or RocksDB does. The
in-memory table is the **memtable**, `mem: map<int, Entry>`. Each key it holds carries the latest
operation on that key: `Put(v)`, "last written with value `v`", or `Del`, "deleted". A delete is
not a removal from `mem`: it is a **tombstone**, an entry that records the deletion, because the
disk table `disk: map<int, int>` may still hold an older value for that key, and the disk is not
rewritten on every delete. A read asks the newer layer first. `Read(mem, disk, k)` is the key's
current value as an `Option<int>`: `Some(v)` for a value, `None` (no value) for a deleted key or
one never written. The four `ensures` pin `Read` exactly: `Put(v)` in `mem` gives `Some(v)`, `Del`
in `mem` gives `None` whatever the disk says, and only for a key absent from `mem` does the disk
decide. Later problems of this topic declare `Option` and `Entry` again, byte for byte, and stack
many such layers (sorted runs, newest first) in the LSM read and write paths.

### Looking up a key

**R1 · `m[k]` (a map lookup)** changes the **goal**: it adds `k in m` at the place it is written.
The test `k in m` itself is always allowed, and behind it (`if k in m then m[k] else …`) the
lookup is legal. After `m[k := v]`, `k` is a key with value `v`. Placeholders: `m: map<int, int>`,
`k: int`, in the lemma `R1_lookup(m, k)`.

| Experiment | Verifier |
|---|---|
| probe `var p := m[k];` | ✗ "element might not be in domain" |
| probe `var p := if k in m then m[k] else 0;` | ✓ known |
| probe `assert k in m[k := 5] && m[k := 5][k] == 5;` | ✓ known |

The first probe fails on the lookup itself, before any `ensures` is considered: an unknown key has
no value to read.

### Splitting on the entry

**R2 · `match e { case C(x) => … case _ => … }`** (a `match` expression on a datatype value)
changes the **goal list**: one branch per case, and every `ensures` is a goal on every branch. In
`case Desk(r)`, `e == Desk(r)` is known and `r` names the field. `case _` catches every
constructor not listed above it. A field read `s.room` outside such a case adds the goal
`s.Desk?`. A user-defined option type is an ordinary datatype: `Just(7).x == 7` and
`Just(7) != Nothing` are known with no step. Placeholders: the guide's
`datatype Status = Desk(room: int) | Away`, `R2_RoomOr(s, d)` (the room, or the default `d`), and
the lemma `R2_cases(s)` for the probes, with the guide's `datatype Maybe<T> = Nothing | Just(x: T)`.

| Experiment | Verifier |
|---|---|
| off R2 `case Desk(r) => r` | ✗ postcondition `ensures s.Desk? ==> R2_RoomOr(s, d) == s.room` |
| probe `var r := s.room;` | ✗ "destructor 'room' can only be applied to datatype values constructed by 'Desk'" |
| probe `var r := if s.Desk? then s.room else 0;` | ✓ known |
| probe `assert !s.Desk? ==> s.Away?;` | ✓ known |
| probe `assert Just(7).x == 7 && Just(7) != Nothing;` | ✓ known |

Without the step, `Desk` falls into `case _ => d`, and the error points there. The fourth probe
is why two constructors need no third case: ruling one out decides the other.

### Asking the layers in order

**R3 · `if c1 then e1 else if c2 then e2 else e3`** (a chain of tests) changes the **context**:
`e2` is checked knowing `!c1`, and `e3` knowing `!c1 && !c2`. So the first test that holds
decides, and the order of the tests is a priority: here map `a` overrides map `b`. Placeholders:
`a b: map<int, int>`, `R3_First(a, b, k)` (the value in `a`, else in `b`, else `0`), and the lemma
`R3_order()` for the probes.

| Experiment | Verifier |
|---|---|
| off R3 `if k in a then a[k] else` | ✗ postcondition `ensures k in a ==> R3_First(a, b, k) == a[k]` |
| probe `assert R3_First(map[1 := 10], map[1 := 20], 1) == 10;` | ✓ known |
| probe `assert R3_First(map[1 := 10], map[1 := 20], 1) == 20;` | ✗ unknown |

Without the step the chain starts at `b`, and the error points at that test: a key in both maps
now reads `b`'s value. The probes run `R3_First` on literal maps where both hold key `1`: the
first test wins.

### Worked combination

**W1 · R1 + R2:** where is badge `b`? The guide's directory `dir: map<int, Status>` gives
`Just(room)` for a badge at a desk, and `Nothing` for one that is `Away` or unknown. The lookup
`dir[b]` only behind the test `b in dir` (R1), then one case for `Desk` and `case _` for `Away`
(R2).

| Experiment | Verifier |
|---|---|
| off W1 `case Desk(r) => Just(r)` | ✗ postcondition `ensures b in dir && dir[b].Desk? ==> W1_Where(dir, b) == Just(dir[b].room)` |

`Read` is W1 with R3's second test in the `else` branch: a key absent from the memtable is looked
up on disk. `Away` plays `Del`'s part: an answer that ends the search.

## Traps

- **A tombstone ends the read.** `case Del => if k in disk then Some(disk[k]) else None` treats
  `Del` as "not here, keep looking" and resurrects the value the delete was meant to hide: "a
  postcondition could not be proved on this return path" at that branch, related location the
  `Del` ensures.
- **Newest layer first.** Testing `k in disk` before `k in mem` returns stale data for a key that
  was overwritten or deleted since the disk was written: the same error at the disk branch, for
  the `Put` and the `Del` ensures.
- **No lookup without the test.** `match mem[k]` with no `if k in mem` in front fails with "element
  might not be in domain" at `mem[k]`, before any `ensures` is checked.
- **`mem[k].v` is a field read.** `if k in mem then Some(mem[k].v) else …` fails with "destructor
  'v' can only be applied to datatype values constructed by 'Put'": a `Del` has no value. Use the
  `match`.
- **Both constructors need a case.** A `match mem[k]` with only `case Put(v)` gives "missing case in
  match expression: Del" at the `match`: nothing there rules out a `Del`.
- **The stub is right in two cases.** `None` already satisfies the `Del` clause and the
  "nowhere" clause, so the stub gives exactly two errors, both at `None`: the `Put` clause and the
  disk clause.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| is `k` a key of `m`? | `k in m` / `k !in m` (always allowed) | R1 |
| the value at `k` | `m[k]`, only where `k in m` is known | R1 |
| a map with one more key | `m[k := v]`; literal `map[1 := 10]` | R1 |
| one branch per constructor | `match e case Put(v) => … case Del => …` | R2 |
| every remaining constructor | `case _ => …`, last | R2 |
| an option type (no standard library) | `datatype Option<T> = None \| Some(value: T)` | R2 |
| a newer layer over an older one | `if k in newer then … else if k in older then … else …` | R3 |
| a tombstone | `Del` in the newer layer: answer `None`, do not ask the older layer | W1 |
| the error at an unguarded lookup | "element might not be in domain" | R1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
