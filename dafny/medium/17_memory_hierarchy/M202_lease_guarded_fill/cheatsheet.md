# M202 · Look-aside cache with leases: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the predicate, function or lemma
whose name starts with **Rn** there, or the one named here (R2 and R3 are two lines of `CopyOk`,
with `R2_use` and `R3_repost`; W1 is `Below` with `W1_take`; W2 is `W2_reach`). Toggle its step
and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, datatypes with update syntax
`d.(f := v)`, maps, sets and sequences, ghost predicates and functions; and M197's simulation
relation: a ghost predicate whose frozen lemmas have empty bodies, written line by line from the
step that fails. **New here:** an inductive invariant over the messages in flight (a forall over
a set of datatype values); an implication conjunct, true only while its guard holds; a bound line
that makes a guard false after a counter is bumped; proving an `exists` by giving a witness;
stepping-stone asserts that unfold a recursive predicate along a written run.

**Symbols.** A **look-aside cache** sits beside a database, not in front of it (memcache, Redis
used as a cache): a client that **misses** (finds no entry) reads the database itself, then asks
the cache server to store the value, a **fill**. A **write** goes to the database and deletes the
cached copy. The race this problem is about: client A misses and reads the old value; a write
changes the database and deletes the (absent) entry; A's fill arrives and installs the old value,
which stays until the next write. Memcache's **leases** stop it: the cache server hands out a
token with a miss, every delete invalidates the tokens for that key, and a fill with a stale token
is refused. Here a token is a number: `ver[a]`, the cache server's **lease counter** for `a`, is
bumped by every write's delete.

| Name | Meaning |
|---|---|
| `Addr`, `Client` | ints `a` with `0 <= a < 16` and `c` with `0 <= c < 3` (16 addresses holding one word (an int) each, 3 clients) |
| `Full(m)` | the map `m` holds every address; `db` and `ver` are full |
| `Sys(db, ver, cache, net)` | the database, the lease counters, the cache (a partial map), the messages in flight |
| `SetReq(c, a, v, tok)` | client `c` asks the cache server to install `v` at `a`, with token `tok` |
| `Idle(net, c)` | client `c` has no message in flight |
| `NextL(s, op)` / `NextNL(s, op)` | one step with leases / without (a fill always installs) |
| `Out(s, op)` | what the step returns: `Some(cache[a])` for a Read, `Some(db[a])` for a Miss, else `None` |
| `RunsNL(s, ops)`, `AfterNL(s, ops)` | every op of `ops` is enabled where it runs (no leases); the state at the end |
| `Stale(s)` | some cached value differs from the database |

| Op | Enabled when | Step (`NextL`) | Returns |
|---|---|---|---|
| `Read(a)` | `a in cache` (a hit) | nothing changes | `Some(cache[a])` |
| `Write(a, v)` | always | `db[a] := v`, `ver[a] := ver[a] + 1`, `a` leaves the cache | `None` |
| `Miss(c, a)` | `a !in cache` and `Idle(net, c)` | `SetReq(c, a, db[a], ver[a])` joins `net` | `Some(db[a])` |
| `Fill(m)` | `m in net` | `m` leaves `net`; `cache[m.a] := m.v` only if `m.tok == ver[m.a]` | `None` |
| `Evict(a)` | `a in cache` | `a` leaves the cache | `None` |

**Channel model.** Client-to-server messages form an unordered `set<CMsg>` (`net`), and each
client has at most one message of each kind in flight (`Idle`; there is one kind, `SetReq`). A
message leaves `net` when the server takes it, so fills may be taken in any order, or never (a
message never taken is a lost one: its client is never `Idle` again, which only removes
behaviours). Messages are not duplicated: `Fill` removes the one it takes. The server sends no
messages here: a hit answers at once. Safety only: no timing, no crashes.

**What the model simplifies.** `Miss` reads `db[a]` and takes the token `ver[a]` in one atomic
step, and `Write` updates `db`, bumps `ver` and deletes the cached copy in one step. Real
memcache does neither: the client must take the lease **before** it reads the database. If it
read first and took the token after, a write could fall in between (old value read, counter
bumped, new token taken) and the stale fill would be accepted; one atomic `Miss` cannot show
that order, so do not conclude that any order works. A real write also leaves a short stale
window between its database update and its delete, which is why `InvSafe` here (every value
returned equals the database's) is stronger than what a real look-aside cache promises.

An **inductive invariant** `Inv` is a property of states that holds at the start (`InitInv`), is
kept by every step (`InvStep`), and implies what you want (`InvSafe`: every value returned equals
the database's). Then every reachable state is safe, with no induction over runs.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it gives |

A step can be one line of a predicate: commenting it out removes that clause, from every
`requires` and `ensures` that mentions the predicate. A probe can be one too (in `CopyOk`):
uncommenting it adds that clause. Error kinds are the messages under *Reading the verifier
output*. The clause can be the line of a related location, such as the part of a predicate that
failed. Every row is a result the verifier really gives on `guide.dfy`;
`tools/guide_sync.py dafny M202` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a stronger invariant, or the assert that supplies the fact |
| Related location: this proposition could not be proved | points into a predicate's body (a line of your `Inv`, the body of `RunsNL`): the part that does not hold | look at which step breaks that line; the missing line is often another one |
| assertion might not hold | the asserted fact is not known there | a stepping stone before it (R5), or a different witness |
| function precondition could not be proved | a function such as `AfterNL` is applied where its `requires` (`RunsNL(s, ops)`) is not known | assert the `requires` first |
| element might not be in domain | a map lookup `m[k]` where `k in m` is not known | a guard `k in m ==>`; under `Full`, a binder of type `Addr` |

---

## Part 1 · `Inv`

Statement: write the body of `ghost predicate Inv(s: Sys)` so that the frozen lemmas verify
**with their empty bodies**: `InitInv` (any full `db` and `ver`, an empty cache and no messages
satisfy `Inv`), `InvStep` (every enabled `NextL` step keeps `Inv`) and `InvSafe` (under `Inv`,
`Out(s, op)`, when it is `Some`, holds `s.db[op.a]`). The frozen `requires Full(s.db) &&
Full(s.ver)` on `Inv` makes `s.db[a]` and `s.ver[a]` safe in its body for every `a: Addr`.
`Inv = true` fails `InvSafe`; `Inv = false` fails `InitInv`.

### Messages in flight

**R1 · a forall over a set, `forall t :: t in bag ==> P(t)`**, changes the **context** with no
step when the set changes: after `bag + {u}` the members are the old ones and `u`, so the fact
needs `P(u)` and nothing more; after `bag - {u}` every member is an old one, so it holds for free.
That is what `Miss` and `Fill` do to `net`. A set says nothing about order or duplicates, and
`u !in bag` is not known unless something says so. The binder needs no type: `t in bag` fixes it
(in the exercise, `m in s.net` makes `m` a `CMsg`, and `m.a` is an `Addr`). Placeholders:
`bag: set<Tag>`, `u: Tag`, `top: int`.

| Experiment | Verifier |
|---|---|
| off R1 `requires forall t :: t in bag ==> t.num < top` | ✗ postcondition `ensures forall t :: t in bag + {u} ==> t.num < top` |
| probe `assert u in bag + {u};` | ✓ known |
| probe `assert forall t :: t in bag - {u} ==> t in bag && t != u;` | ✓ known |
| probe `assert u !in bag;` | ✗ unknown |

Only one `ensures` is reported when `R1` is off: the first failure is then assumed, which hides
the second.

### A promise with a guard

**R2 · an implication line `A ==> B`** changes the **context** where the predicate is known: `B`
is known only once `A` is. A step that makes `A` false keeps the line for free; a step that makes
`A` true must bring `B` along. In the guide a board has a text and an edition, and a copy taken
earlier remembers both: "a copy of the current edition has the current text". The unguarded
probe line, "every copy has the current text", claims too much: a repost changes the text, and an
old copy keeps its own. Placeholders: `b: Board`, `p: Copy`.

| Experiment | Verifier |
|---|---|
| off R2 `&& (p.ed == b.ed ==> p.text == b.text)` | ✗ postcondition `ensures p.text == b.text` |
| probe `&& p.text == b.text` | ✗ postcondition `&& p.text == b.text` |

### A bound that keeps the guard false

**R3 · a bound line `p.ed <= b.ed`** changes the **context** of the step lemma. A repost sets the
edition to `b.ed + 1`. Without the bound, nothing says the old copy's edition is not exactly that
one, and then R2's line would claim the old copy has the new text. With it, the guard is false
after the repost and R2's line holds for free. The error points at R2's line (the one that
breaks), not at the missing bound: ask which step makes the guard of the broken line true.
Placeholders: `b: Board`, `p: Copy`, `x: int` (the new text).

| Experiment | Verifier |
|---|---|
| off R3 `&& p.ed <= b.ed` | ✗ postcondition `&& (p.ed == b.ed ==> p.text == b.text)` |
| probe `assert p.ed != b.ed + 1;` | ✓ known |

### Worked combination

**W1 · R1 + R3:** ticket desks. `next[d]` is the number desk `d` hands out next, and every ticket
out is below its desk's counter (a bound line, like R3). Taking a ticket adds `Tag(d, next[d])`
and bumps `next[d]`. R1 gives the old tickets with no step; the map update `next[d := …]` changes
one key and keeps the others, with no step. The probe shows what the bound buys: the new ticket
differs from every ticket already out. The bound is `<` here because `next[d]` has not been handed
out yet; R3's bound is `<=` because a copy can carry the current edition.

| Experiment | Verifier |
|---|---|
| off W1 `requires Below(bag, next)` | ✗ postcondition `forall t :: t in bag ==> t.desk in next && t.num < next[t.desk]` |
| probe `assert forall t :: t in bag ==> t != Tag(d, next[d]);` | ✓ known |

The SKELETON's `Inv` has three lines: R1's kind over the cache, an R2 line over the messages in
`net`, and the line that keeps it through `Write`, found from the failing step as in R3. Its
step 3 cites W1 for the choice between `<` and `<=`.

## Part 2 · `NoLeaseIsStale`

Statement: for every full `db` and `ver`, some run `ops` of the machine without leases, from
`Sys(db, ver, map[], {})`, is legal (`RunsNL`) and ends in a `Stale` state (`AfterNL`). The proof
is the run itself: write it down and let the verifier check it.

### Giving the witness

**R4 · a witness for an `exists`** changes the **context**. The verifier never invents a value
for `exists j :: P(j)`: it tries only terms already in the proof. Asserting `P` at a concrete
term puts that term in, and the `exists` follows. Naming a value (`var j := k + 1;`) is not
enough; the term `P(j)` itself must appear. The probe asks for the `exists` before the witness.
Placeholders: `k: int`, `Twice(x) = 2 * x`.

| Experiment | Verifier |
|---|---|
| probe `assert exists j :: Twice(j) == 2 * k + 2;` | ✗ unknown |
| off R4 `assert Twice(k + 1) == 2 * k + 2;` | ✗ postcondition `ensures exists j :: Twice(j) == 2 * k + 2` |

### Unfolding along a run

**R5 · a stepping-stone assert** changes the **context** for a recursive predicate on a written
sequence whose elements are not literals. From a goal `Climbs(x, hs)` the verifier unfolds the
definition about two levels by itself, so a run of three needs one assert on a suffix, from the
state after the first step. `hs[1..]` of a written sequence is known with no step (the probe).
Placeholders: `x k: int` with `k > 0`; `Climbs(x, hs)`: every step `hs[i]` is positive, starting
from `x` and moving to `Up(x, hs[0]) = x + hs[0]`.

| Experiment | Verifier |
|---|---|
| probe `assert hs[1..] == [k, k];` | ✓ known |
| off R5 `assert Climbs(Up(x, k), hs[1..]);` | ✗ postcondition `ensures Climbs(x, [k, k, k])` |

### Worked combination

**W2 · R4 + R5:** some climb from `x` ends at `x + 3 * k`. The witness is a written sequence. Name
the point after each step (`y1`, `y2`), then work from the end of the run back to its start: a
stone for `Climbs` on the suffix after the first step, one for `EndAt` on the suffix after the
second (`EndAt` needs its stone one step further on), then the whole claim at the
witness. `EndAt` requires `Climbs`, so `Climbs` must be known on a suffix before `EndAt` is
asserted there. After the stone at `y2`, the one at `y1` is known (the probe).

| Experiment | Verifier |
|---|---|
| off W2 `assert Climbs(y1, hs[1..]);` | ✗ assertion `hs == [] \|\| (hs[0] > 0 && Climbs(Up(x, hs[0]), hs[1..]))` · ✗ assertion `assert Climbs(x, hs) && EndAt(x, hs) == x + 3 * k;` |
| off W2 `assert EndAt(y2, hs[2..]) == x + 3 * k;` | ✗ assertion `assert Climbs(x, hs) && EndAt(x, hs) == x + 3 * k;` |
| probe `assert EndAt(y1, hs[1..]) == x + 3 * k;` | ✓ known |
| off W2 `assert Climbs(x, hs) && EndAt(x, hs) == x + 3 * k;` | ✗ postcondition `ensures exists hs :: Climbs(x, hs) && EndAt(x, hs) == x + 3 * k` |

`NoLeaseIsStale` is W2 with `RunsNL` for `Climbs`, `AfterNL` for `EndAt`, and states for points.
Its steps do more (map updates, a set of messages), so asserting both at **every** suffix, last
first, is the safe habit there: some of those asserts turn out redundant, but together they
always verify.

## Traps

- **"Every message carries the current value" is too strong.** A `Write` changes `db[a]` while an
  older `SetReq` for `a` is still in `net`. Only a message whose token is current makes a
  promise (R2).
- **The error points at the line that breaks, not at the missing one.** Without the bound line,
  `InvStep` fails with the related location on the token-current line: after a `Write` the
  counter is new, and nothing says no old message carries the new number (R3).
- **The lemmas are frozen with empty bodies.** You cannot add proof steps to `InvStep`: if it
  fails, `Inv` is too weak (or wrong). Read the related location to see which line broke.
- **Write a different value in the run.** The start state is arbitrary, so `Write(0, db[0] + 1)`;
  with `db[0]` the run is legal but nothing is stale, and only the postcondition fails.
- **The fill message must be the one the miss sent:** `SetReq(c, a, db[a], ver[a])` with the
  start state's values, the client of the miss, and `Idle` true at the start (`net` is empty).
- **The verifier unfolds `RunsNL` and `AfterNL` only a level or two from a goal.** Asserting just
  `RunsNL(s0, ops)` fails; build up from the end of the run (R5, W2).
- **`AfterNL` requires `RunsNL`.** Assert `RunsNL` on a suffix before `AfterNL` there, or the
  assert is "function precondition could not be proved".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about every message in flight | `&& (forall m :: m in s.net ==> P(m))` | R1 |
| a set grows or shrinks by one | `net + {m}`, `net - {m}`: old members keep their facts, no step | R1 |
| a promise that holds only under a condition | `&& (forall m :: m in s.net && A(m) ==> B(m))` | R2 |
| keep a guard false after a counter bump | a bound line next to the guarded line: `x <= counter` when the counter's current value is copied out (R3's edition), `x < counter` when it is the next number to issue (W1's desks) | R3 |
| change one key of a map | `m[k := v]`: other keys unchanged, no step | W1 |
| prove `exists x :: P(x)` | `var x := t;` then `assert P(x);` (or `P(t)` directly) | R4 |
| unfold a recursive predicate along a written run | name each state, then assert it at each suffix, last first | R5, W2 |
| a function that requires the predicate | assert the predicate at that suffix first | W2 |
| try a checkpoint | on a copy: `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
