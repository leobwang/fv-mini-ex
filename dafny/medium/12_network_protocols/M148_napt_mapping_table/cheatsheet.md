# M148 · NAPT mapping table stays a bijection: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `requires`/`ensures`, `while` loops with invariants,
datatypes, sets, and `forall` in specs. **New here:** NAPT port mapping (RFC 4787
endpoint-independent mapping), map update `m[k := v]` and what it keeps, a search loop whose
invariant proves "nothing is free", two maps kept inverse, and an option result with an early
`return`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M148` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: `Valid(t')` and the **pool** conjunct of `Valid`) | the port given out may lie outside `[LO, LO + POOL)` | a cursor invariant `LO <= q <= LO + POOL`, and give out no port when the search ran off the end (R2, W1) |
| a postcondition could not be proved on this return path (+ related locations: `Valid(t')` and the **out** conjunct of `Valid`) | some endpoint's port no longer leads back to it through `inb`: `inb` was not updated, or a port that is already a key of `inb` was given to `src` | add the pair to both maps, with a port that is not a key of `inb` (R3) |
| a postcondition could not be proved on this return path (+ related locations: `Valid(t')` and the **inb** conjunct of `Valid`) | some port of `inb` no longer leads back to itself through `out`: an endpoint that already had a port was mapped a second time, or only `inb` was updated | keep an existing mapping (R1); add the pair to both maps (R3) |
| a postcondition could not be proved on this return path, at the None `return` (+ related location: the `forall` of the None `ensures`) | the verifier does not know every pool port is taken | the "every port passed is taken" invariant (R2) |
| a postcondition could not be proved on this return path (+ related location: the unchanged-mappings `forall`) | an old entry of `out` was overwritten | `m[k := v]` keeps old entries only for a new key `k` (R1) |
| out-parameter 'p', which is subject to definite-assignment rules, might be uninitialized at this return point | some path ends without assigning `p` | every path returns `Some(…)` or `None` |
| element might not be in domain | a lookup `m[k]` where `k in m` is not known | guard it with `k in m` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Translate`

Statement: a NAPT (network address and port translator, the box between a home network and the
internet) rewrites the source of every outgoing packet from an inside endpoint
`Endpoint(ip, port)` to an external port taken from its pool `[LO, LO + POOL)`, with
`LO = 0xC000 = 49152` and `POOL = 8`. RFC 4787's endpoint-independent mapping means an endpoint
keeps one external port for every destination; here mappings never expire. The `Table` holds
`out` (endpoint ↦ port, used for outgoing packets) and `inb` (port ↦ endpoint, used for return
traffic). `Valid(t)` has three conjuncts, marked in the spec: the **pool** conjunct (every port in
`out` is in the pool), the **out** conjunct (`inb[out[e]] == e` for every endpoint of `out`) and the
**inb** conjunct (`out[inb[q]] == q` for every port of `inb`). The last two make the maps
**inverse**.
The given lemma `NoSharedPort` is the safety payoff: in a valid table two endpoints never share a
port, so a reply to port `q` reaches exactly `inb[q]`.

`Translate(t, src)` handles one outgoing packet from `src`, and returns the new table `t'` and the
port used (`Some(q)`) or `None` when the pool is exhausted. The `ensures` require: `t'` is valid;
no existing mapping changes; on `Some(q)`, `src` maps to `q` and `q` back to `src`, and the
endpoints of `out` grow by `src` only (no junk mappings); on `None`, `src` had no mapping, every
pool port is a key of `inb`, and nothing changed. The search may return any free port, not
necessarily the lowest.

The exercise is mostly code: with the right branches and loop invariants, Dafny proves `Valid(t')`
by itself. The postcondition that fails, and its related location, tells you which part is missing
(*Reading the verifier output*).

### Map update

**R1 · `m[k := v]`** changes the **context**: the new map has `k` as a key with value `v`, and
every other key keeps its membership and value. `m.Keys` is the set of keys of `m`; the new
map's keys are `m.Keys + {k}`, known with no step.
When `k` was already a key, its old value is gone. So "every old entry is unchanged" needs `k` to be
a **new** key, and code that may see an old key must check `k in m` first. Placeholders:
`m: map<int, int>`, a key `k`, a value `v`.

| Experiment | Verifier |
|---|---|
| off R1 `requires k !in m` | ✗ postcondition `ensures forall j :: j in m ==> j in m[k := v] && m[k := v][j] == m[j]` |
| probe `assert m[k := v][k] == v;` | ✓ known |
| probe `assert m[k := v].Keys == m.Keys + {k};` | ✓ known |
| probe `assert m[k := v].Keys == m.Keys;` | ✗ unknown |

### The search loop

**R2 · a search loop with the invariant "every number below the cursor is taken"** changes the
**goal list**. The loop `while i < K && i in used` stops at the first free number or at the end.
After it, the verifier knows only the invariants and the negated guard. The bound invariant says
where `i` is. The "taken below `i`" invariant at `i == K` says that everything is taken, which is
the only way to prove a "none is free" result. The verifier knows `i >= 0` by itself, but not
`i <= K`. Placeholders: `K = 6`, `used: set<int>`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant 0 <= i <= K` | ✗ postcondition `ensures 0 <= i <= K` |
| off R2 `invariant forall j :: 0 <= j < i ==> j in used` | ✗ postcondition `ensures i == K ==> forall j :: 0 <= j < K ==> j in used` |
| probe `assert i == K \|\| i !in used;` | ✓ known |

The probe is the negated guard: after the loop, either the end was reached or `i` is free.

### Two inverse maps

**R3 · adding a pair to two inverse maps** changes the **goal** `Inverse(f[k := v], b[v := k])`
into two freshness facts. `Inverse(f, b)` (the guide's object) says every key of `f` leads through
`f` then `b` back to itself, and every key of `b` through `b` then `f`. Adding `(k, v)` to both
keeps that only when `k` is a new key of `f` **and** `v` is a new key of `b`. An old `k` leaves `b`
pointing at `k` from `k`'s old value. An old `v` leaves `f` pointing at `v` from some other key,
so two keys would share `v`. With both new, Dafny proves it with no further step. The probe shows
the injectivity that inverse maps give: no key of `f` maps to the fresh `v`. Placeholders:
`f b: map<int, int>`, a key `k`, a value `v`.

| Experiment | Verifier |
|---|---|
| off R3 `requires k !in f` | ✗ postcondition `ensures Inverse(f[k := v], b[v := k])` |
| off R3 `requires v !in b` | ✗ postcondition `ensures Inverse(f[k := v], b[v := k])` |
| probe `assert forall x :: x in f ==> f[x] != v;` | ✓ known |

### Worked combinations

**W1 · R1 + R2, an early return and an option result:** a map `owner` sends each claimed number to
its claimant. Claim the first unclaimed number in `[0, K)` for `who`: return the map with
`i ↦ who` added and `Just(i)`, or the map unchanged and `Nothing` when all `K` are claimed. A
`return e1, e2;` assigns both out-parameters and ends the path, so every `ensures` is checked
there; code after `if i == K { return …; }` knows `i != K`, so by the negated guard `i` is a new
key of `owner` (the probe), and the update `owner[i := who]` keeps every old claim (R1).

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall j :: 0 <= j < i ==> j in owner` | ✗ postcondition `ensures r.Nothing? ==> (forall j :: 0 <= j < K ==> j in owner) && owner' == owner` |
| off W1 `if i == K { return owner, Nothing; }` | ✗ postcondition `ensures forall j :: j in owner ==> j in owner' && owner'[j] == owner[j]` · ✗ postcondition `ensures r.Just? ==> 0 <= r.x < K && r.x !in owner && owner' == owner[r.x := who]` |
| probe `assert i !in owner;` | ✓ known |

The first row fails at the `Nothing` return. The second fails twice at the final return: there `i`
may be `K`, which is outside `[0, K)` and may already be a key of `owner`, so the update could
overwrite an old claim.

The exercise uses all of them: a check for an endpoint that already has a mapping (R1 says why it
is needed), a search like W1 over a range that starts at `LO` instead of `0`, an early `None`,
and an insertion into **two** inverse maps instead of one (R3).

## Traps

- **Endpoint-independent mapping.** An endpoint that already has a port must keep it. Searching and
  mapping it again overwrites `out[src]` (the unchanged-mappings `ensures` fails) and leaves `inb`
  pointing at `src` from its old port (the inb conjunct of `Valid` fails). Real NATs that allocate
  per destination break peer-to-peer hole punching; RFC 4787 asks for this behaviour.
- **The pool is half-open.** `[LO, LO + POOL)` contains `LO .. LO + POOL - 1`. When the search
  reaches `LO + POOL`, that value is not a port of the pool: return `None`, do not map it. A missing
  `None` exit fails the pool conjunct of `Valid`.
- **"None" needs a proof of exhaustion.** Returning `None` is allowed only when every pool port is a
  key of `inb`. Without the "every port passed is taken" invariant the verifier cannot show that,
  even though the loop really checked every port.
- **Both maps change together.** Updating only `out` fails the out conjunct of `Valid`; updating only
  `inb` fails the inb conjunct (and the `Some` ensures). The new pair goes into both: `src ↦ q` in
  `out` and `q ↦ src` in `inb`.
- **Only a free port.** Giving `src` a port that is already a key of `inb` overwrites another
  endpoint's return path: the out conjunct of `Valid` fails for that endpoint.
- **`:|` is banned.** `if forall r :: … { return t, None; }` followed by
  `var q :| LO <= q < LO + POOL && q !in t.inb;` verifies with no loop and no invariant, so it
  skips the exercise; the `BANNED:` line rejects it.
- **The Keys equation.** `t'.out.Keys == t.out.Keys + {src}` rules out a `Translate` that adds other
  mappings while it is at it. `m[k := v].Keys == m.Keys + {k}` is known with no step (R1).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| add or replace one entry of a map | `m[k := v]`: `k ↦ v`, every other key unchanged | R1 |
| keys after an update | `m[k := v].Keys == m.Keys + {k}`, known | R1 |
| keep every old entry | insert only a new key: `requires k !in m` in R1, or check `k in m` first | R1 |
| search for the first free number | `while i < K && i in used` | R2 |
| "everything passed is taken" | `invariant forall j :: 0 <= j < i ==> j in used` | R2 |
| where the cursor is | `invariant 0 <= i <= K` | R2 |
| after the loop | the negated guard: `i == K \|\| i !in used` | R2 |
| keep two maps inverse | add `(k, v)` to both, with `k !in f` and `v !in b` | R3 |
| an option result | `datatype Opt = Nothing \| Just(x: int)`; test with `r.Just?`, read `r.x` | W1 |
| leave early with two results | `if i == K { return owner, Nothing; }` | W1 |
| claim a number the search found free | `owner[i := who]`: `i` is a new key, so old claims stay | W1 |
| which branch is wrong | the related location of the failed `ensures` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
