# H118 · Inclusive two-level write-back hierarchy: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the predicate, lemma or method
whose name starts with **Rn** there, or the one named here (R1 is `Backed` and `NoReq` with
`R1_drop`; R2 is `R2_Inv` with `R2_hit` and `R2_drop`; R6 is `R6_drop` with `R6_caller`; W1 is
`W1_flush`; W2 is `W2_load`). Toggle its step or uncomment its probe and watch the same results
appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M197 (two cache machines over `Addr`, `Line(v, dirty)`, `Full`, a relation written
as conjuncts of a ghost predicate whose frozen lemmas have empty bodies, `m - {k}` and `m[k := v]`),
E126 (`Overlay`, the CPU's view of memory under dirty lines) and Dafny basics (functions, methods,
`return` with several results, datatype update `s.(f := e)`). **New here:** a two-level
abstraction function (one `Overlay` over another), an invariant per cache level that holds only
for clean lines, inclusion and back-invalidation, eviction functions that leave the view unchanged
(stutter steps), a frame condition on a miss (`MissFrame`), compiled `var x :| x in m;` over map
keys, map sizes, and a helper method whose `ensures` are all its callers learn.

**Symbols and hardware terms.** Memory has 16 word-sized addresses: `Addr` is the subset type of
ints `0..15`, and a line holds one int. `mem` is a `map<Addr, int>` that holds every address
(`Full(mem)`). The hierarchy `Hier(mem, l1, l2)` has two caches, each a partial map from `Addr` to
`Line(v, dirty)`: **L1**, next to the CPU, with at most `CAP1 = 2` lines, and **L2**, between L1
and memory, with at most `CAP = 4`. A line is **dirty** when its value is newer than the level
below and has not been written back yet; otherwise it is **clean**. Both caches are
**write-back** (a write hit changes only the L1 line and marks it dirty; memory is updated later,
when the line leaves L2) and **write-allocate** (a write miss first brings the address into the
caches).
The hierarchy is **inclusive**: every address in L1 is also in L2. `Shape(s)` is the frozen part
of the invariant: `mem` full, both capacities, and inclusion (`s.l1.Keys <= s.l2.Keys`). A **hit**
finds the address in L1; a **miss** does not. A **victim** is a line removed to make room
(**eviction**). Evicting an L2 line must also remove that address from L1, or inclusion breaks:
this is **back-invalidation**. Intel's inclusive L3 caches back-invalidated the cores' private
caches in the same way.

| Operation | What it does to the state |
|---|---|
| Read `a`, hit | nothing; returns L1's value |
| Read `a`, miss | room in L1 (and in L2 if `a` misses there too), then clean lines for `a`: L2 from `mem`, L1 from L2 |
| Write `a`, hit | L1's line at `a` becomes `Line(v, true)`; nothing else |
| Write `a`, miss | as a Read miss, then the L1 update |
| evict `x` from L1 | a dirty line is copied into L2's line at `x` (which exists, by inclusion) |
| evict `x` from L2 | `x` leaves both levels; the newest dirty value (L1's, else L2's) goes to `mem` |

`View(s)` is what the CPU sees: `Dirty(c)` is the dirty values of cache `c`, `Overlay(m, d)` is `m`
with `d`'s values on top (E126), and `View` is `Overlay(Overlay(mem, Dirty(l2)), Dirty(l1))`:
L1's dirty value if there is one, else L2's, else memory's. Evictions and fills are **stutter
steps**: the CPU does not see them, so `View` stays. Read returns `View(s)[a]`; Write changes
`View` at `a` only. There is no timing and there are no crashes (caches are volatile; persistence
is in other topics).

`MissFrame(s, s', a)` is the **frame** of a miss on `a` (`s` before, `s'` after): what a miss may
change. Each level gains at most `a`. L2 is no smaller, so it loses at most one line (its
victim). L1 is no smaller either, unless one of its addresses left L2 (a back-invalidation). A
line that stays in L1 is unchanged; a line that stays in L2 is unchanged, except that it takes
the dirty line of an L1 victim at its address. Memory changes only at an address that left L2
(the one write-back an L2 eviction does). It rules out shortcuts that keep `View` right but skip
the single-victim work: copying dirty values into memory on a miss (with or without clearing
their dirty bits), writing through to memory on a write miss, or emptying L1 before an L2
eviction so that no L1 value ever needs merging. It bounds the number of victims but does not
demand that a level be full first: an extra eviction is allowed, since the CPU cannot see it
(`Bring` needs none). On a miss where `a` also missed L2, `Read` and `Write` both promise a
clean new L2 line holding `View(s)[a]`, which is memory's value there.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), or `✗ unknown` (it fails) and what fails |

A step can be one line of a predicate: commenting it out removes that clause. A probe can be one
too (in `NoReq`). Error kinds are the messages under *Reading the verifier output*. The clause can
be the line of a related location, such as the part of a predicate that failed. Every row is a
result the verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny H118` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and "this proposition could not be proved" at a line of `Shape` or of your `Valid`) | at that return the new state breaks that line | the code that builds the new state (which line it breaks says what is missing), or a conjunct of `Valid` |
| function precondition could not be proved (+ related location: the `requires`) | a function such as `Fill` is applied where its `requires` is not known | the step before it that gives the `requires` (making room) |
| a precondition for this call could not be proved | a method such as `Bring` is called where its `requires` is not known | the case split before it (a hit returns first) |
| cannot establish the existence of LHS values that satisfy the such-that predicate | `var x :\| x in m;` where `m` is not known to have a key | test the size first (R4) |
| Verification out of resource | the verifier gave up: the body may be wrong, or right but too much for it. In this exercise: on a milestone (and on `Bring`, which calls it), a dirty line dropped; on `Bring` alone, an eviction written inline (a correct body) or L1 emptied before the L2 eviction (a wrong one); on `Read` or `Write`, a memory change or L2 line that `MissFrame` or the `ensures` forbid, a wrong L1 line installed, or a `Bring` without its frame `ensures` | on a copy, put `{:isolate_assertions}` on the declaration it names (see Traps): the message then points at the goal that fails. Call the milestone functions instead of inlining them |
| element might not be in domain | a lookup `m[k]` where `k in m` is not known | a guard, or the inclusion from `Shape` (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Valid`

Statement: write the body of `ghost predicate Valid(s: Hier)`, the invariant beyond `Shape`. The
frozen `InitValid` (empty body) says that a full memory with two empty caches satisfies `Shape` and
`Valid`, so `Valid = false` fails there. `Valid = true` fails where a clean line's value is used.
Its frozen `requires Shape(s)` makes `s.mem[a]` safe for every `a: Addr` and `s.l2[a]` safe
wherever `a in s.l1` is known.

### A predicate with a requires

**R1 · `requires` on a ghost predicate** changes the **context** of its body: there the requires
is known, so `p.Keys <= q.Keys` makes `q[k]` safe wherever `k in p` is known (in the exercise,
`Shape`'s inclusion makes `s.l2[a]` safe under `a in s.l1`). It also adds a **goal** at every use:
wherever `Backed(p, q)` is written, in a `requires` or an `ensures`, the verifier must know the
inclusion there. The same line in a predicate without the requires fails. Placeholders:
`p q: map<Slot, Tag>`, `k: Slot`.

| Experiment | Verifier |
|---|---|
| probe `&& (forall k :: k in p && !p[k].changed ==> p[k].n == q[k].n)` | ✗ unknown (element might not be in domain: `NoReq` has no requires) |
| off R1 `requires p.Keys <= q.Keys` | ✗ precondition `requires Backed(p, q)` |

### Clean lines are invisible to the view

**R2 · a conjunct about the unchanged (clean) entries** changes the **context** where such an
entry's value is used. `Seen`, like the exercise's `View`, reads only changed (dirty) entries, so
a clean one is invisible to it: dropping a clean entry keeps `Seen` with no invariant at all (the
first probe). The second probe changes the base under a dropped entry, which does change what is
seen. But a hit returns the entry's value whatever its flag (`R2_hit`), and for a clean entry that
is right only if the invariant says it equals the level below. Placeholders: `p: Pad`, `k: Slot`.

| Experiment | Verifier |
|---|---|
| off R2 `&& (forall k :: k in p.notes && !p.notes[k].changed ==> p.notes[k].n == p.base[k])` | ✗ postcondition `ensures p.notes[k].n == Seen(p)[k]` |
| probe `assert Seen(Pad(p.base, p.notes - {k})) == Seen(p);` | ✓ known |
| probe `assert Seen(Pad(p.base[k := 0], p.notes - {k})) == Seen(p);` | ✗ unknown |

The exercise has two levels, so `Valid` has one such line per level. What each compares a clean
value with is yours to decide: a clean L1 line can sit over a dirty L2 line, and then memory is
old. The SKELETON's checkpoints show where each line is needed: a Read hit (L1's line) and `Fill`
(an L2 value copied up).

## Part 2 · `EvictL1`, `EvictL2` (milestones)

Statement: each removes victim `x` and keeps `Shape`, `Valid` and `View`; the last `ensures`
lines say which keys change and where `mem` may change. `EvictL1` copies a dirty L1 line into L2
first. `EvictL2` is the back-invalidation: `x` leaves both levels, and memory gets the newest
dirty value of `x`. Each body is one expression (an `if … then … else`, with `var` bindings if you
like), and its `ensures` then verify with no step.

### The two-level view

**R3 · a composed abstraction function** changes the **context** with no step. At any key the
verifier evaluates both layers of a map comprehension built on another one, and an equation
between two such maps is proved key by key (extensionality) with no `assert`. So once a body
builds the right state, `View(s') == View(s)` needs nothing more. Only true equations pass: the
last probe forgets the changed entries. Placeholders: `b: map<Slot, int>` with `AllSlots(b)`,
`c e: map<Slot, Tag>`, `k: Slot`, `v: int`.

| Experiment | Verifier |
|---|---|
| probe `assert Seen(Pad(b, c))[k] == (if k in c && c[k].changed then c[k].n else b[k]);` | ✓ known |
| probe `assert Changed(c[k := Tag(v, false)]) == Changed(c) - {k};` | ✓ known |
| probe `assert Changed(c[k := Tag(v, true)]) == Changed(c)[k := v];` | ✓ known |
| probe `assert Cover(Cover(b, Changed(e)), Changed(c))[k] == (if k in c && c[k].changed then c[k].n else if k in e && e[k].changed then e[k].n else b[k]);` | ✓ known |
| probe `assert Cover(b, Changed(c))[k] == b[k];` | ✗ unknown |

### Worked combination

**W1 · R2 + R3:** flushing one entry of a one-level `Pad`. A changed entry is written to the base
first, then dropped; `Seen` does not change and `R2_Inv` is kept. Without the write-back line the
newest value is lost.

| Experiment | Verifier |
|---|---|
| off W1 `p' := p'.(base := p'.base[k := p.notes[k].n]);` | ✗ postcondition `ensures Seen(p') == Seen(p)` |

`EvictL1` is W1 one level up: the level below is L2, so the dirty line goes into L2's line at `x`.
`EvictL2` is W1 with two candidates for the newest value: L1's line when it is dirty (it is newer
than L2's), else L2's. Dropping only L2's line breaks inclusion (`Shape`), and writing back L2's
value when L1's copy is dirty breaks `View` (the SKELETON's checkpoints).

## Part 3 · `Fill`, `Bring` (milestones)

Statement: `Fill(s, a)`, for `a` not in L1 with room in L1 (and in L2 if `a` misses there),
installs clean lines: L1 gets L2's value when `a` is in L2; otherwise both levels get `mem[a]`.
`Bring(s, a)` is a method: it makes the room, then calls `Fill`. Its last `ensures`,
`MissFrame(s, s', a)`, is there for `Read` and `Write` (R6); inside `Bring` it needs no step,
because the milestones are functions and the verifier sees their bodies.

### Picking a victim

**R4 · `var k :| k in m;`** (assign such that, in compiled code) changes the **goal list**: first
the goal "some key exists", then `k` is a key and nothing else is known about it, so any key may be
chosen. A map whose size is known to be positive has a key with no step; a map that may be empty
does not, so test the size first (in the exercise: is the level full?). Placeholders:
`m: map<Slot, Tag>`.

| Experiment | Verifier |
|---|---|
| probe `var j :\| j in m;` | ✗ unknown ("cannot establish the existence of LHS values that satisfy the such-that predicate": here `\|m\| <= 2` only) |
| probe `if \|m\| == 2 { var j :\| j in m; }` | ✓ known |

### Sizes

**R5 · map sizes after `m - {k}` and `m[j := t]`** change the **context** with no step: removing a
key shrinks the size by one, adding a new key grows it by one, updating an old key or removing a
missing one keeps it, and key-set inclusions follow. So the capacities in `Shape` need no step. A
size comparison between two maps from an inclusion of their keys is **not** known (it needs a step,
`assert q.Keys == m.Keys + (q.Keys - m.Keys);`), and the exercise never needs one. Placeholders:
`m q: map<Slot, Tag>`, `k` a key of `m`, `j` not a key, `m.Keys <= q.Keys`, `t: Tag`.

| Experiment | Verifier |
|---|---|
| probe `assert \|m - {k}\| == \|m\| - 1;` | ✓ known |
| probe `assert \|m[j := t]\| == \|m\| + 1;` | ✓ known |
| probe `assert \|m[k := t]\| == \|m\|;` | ✓ known |
| probe `assert \|m - {j}\| == \|m\|;` | ✓ known |
| probe `assert (m - {k}).Keys <= q.Keys - {k};` | ✓ known |
| probe `assert \|m\| <= \|q\|;` | ✗ unknown |

### What a caller learns from a method

**R6 · a method call** changes the **context**: the caller learns the callee's `ensures` and
nothing else, because a method's body is never looked at from outside (a function's body is, so
the milestone functions' last `ensures` lines are there for you: at the learner limit `Bring`
verifies without them). `Bring` is
a method: its `ensures` are all that `Read` and `Write` know about its result. Placeholders:
`m: map<Slot, Tag>` with `|m| == 2`.

| Experiment | Verifier |
|---|---|
| off R6 `ensures m' == m - {k}` | ✗ postcondition `ensures \|r\| == 1` |
| probe `assert k !in r;` | ✓ known |

### Worked combination

**W2 · R4 + R5 + R6:** load slot `k` into a full one-level `Pad`. Pick a victim `j` with `:|`
under the size test, flush it with `W1_flush`, whose `ensures` are all that is known afterwards,
and add a clean entry with the base's value. The victim is never `k`, since `k` had no entry.
Without the flush the `Pad` has three entries: the error is at `ensures AllSlots(p'.base) &&
R2_Inv(p')`, and its related location is `R2_Inv`'s size line.

| Experiment | Verifier |
|---|---|
| probe `assert j != k;` | ✓ known |
| off W2 `p' := W1_flush(p', j);` | ✗ postcondition `&& \|p.notes\| <= 2` |

`Bring` is W2 with two levels to make room in. `Fill`'s two `requires` say when each needs it.
Here `a` may already be in L2, so "the victim is never `a`" is not automatic there as it is for
`j != k`: it depends on the test you put around the eviction. Call the milestone functions rather
than writing their bodies inline: an inline eviction makes `Bring` run out of resource.

## Part 4 · `Read`

Statement: return `View(s)[a]` and leave `View` unchanged, keep `Shape` and `Valid`, and end with
`a` in L1 holding the value read. A hit changes nothing; a miss leaves a clean L1 line, and if `a`
also missed L2, a clean L2 line with the value read, and changes the state only as
`MissFrame(s, s', a)` allows. No new entry: a hit returns at once with
`return s, s.l1[a].v;` (both results), and a miss is one call of `Bring` (R6) and one lookup.

## Part 5 · `Write`

Statement: change `View` at `a` only, to `v`, keep `Shape` and `Valid`, and end with
`Line(v, true)` in L1 at `a`. A hit replaces only that L1 line (memory and L2 stay: that is
write-back). A miss satisfies `MissFrame(s, s', a)`, as for `Read`, and if `a` also missed L2,
leaves a clean L2 line holding `View(s)[a]` (memory's value: no write-through). No new entry: a
miss is `Bring` (write-allocate; by inclusion L2 must hold `a` before L1 may), then the same
one-line update with datatype update syntax.

## Traps

- **`Valid = true` looks enough for the evictions.** `View` reads only dirty lines, so evicting a
  clean line never changes it, and the eviction milestones verify even with `Valid = true`. The
  invariant is needed where a clean value is *used*: a Read hit and `Fill`. Without the L1 line
  only the hit fails; without the L2 line `Fill` fails too.
- **Back-invalidation.** An L2 victim that stays in L1 breaks inclusion: the error is at `Shape`'s
  `s.l1.Keys <= s.l2.Keys`.
- **The newest value.** When an L2 victim is also in L1 and L1's copy is dirty, that copy is newer
  than L2's line. Writing back L2's value breaks `View(s') == View(s)`.
- **Out of resource is not a verdict.** It can mean a wrong body: `EvictL1` that drops a dirty
  line without copying it gives "Verification out of resource (EvictL1)" (and the same for
  `Bring`) rather than a postcondition error, and a `Write` that installs `Line(v, false)` gives
  "Verification out of resource (Write)". It can also mean a correct body that is too much at
  once: `EvictL1`'s body written inline in `Bring`. To tell which, write `{:isolate_assertions}`
  on the declaration in a copy (`function {:isolate_assertions} EvictL1(…)`): each goal is then
  checked by itself, with its own resource limit, and the message points at the goal that fails.
  Measured here: the dropped dirty line points at `ensures View(s') == View(s)`; `Line(v, false)`
  in `Write` at `ensures Shape(s') && Valid(s')` and `ensures a in s'.l1 && s'.l1[a] == Line(v,
  true)`; memory changed on a Read miss at the `MissFrame` ensures; the correct inline body
  verifies.
- **`Bring`'s `ensures` must include the frame.** Without `ensures MissFrame(s, s', a)`, `Read`
  gets three errors at its `MissFrame` ensures (one at each of the first three lines of
  `MissFrame`: the two about keys, and `|s'.l2| >= |s.l2|`), and `Write` runs out of resource.
- **No shortcuts on a miss.** These keep `View` right but break `MissFrame`: copying dirty values
  into memory after `Bring` (even keeping their dirty bits) or writing through on a write miss
  (memory may change only at an address that left L2), and evicting every L1 line before making
  room in L2 (L1 may lose only its victim and a back-invalidated line). The error is
  "Verification out of resource", on `Read` or `Write` for the first two and on `Bring` for the
  last. Doing a back-invalidation in two steps is fine: `EvictL1(s, x)` when `x` is in L1, then
  an L2 eviction that may then assume `x !in s.l1`.
- **Keep `Bring` small.** Writing an eviction's body inline in `Bring` gives "Verification out of
  resource (Bring)". Call the milestone functions: `Shape`, `Valid` and `View` of each result are
  then already proved, as their `ensures`.
- **`var y :| y in m;` needs a key.** Without the size test around it: "cannot establish the
  existence of LHS values that satisfy the such-that predicate".
- **A hit must return first.** `Bring` requires `a !in s.l1`; calling it on a hit is "a
  precondition for this call could not be proved".
- **The frozen `InitValid` has an empty body.** If it fails, `Valid` is too strong for empty
  caches.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| lookups in a predicate body made safe by its frozen requires | with `requires p.Keys <= q.Keys`: `forall k :: k in p && … ==> … q[k] …` | R1 |
| an invariant for clean lines only | one conjunct guarded by "in the cache and not dirty", as R2's step line | R2 |
| a view over two levels | nothing: equations between map comprehensions verify key by key | R3 |
| an eviction that keeps the view | write the dirty value one level down, then drop the key | W1 |
| keep an inclusive hierarchy | an L2 victim leaves L1 too (`l1 - {x}`) | W1 |
| pick a victim | `var y :\| y in m;` under a test that gives `\|m\| > 0` | R4 |
| capacities after remove / add | nothing: `\|m - {k}\|`, `\|m[j := t]\|` are known | R5 |
| a helper method | its `ensures` must say everything callers use | R6 |
| make room, then load | W2: victim with `:\|`, evict, then a clean line | W2 |
| return two results at once | `return s, s.l1[a].v;` | |
| find the clause behind "out of resource" | on a copy: `{:isolate_assertions}` after `method` / `function` | |
| try a checkpoint | on a copy: `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
