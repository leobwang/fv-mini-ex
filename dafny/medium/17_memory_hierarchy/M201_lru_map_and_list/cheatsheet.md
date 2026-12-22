# M201 · LRU cache: map plus recency list: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method whose name
starts with **Rn** there (R2 is `R2_members` with `R2_setform`; W2 is `Pool`, `Ok` and
`W2_dropneg`). Toggle its step and watch the same errors appear.
Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, methods, `requires`/`ensures`, datatypes, maps
(`k in m`, `m[k]`, `m[k := v]`), sets and sequences, slices `s[1..]` and `s[..k]`, ghost predicates
(E046), a user-defined `Option` (E028), a lemma proved by induction with `{:induction false}`
(E017), map key removal `m - {k}` (E127).
**New here:** a helper lemma about a recursive sequence function, proved by induction on `s[1..]`;
stating element facts per member rather than as a set equality; the "head is not in the tail"
step that puts a no-duplicates predicate to work; calling a lemma inside a compiled method before
building a new state; a ghost out-parameter that reports the evicted key.

**Symbols.** An **LRU** (least recently used) cache with room for `CAP = 4` entries. The state
`LRU(data, order)` has the map `data` (cached key to value) and the **recency list** `order`: the
cached keys, most recently used first, so the **last** key is the least recently used. A **hit**
is a key that is cached, a **miss** one that is not; to **evict** a key is to drop it from the
cache to make room. `Valid(c)`: `order` has no duplicates (`NoDup`), its set of elements is
`data.Keys`, and it has at most `CAP` keys. `Without(s, k)` is `s` with every `k` removed, the other
elements in their old order; it is a compiled function, so methods may call it. Keys and values
are ints; there is no timing. `Option` is the file's own `None | Some(val)` (no standard library).

| Operation | Case | New `data` | New `order` | Returns |
|---|---|---|---|---|
| `Get(c, k)` | hit (`k in c.data`) | unchanged | `[k] + Without(c.order, k)` | `Some(c.data[k])` |
| `Get(c, k)` | miss | unchanged | unchanged | `None` |
| `Put(c, k, v)` | hit, or a new key with room | `c.data[k := v]` | `[k] + Without(c.order, k)` | ghost `evicted == None` |
| `Put(c, k, v)` | new key, `\|c.order\| == CAP` | the last key dropped, then `k := v` | `[k] + c.order[..CAP - 1]` | ghost `evicted == Some(` last key `)` |

The specs pin every case down: on a `Put`, `Valid(c')` and the new `order` fix the key set of the
new `data`, and the ensures fix every value. A real LRU cache uses a hash map plus a doubly linked
list for O(1) moves; here the list is a `seq`, which keeps the verification about the invariant.
The declarative claim "the cache holds the CAP most recently used keys" is the hard problem H116.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

A step can be an `ensures` line (in `R2_members`): commenting it out removes that promise, and
the callers that relied on it fail. Error kinds are the messages under *Reading the verifier
output*. The clause can be the line of a related location, such as the line of a predicate that
failed. Every row is a result the verifier really gives on `guide.dfy`;
`tools/guide_sync.py dafny M201` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a lemma call before building the result (R4), or a missing `ensures` in the lemma |
| Related location: this proposition could not be proved | points into a predicate's body (a line of `Valid`, the forall of `NoDup`): the part that does not hold | the lemma line that supplies that part |
| assertion might not hold | the asserted fact is not known there | the step or call that would supply it |
| out-parameter 'evicted', which is subject to definite-assignment rules, might be uninitialized at this return point | a path reaches the end without assigning the (ghost) out-parameter | assign it on every path (R5). The Put SKELETON checkpoint shows this message; the R5 experiment does not, because `cut` gets a default first |
| Warning: Could not find a trigger for this quantifier | a set comprehension over a slice can cause it: `assert (set y \| y in t[..\|t\| - 1]) <= (set y \| y in t);` warns (the same assert over `t[..n]` did not). Warnings fail the checker | state the fact per member instead (R2, R6) |

---

## Part 1 · `Get`

Statement: on a hit, return `Some(c.data[k])`, keep `data`, and move `k` to the front:
`c'.order == [k] + Without(c.order, k)`. On a miss, return `None` and `c` itself. `Valid(c')` must
hold. Its three lines need three facts about `Without(c.order, k)` (no duplicates, which members,
how long) that the verifier cannot find by itself, because `Without` is recursive and unfolds only
a level or two. A helper lemma proves them by induction; `Get` calls it.

### Induction on a sequence

**R1 · a recursive lemma call on `s[1..]`** changes the **context**: it is the induction
hypothesis, the lemma's `ensures` for the tail. The function (`Keep` in the guide, `Without` in the
exercise) unfolds one level by itself, to its value on `s[1..]` with or without `s[0]` in front;
the call says what is known about that value. `{:induction false}` turns off Dafny's own
induction, so you write, and see, the call. No `decreases` is needed: `s[1..]` is a slice of `s`,
which the default measure counts as smaller. Placeholders: `s: seq<int>`; `Keep(s)` drops the
negative numbers.

| Experiment | Verifier |
|---|---|
| probe `assert \|Keep(s[1..])\| <= \|s[1..]\|;` | ✗ unknown |
| off R1 `R1_len(s[1..]);` | ✗ postcondition `ensures \|Keep(s)\| <= \|s\|` |

The probe sits before the call: the hypothesis is known only from the call on.

### Members, per member

**R2 · an `ensures` stated per member, `forall x :: x in F(s) <==> …`,** changes the **context**
of every caller: membership in `F(s)` is decided element by element, and a set equality
`(set x | x in F(s)) == …` then follows with no step. Stated as a set equality instead, the same
fact does not survive its own induction (`R2_setform`: the hypothesis for `s[1..]` alone does not
prove it), and the callers, which mostly ask about one element (is `s[0]` in it? is `k`?), cannot
use it. `Valid`'s set line `(set x | x in c.order) == c.data.Keys` is such a caller.
Placeholders: `s: seq<int>`, `y: int` with `y >= 0`, `r` the result of `R4_front`.

| Experiment | Verifier |
|---|---|
| off R2 `ensures forall x :: x in Keep(s) <==> x in s && x >= 0` | ✗ postcondition `ensures (set x \| x in Keep(s)) == (set x \| x in s && x >= 0)` · ✗ postcondition `ensures (set x \| x in r) == (set x \| x in s && x >= 0) + {y}` |
| off R2 `R2_members(s);` | ✗ postcondition `ensures (set x \| x in Keep(s)) == (set x \| x in s && x >= 0)` |

### The head is not in the tail

**R3 · `assert s[0] !in s[1..];`** changes the **context**. A no-duplicates predicate (`Distinct`
in the guide, `NoDup` in the exercise) is a forall over pairs of indices, and the verifier uses it
only at index terms already in the proof. As a goal the assert is easy: each element of `s[1..]`
is some `s[j + 1]` with `j + 1 > 0`. Afterwards "the head is not in the tail" is known, so the head
is not in any `u` whose members all lie in the tail, and `[s[0]] + u` has no duplicates. Without
the assert, the goal never mentions `s[1..]` and the verifier does not make that detour.
Placeholders: `s u: seq<int>`, `Distinct(s)`, `Distinct(u)`, every member of `u` in `s[1..]`.

| Experiment | Verifier |
|---|---|
| off R3 `assert s[0] !in s[1..];` | ✗ postcondition `ensures Distinct([s[0]] + u)` |

### Worked combination

**W1 · R1 + R2 + R3:** `Keep` keeps a list distinct. The hypothesis for `s[1..]` (R1) gives
`Distinct(Keep(s[1..]))` and its members (R2). When `s[0]` is kept it goes in front of
`Keep(s[1..])`, so it must not be a member of it: the R3 step. The lemma states both facts, one
per `ensures`, as the exercise's helper does.

| Experiment | Verifier |
|---|---|
| off W1 `W1_facts(s[1..]);` | ✗ postcondition `ensures Distinct(Keep(s))` · ✗ postcondition `ensures forall x :: x in Keep(s) <==> x in s && x >= 0` |
| off W1 `assert s[0] !in s[1..];` | ✗ postcondition `ensures Distinct(Keep(s))` |

The exercise's helper has W1's two lines, with `x != k` for `x >= 0`, plus a length line for
`Valid`'s CAP line and a fourth line the length line's own induction needs (the SKELETON says how
to find it).

### Calling the lemma

**R4 · a lemma call inside a method** changes the **context**: its `ensures` at the arguments are
known from that line on, for the code below and for the method's `ensures`. The lemma is ghost
and costs nothing at run time; the method stays compiled. Call it before you build the new state.
Placeholders: `s: seq<int>`, `y: int` with `y >= 0`.

| Experiment | Verifier |
|---|---|
| probe `assert forall x :: x in Keep(s) ==> x >= 0;` | ✗ unknown |
| off R4 `R2_members(s);` | ✗ postcondition `ensures (set x \| x in r) == (set x \| x in s && x >= 0) + {y}` |

## Part 2 · `Put`

Statement: store `v` under `k` and move `k` to the front, keeping the other keys' values and
relative order. Exactly when `k` is new and `|c.order| == CAP`, first evict the least recently used
key, `c.order[|c.order| - 1]`: it leaves `data` and `order`, and the ghost out-parameter `evicted`
is `Some` of it; otherwise `evicted` is `None` and `c'.order == [k] + Without(c.order, k)`.
`Valid(c')` must hold.

### A ghost out-parameter

**R5 · a ghost out-parameter, `returns (r: T, ghost g: U)`,** changes the **goal list**: like any
out-parameter, every `ensures` about it must hold on every path, so each path assigns it. It may
be assigned compiled values (a key read from the list); compiled code may not read it (that is a
resolution error, before verification). In the guide `cut` is first assigned the default
`false`, so turning the step off leaves only the `ensures` failing. A path that assigns it nowhere
also gets "out-parameter … might be uninitialized" (`Put`'s checkpoint without
`evicted := Some(victim)` shows it). Placeholders: `s r: seq<int>`, the ghost `cut: bool`.

| Experiment | Verifier |
|---|---|
| off R5 `cut := true;` | ✗ postcondition `ensures cut == (\|s\| > 0 && s[0] < 0)` |

### Dropping the last element, and map operations

**R6 · a prefix `t[..|t| - 1]` and the map operations `m - {x}`, `m[k := v]`** change the
**context** with no step. With `Distinct(t)` the last element is not in the prefix, the prefix
is still distinct, and its members are `t`'s members minus the last one. That is the eviction
branch: it needs no lemma. Placeholders: `t: seq<int>` with `Distinct(t)` and `|t| > 0`,
`m: map<int, int>`, `x in m`, `k !in m`.

| Experiment | Verifier |
|---|---|
| probe `assert \|t[..\|t\| - 1]\| == \|t\| - 1;` | ✓ known |
| probe `assert t[\|t\| - 1] !in t[..\|t\| - 1];` | ✓ known |
| probe `assert Distinct(t[..\|t\| - 1]);` | ✓ known |
| probe `assert forall y :: y in t[..\|t\| - 1] <==> y in t && y != t[\|t\| - 1];` | ✓ known |
| probe `assert ((m - {x})[k := 7]).Keys == m.Keys - {x} + {k};` | ✓ known |

### Worked combination

**W2 · R4 + W1:** a record whose list and map must agree, like `LRU`. `Ok(p)`: the ids are
distinct and are exactly the keys of `owner`. Dropping the negative ids builds a new record, and
one lemma call (W1) supplies both facts `Ok(p')` needs. The ghost out-parameter `lost` (R5) holds
exactly the dropped ids: its `ensures forall x :: x in lost <==> x in p.owner && x < 0` fixes it,
so `lost := {}` would fail.

| Experiment | Verifier |
|---|---|
| off W2 `W1_facts(p.ids);` | ✗ postcondition `&& Distinct(p.ids)` · ✗ postcondition `&& (set x \| x in p.ids) == p.owner.Keys` |

`Put` is W2 with two branches: the eviction branch is R6 (no lemma), the other branch calls the
helper first, as `Get` does.

## Traps

- **State the members per element.** A helper `ensures (set x | x in Without(s, k)) == (set x | x
  in s) - {k}` fails in its own induction, and `Valid(c')` still fails at its set line in `Get` and
  `Put` (four errors in all). `forall x :: x in Without(s, k) <==> x in s && x != k` proves, and the
  set line follows (R2).
- **The head-not-in-tail step.** Without `assert s[0] !in s[1..];` after the recursive call, the
  helper's no-duplicates line fails: the verifier does not apply `NoDup(s)` at index 0 by itself
  (R3).
- **The fourth line.** The length line `k in s ==> |Without(s, k)| == |s| - 1` fails in its own
  induction without a line about a sequence that does not contain `k`: when `s[0] == k`, the tail
  no longer contains `k`, and its length is then needed. `Put` (a new key with room) needs it too.
- **`{:induction false}` on the helper.** Without it, and without the recursive call, Dafny's own
  induction proves the helper (the R3 step is still needed). That is still a solution, but the
  topic's convention is to write the induction out.
- **Avoid set comprehensions over a slice.** `set y | y in t[..|t| - 1]` inside an `assert`
  can get "Could not find a trigger": a warning, which fails the checker (over `t[..n]`, or in an
  `ensures`, it did not warn). `set x | x in c.order` (a plain sequence) is fine (R6).
- **Assign `evicted` on every path.** A path that does not gives "out-parameter 'evicted' … might
  be uninitialized", plus the `evicted` ensures (R5; the Put checkpoint shows it). Compiled code
  may not read it.
- **A failed `ensures` is assumed afterwards.** The first error can hide later ones; fix it first.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier found no proof with what it
  knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an induction on a sequence | `lemma {:induction false} L(s: seq<int>, …)`, body `if \|s\| > 0 { L(s[1..], …); }` | R1 |
| what a recursive function keeps | `ensures forall x :: x in F(s) <==> x in s && …` (per member) | R2 |
| a set equality from it | nothing: `(set x \| x in F(s)) == …` follows | R2 |
| no duplicates survive a filter | after the recursive call: `assert s[0] !in s[1..];` | R3 |
| use a lemma in a method | call it before building the result: `L(c.order, k);` | R4 |
| report something only the proof needs | `returns (c': T, ghost g: U)`, assign `g` on every path | R5 |
| drop the last element | `t[..\|t\| - 1]`; with no duplicates, the last is not in it | R6 |
| update a map, drop a key | `m[k := v]`, `m - {x}` | R6 |
| keep a list and a map in step | one lemma call gives every line of the invariant | W2 |
| try a checkpoint | on a copy: `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
