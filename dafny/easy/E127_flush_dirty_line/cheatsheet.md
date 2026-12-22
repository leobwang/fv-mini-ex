# E127 · Flush one dirty line: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with out-parameters, `requires`/`ensures`, maps with `k in m`
and the lookup `m[k]`, map literals `map[1 := 10]`, sets, and `m.Keys` (the set of keys of `m`).
**New here:** the map update `m[k := v]`, key removal `m - {k}`, reading a map comprehension
`map x | x in m :: e`, map equality proved key by key, and the memory-hierarchy model that every
problem of this topic shares: 16 addresses as the subset type `Addr`, one int per line, memory as
a total map, dirty lines as a partial map, and the overlay view `Overlay(mem, dirty)`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E127` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | the out-parameters, as the body leaves them, break that `ensures` | the right map for that out-parameter (R1, R2) |
| out-parameter 'mem'', which is subject to definite-assignment rules, might be uninitialized at this return point | the body never assigns that out-parameter | assign it (R1 or R2) |
| element might not be in domain | a lookup `m[k]` where `k in m` is not known, for example `dirty'[a]` after `a` was removed | look the value up in a map that still has the key (R2) |
| assertion might not hold | the asserted fact is not known there (or is false) | the step that would supply it |

---

## Part 1 · `Flush`

Statement: the machine has 16 addresses, `type Addr = x: int | 0 <= x < 16` (a **subset type**:
an `int` known to lie in `0 .. 15`), and word-sized lines, so a cache line holds one `int`.
Memory `mem: map<Addr, int>` is **total**: `requires forall x: Addr :: x in mem` says every
address is a key. A **write-back cache** does not copy a CPU store to memory at once. It keeps the
newest value in the cache and marks the line **dirty**: `dirty: map<Addr, int>` maps each dirty
address to the value the CPU last stored there, a value memory does not have yet. A CPU load
returns the cached value, so what the CPU sees is the frozen view

```dafny
ghost function Overlay(mem: map<Addr, int>, dirty: map<Addr, int>): map<Addr, int> {
  map x: Addr | x in mem :: if x in dirty then dirty[x] else mem[x]
}
```

the dirty value where there is one, memory elsewhere. A **writeback** (flush) of line `a` copies
its value to memory and marks it clean. `Flush(mem, dirty, a)` returns the new memory `mem'` and the
new dirty lines `dirty'` (`'` is an ordinary letter in a Dafny name). The five `ensures` pin both
results: memory stays total and changes at most at `a`; `a` is no longer dirty, and every other
dirty line stays dirty with its value; and `Overlay` is unchanged, so the CPU cannot tell that the
flush happened. That last clause also decides the value written to memory at `a`. The later
write-back problems of this topic (a whole cache, a store buffer, a two-level hierarchy) all use
this view: eviction and writeback are steps the CPU does not see.

### Writing memory

**R1 · `m[k := v]` (map update)** changes the **context**: the result is a new map in which `k` is
a key with value `v`, and every other key keeps its membership and its value. `m` itself is a value
and does not change: after `r := m[k := v]` nothing new is known about `m`. Placeholders:
`m: map<int, int>`, `k v: int`, in the method `R1_update(m, k, v)`.

| Experiment | Verifier |
|---|---|
| off R1 `r := r[k := v];` | ✗ postcondition `ensures k in r && r[k] == v` |
| probe `assert r.Keys == m.Keys + {k};` | ✓ known |
| probe `assert k in m;` | ✗ unknown |

Without the step `r` is still `m`, which need not have the key `k`: the error points at the
`ensures` about `k` (twice, once per half of the `&&`), and the one about the other keys holds. The
second probe fails because the update made a new map and told the verifier nothing about `m`.

### Marking the line clean

**R2 · `m - {k}` (key removal)** changes the **context**: `k` is not a key of the result, and every
other key keeps its membership and its value. `m - s` removes every key in the set `s`. Afterwards a
lookup at `k` in the result is illegal. Placeholders: `m: map<int, int>`, `k: int`, in the method
`R2_remove(m, k)`.

| Experiment | Verifier |
|---|---|
| off R2 `r := r - {k};` | ✗ postcondition `ensures k !in r` |
| probe `assert r.Keys == m.Keys - {k};` | ✓ known |
| probe `var bad := r[k];` | ✗ "element might not be in domain" |

The last probe is the trap of step 1 in the exercise: after `dirty' := dirty - {a}`, the value at
`a` is still `dirty[a]`, but `dirty'[a]` no longer exists.

### Reading the view

**R3 · `map k | k in m :: e` (map comprehension)** changes the **context**: its keys are exactly
the `k` with `k in m`, and its value at such a `k` is `e`. In the guide's `Effective(file, flags)`
the keys are the file's settings and the value is the flag where one is given, like `Overlay` with
memory as the file and the dirty lines as the flags. On literal maps the verifier computes it.
Placeholders: the guide's `Effective`, in the lemma `R3_view()`.

| Experiment | Verifier |
|---|---|
| probe `assert Effective(map[1 := 10, 2 := 30], map[1 := 20])[1] == 20;` | ✓ known |
| probe `assert Effective(map[1 := 10, 2 := 30], map[1 := 20])[2] == 30;` | ✓ known |
| probe `assert 2 in Effective(map[1 := 10], map[2 := 20]);` | ✗ unknown |
| probe `assert Effective(map[1 := 10], map[2 := 20]) == map[1 := 10];` | ✓ known |

A flag for a setting the file lacks is ignored: the keys come from `file` only. In the exercise
memory is total, so `Overlay` has all 16 addresses as keys.

### The view is unchanged

**R4 · `A == B` on maps** as a **goal** is proved key by key: the same keys, and the same value at
every key (extensionality). Updates, removals and comprehensions need no `assert` for it. A false
equation stays unproved. Placeholders: `m: map<int, int>` with `k in m`, `v: int`, in the lemma
`R4_equal(m, k, v)`.

| Experiment | Verifier |
|---|---|
| probe `assert (m - {k})[k := m[k]] == m;` | ✓ known |
| probe `assert m[k := v] - {k} == m - {k};` | ✓ known |
| probe `assert m[k := v] == m;` | ✗ unknown |

The third probe holds only when `m[k] == v`, which nothing says. In the exercise the `Overlay`
clause is such an equation; the verifier checks it address by address with no help.

### Worked combinations

**W1 · R2 + R4:** drop the command-line flag for setting `k`. The program then uses the file's value
at `k` and nothing else changes; the equation between the two `Effective` maps needs no `assert`.

| Experiment | Verifier |
|---|---|
| off W1 `flags' := flags' - {k};` | ✗ postcondition `ensures Effective(file, flags') == Effective(file, flags)[k := file[k]]` |
| probe `assert Effective(file, flags')[k] == file[k];` | ✓ known |

**W2 · R1 + R4:** give setting `k` the flag value `v`. The program then uses `v` at `k`, and nothing
else changes.

| Experiment | Verifier |
|---|---|
| off W2 `flags' := flags'[k := v];` | ✗ postcondition `ensures Effective(file, flags') == Effective(file, flags)[k := v]` |

`Flush` uses both: an update of the lower layer (memory, like W2 on `flags`) and a removal from the
upper layer (the dirty lines, like W1), chosen so that the view does not change at all.

## Traps

- **A dropped line is lost data.** `mem' := mem; dirty' := dirty - {a};` marks the line clean
  without writing it back: "a postcondition could not be proved on this return path", related
  location the `Overlay` clause. The CPU would now read the old memory value at `a`.
- **The value comes from `dirty`, not `dirty'`.** Writing `dirty'` first and then
  `mem' := mem[a := dirty'[a]];` fails with "element might not be in domain": `a` is no longer a
  key of `dirty'`. The input `dirty` is a value and still has it.
- **Assign both out-parameters.** A missing assignment gives "out-parameter … might be
  uninitialized" and postcondition errors for the clauses about it. The empty stub gives four
  postcondition errors (the two `mem'` clauses and the two `dirty'` clauses) plus that error for
  `dirty'`. It shows no error for the `Overlay` clause: after a failed clause the verifier assumes
  it and checks the next ones, so a later clause can be hidden until the earlier ones hold.
- **Memory is total.** `mem[a := v]` keeps `mem.Keys` only because `a` is already a key, which
  `requires forall x: Addr :: x in mem` gives. Without that `requires`, `mem'.Keys == mem.Keys`
  would fail for an `a` outside memory.
- **Nothing to prove by hand.** The `Overlay` clause is a map equation, checked key by key (R4).
  An `assert` or lemma for it is not needed.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a map with key `k` set to `v` | `m[k := v]` (a new map; `m` is unchanged) | R1 |
| a map without key `k` | `m - {k}`; without several keys, `m - {k1, k2}` | R2 |
| the keys of a map | `m.Keys` (a set): `(m[k := v]).Keys == m.Keys + {k}`, `(m - {k}).Keys == m.Keys - {k}` | R1, R2 |
| a map built key by key | `map x \| x in m :: e` (keys: those of `m`; value at `x`: `e`) | R3 |
| prove two maps equal | nothing: same keys, same value at each key, checked by the verifier | R4 |
| the CPU's view of a write-back cache | `Overlay(mem, dirty)`: dirty value on top, memory elsewhere | R3 |
| write back dirty line `a` | memory gets `dirty[a]` at `a`; `a` leaves the dirty map | W1, W2 |
| the error at a lookup of a removed key | "element might not be in domain" | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
