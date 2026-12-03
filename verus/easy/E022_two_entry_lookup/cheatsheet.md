# E022 · Two-entry lookup: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: exec `fn` with `requires`/`ensures`, `proof fn`, `u32`/`u64`, the
unbounded spec integer `int` (a literal `7int` is `7` typed as `int`), `assert`, `if … else` as an
expression. **New here:** spec maps (`Map<K, V>`): the literal `map![k => v, …]`,
`m.insert(k, v)`, `m.dom()`, `m[k]`; and `Option` in a contract (`r is Some`, `r->0`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E022` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at that return, what the verifier knows does not imply that clause | the branch that returns there returns the wrong value, or needs a fact (a `requires`, a test in the `if`) |
| assertion failed | the asserted fact is not known there | the fact needs a condition, e.g. `r is Some ==>` before `r->0` (R3), or `a != b` before reading the first key (R1) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is a part not proved (it may still be true, see below) | look at the `✘` parts; for a `<==>`, check each direction yourself |

In the trees Verus writes the literal `map![a => x, b => y]` as `empty().insert(a, x).insert(b, y)`,
`m[k]` as `m.index(k)`, `m.dom().contains(k)` as `m.dom().to_iset().contains(k)`, and `r->0` as
`r.0`. `old(q)` is the parameter `q` as it was passed in.

A `✘` does not always mean the part is false. The tree evaluates each part on its own, and a line
`function is uninterpreted` under a `✘` says it could not evaluate a map function there: that part
may be one it could not check rather than one that fails. The stub (body `None`) shows this: the
tree marks `r is Some ==> … .contains(old(q))` ✘, yet with `r` equal to `None` that direction holds.
When a `<==>` fails, check each direction yourself and fix the one that is really false. R3 shows
the same with no map at all.

---

## Part 1 · `lookup2`

Statement: given two keys `k1`, `k2` with values `v1`, `v2` and a query `q`, return `Some(v)` exactly
when `q` is a key of the spec map `map![k1 => v1, k2 => v2]`, with `v` its value there, and `None`
otherwise. The map exists only in the spec: the exec code compares `u64`s.

### The map literal and its values

**R1 · `map![a => x, b => y]` and `m[k]`** change the **goal**: the literal is the spec map
`Map::empty().insert(a, x).insert(b, y)`, so a clause that mentions it is a clause about that chain
of inserts, and `m[k]` is the value at a key `k` of `m`. A later insert at the same key
**overwrites** the earlier one: the value at the last key `b` is always `y`, while the value at the
first key `a` is `x` only when `a != b`. Placeholders: `a b: int`, values `7int`, `9int` (written
with the suffix so the map's values are `int`s; `Map::<int, int>` names that map type).

| Experiment | Verifier |
|---|---|
| off R1 `a != b,` | ✗ postcondition `map![a => 7int, b => 9int][a] == 7` |
| probe `assert(map![a => 7int, b => 9int] == Map::<int, int>::empty().insert(a, 7int).insert(b, 9int));` | ✓ known |
| probe `assert(map![a => 7int, b => 9int][b] == 9);` | ✓ known |
| probe `assert(map![a => 7int, a => 9int][a] == 9);` | ✓ known |

The first probe is true by definition: the macro writes exactly that chain. The last probe is the
overwrite with equal keys written out.

### The domain

**R2 · `m.dom()` and `m.dom().contains(k)`** change the **goal**: `m.dom()` is the set of keys of
`m`, and for a literal `map![a => x, b => y].dom().contains(c)` holds exactly when `c == a` or
`c == b`, whatever the values. So `c` is *not* a key only when it differs from both keys. When
`a == b` the domain has one element. Placeholders: `a b c: int`, values `1int`, `2int`.

| Experiment | Verifier |
|---|---|
| off R2 `c != b,` | ✗ postcondition `!map![a => 1int, b => 2int].dom().contains(c)` |
| probe `assert(map![a => 1int, b => 2int].dom().contains(b));` | ✓ known |
| probe `assert(map![a => 1int, b => 2int].dom().len() == 2);` | ✗ unknown |

The last probe fails because nothing says `a != b`: the two inserts may share a key.

### Returning an Option

**R3 · `r is Some` and `r->0`** change the **goal list**: `r is Some <==> P` asks for `Some` exactly
when `P` holds (both directions are goals), and `r is Some ==> r->0 == e` asks for the right value
only when `r` is `Some`. `r->0` of a `None` is some unknown value, so a fact about it is provable
only under `r is Some`. Placeholders: `x y: u32`, `r: Option<u32>`, a division that is defined only
for `y != 0`.

| Experiment | Verifier |
|---|---|
| off R3 `if y != 0 { r = Some(x / y); }` | ✗ postcondition `r is Some <==> y != 0` · ✘ `r is Some == !(old(y) == 0)` |
| probe `assert(r is None ==> y == 0);` | ✓ known |
| probe `assert(r->0 == x / y);` | ✗ unknown |

Without the step `r` stays `None`, so the direction `y != 0 ==> r is Some` of the `<==>` is false.
The tree marks both directions ✘, but the ✘ on `r is Some ==> !(old(y) == 0)` is a tree artifact:
with `r` equal to `None` that direction holds. The second postcondition still holds: under
`r is Some` it asks nothing of a `None`.

The exercise combines the three: one `if … else if … else` chain whose branches return `Some(…)`
(R3) at the keys of the domain (R2), testing the key whose insert wins (R1) first.

## Traps

- **`k1` and `k2` may be equal.** Then the map has one key and its value is `v2`: the second insert
  overwrites the first (R1). Testing `q == k1` first returns `v1` there and fails the second
  postcondition.
- **The domain of a two-entry literal may have one element** (R2): do not count on two distinct keys.
- **`r->0` means something only under `r is Some`** (R3). The second postcondition says nothing about
  `None`, so the `None` branch needs only the first.
- **The map is spec-only.** Exec code cannot build or read `map![…]`; compare the `u64` keys directly.
- **A ✘ in the tree is not always a false part.** Under a failed `<==>` the tree may mark a
  direction ✘ that holds (`function is uninterpreted`, or `r is Some ==> …` when `r` is `None`).
  Check each direction yourself.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a two-entry spec map | `map![a => x, b => y]` (= `Map::empty().insert(a, x).insert(b, y)`) | R1 |
| the value at a key | `m[k]`; a later insert at the same key wins | R1 |
| is `k` a key? | `m.dom().contains(k)`; for a literal: `k == a \|\| k == b` | R2 |
| return a value or nothing | `Some(v)` / `None` in an `Option<T>` | R3 |
| say "Some exactly when P", "the value is e" | `r is Some <==> P`, `r is Some ==> r->0 == e` | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
