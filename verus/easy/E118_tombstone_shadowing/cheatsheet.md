# E118 · A tombstone hides the older value: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, enums and `match`, `Option`, `u32`/`u64`,
spec code, `if`/`return`. **New here:** nested patterns on an `Option` of an enum with a payload
and what a catch-all arm knows, an `ensures` written as one shape test per case (`matches`, `==`,
`is`), exec `==` on an `Option` of a `Structural` enum, and the newest-level-wins rule with
tombstones.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E118` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | for inputs of that clause's shape, the value returned is not the one the clause asks for | an arm for that shape, before any catch-all (R2) |
| postcondition not satisfied … `at this exit` | the failure is at that `return`, not at the end of the body | look at which inputs reach that return |
| error[E0004]: non-exhaustive patterns: `Some(Entry::Del)` not covered | a `match` has no arm for that shape; rustc stops before verification | add the arm, or a catch-all `_ =>` (and decide what it should return) |
| assertion failed | the asserted fact is not known there | in a catch-all arm, list the shapes it really covers (R1) |

In the trees Verus writes a `matches` clause as `old(u) is Some && (old(u).0 is File && true) ==>
let s = old(u).0.0; …`: `.0` is the payload of `Some`, and `.0.0` the payload inside it. A
parameter `u` appears as `old(u)`. `==` between enum values prints as `=~=`.

---

## Part 1 · `get2`

Statement: a two-level LSM store (log-structured merge tree). For one key, the memtable `mem`
(in memory, the newer level) and `disk` (an older on-disk run) each hold `Some(e)` or `None` (no
entry at that level). An `Entry` is `Put(v)` (the key's value is `v`) or `Del` (a tombstone: the
key was deleted). The newest level with an entry decides: `get2` returns `Some(v)` for `Put(v)`,
and `None` for `Del`, without looking at `disk`. When `mem` has no entry, the result is
`visible(disk)`: `Some(v)` for `Some(Put(v))`, and `None` for `Some(Del)` or `None`. A tombstone
is an entry, so it hides an older `Put` of the same key.

### Matching nested shapes

**R1 · `match` on an `Option` of an enum with a payload** changes the **context** in each arm.
Patterns nest: in the arm `Some(Upper::File(s)) =>`, `u == Some(Upper::File(s))` is known, with
`s` bound to the payload. A catch-all arm `_ =>` knows only that the earlier arms did not match, so
it covers `None` **and** `Some(Upper::Whiteout)`. In an `ensures`, `u matches Some(Upper::File(s))
==> P(s)` tests the shape and binds `s` for `P`, and `u is None` tests the variant only.
Placeholders: `Upper` is `File(u32)` or `Whiteout`, `u: Option<Upper>`.

| Experiment | Verifier |
|---|---|
| off R1 `Some(Upper::File(s)) => s,` | ✗ postcondition `u matches Some(Upper::File(s)) ==> n == s,` · ✘ `n == s` |
| probe `assert(u is None);` | ✗ unknown |
| probe `assert(u is None \|\| u == Some(Upper::Whiteout));` | ✓ known |

Without the step a file falls into the catch-all and returns `0`. The two probes show what the
catch-all arm knows: not `u is None`, because a whiteout lands there too.

### One clause per case

**R2 · an `ensures` made of shape tests** (`u matches …`, `u == Some(Upper::Whiteout)`, `u is
None`, each followed by `==>`) changes the **goal list**: one goal per clause, and a clause says
something only about inputs that pass its test. Each case must be handled on its own: a case that
falls into another arm fails exactly the clause for its shape, and the other clauses still pass.
An arm for the constant variant, placed before the catch-all, keeps it from falling through.
Placeholders: `u: Option<Upper>`, a default `d: u32` for `None`.

| Experiment | Verifier |
|---|---|
| off R2 `Some(Upper::Whiteout) => 0,` | ✗ postcondition `u == Some(Upper::Whiteout) ==> n == 0,` · ✘ `n == 0` |

Without the step the whiteout falls through to `_ => d`. Only its own clause fails.

### Exec equality on the enum

**R3 · `#[derive(Structural)]`** (with `PartialEq, Eq`) changes the **context** after an exec
`==` on the type, and on an `Option` of it: the `bool` returned is the spec `==` (same variant,
equal payloads). Without `Structural`, exec `==` runs `PartialEq` code the verifier knows nothing
about. A second derive line adds to the first, which is why the step can be toggled on its own.
The exercise's `Entry` already derives `Structural` inside the spec. Placeholders: `Upper`, `u`.

| Experiment | Verifier |
|---|---|
| off R3 `#[derive(Structural)]` | ✗ postcondition `b == (u == Some(Upper::Whiteout)),` · ✗ postcondition `upper matches Some(Upper::File(s)) ==> r == Some(s),` · ✗ postcondition `upper == Some(Upper::Whiteout) ==> r is None,` · ✘ `old(u).0 == Whiteout` · ✘ `r is None` |

The step is on the enum, so it breaks every exec `==` on it: `r3_is_whiteout`, and both of
W1's paths (its early return may now be taken for a file, `at this exit`, and the whiteout may
reach the match's catch-all).

### Worked combinations

**W1 · R1 + R2 + R3:** look a name up through an overlay file system. The upper layer is newer
and decides when it has an entry: a file gives its size, and a whiteout (the name was deleted in
the upper layer) gives `None`, without consulting the lower layer. Only when the upper layer has
nothing does the lower layer's answer come back. The whiteout is tested first with an exec `==`
(R3), and a match handles the rest (R1).

| Experiment | Verifier |
|---|---|
| off W1 `return None;` | ✗ postcondition `upper == Some(Upper::Whiteout) ==> r is None,` · ✘ `r is None` |
| probe `assert(upper is None);` | ✓ known |

Without the step the whiteout falls through to the lower layer: the tombstone bug. After the early
return the catch-all knows `upper is None`, unlike R1's probe. The exercise is W1 with the
tombstone handled by its own match arm, and with the older level an `Option<Entry>` read through
`visible`.

## Traps

- **A tombstone is an entry, not a miss.** `Some(Entry::Del)` must return `None` even when `disk`
  holds a `Put`. Folding it into a catch-all that reads `disk` fails the `Del` clause (R2, W1).
- **`_ =>` covers more than `None`.** After `Some(Entry::Put(v))`, a catch-all also gets
  `Some(Entry::Del)` (R1's probe). Write the three arms out: rustc then reports a forgotten shape
  as E0004 before verification.
- **Exec `==` on an enum needs `Structural`.** With a plain `#[derive(PartialEq, Eq)]` the verifier
  knows nothing about the `bool` returned (R3). `Entry` derives `Structural`, so
  `mem == Some(Entry::Del)` is meaningful in exec code.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take an enum's payload out of an `Option` | `match u { Some(Upper::File(s)) => s, _ => 0 }` | R1 |
| state a result case by case | `ensures u matches Some(Upper::File(s)) ==> n == s, u is None ==> n == 0` | R1 R2 |
| keep a constant variant out of the catch-all | `Some(Upper::Whiteout) => 0,` before `_ => d` | R2 |
| exec `==` that the verifier understands | `#[derive(PartialEq, Eq, Structural)]`, then `u == Some(Upper::Whiteout)` | R3 |
| newest level wins, tombstones included | test the newer level's shapes first; read the older one only on `None` | W1 |
| try a SKELETON checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
