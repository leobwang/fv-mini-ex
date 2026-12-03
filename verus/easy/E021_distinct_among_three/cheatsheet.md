# E021 · Distinct among three: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: exec `fn` and `proof fn` with `requires`/`ensures`, `u8`/`u64`,
`assert`, `if`/`else`, `return`. **New here:** the finite set literal `set![…]`, its size `s.len()`
and membership `s.contains(x)`, and how branch conditions (with `&&` and `||`) give the verifier
the case knowledge it needs to count a literal.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E021` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under `ensures r == …len()`, and `at the end of the function body` under the `if` expression) | in some branch the context does not fix which elements of the literal are equal, or the branch returns the wrong count for that case | split the cases so each branch's condition (and the negation of the earlier ones) decides every equality (R2, R3) |
| assertion failed | the asserted fact is not known there | the case split that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes a set literal `set![a, b]` as `empty().insert(a).insert(b)`, and `old(a)`
is the parameter `a` as it was passed in. Membership `s.contains(x)` in a finite set is printed as
`s.to_iset().contains(x)`: vstd defines a finite `Set` through a possibly infinite set type
`ISet`, and `to_iset()` is the same set viewed as one, so it means the same as `s.contains(x)`.
A failed `len()` equation shows no `✘` part: it is a single comparison.

---

## Part 1 · `distinct3`

Statement: for `a b c: u64`, return `r: u64` equal to the number of distinct values among `a`, `b`,
`c`, that is the size of the set literal `set![a, b, c]`.

### Set literals and their size

**R1 · `set![x, y, …]` and `s.len()`**: the size of a literal is computed from the
(dis)equalities in the **context**; the step, `requires x != y`, adds to the context the one this
count needs. The literal and `.len()` are terms, not steps: the literal is
`Set::empty().insert(x).insert(y)…`, inserting an element that is already there adds nothing, and
`s.len()` (a `nat`) counts the distinct elements. Equality of literals that differ only in order
or repetition is automatic. With no fact about `x` and `y`, the size of `set![x, y]` is only known
to be at most 2. Placeholders: `x y: char`.

| Experiment | Verifier |
|---|---|
| off R1 `x != y,` | ✗ postcondition `set![x, y, x].len() == 2,` |
| probe `assert(set!['a', 'b', 'a'].len() == 2);` | ✓ known |
| probe `assert(set![x, x] == set![x]);` | ✓ known |
| probe `assert(set![x, y] == set![y, x]);` | ✓ known |
| probe `assert(set![x, y].len() <= 2);` | ✓ known |
| probe `assert(set![x, y, 'a'].len() == 3);` | ✗ unknown |

The last probe fails although `x != y` is known: nothing says `x` or `y` differs from `'a'`.

### Branches give the case

**R2 · `if c { … }`** changes the **context** of each branch: inside the branch `c` is known;
after an `if` whose branch returned, or in the `else`, `!c` is known. An `else if` arm knows its
own condition and that every earlier condition was false. This is what lets R1 count a literal
in each branch. Placeholders: `a b: u8`, the set of their parities `set![a % 2, b % 2]`.

| Experiment | Verifier |
|---|---|
| probe `assert(set![a % 2, b % 2].len() == 2);` | ✗ unknown |
| probe `assert(set![a % 2, b % 2].len() == 1);` | ✓ known |
| off R2 `return 1;` | ✗ postcondition `r == set![a % 2, b % 2].len(),` |
| probe `assert(a % 2 != b % 2);` | ✓ known |

The first probe sits before the `if` (no case known), the second inside the branch, the last
after it.

**R3 · a condition with `||` or `&&`** changes the **context** of its branch by the whole
condition: in `if p || q { … }` the verifier knows `p || q`, not which one holds, and splits the
two cases by itself when a goal needs it. After the branch it knows the negation, `!p && !q`
(and after `if p && q`, it knows `!p || !q`). Placeholders: `a b: u8`, the membership
`set![a, b].contains(0)`.

| Experiment | Verifier |
|---|---|
| probe `assert(set![a, b].contains(0));` | ✓ known |
| probe `assert(a == 0);` | ✗ unknown |
| off R3 `return true;` | ✗ postcondition `r == set![a, b].contains(0),` · ✘ `empty().insert(old(a)).insert(old(b)).to_iset().contains(0)` |
| probe `assert(a != 0 && b != 0);` | ✓ known |

The exercise puts the three together: an `&&` test for "all equal", then an `||` test for "some
pair equal" whose branch also knows (R2) that not all three are equal, and an `else` that knows no
pair is equal. In each branch R1 counts `set![a, b, c]` by itself.

## Traps

- **The order of the tests matters.** "Some pair equal" is also true when all three are equal, so
  that test must come after the all-equal test; the reverse order fails the postcondition on the
  all-equal case (R2).
- **All three pairs belong in the `||` test** (`a == b`, `b == c`, `a == c`). With one left out,
  the `else` branch is reached in a case where two values coincide, and the postcondition fails.
- **No lemma and no `assert` are needed.** The size of a small literal comes from the case
  knowledge alone (R1); if the postcondition fails, look at which case a branch leaves open.
- **`s.len()` is a `nat`, `r` is a `u64`.** Comparing them in `ensures` is fine: spec code
  compares the values as integers.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a finite set of a few values | `set![x, y, z]` (duplicates collapse, order does not matter) | R1 |
| its number of distinct elements | `s.len()` (a `nat`), computed by itself once the equalities are known | R1 |
| membership | `s.contains(x)` | R3 |
| knowledge of the case in a branch | `if c { … } else if d { … } else { … }`: each arm knows its condition and that the earlier ones are false | R2 |
| a case made of several equalities | `if p && q { … }` / `if p \|\| q { … }`; the verifier splits `\|\|` by itself | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
