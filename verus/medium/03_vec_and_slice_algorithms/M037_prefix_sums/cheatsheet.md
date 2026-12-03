# M037 · Prefix sums: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`. **New here:** `Vec::new`/`push`, `for` loops, loop
isolation, overflow obligations and widening, sequence extensionality (`=~=`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M037` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant or `assert` that supplies the missing fact |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body (R6), or a stronger invariant |
| invariant not satisfied before loop | the invariant is false at the start | fix the start values or the invariant at `i = 0` |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range | a bound in `requires` or the invariant (R5), or widen first (R4) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; `#![auto]` on the `forall` silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(v)` is `v` at the start of the function.

---

## Part 1 · `prefix_sums`

Statement: return a new `Vec<u64>` `out` with one more entry than `v`, where `out[i]` is the sum of
the first `i` elements of `v`, so `out[0] == 0`. `v.len() <= 0xFFFF_FFFF` makes every sum fit in
`u64`.

### Building the result

**R1 · `Vec::new()` and `w.push(x)`** change the **context**: after `push`, `w@` is the old `w@` with
`x` appended. So `w.len()` grew by one, `w[old length] == x`, and every earlier entry is unchanged.
Placeholders: `w: Vec<u64>`.

| Experiment | Verifier |
|---|---|
| off R1 `w.push(9);` | ✗ postcondition `w.len() == 2` · ✗ postcondition `w[1] == 9` · ✘ `spec_vec_len(w) == 2` |
| probe `assert(w@ =~= seq![5u64, 9u64]);` | ✓ known |

### The loop

**R2 · `for i in lo..hi` with `invariant J`** changes the **goal list**. The verifier knows
`lo <= i < hi` in the body by itself. It proves `J` at `i = lo`, proves that one pass of the body
keeps `J` (from `i` to `i + 1`), and proves the code after the loop from `J` at `i = hi`. Without `J`
it forgets everything the loop changed. `i` exists only inside the loop. Placeholders: `n: u32`, the
counter `c: u32`.

| Experiment | Verifier |
|---|---|
| off R2 `c == i,` | ✗ overflow `c = c + 1` · ✗ postcondition `c == n` · ✘ `c + 1 < 4294967296` |
| probe `assert(i < n);` | ✓ known |

Without the invariant the verifier no longer knows `c <= n`, so it cannot rule out `c + 1`
overflowing either.

**R3 · loop isolation** changes the **context** inside a loop: the function's `requires` are **not**
known there. The body and the invariant see only the invariant and the loop's own facts. A
precondition the loop needs is restated in the invariant, where it holds trivially at the start.
Placeholders: `n: u32` with `requires n <= 1000`.

| Experiment | Verifier |
|---|---|
| off R3 `n <= 1000,` | ✗ overflow `c = c + 1000` · ✘ `c + 1000 < 4294967296` |

### Arithmetic that cannot overflow

**R4 · widening with `as u64`** changes the **goal**: exec `x + y` on `u32` must stay below `2^32`,
which nothing guarantees for arbitrary `x, y`. `x as u64 + y as u64` cannot overflow, since each side
is below `2^32`. Arithmetic in spec code (`ensures`, `invariant`, `assert`) is on `int` and never
overflows. Placeholders: `x y: u32`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u32 = x + y;` | ✗ overflow `let bad: u32 = x + y;` · ✘ `x + y < 4294967296` |

**R5 · a bound in the invariant** changes the **goal list**: it adds "the bound holds and is kept",
and in exchange the running total's next `+` is safe. A bound `t <= i * K`, a variable times a
literal, is linear, so the verifier proves it without help: from `t <= i * 255` and `v[i] <= 255`
it gets `t + v[i] <= (i + 1) * 255`. Pick `K` as the largest value one step can add, and check that
`(largest i + 1) * K` fits the type. Placeholders: `v: &Vec<u8>` with `v.len() <= 1000`, the total
`t: u64`.

| Experiment | Verifier |
|---|---|
| off R5 `t <= i * 255,` | ✗ overflow `t = t + v[i] as u64` · ✗ postcondition `t <= v.len() * 255` |

### Unfolding the spec function

**R6 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**.
A recursive spec fn on sequences (`count` in the guide, `sum` in the exercise) peels off the last
element. So unfolding `count(s.subrange(0, k + 1))` needs "the longer prefix without its last
element is the shorter prefix". The verifier does not see that by itself. `=~=` makes it compare the
two sequences element by element (extensionality), and afterwards the unfolding works.
Placeholders: `s: Seq<u32>`, `k: int` with `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `count(s.subrange(0, k + 1)) == count(s.subrange(0, k))` |

### Entries pushed so far

**R7 · `w.len() == i` and `forall|k: int| 0 <= k < i ==> w[k] == F(k)`** change the **goal list**:
the invariant "every entry pushed so far is right" plus the length, which says where the next push
lands. `push` leaves earlier entries unchanged (R1), so writing entry `i` keeps both. Placeholders:
`w: Vec<u64>`, the rule `F(k) = 3 * k`.

| Experiment | Verifier |
|---|---|
| off R7 `w.len() == i,` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> w[k] == 3 * k` · ✗ postcondition `w.len() == n` · ✘ `spec_vec_len(w) == old(n)` |
| off R7 `forall\|k: int\| 0 <= k < i ==> w[k] == 3 * k,` | ✗ postcondition `forall\|k: int\| 0 <= k < n ==> w[k] == 3 * k` · ✘ `w.view().index(k) == 3 * k` |
| probe `assert(w[i as int] == 3 * i);` | ✓ known |

### Worked combinations

**W1 · R2 + R5 + R6:** count the even elements of `v` with a running count `c: usize`. Invariant:
`c` counts the scanned part, and `c <= i` bounds it for the `+ 1`. Body: unfold `count` one element.
After the loop the scanned part is `v@.subrange(0, v.len())`, and one more `=~=` makes that `v@`.

| Experiment | Verifier |
|---|---|
| off W1 `c == count(v@.subrange(0, i as int)),` | ✗ postcondition `c == count(v@)` |
| off W1 `c <= i,` | ✗ overflow `c = c + 1` · ✘ `c + 1 < 4294967296` · ✘ `c + 1 < 18446744073709551616` |
| off W1 `assert(v@.subrange(0, i + 1).drop_last() =~= v@.subrange(0, i as int));` | ✗ invariant maintained `c == count(v@.subrange(0, i as int))` |
| probe `assert(c == count(v@));` | ✗ assertion `assert(c == count(v@));` |
| off W1 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `c == count(v@)` |

The two `✘` lines for `c <= i` are Verus checking both possible sizes of `usize` (32 and 64 bits).

**W2 · R1 + R4 + R7:** a new `Vec<u64>` `w` with `w[k] == v[k] + 1`, widened so `+ 1` cannot
overflow.

| Experiment | Verifier |
|---|---|
| off W2 `forall\|k: int\| 0 <= k < i ==> w[k] == v[k] + 1,` | ✗ postcondition `forall\|k: int\| 0 <= k < v.len() ==> w[k] == v[k] + 1` · ✘ `w.view().index(k) == old(v).view().index(k) + 1` |

The exercise combines the two: a running total like W1's `c`, and a `Vec` built by `push` like W2's
`w`, whose first entry is pushed before the loop.

## Traps

- **`requires` are forgotten inside loops** (R3). Restate `v.len() <= 0xFFFF_FFFF` in the invariant,
  or the overflow bound has nothing to stand on.
- **Overflow is checked on every exec `+`**, including `acc + v[i]`. Widen `v[i]` to `u64` (R4) and
  keep a bound on `acc` (R5).
- **`out` has one more entry than `v`.** Push `0` before the loop, so the invariant is
  `out.len() == i + 1` and covers `k <= i`, not `k < i`.
- **`sum` does not unfold by itself** on `v@.subrange(0, i + 1)` (R6). Without the step the total's
  invariant is "not satisfied at end of loop body", even though it is true.
- **`subrange` takes `int`.** In spec code `i + 1` on a `usize` is already an `int`, but a bare `i`
  is a `usize`: write `v@.subrange(0, i as int)`. The same holds for `out[k]` with `k: int`.
- **`==` on sequences can fail where `=~=` succeeds.** `=~=` asks for the element-by-element
  comparison; after it, `==` is known.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an empty Vec, then its first entry | `let mut out: Vec<u64> = Vec::new(); out.push(0);` | R1 |
| a loop over `0 .. n - 1` | `for i in 0..n invariant … { … }` | R2 |
| a `requires` fact inside the loop | restate it in the invariant | R3 |
| add a `u32` to a `u64` | `acc + v[i] as u64` | R4 |
| a running total cannot overflow | `invariant acc <= i * K` | R5 |
| unfold a last-element spec fn one step | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R6 |
| "every entry pushed so far is right" | `invariant w.len() == i, forall\|k: int\| 0 <= k < i ==> w[k] == …` | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
