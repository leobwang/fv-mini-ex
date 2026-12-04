# M188 · Landlock rule check: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u8`, `u64`
and `usize`, `Vec` with its view `v@`, structs, `spec fn`, `proof fn`, and paths as
`Vec<Vec<u8>>` with `deep_view()` (M186). **New here:** the entry fact between a deep view and an
entry's view, a `b == (forall …)` result with an early `return false`, a fold over a `Vec` of
structs on `take(i)`, and bit identities by `by (bit_vector)`.

**Words.** *Landlock* is a Linux security module that lets an unprivileged process sandbox itself.
ABI v1 knows 13 filesystem *access rights* (`EXECUTE`, `WRITE_FILE`, `READ_FILE`, `READ_DIR`,
`REMOVE_DIR`, `REMOVE_FILE`, `MAKE_CHAR`, `MAKE_DIR`, `MAKE_REG`, `MAKE_SOCK`, `MAKE_FIFO`,
`MAKE_BLOCK`, `MAKE_SYM`), bits 0 to 12 of a `u64` mask. A *ruleset* names the rights it
*handles*; a right it does not handle is never restricted. A `LANDLOCK_RULE_PATH_BENEATH` rule
grants rights on a directory and on everything beneath it. An access to path `p` that requests the
rights `req` is allowed when every handled requested right is granted by some rule whose directory
is a component prefix of `p`. In masks: `req & handled & !granted == 0`, where `&`, `|`, `!` are
bitwise and, or, not, and `x & !y == 0` says "x is a subset of y". *Component prefix* means whole
names: `/home/al` is not a prefix of `/home/alice`, although the byte string `"/home/al"` is a
prefix of `"/home/alice"`. That byte-prefix confusion is a classic sandbox bug. The second one is
`..`: under a plain prefix test a rule on `/home/alice` covers `/home/alice/../bob`, which is
`/home/bob`. Real Landlock never sees such a path: it checks the resolved file, walking up its
parent directories. The model says the same with `requires canonical(…)` on `p` and on every rule
path: absolute and already resolved, every component a normal name (nonempty, not `.` or `..`, no
`/` or 0 byte), as `canonical` in M186. The proof never uses these `requires`; they say on which
paths a prefix test is the right check.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M188` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on `b == is_prefix(…)`, at the `return false` | the verifier does not know that the components that differ in exec make the deep views differ at `k` | R1's entry fact for `dir` before the comparison |
| postcondition not satisfied, on `b == is_prefix(…)`, at the final `true` | nothing says the components below `dir.len()` all agree | the agreement invariant (R3) |
| precondition not satisfied (pointing into `std_specs/vec.rs`), tree `k < p.view().len()` | a read `p[k]` whose bound is not known in the loop: the length test before the loop is forgotten there | restate `dir.len() <= p.len()` as an invariant (R2) |
| invariant not satisfied at end of loop body, on `acc == granted(…)` | one pass does not give the fold for `i + 1`: the fold was not unfolded (R4), or the no-match branch adds `\| 0` without the bit fact (R5) | R4 at the top of the body; R5 in the `else` branch |
| postcondition not satisfied, on `r == (… granted(rules@, …) …)` | the invariant talks about `rules@.take(rules.len())`, the ensures about `rules@` | R6 after the loop |
| assertion failed, on a `& \| !` fact without `by (bit_vector)` | the default solver knows nothing about bitwise operators | add `by (bit_vector)` (R5) |
| bitvector assertion not satisfied | the bit fact is false at that width, or it needs a fact the bit-vector solver cannot see (it sees only its formula and its own `requires`) | state the fact about the variable itself (R5) |
| `… =~= … ✘` followed by `datatype is opaque here` | a failed `==` between sequences, compared entry by entry. The note only means the tree cannot split it further. The cause is a missing fact: R1, an invariant, or an R4/R6 step | find which of those is missing |
| note: recommendation not met (pointing into `seq.rs`) | beside a real error: a spec index `s[k]` whose bound is not known there. Information only | fix the real error next to it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees `v@` is `v.view()`, `s[k]` is `s.index(k)`, `old(x)` is a parameter as passed, and
`v.len()` is `spec_vec_len(v)`.

---

## Part 1 · `is_beneath`

Statement: given two paths `dir` and `p`, return whether `dir.deep_view()` is a component prefix of
`p.deep_view()`: `dir` has at most as many components as `p`, and each of `dir`'s components equals
`p`'s at the same position.

### Comparing components

**R1 · `assert(v.deep_view()[k] == v[k]@);`** changes the **context**. For `v: Vec<Vec<u8>>`, entry
`k` of the deep view and the view of the entry `v[k]` are equal sequences, but the verifier sees
that only element by element, which an `==` written in an `assert` asks for. Exec `v[0] == u[0]`
compares two components. When it returns `true`, the verifier already links that to the deep views.
When it returns `false`, "the deep views differ at 0" needs this fact first. In the exercise the
`false` case is the `return false` at a mismatch, so write the fact for `dir[k]` before comparing.
Placeholders: `v`, `u`: `Vec<Vec<u8>>`, index 0.

| Experiment | Verifier |
|---|---|
| off R1 `assert(v.deep_view()[0] == v[0]@);` | ✗ postcondition `!b ==> v.deep_view()[0] != u.deep_view()[0]` · ✘ `!(old(v).deep_view().index(0) == old(u).deep_view().index(0))` |

### The loop

**R2 · loop isolation** changes the **context** inside a loop: a fact known just before the loop
(here from an early `return false`) is **not** known in the body. Restate it as an invariant. It
then keeps `v[k]` in bounds for every `k < w.len()`. Placeholders: `v`, `w`: `Vec<u8>`, the test
`w.len() > v.len()`.

| Experiment | Verifier |
|---|---|
| off R2 `w.len() <= v.len(),` | ✗ precondition `let x = v[k];` |
| probe `assert(k < v.len());` | ✓ known |

**R3 · `ensures b == (forall|k| … ==> P(k))`** changes the **goal list**. A `return false` must show
a `k` where `P` fails: the current index, after the test. The final `true` must show `P` everywhere.
A loop that returns at the first failure keeps the invariant "P holds below k"; at `k = v.len()`
that is the `forall`. In the exercise `P(k)` is "component `k` of `dir` equals component `k` of
`p`", on the deep views. Placeholders: `v: Vec<u8>`, `P(k)` is `v[k] != 0`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|j: int\| 0 <= j < k ==> v[j] != 0,` | ✗ postcondition `b == (forall\|k: int\| 0 <= k < v.len() ==> v[k] != 0)` · ✘ `!(old(v).view().index(k) == 0)` |

### Worked combination

**W1 · R1 + R2 + R3:** the first index where two component lists of equal length differ, or their
length if none does. The restated `requires` keeps `u[k]` in bounds (R2), the invariant says every
earlier component agrees (R3), and R1's fact proves the difference at the `return k`.

| Experiment | Verifier |
|---|---|
| off W1 `v.len() == u.len(),` | ✗ precondition `if v[k] != u[k] {` · ✗ postcondition `r < v.len() ==> v.deep_view()[r as int] != u.deep_view()[r as int]` |
| off W1 `forall\|j: int\| 0 <= j < k ==> v.deep_view()[j] == u.deep_view()[j],` | ✗ postcondition `return k;` · ✗ postcondition `v.len()` · ✘ `old(v).deep_view().index(j) =~= old(u).deep_view().index(j)` |
| off W1 `assert(v.deep_view()[k as int] == v[k as int]@);` | ✗ postcondition `r < v.len() ==> v.deep_view()[r as int] != u.deep_view()[r as int]` · ✘ `!(old(v).deep_view().index(r) == old(u).deep_view().index(r))` |

The exercise turns W1 into a yes/no answer: a length test first (then R2 restates it), and
`return false` where W1 returns `k`.

## Part 2 · `landlock_allowed`

Statement: given the handled mask, the rules, a path `p` and the requested rights `req`, return
whether `req & handled & !granted(rules@, p.deep_view()) == 0`. `granted` ORs together the `access`
of every rule whose path is a component prefix of `p`, peeling off the last rule.

### The fold

**R4 · `assert(s.take(i + 1).drop_last() =~= s.take(i));`** changes the **context**. A fold that
peels off the last element (`total` and `common` in the guide, `granted` in the exercise) unfolds
on `s.take(i + 1)` only once the verifier knows that this prefix without its last element is
`s.take(i)`. `=~=` makes it compare the two sequences element by element. Placeholders:
`s: Seq<u8>`, `0 <= i < s.len()`, the fold `total`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(s.take(i + 1).drop_last() =~= s.take(i));` | ✗ postcondition `total(s.take(i + 1)) == total(s.take(i)) + s[i]` |

**R5 · `assert(F) by (bit_vector);`** changes the **context**: the default solver knows nothing
about `& | ^ !` on machine integers, not even that ANDing all-ones or ORing 0 changes nothing. The
bit-vector solver proves `F` at the fixed width (here `u64`), and `F` is known afterwards. It sees
only `F` itself, so state the fact about the variable directly. In the exercise the no-match branch
leaves `acc` alone, while the fold ORs in `grant_of == 0`. Placeholders: `x: u64`, the identity
`x & 0xFFFF_FFFF_FFFF_FFFF == x`.

| Experiment | Verifier |
|---|---|
| probe `assert(x & 0xFFFF_FFFF_FFFF_FFFF == x);` | ✗ assertion `assert(x & 0xFFFF_FFFF_FFFF_FFFF == x);` |
| probe `assert(x \| 0u64 == x);` | ✗ assertion `assert(x \| 0u64 == x);` |
| off R5 `assert(x & 0xFFFF_FFFF_FFFF_FFFF == x) by (bit_vector);` | ✗ postcondition `y == x & 0xFFFF_FFFF_FFFF_FFFF` |

**R6 · `assert(s.take(s.len() as int) =~= s);`** changes the **context**. After a loop over all of
`s`, the invariant talks about `s.take(s.len())` and the ensures about `s`. They are the same
sequence, but a spec fn applied to them is equal only once `=~=` has said so. Placeholders:
`s: Seq<u8>`, the fold `total`.

| Experiment | Verifier |
|---|---|
| off R6 `assert(s.take(s.len() as int) =~= s);` | ✗ postcondition `total(s.take(s.len() as int)) == total(s)` |

### A Vec of structs

**R7 · `let g = &gs[i];`** on a `Vec` of structs changes the **context**: `g` is `gs@[i]`, so in
spec code `g.uid` and `g.bits` are `gs@[i].uid` and `gs@[i].bits`. Exec code reads the fields
through `g`, and may pass a field by reference to another exec fn, as in `is_beneath(&rule.path, p)`.
That call gives back only `is_beneath`'s `ensures`. Placeholders: `gs: Vec<Grant>`, `i < gs.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(g.uid == gs@[i as int].uid);` | ✓ known |

### Worked combination

**W2 · R4 + R5 + R6 + R7:** the bits every grant to user `u` has, an AND fold with a running mask
`m` that starts at all-ones. Invariant: `m` is the fold over the first `i` grants. Body: unfold one
grant (R4), read it (R7), and in the other-user branch say that `& all-ones` keeps `m` (R5).
After the loop: R6.

| Experiment | Verifier |
|---|---|
| off W2 `m == common(gs@.take(i as int), u),` | ✗ postcondition `m == common(gs@, u)` |
| off W2 `assert(gs@.take(i + 1).drop_last() =~= gs@.take(i as int));` | ✗ invariant maintained `m == common(gs@.take(i as int), u)` |
| off W2 `assert(m & 0xFFFF_FFFF_FFFF_FFFF == m) by (bit_vector);` | ✗ invariant maintained `m == common(gs@.take(i as int), u)` |
| off W2 `assert(gs@.take(gs.len() as int) =~= gs@);` | ✗ postcondition `m == common(gs@, u)` |

The exercise is W2 with `|` for `&`, 0 for all-ones (both as the start and in the no-match
branch), and `is_beneath` for the user test. The result is then one subset test on the mask.

## Traps

- **Byte prefix is not component prefix.** Joining the components and comparing bytes accepts
  `/home/al` for `/home/alice`. `is_prefix` compares whole components with `==` on `Seq<u8>`, and
  so does exec `dir[k] != p[k]` on `Vec<u8>`.
- **A component prefix is the right check only on resolved paths.** Without the `canonical`
  `requires`, `/home/alice/../bob` would be beneath `/home/alice`. Resolve first (M186), then
  check.
- **The early length test is forgotten in the loop** (R2). Without the restated
  `dir.len() <= p.len()` the read `p[k]` is out of bounds as far as the verifier knows.
- **R1 is needed for `dir`, not for `p`.** `is_prefix`'s `forall` has the trigger `q[k]`, which is
  `dir.deep_view()[k]` here. The entry fact for `dir` proves the `return false`; the same fact for
  `p` alone leaves it unproved, and so does a fact that only mentions `dir.deep_view()[k]` (such as
  its length) without linking it to `dir[k]@`.
- **`| 0` is not known to change nothing** (R5). The natural `if is_beneath(…) { acc = acc | … }`
  has an empty `else` for the code, but the fold still ORs in `grant_of == 0` there.
- **AND instead of OR, or ignoring `handled`**, fails: AND gives the rights every matching rule
  grants (the invariant fails), and `req & !acc == 0` refuses unhandled rights that Landlock always
  allows (the postcondition fails).
- **Return the subset test on `acc` exactly as the ensures writes it**, `(req & handled & !acc) == 0`:
  then no bit reasoning is needed at the end.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| deep view entry `k` is entry `k`'s view | `assert(v.deep_view()[k as int] == v[k as int]@);` | R1 |
| a fact from before the loop, inside it | restate it as an invariant | R2 |
| `b == (forall …)` with an early `return false` | `invariant forall\|j: int\| 0 <= j < k ==> P(j)`, return false at the first `!P(k)` | R3 |
| unfold a last-element fold one step | `assert(s.take(i + 1).drop_last() =~= s.take(i as int));` | R4 |
| a bit identity (`x \| 0 == x`, `x & ones == x`) | `assert(F) by (bit_vector);` | R5 |
| the whole sequence after the loop | `assert(s.take(s.len() as int) =~= s);` | R6 |
| read a struct from a Vec | `let g = &gs[i];` then `g.field`, `&g.field` | R7 |
| x is a subset of y (masks) | `x & !y == 0` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
