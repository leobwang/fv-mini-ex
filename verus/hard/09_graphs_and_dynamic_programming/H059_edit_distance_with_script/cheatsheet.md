# H059 · Edit distance with an edit script: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`. The M037 constructs (`Vec::new`/`push`, `for` loops,
loop isolation, widening, `=~=` on a prefix) and the H057 ones (a row built by push, a bound lemma
by induction, a lemma call in a `proof` block). **New here:** induction on a sequence of enum values
with `match`, the payload of an `Option` (`o->0`), unfolding a spec fn that reads from the front of
a suffix, `Vec::insert(0, x)`, a recursive exec fn with `decreases`, the row-length trigger of a
`Vec<Vec<u64>>` table, and `assert forall … implies … by`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H059` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | an invariant, a lemma call or an `assert` that supplies the missing fact |
| postcondition not satisfied, in a recursive `proof fn` | the induction hypothesis is missing in some branch or `match` arm | call the lemma itself there, on what that branch leaves (R1, R2) |
| precondition not satisfied, at a lemma call | the call's `requires` is not known at those arguments; often a sequence that is equal element by element but is a different term | `assert(s =~= t);` before the call (R3) |
| precondition not satisfied, at an exec read `t[i][j]` | `j < t[i]@.len()` is not known there | a row-length fact triggered on `t[x]@.len()` (R7) |
| recursive function must have a decreases clause | a recursive exec or proof fn has no termination measure | add `decreases e` to its statement (R6); never the `exec_allows_no_decreases_clause` that the help line offers |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | a step in the body: here usually a missing `=~=` that lets a spec fn unfold (R4) |
| possible arithmetic underflow/overflow | an exec `+` may leave `u64` | a bound from a lemma call in a `proof` block (R1) |
| assertion failed, on an `assert forall … by { … }` | the block does not prove the body for an arbitrary value | the lemma call inside the block (R8) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `v[k]` as `v.view().index(k)` and `o->0`
as `o.0`; `old(x)` of a plain parameter is just `x`, and `tmp%` is an argument computed before a call.

---

## Part 1 · `lemma_ed_le`

Statement (milestone): `ed(x, y) <= x.len() + y.len()`. `ed(x, y)` is the edit distance by its
recurrence on first elements: the other length when one side is empty, otherwise the smallest
(`min3`) of three branches. The exec code needs the bound: every table entry is at most
`10_000 + 10_000`, so `t[i - 1][j - 1] + 1` cannot overflow `u64`.

### A bound on a min-recurrence

**R1 · one recursive call bounds a min** changes the **context**. A minimum is at most each of its
branches, so the induction hypothesis at ONE smaller pair, the first branch's, bounds the whole
value: the other branches do not need their own calls. In an exec fn, `proof { lemma(args); }`
then puts the bound in the context and discharges an overflow goal. Placeholders: `meet(i, j)` (the
smaller of `meet(i - 1, j - 1)` and `1 + meet(i - 1, j)`), `x: u64`.

| Experiment | Verifier |
|---|---|
| probe `assert(meet((i - 1) as nat, (j - 1) as nat) <= i + j - 2);` | ✗ unknown |
| off R1 `r1_meet_le((i - 1) as nat, (j - 1) as nat);` | ✗ postcondition `meet(i, j) <= i + j` |
| off R1 `proof { r1_meet_le(i as nat, j as nat); }` | ✗ overflow `x + 1` · ✘ `x + 1 < 18446744073709551616` |

Before the call the hypothesis is not known (the probe fails); after it, `meet(i, j) <= i + j`
follows, since `meet(i, j)` unfolds one level by itself and is at most its first branch.

## Part 2 · `lemma_lower_bound`

Statement (milestone): if `apply(ops, x) == Some(y)` then `ed(x, y) <= cost(ops)`: no script that
turns `x` into `y` is cheaper than `ed`. `apply` reads `x` from the front, one op at a time, and is
`None` when an op needs an element that is not there or the ops end early.

### Induction on a script of enum values

**R2 · `match ms[0] { … }` with one recursive call per arm** changes the **context** of each arm.
With `decreases ms.len()` the lemma is an induction on the sequence. Each arm knows which variant
`ms[0]` is and names its payload (`Mv::Hop(x)`), so `pos` and `fare` unfold there by that arm, and
the arm's call on `ms.drop_first()` adds the hypothesis for the rest. The call's other arguments are
what that move leaves (`k`, `k - x`, `k + 1`), so the call's `requires` holds. Placeholders:
`enum Mv { Rest, Hop(u8), Back }`, `pos(ms)` where the moves end, `fare(ms)` the moves that are not
`Rest`.

| Experiment | Verifier |
|---|---|
| off R2 `r2_pos_le(ms.drop_first(), k);` | ✗ postcondition `k <= 255 * fare(ms)` |
| probe `assert(pos(ms.drop_first()) == k - x);` | ✓ known |
| off R2 `r2_pos_le(ms.drop_first(), k - x);` | ✗ postcondition `k <= 255 * fare(ms)` |
| off R2 `r2_pos_le(ms.drop_first(), k + 1);` | ✗ postcondition `k <= 255 * fare(ms)` |

In the exercise the arms are `Op::Keep`, `Op::Sub(c)`, `Op::Ins(c)` and `Op::Del`, and the call's
arguments are what the op leaves of `x` and `y`.

### The payload of an Option

**R3 · `let r = o->0;` and `assert(r =~= y.drop_first());`** change the **context**. `o->0` is
the value inside `o` (meaningful when `o is Some`). From `front(x, o) == Some(y)` the verifier knows
`o` is `Some(r)` with `seq![x] + r == y`, but not that `r` is the term `y.drop_first()` that
unfolding a spec fn on `y` produces, or that a call's `requires` mentions. `=~=` compares the two
element by element; afterwards they are equal. Placeholders: `front(x, o)` puts `x` in front of a
`Some` page, `ones(s)` counts the 1s in `s` from the front.

| Experiment | Verifier |
|---|---|
| probe `assert(o is Some);` | ✓ known |
| probe `assert(y[0] == x);` | ✓ known |
| probe `assert(Some(seq![x] + y.drop_first()) == Some(y));` | ✓ known |
| off R3 `assert(r =~= y.drop_first());` | ✗ postcondition `ones(y) == (if x == 1 { 1nat } else { 0nat }) + ones(o->0)` |

The third probe shows the other side: in an `assert` or an `ensures`, `==` between sequences, also
inside `Some`, is checked element by element by itself. So the payload needs `=~=` only where it
must become a particular term: a call's `requires` (W1) or a spec fn's unfolding (the off-R3 row). In
`trace` this is why the `apply` clause needs no assert that `suf(b@, j)` is
`seq![c] + suf(b@, j - 1)`.

### Worked combination

**W1 · R2 + R3 + R8:** no pen script prints `y` with fewer than `y.len()` pens. Induction on the
script with `match ps[0]`: the `Ink` arm peels the payload and calls the lemma on the rest; the
`Blot` arm prints `None`, which contradicts the `requires`, so it needs nothing. Then R8 states it
for every script.

| Experiment | Verifier |
|---|---|
| off W1 `assert(r =~= y.drop_first());` | ✗ precondition `print(ps) == Some(y)` · ✘ `print(tmp%).0 == tmp%` |
| off W1 `w1_len_le(ps.drop_first(), y.drop_first());` | ✗ postcondition `y.len() <= ps.len()` |
| off W1 `w1_len_le(ps, y);` | ✗ assertion `implies y.len() <= ps.len() by {` |

Without the `=~=` the failure is the call's precondition, not the postcondition: the call wants
`print(ps.drop_first()) == Some(y.drop_first())`, and the tree shows the payload part is the one
not proved. `lemma_lower_bound` is W1 with four arms and two sequences.

## Part 3 · `next_row`

Statement (milestone): given rows `0 .. i` of the table, entries `t[x][k] == ed(suf(a@, x), suf(b@, k))`
where `suf(s, i)` is the last `i` elements of `s`, return row `i`: `m + 1` entries with
`row[k] == ed(suf(a@, i), suf(b@, k))`. Entry `(i, j)` reads `a[n - i]` and `b[m - j]`, the first
elements of the two suffixes.

### Unfolding a front-reading spec fn on a suffix

**R4 · `assert(last_n(s, i).drop_first() =~= last_n(s, i - 1));`** changes the **context**. A spec
fn that reads from the front (`ones`, `ed`) unfolds on `last_n(s, i)` to a call on
`last_n(s, i).drop_first()`. That is `last_n(s, i - 1)`, the entry one step back, but the verifier
does not see it by itself: `=~=` compares the two element by element. After the assert the unfolding
connects to the shorter suffix. Placeholders: `last_n(s, i)` the last `i` elements of `s`.

| Experiment | Verifier |
|---|---|
| probe `assert(last_n(s, i)[0] == s[s.len() - i]);` | ✓ known |
| off R4 `assert(last_n(s, i).drop_first() =~= last_n(s, i - 1));` | ✗ postcondition `ones(last_n(s, i)) == (if s[s.len() - i] == 1 { 1nat } else { 0nat }) + ones(last_n(s, i - 1))` |

The first element is known without help (the probe); only the rest needs `=~=`. In `next_row` you
need it for both sides, `suf(a@, i)` and `suf(b@, j)`, and then R1's call at `(i - 1, j - 1)` for
the `+ 1`s: the entry above and the one to the left unfold to at most the diagonal + 1. Row 0
needs none of this: `ed` of an empty `x` unfolds to `y.len()` by itself, so the entry is `j`.

## Part 4 · `trace`

Statement (milestone): with the whole table, return `ops` with
`apply(ops@, suf(a@, i)) == Some(suf(b@, j))` and `cost(ops@) == t[i][j]`: a cheapest script for the
two suffixes, read off the table. It recurses toward `(0, 0)` with `decreases i + j`.

What each cell needs (measured on the solution):

| Cell | Op, toward | Needs |
|---|---|---|
| `(0, 0)` | none: the empty `Vec` | nothing |
| `(0, j)` | `Ins(b[m - j])`, `(0, j - 1)` | nothing: `ed` of an empty `x` unfolds to `y.len()` |
| `(i, 0)` | `Del`, `(i - 1, 0)` | R4's assert for `a` (without it: postcondition, the `apply` clause) |
| inside | Keep/Sub `(i - 1, j - 1)`, else Del `(i - 1, j)`, else Ins `(i, j - 1)` | R4's assert for `a` and for `b`, R1's call |

Inside, the last branch needs no test of its own: when `t[i][j]` equals neither earlier branch,
`min3` makes it the third. Keep and Sub may share one test, `t[i][j] == t[i - 1][j - 1] + dc` with
`dc` 0 when `a[n - i] == b[m - j]` and 1 otherwise (it verifies too). Use R4's `drop_first` form for
`b`: `assert(suf(b@, j as int) =~= seq![b@[m - j]] + suf(b@, j - 1))` in its place leaves the cost
clause and the overflow on `t[i - 1][j] + 1` unproved, as if no assert were there.

### Putting an op in front

**R5 · `w.insert(0, x)`, then `assert(w@.drop_first() =~= old_w);`** changes the **context**.
After `insert(0, x)`, `w@` is the old `w@` with `x` at position 0. A spec fn that reads from the
front unfolds on `w@` to a call on `w@.drop_first()`, and the verifier must be shown that this is
the old `w@`: name the old view first with `let ghost old_w = w@;`, then compare with `=~=`.
Placeholders: `v: Vec<u8>`, `x: u8`, `ones`.

| Experiment | Verifier |
|---|---|
| probe `assert(w@ == seq![x] + old_w);` | ✓ known |
| off R5 `assert(w@.drop_first() =~= old_w);` | ✗ postcondition `ones(w@) == (if x == 1 { 1nat } else { 0nat }) + ones(v@)` |

### A recursive exec fn

**R6 · `decreases k` on a recursive exec fn** changes the **goal list**: each recursive call adds
the goal that the measure at the call's arguments is smaller and stays `>= 0`, and the call adds its
`ensures` to the context. It is part of the statement. In `trace` the measure `i + j` is given;
every cell you recurse to has a smaller `i + j`. Placeholders: `k: u8`, a script of `k` hops.

| Experiment | Verifier |
|---|---|
| off R6 `decreases k,` | ✗ termination `fn r6_hops(k: u8) -> (ms: Vec<Mv>)` |

### Worked combination

**W2 · R4 + R5 + R6:** a script of moves read off the last `i` elements of `s`, by recursion toward
`i == 0` and `insert(0, ..)`: `Hop(1)` for a 1, `Rest` for anything else. Both sides unfold one step:
the script (R5) and the suffix (R4). This is `trace` in miniature, with one choice per step instead
of four.

| Experiment | Verifier |
|---|---|
| off W2 `assert(ms@.drop_first() =~= rest);` | ✗ postcondition `pos(ms@) == ones(last_n(s@, i as int))` · ✗ postcondition `fare(ms@) == ones(last_n(s@, i as int))` · ✘ `pos(ms.view()) == ones(last_n(old(s).view(), old(i)))` |
| off W2 `assert(last_n(s@, i as int).drop_first() =~= last_n(s@, i - 1));` | ✗ postcondition `pos(ms@) == ones(last_n(s@, i as int))` · ✗ postcondition `fare(ms@) == ones(last_n(s@, i as int))` |

## Part 5 · `edit_script`

Statement: return `(d, ops)` with `apply(ops@, a@) == Some(b@)`, `cost(ops@) == d`, and
`d <= cost(o)` for every script `o` with `apply(o, a@) == Some(b@)`: `d` is the edit distance and
`ops` a cheapest script. `a.len(), b.len() <= 10_000`.

### The row length of a table

**R7 · a row-length fact triggered on `t[x]@.len()`** changes the **context**. An exec read
`t[i][j]` on a `Vec<Vec<u64>>` has the precondition `j < t[i]@.len()`, so a `forall` whose trigger
is `t[x]@.len()` fires there and supplies it. `t[x].len()` is a different term (the tree writes it
`spec_vec_len(…)`): a forall triggered on it never fires at the read. The same holds for the
`requires` of `next_row` and `trace`, which are stated with `t[x]@.len()`. Placeholders:
`t, u: &Vec<Vec<u64>>`, the row length `m`.

| Experiment | Verifier |
|---|---|
| off R7 `forall\|x: int\| 0 <= x < t.len() ==> #[trigger] t[x]@.len() == m,` | ✗ precondition `t[i][j]` |
| probe `let bad = u[i][j];` | ✗ precondition `let bad = u[i][j];` |

### A statement about every script

**R8 · `assert forall|ms| P(ms) implies Q(ms) by { lemma(ms); }`** changes the **context**: inside
the block `ms` is arbitrary and `P(ms)` is known; the block proves `Q(ms)`; afterwards
`forall|ms| P(ms) ==> Q(ms)` is known, here as the postcondition. The lemma call inside the block is
what proves `Q` for that `ms`. In the exercise, `P` is `apply(o, a@) == Some(b@)` (the trigger of the
frozen `ensures`) and the lemma is `lemma_lower_bound`. Placeholders: R2's lemma.

| Experiment | Verifier |
|---|---|
| off R8 `r2_pos_le(ms, pos(ms));` | ✗ assertion `implies fare(ms) >= 2 by {` |

`ed(a@, b@)` is about `suf(a@, n)` and `suf(b@, m)` in the table, so also assert
`suf(a@, n as int) =~= a@` (and the same for `b@`), R4's move on a whole sequence.

## Traps

- **`=~=` before a call, not only before a postcondition.** In an `assert` or an `ensures`, `==`
  between sequences (also inside `Some`) is compared element by element by itself (R3's third
  probe; `trace`'s `apply` clause). A call's `requires` is not: without R3's assert,
  `lemma_lower_bound`'s recursive call fails its precondition. Nor does it rename a spec fn's argument:
  `ed(…, suf(b@, j))` unfolds to calls on `suf(b@, j).drop_first()`, and that exact term needs R4.
- **One call per `match` arm.** A hypothesis added in one arm is not known in the others (R2).
- **One `lemma_ed_le` call is enough** in `next_row` and `trace`, at `(i - 1, j - 1)`: the entry
  above and the entry to the left unfold to at most that + 1 (R1).
- **`t[x]@.len()`, not `t[x].len()`,** in every row-length invariant and `requires` (R7). With
  `t[x].len()` the calls to `next_row` and `trace` and the read `t[n][m]` fail their preconditions.
- **`suf(a@, n)` is not `a@` by itself.** Assert `suf(a@, n as int) =~= a@` (and for `b@`) before
  the optimality proof and the return.
- **Recursive exec fns need `decreases`.** Verus's help line offers
  `#[verifier::exec_allows_no_decreases_clause]`; it is not allowed here (it would admit a
  non-terminating `trace`).
- **No `std::cmp::min`.** Write the smallest of three with `if a <= b && a <= c { a } else if …`.
- **Index arithmetic:** entry `(i, j)` reads `a[n - i]` and `b[m - j]` (the first elements of the two
  suffixes), which are in range only for `i >= 1` and `j >= 1`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| bound a min-recurrence | one recursive call at the first branch's arguments | R1 |
| make `x + 1` safe from a bound | `proof { lemma_ed_le(…); }` before the addition | R1 |
| induction on a script | `match ops[0] { Op::Keep => { …; lemma(rest, …); }, … }`, `decreases ops.len()` | R2 |
| the value inside a `Some` | `let r = o->0;` | R3 |
| use a payload as `y.drop_first()` | `assert(r =~= y.drop_first());` | R3 |
| unfold a front-reading spec fn on a suffix | `assert(suf(s, i).drop_first() =~= suf(s, i - 1));` | R4 |
| put an op in front | `let ghost rest = ops@; ops.insert(0, op); assert(ops@.drop_first() =~= rest);` | R5 |
| a recursive exec fn | `decreases i + j` in its statement; recurse to a smaller measure | R6 |
| row lengths of a table | `forall\|x: int\| 0 <= x < i ==> #[trigger] t[x]@.len() == m + 1` | R7 |
| prove a forall over all scripts | `assert forall\|o: Seq<Op>\| P(o) implies Q(o) by { lemma(o, …); }` | R8 |
| the whole sequence as a suffix | `assert(suf(a@, n as int) =~= a@);` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
