# M174 · Longest-prefix match: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, loop isolation (restate a `requires` the loop needs), `u8`/`u32`/`usize`, `Vec` and its
view `v@`, `Option`, Copy structs, `spec fn`, `proof fn` and `proof { }` blocks.
**New here:** the library lemma `vstd::bits::lemma_u32_shr_is_div` that turns an exec `>>` into a
division by `vstd::arithmetic::power2::pow2`, the `k < 32` goal of a shift and the `len == 0` case it
forces, an `Option<usize>` loop state with one invariant clause per variant (`matches` / `is`), and
an argmax whose ties go to the smallest index.

**Terms.** A *prefix* `net/len` is the set of 32-bit addresses whose top `len` bits equal the top
`len` bits of `net` (RFC 4632 CIDR); `len == 0` is the *default route*, which contains every address.
`pow2(k)` is `2^k` (a `nat`), and `x / pow2(k)` is `x` with its low `k` bits dropped, which is what
exec `x >> k` computes. A router forwards along the *longest* matching prefix (RFC 1812
§5.2.4.3); this exercise breaks ties between equal lengths by the smaller table index.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M174` checks that.
To try a step of the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | the invariant that carries that clause up to `i` (R3, R4), or the lemma call (R1) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again | a missing fact in the body (the R1 lemma calls), a missing invariant the others lean on (the None clause, R3), or an update that breaks a tie the wrong way (R4) |
| precondition not satisfied, pointing into `bits.rs` | the `requires` of `lemma_u32_shr_is_div` (`shift < 32`) is not known at the call | handle `len == 0` before computing `32 - len` (R2) |
| precondition not satisfied, pointing into `std_specs/vec.rs` | a read `v[b]` with `b < v.len()` not known | keep `b < i` in the invariant for `Some(b)` (W1) |
| possible bit shift underflow/overflow | an exec `x >> k` with `k < 32` not known (`u32` width); it is reported like an overflow | the `len == 0` case first (R2) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range: here `32 - len` | restate the `len <= 32` bound in the invariant (W1) |
| note: while loop: not all errors may have been reported | Verus stopped listing failures inside that loop | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v[k]` as `v.view().index(k)` and `v.len()` as `spec_vec_len(v)`;
`old(v)` is a parameter as passed in. A cast of an `int` expression prints as `clip(T, e)`:
`(32 - l) as nat` as `clip(nat, 32 - l)`, `(32 - w) as u32` as `clip(u32, 32 - w)`. A cast that
cannot change the value prints as the plain operand: `a as nat` with `a: u32` is just `old(a)`. A library `requires` prints with temporaries: `tmp%% < tmp%%` under a
`lemma_u32_shr_is_div` failure is `shift < 32`.

---

## Part 1 · `lpm`

Statement: return the index of a route that matches `a` with the largest `len`, the smallest such
index among equal lengths, or `None` when no route matches. `pmatch(a, net, len)` compares the top
`len` bits as `a / pow2(32 - len) == net / pow2(32 - len)`, and is true for `len == 0`.

### The match test

**R1 · `vstd::bits::lemma_u32_shr_is_div(x, k)`** changes the **context**. Exec `x >> k` has no
arithmetic meaning for the solver by itself, while a spec written with `/ pow2(..)` is about
division. The lemma (which requires `k < 32`) adds `x >> k == x as nat / pow2(k as nat)`. Call it in
a `proof { }` block, once for each value you shift: the exercise shifts two (`a` and `net`).
Placeholders: `x, k: u32` with `k < 32`.

| Experiment | Verifier |
|---|---|
| probe `assert(x >> k == x as nat / vstd::arithmetic::power2::pow2(k as nat));` | ✗ unknown |
| off R1 `proof { vstd::bits::lemma_u32_shr_is_div(x, k); }` | ✗ postcondition `r == x as nat / vstd::arithmetic::power2::pow2(k as nat)` |

**R2 · the shift amount must be below 32** changes the **goal list**: an exec `x >> k` on a `u32`
adds the goal `k < 32`, and the lemma's `requires` adds it again. A width `w` in `0 ..= 32` shifted
by `32 - w` therefore needs `w == 0` handled first. There the spec holds by its first disjunct
(`w == 0 || …`), so the case returns without shifting. Placeholders: the guide's
`top_zero(x, w)` (the top `w` bits of `x` are zero), `w <= 32`.

| Experiment | Verifier |
|---|---|
| probe `let bad = x >> (32 - w);` | ✗ overflow `let bad = x >> (32 - w);` · ✘ `clip(u32, 32 - w) < 32` |
| off R2 `if w == 0 { return true; }` | ✗ precondition `proof { vstd::bits::lemma_u32_shr_is_div(x, k); }` · ✗ overflow `(x >> k) == 0` · ✘ `tmp%% < tmp%%` |

In the exercise the same missing case gives "precondition not satisfied" on **both** lemma calls
and the note "while loop: not all errors may have been reported". The shift error is still there:
it is the one the loop's error cap holds back (a third error, "possible bit shift
underflow/overflow" on `(a >> k) == (t.net >> k)`, as in the row above). A failed lemma
precondition does not remove the shift check.

### The scan

**R3 · an `Option<usize>` loop state** changes the **goal list**: the invariant gets one clause per
variant. `found matches Some(k) ==> P(k)` says what a found index satisfies (`k` exists only under
the `matches`), and `found is None ==> Q` says what "nothing found yet" means, up to `i`. Each clause
is a goal only for the variant the code holds, so assigning `Some(i)` proves `P(i)` and nothing about
`Q`. Placeholders: `v: &Vec<u32>`, the last index of a zero.

| Experiment | Verifier |
|---|---|
| off R3 `found matches Some(k) ==> k < i && v[k as int] == 0,` | ✗ postcondition `r matches Some(k) ==> k < v.len() && v[k as int] == 0` · ✘ `k < spec_vec_len(old(v))` · ✘ `old(v).view().index(k) == 0` |
| off R3 `found is None ==> forall\|j: int\| 0 <= j < i ==> v[j] != 0,` | ✗ postcondition `r is None ==> forall\|j: int\| 0 <= j < v.len() ==> v[j] != 0` · ✘ `!(old(v).view().index(j) == 0)` |
| probe `assert(found->0 < v.len());` | ✗ unknown |

The probe fails because `found` may be `None`, and `None->0` is an unknown value: a payload fact
belongs under `matches Some(k)`.

**R4 · an argmax with ties to the smallest index** changes the **goal list** by one invariant
clause: every earlier entry equal to the best is at or after it,
`forall|j| j < i && v[j] == v[b] ==> b <= j`. It is kept only when the update fires on a strictly
larger value (`>`); with `>=` a tie moves `b` to the later index. Placeholders: `v: &Vec<u32>`
(non-empty), the best index `b`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|j: int\| 0 <= j < i && v[j] == v[b as int] ==> b <= j,` | ✗ postcondition `forall\|j: int\| 0 <= j < v.len() && v[j] == v[b as int] ==> b <= j` · ✘ `b <= j` |
| probe `if v[i] == v[b] { b = i; }` | ✗ invariant maintained `forall\|j: int\| 0 <= j < i && v[j] == v[b as int] ==> b <= j` |

### Worked combination

**W1 · R3 + R4 + loop isolation:** among the servers that are up, the one with the most free
slots (`100 - load`), ties to the smallest index, `None` when none is up. The load bound is
restated from `requires`, because the exec `100 - load` needs it inside the loop. `Some(b)` gets
three clauses: `b` is up and before `i`, no up server before `i` has more free slots, and an
up server before `i` with as many free slots is not before `b`. `None` gets one: no server
before `i` is up. Placeholders: the guide's `Srv { load, up }` and `up_at(s, j)`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|j: int\| 0 <= j < srv.len() ==> srv[j].load <= 100,` | ✗ overflow `let free = 100 - s.load;` · ✗ overflow `100 - srv[b].load` · ✘ `0 <= 100 - s.load` |
| off W1 `best matches Some(b) ==> b < i && up_at(srv@, b as int),` | ✗ precondition `100 - srv[b].load` · ✗ overflow `100 - srv[b].load` · ✗ postcondition `r matches Some(b) ==> up_at(srv@, b as int)` |
| off W1 `best matches Some(b) ==> forall\|j: int\| j < i && up_at(srv@, j) ==> 100 - srv[j].load <= 100 - srv[b as int].load,` | ✗ invariant maintained `srv[j].load == srv[b as int].load ==> b <= j` · ✗ postcondition `r matches Some(b) ==> forall\|j: int\| up_at(srv@, j) ==> 100 - srv[j].load <= 100 - srv[b as int].load` · ✘ `100 - old(srv).view().index(j).load <= 100 - old(srv).view().index(b).load` |
| off W1 `best matches Some(b) ==> forall\|j: int\| j < i && up_at(srv@, j) && srv[j].load == srv[b as int].load ==> b <= j,` | ✗ postcondition `up_at(srv@, j) && srv[j].load == srv[b as int].load ==> b <= j` · ✘ `b <= j` |
| off W1 `best is None ==> forall\|j: int\| j < i ==> !up_at(srv@, j),` | ✗ invariant maintained `up_at(srv@, j) ==> 100 - srv[j].load` · ✗ invariant maintained `srv[j].load == srv[b as int].load ==> b <= j` · ✗ postcondition `r is None ==> forall\|j: int\| !up_at(srv@, j)` · ✘ `!(up_at(old(srv).view(), j))` |

Without `b < i` the read `srv[b]` is not known to be in bounds. Without the "no better" clause the
tie-break clause fails as well: when `b` moves to a strictly better `i`, proving that no earlier up
server with `i`'s free slots comes before `i` needs the fact that every earlier up server had at
most `b`'s free slots, which is fewer than `i`'s. Without the `None` clause, the step from `None`
to `Some(i)` cannot show that no earlier server was up, so both "before `i`" clauses of `Some`
fail as well.

The exercise is W1 with `hits` as the filter and `len` as the key, plus the match test of R1 and
R2. Without its lemma calls it reports "invariant not satisfied at end of loop body" on the
`Some(b)` candidate clause and on the `None` clause, among others: the loop's error cap holds back
the rest (the "longest" clause fails too). It is not a postcondition as in R1's row: the match
test feeds the invariants, not the return.

## Traps

- **A shift by 32 is not allowed.** `32 - len` is 32 for the default route (`len == 0`). Handle
  that case first and return a match: the spec says `len == 0 ||` (R2).
- **`>>` means nothing to the solver.** Call `lemma_u32_shr_is_div` on **each** value you shift,
  `a` and `net`, inside `proof { }` (R1).
- **`32 - t.len` can underflow** inside the loop unless the `len <= 32` bound is restated in the
  invariant: loop isolation hides the `requires` (W1).
- **Update on strictly longer only.** With `>=` a later route of the same length replaces the
  earlier one, and the tie-break invariant fails (R4).
- **`best->0` outside `matches Some(b)`** is an unknown value. Put each fact about `b` under
  `best matches Some(b) ==>` (R3).
- **`pow2` returns a `nat`.** Divide a `nat` by it (`a as nat / pow2(..)`): `a as int / pow2(..)`
  is a type error (E0308, "expected `int`, found `nat`").
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| exec `>>` as a division | `proof { vstd::bits::lemma_u32_shr_is_div(x, k); }` (needs `k < 32`) | R1 |
| a shift by `32 - w` with `w` in `0 ..= 32` | `if w == 0 { … } else { let k: u32 = 32 - w; … x >> k … }` | R2 |
| an `Option<usize>` loop state | `invariant best matches Some(b) ==> P(b), best is None ==> Q` | R3 |
| the best index, ties to the earliest | update on `>` only; `invariant forall\|j\| j < i && key(j) == key(b) ==> b <= j` | R4 |
| a `requires` bound used in the loop | restate it as the first invariant | W1 |
| a filtered argmax | W1's four clauses, with the filter in every `forall` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
