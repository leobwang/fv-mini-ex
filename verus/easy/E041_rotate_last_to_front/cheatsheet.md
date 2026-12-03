# E041 · Rotate last to front: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `&mut` parameters with `old(v)` (the
value at entry) and `final(v)` (the value at exit, in `ensures`), `u8`/`u64`, `Vec` and its view
`v@`, and the `Seq` operations the spec uses: `s.last()` (the last element), `s.drop_last()` (all but
the last), `seq![x]` (the one-element sequence) and `s + t` (concatenation). **New here:**
`Vec::pop` and the `Option` it returns, `o is Some` (o is the `Some` variant), `unwrap` and its
precondition, `Vec::insert`, and how Verus prints a failed equality of sequences (`=~=`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E041` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | what the verifier knows about `v` at the end does not give that clause | the missing call (`pop`, `insert`), or the right index for `insert` |
| precondition not satisfied, on an `unwrap()` call (`failed precondition` in vstd's `std_specs`) | the `Option` is not known to be `Some` | a `requires` or earlier fact that makes it `Some`, such as `v.len() > 0` before `pop` (R2) |
| precondition not satisfied, on an `insert(i, x)` call (`failed precondition` in `std_specs/vec.rs`) | `i <= v.len()` is not known at that point; the expansion under it is `tmp% <= spec_vec_len((mut_ref_current(tmp%)))`, with no ✔/✘ marks: `tmp%` is Verus's temporary name, the first for the index `i`, the second for the `Vec` | an index no larger than the current length; remember `pop` made it one smaller (R3) |
| possible arithmetic underflow/overflow | an exec `+ - *` may leave its type's range, e.g. `n - 1` with `n == 0` | a `requires` that bounds it (W1) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| `note: diagnostics via expansion`, then `A =~= B` and `datatype is opaque here` (the empty exercise, R3's probe `w.insert(3, 5);`) | a failed `==` between two sequences, printed as `=~=`: sequence extensionality, "same length and the same element at every index". `datatype is opaque here` means the expansion cannot split that clause further; it is not an extra error | the step that makes the two sequences equal: the missing call, or the right index |
| a ✔/✘ tree under `note: diagnostics via expansion` (only for a clause it can split, such as R1's `r == Some(…)`) | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `v.len()` as `spec_vec_len(v)`, `old(v)@` as
`(mut_ref_current(old(v))).view()` and `final(v)@` as `(mut_ref_future(old(v))).view()`; `seq![x]` is
`empty().push(x)`, and `s + t` is `s.add(t)`. With several errors Verus prints only one expansion,
after the last error, and it can belong to any of them: on R3's probe `w.insert(3, 5);` it is the
postcondition's `=~=` line, not the insert's precondition.

---

## Part 1 · `rotate_right`

Statement: `v` is a non-empty `Vec<u64>`. Change it in place so that its last element comes first
and the others follow in their old order: `final(v)@ == seq![old(v)@.last()] + old(v)@.drop_last()`.

### Taking the last element

**R1 · `w.pop()`** changes the **context**: it returns an `Option<u8>`. If `w` was non-empty, the
result is `Some(old last element)` and afterwards `w@` is the old `w@` with its last element dropped
(`.drop_last()`), so `w.len()` is one smaller. If `w` was empty, the result is `None` and `w` is
unchanged. In specs `r is Some` means `r` is the `Some` variant, and `r is None` that it is the
`None` variant. Placeholders: `w: &mut Vec<u8>` with `w.len() >= 1`, the result `r: Option<u8>`.

| Experiment | Verifier |
|---|---|
| off R1 `r = w.pop();` | ✗ postcondition `r == Some(old(w)@.last()),` · ✗ postcondition `final(w)@ == old(w)@.drop_last(),` · ✘ `!(r is None)` |
| probe `assert(r is Some);` | ✓ known |
| probe `assert(w.len() == old(w).len() - 1);` | ✓ known |
| probe `assert(w@ == old(w)@);` | ✗ unknown |

In the off row the tree's `✘ !(r is None)` says the verifier cannot rule out `r == None`: without
the `pop`, `r` keeps its starting value `None`.

### Getting the value out

**R2 · `o.unwrap()`** changes the **goal**: it adds the goal `o is Some` (its precondition, proved
at the call), and its result is the value inside. The precondition is the whole difficulty: the
`Option` comes from a call whose `ensures` say when it is `Some`, so the fact that makes it `Some`
must be known at the call. Placeholders: `x.checked_add(y)` on `x: u8, y: u8`, which is
`Some(x + y)` when the sum fits in a `u8` and `None` when it does not.

| Experiment | Verifier |
|---|---|
| off R2 `x + y <= 255,` | ✗ postcondition `z == x + y,` · ✗ precondition `x.checked_add(y).unwrap()` |
| probe `let bad = x.checked_add(255).unwrap();` | ✗ precondition `let bad = x.checked_add(255).unwrap();` |

The off row fails twice for one missing line: without the `requires`, `x + y` (an `int` in the
`ensures`) can exceed 255, and then no `u8` result `z` equals it. Its expansion reads `z == old(x) +
old(y)`: `old(x)` is `x` at the start, which for a parameter that is not `&mut` is just `x`. The
probe fails although `x` may be `0`: the precondition must hold for every `x` the `requires` allows.

### Putting it at an index

**R3 · `w.insert(i, x)`** changes the **context**: afterwards `w@` is the old `w@` with `x` placed at
index `i` (`.insert(i, x)`): entries before `i` stay, entries from `i` on move one place right, and
the length grows by one. It also changes the **goal**: it adds the goal `i <= w.len()` (its
precondition, proved at the call; inserting at the very end, `i ==
w.len()`, is allowed). The verifier relates `.insert(i, x)` to sequences written with `seq![..]` and
`+` by itself. Placeholders: `w: &mut Vec<u8>` with `w.len() == 2`.

| Experiment | Verifier |
|---|---|
| probe `w.insert(3, 5);` | ✗ precondition `w.insert(3, 5);` · ✗ postcondition `final(w)@ == seq![old(w)[0], 5u8, old(w)[1]],` |
| off R3 `w.insert(1, 5);` | ✗ postcondition `final(w)@ == seq![old(w)[0], 5u8, old(w)[1]],` |
| probe `assert(w@ == old(w)@.insert(1, 5u8));` | ✓ known |

### Worked combinations

**W1 · R1 + R2 + R3:** swap the top two elements of a stack `w: &mut Vec<u8>`. Pop the top with
`unwrap` (the `requires w.len() >= 2` makes it `Some`), then insert it just below the new top, at
index `w.len() - 1`. The same `requires` keeps `n - 1` from underflowing.

| Experiment | Verifier |
|---|---|
| off W1 `w.len() >= 2,` | ✗ overflow `w.insert(n - 1, x);` · ✗ precondition `let x = w.pop().unwrap();` · ✘ `0 <= n - 1` |
| off W1 `w.insert(n - 1, x);` | ✗ postcondition `final(w)@ == old(w)@.drop_last().drop_last() + seq![old(w)@.last(), old(w)@.drop_last().last()],` |

The exercise uses the same three entries in the same order, with a different index.

## Traps

- **`pop` returns an `Option`, not the element** (R1). Take the value out with `unwrap` (R2), or with
  `match`.
- **`unwrap` has a precondition** (R2): the `Option` must be known to be `Some`. Here it is, because
  `requires v.len() > 0` holds when `pop` runs.
- **`insert`'s index is checked against the current length** (R3). After the `pop`, `v` may be empty,
  so only index `0` is safe.
- **`push` is not `insert` at the front**: `push` appends at the end, and the postcondition fails.
- **No `=~=` needed here**: `assert(s =~= t);` (extensionality: same length, same elements; see
  ANNOTATION_EFFECTS.md) is not needed, because the verifier relates `.insert(0, x)` to
  `seq![x] + s` by itself.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| take the last element off a Vec | `let o = v.pop();` (`Some(last)` if `v` was non-empty) | R1 |
| the value inside an `Option` known to be `Some` | `o.unwrap()` | R2 |
| put `x` at index `i`, shifting the rest right | `v.insert(i, x);` with `i <= v.len()` | R3 |
| swap the top two of a stack (`pop` then `insert`) | `let x = w.pop().unwrap(); let n = w.len(); w.insert(n - 1, x);` with `requires w.len() >= 2` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
