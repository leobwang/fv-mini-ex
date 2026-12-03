# E056 · Concatenate: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `Vec` and its view `v@`, slices `&[T]`
and their view `s@` (E032), `Seq` concatenation `+` and `subrange` (E019). **New here:** the specs
vstd gives Vec's bulk operations: `clone` and `extend_from_slice`, plus `split_off`, `append` and
`truncate` in Part W.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E056` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures` clause) | the view of the Vec you return is not the sequence the `ensures` asks for | the missing bulk call (R1), or the right start value |
| assertion failed | the asserted fact is not known there | the call that would supply it; probes above a call run before it |
| precondition not satisfied, `failed precondition` pointing into `std_specs/vec.rs` | a library call's `requires` is not known: `x.split_off(k)` needs `k <= x.len()` | a `requires` on your function, or a check before the call |
| `… is not supported` (e.g. `to_vec`) | vstd has no spec for that std function at this pin | use a supported call (`clone`, `extend_from_slice`, `append`) |

A failed postcondition about a whole sequence shows no ✔/✘ tree. Instead, `note: diagnostics via
expansion` repeats the clause as the verifier sees it, e.g. `r.view() =~= old(a).view().add(old(b).view())`,
followed by `datatype is opaque here`. Read `x.view()` as `x@`, `.add(…)` as `+`, and `old(a)` as
the parameter `a` as it was passed in. "Opaque" only says the verifier did not look inside the
sequences; it is not a separate error.

---

## Part 1 · `concat`

Statement: return a new `Vec<u64>` `r` whose elements are those of `a` followed by those of `b`,
`r@ == a@ + b@`, without a loop.

### Bulk operations on a Vec

**R1 · `v.clone()` and `w.extend_from_slice(s)`** change the **context**. vstd gives both a spec in
terms of the view, so one line each replaces a loop and its invariant. After
`let mut w = v.clone();`, `w@ == v@`: a new Vec with the same elements, and `v` is unchanged. After
`w.extend_from_slice(s);`, `w@` is the old `w@` followed by `s@`, and `w.len()` grew by `s.len()`.
Placeholders: `v: &Vec<u8>`, slices `s t: &[u8]`.

| Experiment | Verifier |
|---|---|
| probe `assert(w@ == v@);` | ✓ known |
| probe `assert(w@ == v@ + s@);` | ✗ unknown |
| off R1 `w.extend_from_slice(s);` | ✗ postcondition `w@ == v@ + s@ + t@,` |
| probe `assert(w.len() == v.len() + s.len());` | ✓ known |
| off R1 `w.extend_from_slice(t);` | ✗ postcondition `w@ == v@ + s@ + t@,` |

The second probe sits above the first `extend_from_slice`, so at that point `w@` is still `v@`.

### Worked combinations

**W1 · R1 + `split_off` + `append`:** rotate `v` left by `k`. `x.split_off(k)` cuts `x` at index
`k`: `x` keeps `x@.subrange(0, k)` and the call returns the rest. It requires `k <= x.len()`.
`w.append(&mut x)` moves all of `x` onto the end of `w`: `w@` becomes the old `w@ + x@`, and `x`
ends empty.

| Experiment | Verifier |
|---|---|
| probe `assert(front@ == v@.subrange(0, k as int));` | ✓ known |
| off W1 `w.append(&mut front);` | ✗ postcondition `w@ == v@.subrange(k as int, v.len() as int) + v@.subrange(0, k as int),` |
| probe `assert(front.len() == 0);` | ✓ known |

**W2 · R1 + `truncate`:** keep the first `n` entries of `v`, then add `s`. `w.truncate(n)` drops
every entry from index `n` on: `w@` becomes the old `w@.subrange(0, n)`, and nothing changes when
`n >= w.len()`.

| Experiment | Verifier |
|---|---|
| off W2 `w.truncate(n);` | ✗ postcondition `w@ == v@.subrange(0, n as int) + s@,` |

The exercise needs only R1: one `clone`, one `extend_from_slice`.

## Traps

- **Loops are banned** (`BANNED: while, for, loop`). A loop that pushes `b[i]` one at a time, with
  the invariant `r@ == a@ + b@.subrange(0, i as int)`, would also verify (E019 did that). The ban
  is there so the exercise teaches the library calls.
- **`extend_from_slice` changes the Vec it is called on**, so the copy must be `let mut`.
- **Start from the copy, not from `Vec::new()`.** `Vec::new()` followed by `extend_from_slice(b)`
  gives `b@`, and the postcondition fails.
- **`b.to_vec()` is not supported at this pin** ("`to_vec` is not supported"). To turn a slice into a
  Vec, extend an empty or cloned Vec with it.
- **`split_off(k)` requires `k <= len`** (W1); `truncate(n)` requires nothing (W2).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a new Vec with the same elements (`w@ == v@`) | `let mut w = v.clone();` | R1 |
| append a whole slice (`w@` becomes `w@ + s@`) | `w.extend_from_slice(s);` | R1 |
| append a whole Vec, emptying it | `w.append(&mut x);` | W1 |
| cut at `k` (`x` keeps `[0, k)`, returns `[k, len)`) | `let rest = x.split_off(k);` with `k <= x.len()` | W1 |
| keep the first `n` entries | `w.truncate(n);` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
