# E085 · Split a slice into halves: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `u64`/`usize`, `Seq` and
`subrange`. E054 (*Middle of a slice*): slices `&[T]` with their view `s@`, and the sub-slice
`&s[a..b]`, whose view is `s@.subrange(a, b)` and which needs `a <= b <= s.len()`. **New here:**
`s.split_at(m)`, the open ranges `&s[..m]` and `&s[m..]`, a pair (tuple) as a result, and `+` on
sequences (concatenation).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E085` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | a piece returned does not have the view, or the length, that the clause names | the right cut point (R1, R2), or the pieces in the right order (R3) |
| precondition not satisfied, pointing at `s.split_at(m)` | the verifier cannot show `m <= s.len()` | a cut point known to be in range, such as `s.len() / 2` (R1) |
| precondition not satisfied, pointing at `&s[..m]` or `&s[m..]` | the same bound for an open range | as above (R2) |
| possible arithmetic underflow/overflow on `s.len() + 1` | exec `usize` addition may pass `usize::MAX` | cut at `s.len() / 2`, which needs no addition |
| assertion failed | the asserted fact is not known there | the step that would supply it |

A failed postcondition about a slice shows a one-line tree: the clause as the verifier sees it, such
as `p.0.view() =~= old(s).view().subrange(0, 2)`, followed by `datatype is opaque here`.
`p.0.view()` is `p.0@`, `a.add(b)` is `a + b`, and `old(s)` is the parameter `s` as it was passed
in. A failed `split_at` precondition shows `tmp%% <= tmp%% ✘`: the bound `m <= s.len()`, with both
sides already computed. A failed precondition on `&s[..m]` shows `s.index_req(…)`, the indexing's
own precondition.

---

## Part 1 · `halves`

Statement: given a slice `s: &[u64]`, return a pair `r` of two slices that borrow from `s`. The
first, `r.0`, has `s.len() / 2` elements (rounded down). Together they are `s`, in order:
`r.0@ + r.1@ == s@`, where `a + b` is the sequence `a` followed by `b`. So for an odd length the
second half is the longer one.

### Cutting a slice in two

**R1 · `s.split_at(m)`** changes the **goal list** and the **context**. It adds the goal
`m <= s.len()` (its precondition), and returns a pair of slices that borrow from `s`: the part
before index `m`, and the part from `m` on. Afterwards `p.0@ == s@.subrange(0, m)` and
`p.1@ == s@.subrange(m, s.len())` are known. The pair is a tuple: its type is written
`(&[u64], &[u64])`, its parts are `p.0` and `p.1` (in exec code and in `ensures` alike), and
`let (a, b) = s.split_at(m);` names them. Placeholders: `s: &[u64]` with `s.len() >= 3`; the
result `p` starts as `(s, s)`, and the step cuts after the first two elements.

| Experiment | Verifier |
|---|---|
| probe `let bad = s.split_at(4);` | ✗ precondition `let bad = s.split_at(4);` |
| off R1 `p = s.split_at(2);` | ✗ postcondition `p.0@ == s@.subrange(0, 2),` · ✗ postcondition `p.1@ == s@.subrange(2, s.len() as int),` · ✘ `p.0.view() =~= old(s).view().subrange(0, 2)` |
| probe `assert(p.1.len() == s.len() - 2);` | ✓ known |

`split_at(4)` fails because `s` may have only 3 elements. A cut at `m == s.len()` is allowed: the
second piece is then empty.

**R2 · the open ranges `&s[..m]` and `&s[m..]`** change the **goal list** and the **context**, like
`&s[a..b]` in E054: a missing start is `0` and a missing end is `s.len()`. So `&s[..m]` has the view
`s@.subrange(0, m)`, `&s[m..]` has the view `s@.subrange(m, s.len())`, and each adds the goal
`m <= s.len()`. Together they give the same two pieces as `s.split_at(m)`. Placeholders:
`s: &[u64]` with `s.len() >= 3`; the pieces `head` (the first element) and `tail` (the rest).

| Experiment | Verifier |
|---|---|
| probe `let bad = &s[4..];` | ✗ precondition `let bad = &s[4..];` |
| off R2 `head = &s[..1];` | ✗ postcondition `p.0@ == s@.subrange(0, 1),` · ✘ `p.0.view() =~= old(s).view().subrange(0, 1)` |
| off R2 `tail = &s[1..];` | ✗ postcondition `p.1@ == s@.subrange(1, s.len() as int),` |
| probe `assert(tail.len() == s.len() - 1);` | ✓ known |

### Putting the pieces back together

**R3 · `a + b` on sequences** is concatenation: the elements of `a`, then those of `b`, in that
order, so `(a + b).len() == a.len() + b.len()`. Cutting `s` at any `m` with `0 <= m <= s.len()`
and concatenating the two subranges gives `s` back. The verifier proves that with no help when the
`==` is written directly in an `ensures` or `assert`: it compares the two sequences element by
element. The range `requires` changes the **context**: without it the bounds of the two `subrange`s
are not known, and nothing about the pieces follows. Placeholders: `s: Seq<u64>`, the cut `m: int`.

| Experiment | Verifier |
|---|---|
| off R3 `0 <= m <= s.len(),` | ✗ postcondition `s.subrange(0, m) + s.subrange(m, s.len() as int) == s,` |
| probe `assert((s.subrange(0, m) + s.subrange(m, s.len() as int)).len() == s.len());` | ✓ known |
| probe `assert(s.subrange(m, s.len() as int) + s.subrange(0, m) == s);` | ✗ unknown |

The last probe is the order: `+` is not a union. The pieces swapped give `s` back only for a cut
at either end.

The exercise is R1 (or R2) once, at the cut `s.len() / 2`: that is at most `s.len()`, so the
precondition holds, and R3 turns the two pieces' views into the first postcondition.

## Traps

- **`+` keeps the order.** Returning `(&s[m..], &s[..m])` fails both postconditions: the
  concatenation is a rotation of `s`, and the first piece has `s.len() - m` elements.
- **Rounding.** `s.len() / 2` rounds down; the spec wants exactly that length for the first half.
  `(s.len() + 1) / 2` rounds up, fails the length clause for odd lengths, and its exec `+ 1` is an
  overflow goal.
- **The halves borrow from `s`.** There is nothing to copy and no loop: a result of type
  `(&[u64], &[u64])` borrows from the one input reference.
- **A view forgets the place.** `r.0@` and `r.1@` list elements, not addresses. On `[1, 1]` the pair
  `(&s[..1], &s[..1])` meets both clauses although the two pieces are the same one. The `ensures`
  cannot tell; check that you cut at one point.
- **`split_at_mut` is the `&mut` version** (`let (a, b) = s.split_at_mut(m);`), for writing into
  both pieces. After the pieces are last used, `s@` reflects the writes. The exercise only reads.
- **Other routes verify too.** `vstd::slice::slice_subrange(s, a, b)` is `&s[a..b]` as a function.
  The checker cannot force one route over another.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| cut a slice in two at `m` | `s.split_at(m)` (needs `m <= s.len()`) | R1 |
| what the verifier knows about it | `p.0@ == s@.subrange(0, m)`, `p.1@ == s@.subrange(m, s.len() as int)` | R1 |
| a pair as a result; its parts | `-> (p: (&[u64], &[u64]))`, then `p.0`, `p.1`; `let (a, b) = …;` | R1 |
| the first `m` elements / the rest | `&s[..m]` / `&s[m..]` (each needs `m <= s.len()`) | R2 |
| the same pieces, writable | `let (a, b) = s.split_at_mut(m);` on `s: &mut [u64]` | |
| `a` followed by `b` | `a + b` on `Seq`s; `(a + b).len() == a.len() + b.len()` | R3 |
| the two pieces are the whole | `s.subrange(0, m) + s.subrange(m, s.len() as int) == s` (automatic for `0 <= m <= s.len()`) | R3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
