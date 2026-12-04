# M091 · Carve a raw region into pages: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `proof fn` with `requires`/`ensures`, `Seq` and `Set` in specs, `int`
and `nat` with `(e) as nat`, and a recursive fn with a `decreases` clause just below `END SPEC`
(E008). From E071, M086 and M087: tracked values, `let tracked`, proof fns that move tracked
values in and out, and the rule that a tracked value is never copied. **New here:** the raw
permission `PointsToRaw` (`split`, `join`, `empty`, `is_range`) and `Set::range`; a tracked
`Seq` built with `tracked_empty`/`tracked_push` and taken apart with `tracked_pop`; a recursive
proof fn whose result is a tracked value; and changing a tracked by-value parameter through a
`let tracked mut` rebinding.

**The model.** A `PointsToRaw` (from `vstd::raw_ptr`) is the permission to use a set of byte
addresses, `p.dom()`, all inside one allocation, `p.provenance()` (a `Provenance`: which
allocation the addresses belong to). Both are **uninterpreted**: outside `vstd` they are only
names, and what is known about them comes from the `ensures` of `empty`, `split` and `join`.
`p.is_range(b, len)` is open: `p.dom()` is exactly the integer range `[b, b + len)`
(`Set::range(b, b + len)`). A permission is **tracked**: it exists only for the verifier, proofs
move it, nothing copies it, and nothing outside `vstd` makes one with a non-empty domain (the
exec allocator is not used here). So the only way to get page permissions is to cut them from the
region, and the only way to get the region back is to glue the pages. A **page** is 4096 bytes:
page `i` of a region at `base` is `[base + 4096 i, base + 4096 (i + 1))`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M091` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on `pages.len() == n` or on the `forall` with `is_range` | the Seq returned does not hold the pages in order: a page was not pushed, or was pushed where its index is not its page number | split off the last page and push it after the recursive call's `n - 1` pages (R1, R2) |
| postcondition not satisfied on `p.is_range(base, ..)` | the permission returned does not cover the whole region: a page was not joined | join the popped page onto the recursive result (R5) |
| precondition not satisfied at `split` (`failed precondition` in vstd's `raw_ptr.rs`; tree `tmp%.subset_of(rec.dom())`) | the range cut is not known to lie inside the permission | cut a range inside `p.dom()` (R1) |
| precondition not satisfied at `join` (`failed precondition` in vstd's `raw_ptr.rs`; tree `head.provenance() == body.provenance()`) | the two pieces are not known to come from one allocation | a `requires` or an `ensures` that states the provenance (R5) |
| precondition not satisfied at a recursive call, on `p.is_range(base, ..)` | the piece passed down is not the region of the first `n - 1` pages: often the pair from `split` bound the wrong way round | `split` returns (the range you named, the rest) (R1) |
| precondition not satisfied at `tracked_pop` | the Seq may be empty: the `n == 0` case is missing | return an empty permission when `n == 0` (R4) |
| recursive function must have a decreases clause | stops before verification | `decreases n,` just below `END SPEC` (R3) |
| E0308 `mismatched types` at a recursive call | `n - 1` is an `int`, the parameter a `nat` | `(n - 1) as nat` (R3) |
| E0596 `cannot borrow pages as mutable` | `tracked_push`/`tracked_pop` change the Seq, which was bound without `mut`, or is a parameter the frozen signature does not declare `mut` | `let tracked mut pages = …;` (R2). Not `tracked mut` in the frozen parameter list, which rustc's help suggests: ./check then says the spec region was modified |
| `expression has mode spec, expected mode proof` | `let tracked page = pages[i];`: an index is a spec copy, not the tracked value | move it out with `tracked_pop` (R2) |
| E0507 `cannot move out of a shared reference` | `*pages.tracked_borrow(i)`: a borrow lends the entry, it does not give it away | `tracked_pop` (R2) |
| E0308 `mismatched types`: ``expected `Set<int>`, found `Option<Set<int>>` `` | `Set::new(\|a: int\| …)` returns an `Option` in this vstd | `Set::range(lo, hi)` (R1) |
| ``E0425 cannot find function `set_int_range` `` | it is not imported here | `Set::range(lo, hi)`, the same set (R1) |

In the trees, `Set::range(a, b)` prints as `range_set(a, b)`, `(n * 4096) as int` as
`clip(nat, n * 4096)`, a parameter `n` as `old(n)`, an argument computed before the call as
`tmp%`, and a failed `is_range` as `=~=` followed by `datatype is opaque here` (not a separate
error). `function is uninterpreted` under `dom()` or `provenance()` is a note, not the bug.

---

## Part 1 · `carve`

Statement: `p` is the permission for exactly `[base, base + 4096 n)`. Return a tracked `Seq` of `n`
permissions, entry `i` exactly page `i`, `[base + 4096 i, base + 4096 (i + 1))`, each with `p`'s
provenance. `p` is owned (by value), so it can be cut up; nothing else can make permissions.

### Cutting a permission

**R1 · `rec.split(Set::range(lo, hi))`** changes the **context**: it consumes `rec` and returns a
pair. The first is the permission for exactly `[lo, hi)`, the second the permission for the rest
of `rec.dom()` (the set difference). Both keep `rec`'s provenance. Its `requires`, `[lo, hi)` a
subset of `rec.dom()`, is a **goal** at the call. The set reasoning (a range minus a range at either
end is a range) is automatic. Placeholders: `rec` (tracked) with `rec.is_range(b, 100)`, `r` the
pair.

| Experiment | Verifier |
|---|---|
| probe `assert(r.1.dom().contains(b + 16));` | ✓ known |
| probe `assert(r.1.dom().contains(b + 15));` | ✗ unknown |
| probe `let tracked r = rec.split(Set::range(b + 90, b + 110));` | ✗ precondition `let tracked r = rec.split(Set::range(b + 90, b + 110));` |

The second probe is unknown because `b + 15` went to the head, `r.0`.

### A tracked Seq

**R2 · `Seq::tracked_empty()`, `s.tracked_push(x)`, `s.tracked_pop()`** change the **context** like
the spec operations they mirror. `tracked_empty` is `Seq::empty()`. `tracked_push(x)` moves `x` in
at the end, so `s` becomes the old `s.push(x)`: its length grows by one and the new entry has
index old length. `tracked_pop()` (it requires `s.len() > 0`) moves the last entry out and leaves
the old `s` without it. Both change `s`, so `s` must be a `let tracked mut` binding: a by-value parameter
not declared `mut` is rebound first (`let tracked mut s = s;`). What was known about an entry stays
known about the moved value. Placeholders: `s: Seq<PointsToRaw>` (tracked), `prov: Provenance`.

| Experiment | Verifier |
|---|---|
| off R2 `s.tracked_push(PointsToRaw::empty(prov));` | ✗ postcondition `s.len() == 2` · ✗ postcondition `s[1].provenance() == prov` · ✘ `s.len() == 2` |
| probe `assert(s.len() == 2);` | ✓ known |

The probe is in `r2_pop`, after popping one of three entries. There `last.is_range(b + 20, 10)`
needs no step: the `forall` about `s[i]` already covers the popped entry.

### Recursion that returns a tracked value

**R3 · a recursive proof fn with a tracked result** changes the **goal list** and, at each call,
the **context**. It needs `decreases n` (just below its `ensures`, or below `END SPEC` in the
exercise) and calls itself on `(n - 1) as nat`. The recursive call is like a lemma call: its
`requires` at `n - 1` is a goal, its `ensures` at `n - 1` are known, and nothing else is. So the
`ensures` must state every fact the next level up needs. Here the length is that fact: it says
where the pushed blank lands. Placeholders: `n: nat`, `s: Seq<PointsToRaw>` (tracked) of blank
permissions.

| Experiment | Verifier |
|---|---|
| off R3 `s.len() == n,` | ✗ postcondition `forall\|i: int\| 0 <= i < n ==> (#[trigger] s[i]).provenance() == prov,` |

### Worked combination

**W1 · R3 + R1:** drop the first `k` bytes of a region, one byte per level of recursion. Each level
cuts one byte off the front and passes the rest down with the start moved by one. The byte is
dropped (Verus allows dropping a tracked value). The cut needs a byte to be there: `k <= len`.

| Experiment | Verifier |
|---|---|
| off W1 `k <= len,` | ✗ precondition `let tracked (byte, q) = p.split(Set::range(b, b + 1));` · ✗ precondition `w1_skip(q, b + 1, (len - 1) as nat, (k - 1) as nat)` |

The exercise keeps each piece instead of dropping it, in a tracked Seq (R2). Cut the **last** page,
so that pushing it after the recursive call's `n - 1` pages puts it at index `n - 1`: index and
page number agree with no shifting.

## Part 2 · `reassemble`

Statement: the inverse. `pages` has `n` entries, entry `i` exactly page `i` of the region at
`base`, all with provenance `prov`. Return one permission for exactly `[base, base + 4096 n)`, with
provenance `prov`. Nothing makes a non-empty permission from nothing, so it has to be joined from
the pages.

### A permission for nothing

**R4 · `PointsToRaw::empty(prov)`** changes the **context**: a permission whose domain is empty,
with the provenance you name. It is the one `PointsToRaw` you can make from nothing, and it
satisfies `is_range(b, 0)` for every `b`, since `[b, b)` is empty. Placeholders: `prov`, `b: int`,
`e` the blank.

| Experiment | Verifier |
|---|---|
| probe `assert(e.dom().contains(b));` | ✗ unknown |

### Gluing permissions

**R5 · `head.join(body)`** changes the **context**: one permission for `head.dom() + body.dom()`
(the union), with `head`'s provenance. Its `requires`, `head.provenance() == body.provenance()`, is
a **goal**: only pieces of one allocation join. Since `provenance()` is uninterpreted, that fact
must come from somewhere, here a `requires` (in the exercise, the `requires` on the pages and the
recursive call's `ensures`). Placeholders: `head` with `is_range(b, 16)`, `body` with
`is_range(b + 16, 84)`.

| Experiment | Verifier |
|---|---|
| off R5 `head.provenance() == body.provenance(),` | ✗ precondition `let tracked rec = head.join(body);` |
| probe `assert(rec.dom().contains(b + 50));` | ✓ known |

### Worked combination

**W2 · R1 + R5:** move the boundary between a 16-byte head and its body 16 bytes to the right: cut
the first 16 bytes off the body (R1) and join them onto the head (R5).

| Experiment | Verifier |
|---|---|
| off W2 `head.provenance() == body.provenance(),` | ✗ precondition `let tracked head2 = head.join(front);` |

The exercise pops the last page (R2), reassembles the first `n - 1` pages by recursion (R3), and
joins the page onto the result (R5). The empty case is R4.

## Traps

- **`split` returns (the range you named, the rest), in that order.** Binding
  `let tracked (rest, page)` passes the page down as if it were the region.
- **Work at the end.** With the last page split off and pushed after the recursive call, page `i`
  is at index `i`. Splitting off the first page instead and pushing it at the end puts it at index
  `n - 1` ("postcondition not satisfied" on the `forall` with `is_range`). From the front,
  `tracked_push_front` and a recursive call at `base + 4096` also verify.
- **The frozen parameter is not `mut`.** `tracked_pop` on the parameter `pages` is E0596, because
  the frozen signature does not declare it `mut`. Rebind it, `let tracked mut pages = pages;`.
  rustc's help suggests `tracked mut pages` in the parameter list: Verus accepts that, but it edits
  the frozen signature and ./check reports the spec region as modified.
- **An index is a spec copy.** `let tracked page = pages[n - 1];` is a mode error, and moving out of
  `tracked_borrow` is E0507. Take entries out with `tracked_pop`.
- **`n - 1` is an `int`.** Pass `(n - 1) as nat` to a `nat` parameter (E0308 otherwise).
- **`Set::range(lo, hi)`, not `Set::new(..)`.** `Set::new` returns an `Option` in this vstd.
  `vstd::set_lib::set_int_range(lo, hi)` is the same set, but needs an import this file does not
  have.
- **Tracked values can be dropped.** Forgetting to push or join a page is not an error by itself;
  the `ensures` about the length or the range is what fails.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| cut `[lo, hi)` off a raw permission `p` | `let tracked (piece, rest) = p.split(Set::range(lo, hi));` | R1 |
| an empty tracked Seq | `Seq::tracked_empty()` | R2 |
| append to / take the last off a tracked Seq | `let tracked mut s = …; s.tracked_push(x); let tracked y = s.tracked_pop();` | R2 |
| change a tracked by-value parameter not declared `mut` | `let tracked mut pages = pages;` | R2 |
| a recursive proof fn | `decreases n,` below the contract; recursive call on `(n - 1) as nat` | R3 |
| a permission for no address | `PointsToRaw::empty(prov)` | R4 |
| glue two pieces of one allocation | `a.join(b)` (needs `a.provenance() == b.provenance()`) | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
