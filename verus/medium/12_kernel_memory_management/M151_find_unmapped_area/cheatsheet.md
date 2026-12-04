# M151 · Find an unmapped area: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`, recursive proof fns with `decreases`, loop
isolation (restate a `requires` in the invariant, M037 R3). **New here:** an overflow-safe room
test, the "nothing good below the cursor" invariant with a `return` inside the loop, a cursor that
only moves up, induction over a neighbour fact, firing a trigger by mentioning its term, and
`assert forall … implies … by { lemma(..) }`.

**Domain words.** A *VMA* (virtual memory area) is one mapped range of an address space, here the
pair `(s, e)` meaning the virtual page numbers `s, s + 1, …, e - 1` (a page number is a virtual
address divided by 4096). Linux keeps an address space's VMAs sorted and disjoint, and
`get_unmapped_area` picks where a new `mmap` of `n` pages goes. It first tries the caller's hint
address, if any; otherwise it searches for a free run of `n` pages. In the bottom-up (legacy)
layout that search, `unmapped_area()`, returns the lowest free run inside a window `[lo, hi)`:
*first fit*, the search modelled here. (The default x86-64 layout is top-down and returns the
highest fitting gap below `mmap_base` instead.)

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M151` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing at `return Some(…)` | at that return the context does not give the `Some` arm of the `match` | an invariant that carries the fact to the return (R2), or an `assert forall` just before it (R6) |
| postcondition not satisfied, pointing at the `None` after the loop | the invariant at the end of the loop does not say "nothing anywhere was good" | the "nothing good below" invariant (R2) |
| postcondition not satisfied on a lemma's `ensures` | the body does not reach the fact | the recursive call (R4), or a line that mentions the trigger term (R5) |
| invariant not satisfied at end of loop body | one pass of the body breaks the invariant | for a cursor: move it only up (R3) |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave `u64` | test the room, not the sum (R1) |
| precondition not satisfied, pointing at a lemma's `requires` | the caller does not know the lemma's premise there | inside a loop: restate the `requires` in the invariant (W2) |
| assertion failed on an `assert forall` | the block does not prove the body for an arbitrary `j` | call the lemma at `j` inside the block (R6) |
| note: automatically chose triggers … low confidence | information about a `forall`, not an error | nothing; `#[trigger]` on a term silences it |

In the trees Verus writes `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`;
`old(x)` is the parameter `x` as passed in.

---

## Part 1 · `find_gap`

Statement: `vmas` is a list of VMAs, each non-empty, each ending at or before the next one starts
(`vmas_ok`). Some may lie partly or wholly outside the window `[lo, hi)`. For `n > 0` pages, return
`Some(a)` for the lowest `a` with `lo <= a`, `a + n <= hi` and `[a, a + n)` overlapping no VMA
(`valid_start`), or `None` when there is no such `a`. `lo`, `hi` and `n` may be any `u64` (an
empty window, `lo > hi`, simply has no valid start).

The spec's triggers matter for this exercise. Both facts of `vmas_ok` about VMA `k` (non-empty;
ends before VMA `k + 1` starts), and `free_at`'s fact about VMA `k`, fire on the term `v[k].1`, the
end of VMA `k`. The code reads `vmas[k]`, which puts `vmas@[k].1` in the context, so the verifier
finds by itself that a page skipped over VMA `k` overlaps VMA `k`. A fact about a VMA the code does
not read needs the term mentioned (R5).

### The room test

**R1 · an overflow-safe `a + n <= hi`** changes the **goal list**. An exec comparison
`used + n <= cap` first computes `used + n` in `u64`, which adds an overflow goal; when `n` can be
any `u64`, nothing proves it. Test the room instead: once `used <= cap` is known (an early return,
or the left side of `&&`), `cap - used` cannot underflow, and `n <= cap - used` means the same.
Placeholders: `used cap n: u64`.

| Experiment | Verifier |
|---|---|
| probe `let bad: bool = used + n <= cap;` | ✗ overflow `let bad: bool = used + n <= cap;` · ✘ `used + n < 18446744073709551616` |
| off R1 `if used > cap { return false; }` | ✗ overflow `n <= cap - used` · ✘ `0 <= cap - used` |

### The lowest one

**R2 · "nothing good below the cursor"**, `forall|j: int| 0 <= j < i ==> !good(j)`, changes the
**goal list** of a search for the first good position. A `return` inside the loop must prove the
`ensures` there, from the invariant and the branch condition: the invariant is what makes the answer
the lowest. After the loop it says that nothing at all was good, which is the `None` arm.
Placeholders: `v: &Vec<u32>`, the threshold `t`, "good" = `v[j] >= t`.

| Experiment | Verifier |
|---|---|
| off R2 `forall\|j: int\| 0 <= j < i ==> v[j] < t,` | ✗ postcondition `return Some(i);` · ✗ postcondition `None => forall\|j: int\| 0 <= j < v.len() ==> v[j] < t,` · ✘ `old(v).view().index(j) < old(t)` |
| probe `assert(v[i as int] >= t && forall\|j: int\| 0 <= j < i ==> v[j] < t);` | ✓ known |

In the exercise the cursor is a page number `cur`, not an index, and the invariant ranges over
pages `b` with `lo <= b < cur`.

### A cursor that only moves up

**R3 · `if x > m { m = x; }`** keeps the invariant "everything scanned so far is at most `m`",
`forall|j: int| 0 <= j < k ==> v[j] <= m`, which changes the **goal list** as any invariant does.
The `if` is what keeps it: `m = v[k]` unconditionally would forget earlier, larger elements.
Placeholders: `v: &Vec<u64>`, the maximum so far `m`.

| Experiment | Verifier |
|---|---|
| off R3 `forall\|j: int\| 0 <= j < k ==> v[j] <= m,` | ✗ postcondition `forall\|j: int\| 0 <= j < v.len() ==> v[j] <= m,` |
| probe `m = v[k];` | ✗ invariant maintained `forall\|j: int\| 0 <= j < k ==> v[j] <= m` |

In the exercise the scanned things are VMA ends, `vmas@[j].1 <= cur`, and the cursor starts at
`lo`, not 0: a VMA that ends below `lo` must not pull it down.

### From neighbours to any two positions

**R4 · a proof fn that calls itself on `(i, j - 1)`** with `decreases j - i` proves a fact about two
positions far apart from a fact about neighbours: induction on the distance. The call adds its
`ensures` at `(i, j - 1)` to the **context**; the last step, from `j - 1` to `j`, is one neighbour
fact. Placeholders: `s: Seq<u64>` with `rises(s)`, every step `gap(s, k) = s[k + 1] - s[k]`
non-negative.

| Experiment | Verifier |
|---|---|
| off R4 `r4_chain(s, i, j - 1);` | ✗ postcondition `s[i] <= s[j],` |

**R5 · mentioning a trigger term** changes the **context**. A `forall` fact is used only where a
term matching its trigger appears. `rises` fires on `gap(s, k)`; a goal `s[2] <= s[3]` does not
mention `gap(s, 2)`, so nothing fires until a line does. An `assert` that mentions the term adds
the instance, and one mention gives one instance. Placeholders: `s` of length 5.

| Experiment | Verifier |
|---|---|
| probe `assert(s[2] <= s[3]);` | ✗ unknown |
| off R5 `assert(gap(s, 2) >= 0);` | ✗ postcondition `s[2] <= s[3],` |
| probe `assert(s[2] <= s[4]);` | ✗ unknown |

In the exercise the trigger is the end of a VMA, `v[k].1`: the inductive step of your helper
mentions `v[j - 1].1`.

### Using the lemma for every later position

**R6 · `assert forall|j: int| P(j) implies Q(j) by { lemma(.., j); }`** changes the **context**:
inside the block `j` is arbitrary with `P(j)` known, the lemma call proves `Q(j)` for that `j`, and
afterwards `forall|j| P(j) ==> Q(j)` is known. Write `implies`, not `==>` (with `==>` the block
does not know `P(j)`). Placeholders: `s` with `rises(s)`, a start `i`.

| Experiment | Verifier |
|---|---|
| off R6 `r4_chain(s, i, j);` | ✗ assertion `assert forall\|j: int\| i <= j < s.len() implies s[i] <= #[trigger] s[j] by {` |

### Worked combinations

**W1 · R1 + R2:** first fit over bins. `used[i]` is the fill of bin `i` and `cap` its size; return the
first bin with room for `n` more. The test is R1's, the invariant R2's.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|j: int\| 0 <= j < i ==> used[j] + n > cap,` | ✗ postcondition `return Some(i);` · ✗ postcondition `None => forall\|j: int\| 0 <= j < used.len() ==> used[j] + n > cap,` · ✘ `old(used).view().index(j) + old(n) > old(cap)` |
| probe `if used[i] + n <= cap { return Some(i); }` | ✗ overflow `if used[i] + n <= cap { return Some(i); }` · ✘ `tmp% + n < 18446744073709551616` |

**W2 · R2 + R4 + R6, with a restated `requires`:** the split point of a rising `Vec`. Below the
returned `p` every element is `< t` (R2's invariant). At the return, every element from `i` on must
be `>= t`, which needs the chain lemma for every later `j` (R6 over R4). Inside the loop the
`requires` are not known, so `rises(v@)` is restated for the lemma's premise.

| Experiment | Verifier |
|---|---|
| off W2 `rises(v@),` | ✗ precondition `r4_chain(v@, i as int, j);` · ✘ `rises(tmp%)` |
| off W2 `r4_chain(v@, i as int, j);` | ✗ assertion `assert forall\|j: int\| i <= j < v.len() implies #[trigger] v[j] >= t by {` |

The exercise puts these together, with one thing neither combination has: the cursor jumps over a
whole VMA (R3), and the "nothing good below" invariant has to survive the jump. Every start `b` it
skips is invalid: the area `[b, b + n)` either ends past `hi` or overlaps VMA `k`.

## Traps

- **`cur + n` can overflow**: `n` is any `u64`. Test `cur <= hi && n <= hi - cur` first (R1);
  only after it is `cur + n <= s` safe, so that order is fixed.
- **`hi - cur` can underflow**: `lo` may exceed `hi`, and a VMA that ends past `hi` pushes `cur`
  past `hi`. Test `cur <= hi` before the subtraction.
- **The cursor only moves up** (R3). VMAs may end below `lo`; `cur = e` unconditionally would move
  `cur` below `lo`, and both `lo <= cur` and the VMA-ends invariant break.
- **`vmas_ok` relates neighbours only.** "VMA `j` starts after VMA `k`" for `j > k + 1` is not
  known; it needs a helper proved by induction (R4) whose step mentions `v[j - 1].1` (R5).
- **The return inside the loop needs the VMAs after `k`.** The invariants describe only the VMAs
  before `k`; an `assert forall` calling the helper (R6) supplies the rest.
- **`requires` are forgotten inside loops.** Restate `vmas_ok(vmas@)`, or the helper's premise is
  "precondition not satisfied" (W2).
- **"Lowest" is part of the spec.** Returning any valid start fails the `Some` arm's second clause;
  the "nothing good below `cur`" invariant (R2) proves it.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| `a + n <= hi` with `n` any `u64` | `a <= hi && n <= hi - a` | R1 |
| the first good position | `invariant forall\|j: int\| 0 <= j < i ==> !good(j)`, `return` in the loop | R2 |
| a cursor that only moves up | `if x > m { m = x; }` with `invariant forall\|j\| 0 <= j < k ==> v[j] <= m` | R3 |
| a fact about `i <= j` from a neighbour fact | `proof fn` with `decreases j - i`, calling itself on `(i, j - 1)` | R4 |
| make a `forall` fire at `k` | mention its trigger term at `k` in an `assert` | R5 |
| a lemma for every `j` at once | `assert forall\|j: int\| P(j) implies Q(j) by { lemma(.., j); }` | R6 |
| a `requires` fact inside a loop | restate it in the invariant | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
