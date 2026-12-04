# M055 · Sorted-Vec map: lookup: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there; the W2 steps
are the two conjuncts of `tidy`. Toggle its step, save, and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with `invariant` and
`decreases`, `Vec` and its view `v@`, `spec fn`, `proof fn`, `Option` results tested with `r is None`
and `r matches Some(v)`; `impl View` and `self@` (E088, M049); a struct invariant `well_formed`
passed in `requires` (Style W, M050); the size of a `to_set` with `unique_seq_to_set` (E060, recalled
in R5). **New here:** a `Map` view built with `Map::new(d, f)`, the key set `s.to_set()` and its
witnesses, `choose` and how uniqueness pins the chosen index, and absence by sortedness.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M055` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | the invariant that carries the scan's fact out of the loop (R1), or the lemma call (R5) |
| precondition not satisfied, pointing into `std_specs/vec.rs` | an index `v[i]` with `i < v.len()` not known | test the length first in an `&&` (R1); for a second Vec, the equal-lengths conjunct of the struct predicate (`tidy` in W2, `well_formed` in the exercise) |
| precondition not satisfied, pointing into `seq_lib.rs` | a lemma's `requires` is not known (for `unique_seq_to_set`: `s.no_duplicates()`) | the strictness fact it follows from (R5) |
| loop must have a decreases clause | a `while` without `decreases`; Verus stops before verifying | `decreases v.len() - i` |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: recommendation not met | a `choose` or an index in spec code whose condition is not known; information only, printed beside a real error | fix the real error |

In the trees Verus writes `m.contains_key(k)` as `m.dom().to_iset().contains(k)`, `m[k]` as
`m.index(k)`, `v.len()` as `spec_vec_len(v)` and `v[k]` as `v.view().index(k)`; `old(self)` is
`self` (a `&self` method changes nothing).

---

## Part 1 · `get`

Statement: `SortedMap` holds `keys` and `vals`, two `Vec<u64>`, and `vals[i]` is the value of
`keys[i]`. The frozen `well_formed` says the lengths are equal and the keys strictly increase. The
frozen view is `Map::new(keys@.to_set(), |k| vals@[idx_of(keys@, k)])`, where `idx_of(ks, k)` is
an index holding `k`, picked by `choose`. `get(k)` returns `None` when `k` is not a key of the view
and `Some(v)` with `v == self@[k]` when it is.

### The scan

**R1 · a scan `while i < v.len() && v[i] < x`** stops at the first entry `>= x`. The condition is
exec code, so `&&` evaluates left to right: the length test comes first, so that `v[i]` is read
only when `i < v.len()`. Like any loop it changes the **goal list**: the invariant must hold at the
start and be kept, and after the loop only the invariant plus the negated condition are known:
`i >= v.len()` or `v[i] >= x`; it is `i == v.len()` only with the invariant `i <= v.len()`. The invariant to keep is what the scan has learned, "every entry
before `i` is below `x`". Placeholders: `v: &Vec<u16>`, the bound `x: u16`, the stop position `p`.

| Experiment | Verifier |
|---|---|
| probe `let early = v[0] < x && 0 < v.len();` | ✗ precondition `let early = v[0] < x && 0 < v.len();` |
| off R1 `i <= v.len(),` | ✗ postcondition `p <= v.len(),` · ✘ `p <= spec_vec_len(old(v))` |
| off R1 `forall\|j: int\| 0 <= j < i ==> v[j] < x,` | ✗ postcondition `forall\|j: int\| 0 <= j < p ==> v[j] < x,` · ✘ `old(v).view().index(j) < old(x)` |
| probe `assert(i == v.len() \|\| v[i as int] >= x);` | ✓ known |

`r1_scan` returns `p` and promises `p <= v.len()`, so it needs `i <= v.len()`: the loop condition
alone does not leave it behind. The exercise never mentions `i` after the loop except behind
`i < self.keys.len() &&`, so its loop needs only the `forall` line.

### The map's keys

**R2 · a view `Map::new(d, f)`** changes the **context**: `m.contains_key(h)` is `d.contains(h)`,
and for such `h`, `m[h]` is `f(h)`; for `h` outside `d`, `m[h]` is unknown. With `d = s.to_set()`,
`d.contains(h)` means "some index of `s` holds `h`". That index is a witness, and the verifier finds
it only when a term `s[j]` with `s[j] == h` and `j` in range is already in the context (an exec read
`v[i]` puts one there). Placeholders: `s: Seq<u16>`, `t: Seq<u32>`, an index `j`; the map
`m = Map::new(s.to_set(), |h: u16| t[spot(s, h)])`.

| Experiment | Verifier |
|---|---|
| off R2 `0 <= j < s.len(),` | ✗ postcondition `Map::new(s.to_set(), \|h: u16\| t[spot(s, h)]).contains_key(s[j]),` |
| probe `assert(m[s[j]] == t[spot(s, s[j])]);` | ✓ known |
| probe `assert(m[s[j]] == t[j]);` | ✗ unknown |
| probe `assert(m.contains_key(7));` | ✗ unknown |

Without `j` in range, `s[j]` is an arbitrary `u16` that need not be in the set. The second probe is
the gap R3 closes: the value is `t` at the chosen spot, which need not be `j` yet.

### The chosen index

**R3 · `choose|j| P(j)`** changes the **context**: once some index `j` with `P(j)` is known, `P`
holds of the chosen value, and nothing else is known about it. Which index it is follows only from
a uniqueness fact. In a strictly increasing `s`, `s[a] == s[b]` forces `a == b`, so the chosen spot
of `s[i]` is `i`. The exercise's `idx_of` is such a `choose`; strictness is `well_formed`'s second
conjunct. Placeholders: `s: Seq<u16>`, `rising(s)` (strictly increasing), `spot(s, h)`.

| Experiment | Verifier |
|---|---|
| off R3 `rising(s),` | ✗ postcondition `spot(s, s[i]) == i,` |
| probe `assert(s[spot(s, s[i])] == s[i]);` | ✓ known |

The probe holds even without `rising`: the chosen index does hold `s[i]`. It just need not be `i`
when `s` repeats a value.

### Absence

**R4 · absence by sortedness** changes the **goal** `!s.to_set().contains(x)` into "no index holds
`x`". For indices before the stop, the scan's fact `s[j] < x` says so. For indices after it,
`s[i] > x` and strictness give `s[j] > s[i] > x`. The verifier combines the two by itself, given
both. When the scan ran off the end, the scan's fact alone covers every index. Placeholders:
`s: Seq<u16>`, `x: u16`, the stop `i` with `x < s[i]`.

| Experiment | Verifier |
|---|---|
| off R4 `rising(s),` | ✗ postcondition `!s.to_set().contains(x),` |
| off R4 `forall\|j: int\| 0 <= j < i ==> s[j] < x,` | ✗ postcondition `!s.to_set().contains(x),` |
| probe `assert(forall\|j: int\| i < j < s.len() ==> x < s[j]);` | ✓ known |

### Worked combinations

**W1 · R4 + R2:** a hook the scan stopped short of is not in use. Every hook before the stop `i`
is below `h`, and the hook at the stop, if the scan did not run off the end (`i < hooks.len()`), is
above `h`. Then no index of `hooks` holds `h` (R4), so `h` is not in the view's key set (R2). The
two `// ◀ W1` lines are the two facts a scan leaves behind: the invariant, and the negated loop
condition plus the test after the loop.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|j: int\| 0 <= j < i ==> c.hooks[j] < h,` | ✗ postcondition `!c@.contains_key(h),` |
| off W1 `i < c.hooks.len() ==> h < c.hooks[i],` | ✗ postcondition `!c@.contains_key(h),` |
| probe `assert(c@.dom() == c.hooks@.to_set());` | ✓ known |

The probe is R2 on the closed view: inside the module that defines it (here the whole guide
file), the view's body is known, so its key set is `hooks@.to_set()`.

**W2 · R2 + R3:** the ticket on the `j`-th hook in use is its value in the view: `hooks[j]` is in
the key set (R2), and the chosen spot of `hooks[j]` is `j` by strictness (R3). The steps are the two
conjuncts of `tidy`, the guide's `well_formed`: each is used somewhere.

| Experiment | Verifier |
|---|---|
| off W2 `&&& self.hooks.len() == self.tickets.len()` | ✗ precondition `c.tickets[j]` |
| off W2 `&&& rising(self.hooks@)` | ✗ postcondition `!c@.contains_key(h),` · ✗ postcondition `c@[c.hooks@[j as int]] == t,` · ✘ `old(c).view().index(old(c).hooks.view().index(old(j))) == t` |

Without equal lengths, `tickets[j]` may be out of range. Without `rising`, both W1's absence (R4)
and W2's chosen spot (R3) fail.

In the exercise neither half needs a proof line: once the scan's invariant and the test after
the loop are in the context, the verifier does W1's and W2's reasoning by itself. Your work is to
leave those facts behind.

## Part 2 · `len`

Statement: `len()` returns the number of keys of the view, `self@.len()`.

### The size of a key set

**R5 · `s.unique_seq_to_set();`** (recalled from E060; a vstd lemma, called as a method of `Seq`) changes the
**context**: it requires `s.no_duplicates()` and ensures `s.to_set().len() == s.len()`. The verifier
never compares the size of a set with a length by itself. A strictly increasing `s` has no
duplicates, and the verifier sees that without help. A `Map::new(d, f)` has `d` as its key set, so
its `len()` is `d.len()`. Placeholders: `s: Seq<u16>` with `rising(s)`.

| Experiment | Verifier |
|---|---|
| off R5 `rising(s),` | ✗ precondition `s.unique_seq_to_set();` |
| probe `assert(s.no_duplicates());` | ✓ known |
| off R5 `s.unique_seq_to_set();` | ✗ postcondition `Map::new(s.to_set(), \|h: u16\| h as u32 + 1).len() == s.len(),` |

In a `proof fn` the call is a plain statement; in the exercise's exec `len`, put it in a
`proof { … }` block.

## Traps

- **The loop forgets what the scan learned** (R1). Without `forall|j: int| 0 <= j < i ==> …` in the
  invariant, the `None` case fails on `r is None ==> !self@.contains_key(k)`, though the code is
  right.
- **Exec `&&` is ordered** (R1): `self.keys[i] < k && i < self.keys.len()` reads `keys[i]` before
  the test and fails with "precondition not satisfied". Test the length first, both in the loop
  condition and after the loop.
- **Stopping is not finding.** The scan stops at the first key `>= k`, which may be above `k`:
  test `keys[i] == k` before returning `Some`. Without the test the `r matches Some(v)` clause fails
  on its contains part.
- **`choose` promises only its condition** (R3). `idx_of(keys@, k)` holds `k`, but it is `i` only
  because the keys are strictly increasing. With duplicate keys the view's value at `k` would be
  any of their values.
- **Set sizes need a lemma** (R5). `self@.len() == self.keys.len()` looks obvious and fails
  without `unique_seq_to_set`.
- **`while` needs `decreases`**: Verus refuses the loop before verifying anything.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| move past every entry below `x` | `while i < v.len() && v[i] < x invariant forall\|j: int\| 0 <= j < i ==> v[j] < x, decreases v.len() - i { i = i + 1; }` | R1 |
| after the scan | `i >= v.len() \|\| v[i] >= x` is known (`i == v.len()` only with the invariant `i <= v.len()`) | R1 |
| `m.contains_key(h)` for `m = Map::new(s.to_set(), f)` | an in-range `s[j]` with `s[j] == h` in the context | R2 |
| `m[h]` for such `h` | `f(h)` (known by itself) | R2 |
| the chosen index of a `choose` | known to satisfy the condition; equal to `i` only via uniqueness (strictness) | R3 |
| `!s.to_set().contains(x)` in a sorted `s` | the scan's fact below the stop + strictness + `x < s[i]` at the stop | R4 |
| `s.to_set().len() == s.len()` | `proof { s.unique_seq_to_set(); }` (requires `s.no_duplicates()`) | R5 |
| `!m.contains_key(h)` after a scan of a sorted key Vec | the invariant (all below the stop are `< h`) + the stop entry `> h`, or the stop at the end | W1 |
| `m[s[j]]` for the `j`-th entry of a sorted key Vec | `t[j]` (known by itself, given strictness) | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
