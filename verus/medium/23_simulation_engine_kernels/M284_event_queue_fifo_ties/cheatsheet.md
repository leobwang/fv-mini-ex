# M284 · Event queue: equal times pop in scheduling order: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is the function **rn_…** there
(**Wn**: **wn_…**). Toggle its step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants, `u32`/`u64`,
`Vec` and its view `v@`, `spec fn`, `proof fn`, structs, `&mut` parameters with `old`/`final`.
**New here:** an order on all pairs used inside a loop; a two-part key whose second part is a fresh
number; a binary search that finds a split; a lemma by induction about a counting spec fn;
`Vec::insert`, `Vec::pop` and `match` on an `Option`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M284` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again | restate the order (R1), or check which side `mid` goes to (R3) |
| precondition not satisfied | a `requires` of the called `fn` or lemma is not known at the call. For `v[i]` and `v.insert(i, x)` it points into `std_specs/vec.rs` | a missing invariant (R3, R5, W1) |
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the end does not imply that clause | for a clause with a counting spec fn: a lemma call (R4, W1). For a predicate about the struct: a field not updated (W2) |
| decreases not satisfied at end of loop | a pass can leave the window as large as it was | `lo = mid + 1`, not `lo = mid` (R3) |
| loop must have a decreases clause | Verus stops before it verifies anything | `decreases hi - lo` (R3) |
| possible arithmetic underflow/overflow | an exec `+` or `-` may leave its type's range | the midpoint of R3 |
| note: recommendation not met | extra information beside a real error, for example that an index is not known to be in range | nothing: fix the error itself |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` parts only |

In the trees Verus writes `old(p)` as `mut_ref_current(old(p))`, `final(p)` as
`mut_ref_future(old(p))`, `v.len()` as `spec_vec_len(v)`, `v@.take(n)` as `v.view().subrange(0, n)`,
and unnamed values as `tmp%`.

---

## Part 1 · `schedule`

Statement: insert `Ev { t, seq: next_seq, kind }` into `v` at index `count_gt(v, t)`, the number of
pending events with a time `> t`, and add 1 to `next_seq`. `v` is strictly descending by the key
`(t, seq)`, so the events with a time `> t` come first, then those with time `t`, then the earlier
ones. The new event goes in front of the ones with time `t`; `pop` takes from the end, so they all pop
before it. The binary search finds that split, and a lemma says that the split is `count_gt(v, t)`.

The guide's objects are a glider's heights (`falling`), numbered tags (`before`), taxi rides
(`affordable`) and flags (`ones` counts those that are on).

### Order inside a loop

**R1 · the order of all pairs as an invariant** changes the **context** of the loop body. One
comparison then decides every entry on one side of it: in a falling sequence, `v[m] > x` says the same
of every entry left of `m`, and `v[m] <= x` of every entry right of it. The function's `requires` are
not known inside a loop, so the order is restated, although the loop never changes `v`. Placeholders:
`v: &Vec<u32>` with `falling(v@)`, a height `x`. The loop reads only every second entry.

| Experiment | Verifier |
|---|---|
| off R1 `falling(v@),` | ✗ invariant maintained `forall\|k: int\| 0 <= k < i ==> v[k] > x,` |
| probe `assert(v[i as int] > x);` | ✓ known |
| probe `assert(v[i + 2] > x);` | ✗ unknown |

The first probe is about an entry that the loop never reads.

### A fresh number breaks ties

**R2 · a number larger than all numbers given so far** changes the **goal**: `before(a, b)` compares
the days, and the numbers only when the days are equal. For a new tag with a fresh number, `a.day <= day`
is enough. Without a number, two tags of one day would have no order at all. Placeholders: an old tag
`a`, the new tag's `day`, its number `fresh`.

| Experiment | Verifier |
|---|---|
| off R2 `a.no < fresh,` | ✗ postcondition `before(a, Tag { day, no: fresh }),` |
| probe `assert(a.day < day);` | ✗ unknown |

### Finding a split by bisection

**R3 · a window `lo..hi` of candidates not decided yet** changes the **goal list**: one invariant says
what holds for everything left of `lo`, one what holds for everything from `hi` on. At `lo == hi` the
two parts meet and `lo` is the split. The two statements are exact opposites, so each candidate belongs
to one side only, and they decide on which side the boundary case belongs: here a ride that costs
exactly `b` is on the left. `lo + (hi - lo) / 2` lies in the window and cannot overflow. Each pass
removes at least `mid` from the window, so `hi - lo` decreases. Placeholders: `n: u32` distances
`0 .. n - 1`, a budget `b: u64`.

| Experiment | Verifier |
|---|---|
| off R3 `lo <= hi <= n,` | ✗ postcondition `r <= n,` |
| off R3 `forall\|d: int\| 0 <= d < lo ==> affordable(d, b as int),` | ✗ postcondition `forall\|d: int\| 0 <= d < r ==> affordable(d, b as int),` |
| off R3 `forall\|d: int\| hi <= d < n ==> !affordable(d, b as int),` | ✗ postcondition `forall\|d: int\| r <= d < n ==> !affordable(d, b as int),` |
| off R3 `decreases hi - lo,` | ✗ termination `while lo < hi` |
| probe `let bad = (lo + hi) / 2;` | ✗ overflow `let bad = (lo + hi) / 2;` · ✘ `lo + hi < 4294967296` |
| probe `assert(lo <= mid < hi);` | ✓ known |
| probe `lo = mid;` | ✗ termination `while lo < hi` |

The cost grows with the distance, and the verifier sees that from the formula. In the exercise the same
job is done by the order of `v` (R1).

### A lemma about a counting spec fn

**R4 · a lemma that calls itself on `s.drop_last()`** changes the **context**: the call is the
induction hypothesis. `ones(s)` unfolds by one flag without help. The value of `ones(s.drop_last())`
is known only from the lemma for the shorter sequence. The call must satisfy the lemma's `requires`
for `s.drop_last()`, and `decreases s.len()` must get smaller, so it stands under `s.len() > 0`.
Placeholders: `s: Seq<bool>`, all flags on.

| Experiment | Verifier |
|---|---|
| probe `assert(ones(s) == ones(s.drop_last()) + 1);` | ✓ known |
| probe `assert(ones(s.drop_last()) == s.len() - 1);` | ✗ unknown |
| off R4 `r4_all_on(s.drop_last());` | ✗ postcondition `ones(s) == s.len(),` |

Here every last flag counts. When only some entries count, the lemma needs one case for a last entry
that counts and one for a last entry that does not, with a recursive call in each.

### Inserting

**R5 · `v.insert(i, x);`** adds a **goal**, `i <= v.len()`, and then changes the **context**: `v@` is
the old `v@.insert(i as int, x)`. Entries below `i` stay, `x` is at `i`, and the entries from `i` on
move up by one. Placeholders: `v: &mut Vec<u32>`, an index `i: usize`, `x = 7`.

| Experiment | Verifier |
|---|---|
| off R5 `i <= old(v).len(),` | ✗ precondition `v.insert(i, 7);` |
| off R5 `v.insert(i, 7);` | ✗ postcondition `final(v)@ == old(v)@.insert(i as int, 7),` |
| probe `assert(forall\|k: int\| 0 <= k < i ==> v[k] == old(v)[k]);` | ✓ known |
| probe `assert(forall\|k: int\| i <= k < old(v).len() ==> v[k] == old(v)[k]);` | ✗ unknown |
| probe `assert(forall\|k: int\| i <= k < old(v).len() ==> v[k + 1] == old(v)[k]);` | ✓ known |

### Worked combinations

**W1 · R4 after a loop:** count how many flags at the front are on. The loop's invariant says "all these
flags are on", and the lemma turns that into a value of `ones`. The call stands in a `proof { … }` block,
and the lemma's `requires` is what the invariant says there. Placeholders: `v: &Vec<bool>`;
`v@.take(n)` is the first `n` flags.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|k: int\| 0 <= k < i ==> v[k],` | ✗ precondition `forall\|k: int\| 0 <= k < s.len() ==> s[k],` |
| probe `assert(ones(v@.take(i as int)) == i);` | ✗ unknown |
| off W1 `r4_all_on(v@.take(i as int));` | ✗ postcondition `ones(v@.take(r as int)) == r,` |

**W2 · R2 with a `&mut` struct:** put a new tag at the end of a roll and raise the counter. `ok()` says
that `next_no` is above every number on the roll. After the push that is false, because the new tag has
the number `next_no` itself, and raising the counter makes it true again. Placeholders:
`roll: &mut Roll`, the new tag's `day`.

| Experiment | Verifier |
|---|---|
| off W2 `old(roll).ok(),` | ✗ postcondition `final(roll).ok(),` |
| probe `assert(roll.ok());` | ✗ unknown |
| off W2 `roll.next_no = roll.next_no + 1;` | ✗ postcondition `final(roll).ok(),` |

---

## Part 2 · `pop`

Statement: remove the last entry of `v`, the event with the smallest key, return it, and set `now` to
its time. With an empty `v`, return `None` and change nothing.

### Taking the last entry

**R6 · `v.pop()`** changes the **context**: on a non-empty `v` it returns `Some` of the last entry and
leaves `v@` as the old `v@.drop_last()`. On an empty `v` it returns `None`, so it needs no `requires`
and the caller looks at the result. Placeholders: `v: &mut Vec<u32>`.

| Experiment | Verifier |
|---|---|
| off R6 `old(v).len() > 0,` | ✗ postcondition `r == Some(old(v)@.last()),` · ✗ postcondition `final(v)@ == old(v)@.drop_last(),` |

### One arm per result

**R7 · `match` on an `Option`, with a `match` in the `ensures`** changes the **goal list**: a return of
`Some(…)` proves only the `Some` arm of the `ensures`, a return of `None` only the `None` arm. A field
of a `&mut` struct keeps its old value until a line assigns it. Placeholders: `m: &mut Meter`,
`o: Option<u32>`; in spec code `o->0` is the value inside `Some`.

| Experiment | Verifier |
|---|---|
| off R7 `m.reading = x;` | ✗ postcondition `Some(y) => o is Some && y == o->0 / 2 && final(m).reading == o->0,` |
| probe `assert(m.reading == old(m).reading);` | ✓ known |

The probe stands in the `None` arm, where nothing is assigned.

## Traps

- **The tie bug.** With `>=` in the comparison the search counts the times `>= t`, and the new event lands
  behind the old events with the same `t` in the Vec. It then pops before them. If only the comparison
  is wrong, the left region's invariant fails. If the regions are wrong too, `final(self).wf()` fails,
  and so does your lemma: its `requires` at the call, or its own `ensures` if it has the same wrong split.
- **`v` runs backwards.** The next event is the LAST entry, and "in front of" in the Vec means "pops
  after".
- **`self.wf()` is forgotten inside the loop** (R1), although the loop changes no field.
- **The two regions alone do not give the `v@` clause.** The verifier does not do induction on its own,
  so `count_gt` needs the lemma (R4).
- **Call the lemma before the insert** (W1). Afterwards `self.v@` is the new sequence, and the contract is
  about `count_gt` of the old one.
- **`count_gt` peels off the LAST event**, so the lemma recurses on `s.drop_last()`. The split moves only
  when the last event is one of the first `p`.
- **A `usize` index is not an `int`.** In a lemma call or a `Seq` index, write `lo as int`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the order of `v` inside a loop | restate it: `invariant falling(v@)` | R1 |
| new entries come after old ones of the same day | a counter above all numbers given so far | R2 |
| a loop that finds a split | `while lo < hi invariant lo <= hi <= n, … decreases hi - lo` | R3 |
| the decided parts | `forall\|d: int\| 0 <= d < lo ==> P(d)` and `forall\|d: int\| hi <= d < n ==> !P(d)` | R3 |
| the midpoint | `lo + (hi - lo) / 2` | R3 |
| `mid` belongs to the left / the right | `lo = mid + 1` / `hi = mid` | R3 |
| induction on a sequence | `proof fn l(s) … decreases s.len() { if s.len() > 0 { l(s.drop_last()); } }` | R4 |
| use a lemma in exec code | `proof { l(v@); }` | W1 |
| insert at an index | `v.insert(i, x);` with `i <= v.len()` | R5 |
| give out a number once | use `roll.next_no`, then `roll.next_no = roll.next_no + 1;` | W2 |
| take the last entry | `match v.pop() { Some(x) => …, None => … }` | R6, R7 |
| the value inside `Some`, in spec code | `o->0` | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
