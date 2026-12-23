# M083 · Histogram in a HashMap: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and its
view `v@`, `spec fn`, `proof fn`, recursive spec fns with `decreases`; unfolding a last-element spec
fn on a prefix with `=~=` (M033, M037); `std::collections::HashMap` with its view `m@`, `insert`, and
the entry API `m.entry(k).or_insert(v0)` with a write through the reference (E061, E095).
**New here:** a map's key set `m@.dom()` as a loop invariant over a growing prefix, a bound on every
value of a map, `Seq::contains` as an exists that needs its witness named, a proof by induction on
`s.drop_last()`, and calling a lemma in only the case where its `requires` holds.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M083` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | what the verifier knows at the return does not imply that clause | after a loop over a prefix: say the prefix is all of `v@` (W1); in a lemma: the recursive call (R3) |
| invariant not satisfied at end of loop body, on the keys invariant | the verifier does not see that the new element is in the longer prefix | name it as an entry of the longer prefix (R1) |
| invariant not satisfied at end of loop body, on the counts invariant | the count on the longer prefix does not unfold, or a new key's old count is not known to be 0 | the `drop_last` `=~=` (R2); the lemma for an absent value, called when the key is new (R3, R4) |
| possible arithmetic underflow/overflow, on `*r + 1` | nothing bounds the stored value | an invariant bounding every value in the map (R6) |
| precondition not satisfied, `failed precondition` on the lemma's `requires` (`!s.contains(c)` in R4's probe; `!s.contains(x)` for the exercise's absent-value lemma) | a lemma is called where its `requires` is not known | call it inside an `if` on that case (R4) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| `(errors above the tail; ./check -v shows everything)`, then lines `error: … --> file:line:column` | plain `./check verus M083` prints the last 25 lines of a failing run; an error that starts above them is listed here by its message and location, so its source lines and ✔/✘ tree can be missing. It hides trigger notes and says how many | read the listed errors first, or rerun as `./check -v verus M083`, which prints the whole output |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing; a `#[trigger]` on `m@.dom().contains(k)` silences it |

In the trees Verus writes `m@.dom().contains(k)` as `m.view().dom().to_iset().contains(k)`, `m@[k]`
as `m.view().index(k)`, `*r` as `mut_ref_current(r)`, and `old(v)` for the parameter `v`.

---

## Part 1 · `histogram`

Statement: given `v: &Vec<u64>`, return a `HashMap<u64, u64>` `m` whose key set is exactly the set
of values occurring in `v` (`m@.dom().contains(k) <==> v@.contains(k)`), with each key mapped to its
number of occurrences, `count(v@, k)`. `count(s, x)` peels off the last entry of `s`, as in M033. A
count is at most `v.len()`, so it fits in `u64`, but each exec `+ 1` has its own overflow check.

The guide's objects, used as placeholders in every entry below: a café's till log `s: Seq<u32>`
(one customer number per visit), `stamps(s, c)` (2 stamps per visit of customer `c`, peeling off
the last visit), and maps `HashMap<u32, u32>` from a customer or a table number to a number.

### An element of a sequence

**R1 · `assert(s[j] == c);`** changes the **context**: it puts the term `s[j]` there.
`s.contains(c)` means `exists|j: int| 0 <= j < s.len() && s[j] == c`. The verifier proves an exists
only when a term `s[j]` that works is already in the context; it does not search for `j`. So to
prove that the log one visit longer contains the new customer, name that visit's index. The other
direction, from a known `contains` to facts about the elements, it does by itself. Placeholders:
the till log `s`, a customer `c`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.push(c).contains(c));` | ✗ unknown |
| probe `assert(forall\|d: u32\| #[trigger] s.push(c).contains(d) ==> s.contains(d) \|\| d == c);` | ✓ known |
| off R1 `assert(s.push(c)[s.len() as int] == c);` | ✗ postcondition `s.push(c).contains(c),` |

### Unfolding the spec function

**R2 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**:
with it, a spec fn that peels off the last element unfolds one step on the prefix one longer, as
in M037's R6. The extra argument (`c` here, `x` in the exercise) changes nothing. Placeholders: the
till log `s`, `0 <= k < s.len()`, a customer `c`.

| Experiment | Verifier |
|---|---|
| off R2 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `stamps(s.subrange(0, k + 1), c) == stamps(s.subrange(0, k), c)` |

### A lemma by induction, and where to call it

**R3 · a proof fn that calls itself on `s.drop_last()`** under `decreases s.len()` is a proof by
induction: the call's `ensures` is the fact for the shorter sequence, and the unfolding of
`stamps(s, c)` adds the last visit. The call's `requires` (`c` is not in the shorter log) is a goal
at the call, and the verifier proves it by itself: an index of `s.drop_last()` is an index of `s`.
Without the call, the empty `if` proves nothing about the shorter log. Placeholders: the till log
`s`, a customer `c` who never came.

| Experiment | Verifier |
|---|---|
| probe `assert(!s.drop_last().contains(c));` | ✓ known |
| off R3 `r3_never_came(s.drop_last(), c);` | ✗ postcondition `stamps(s, c) == 0,` |

**R4 · `proof { if b { lemma(..); } }`** in an exec fn changes the **context** after the block: the
lemma's `ensures` is known under the condition `b`. Its `requires` is a goal at the call, so a lemma
that holds in one case only is called inside an `if` on that case. Placeholders: a till log `v`, a
customer `c`, and `seen`, a bool that says whether `c` is in `v`.

| Experiment | Verifier |
|---|---|
| off R4 `r3_never_came(v@, c);` | ✗ postcondition `!seen ==> n == stamps(v@, c),` |
| probe `proof { r3_never_came(v@, c); }` | ✗ precondition `!s.contains(c),` |

### A map in a loop

**R5 · `invariant forall|t: u32| #[trigger] m@.dom().contains(t) <==> P(t, i)`** changes the **goal
list**: it says which keys the map holds after `i` passes, and each pass must keep it. After
`m.insert(k, e)` (or a write through `m.entry(k).or_insert(v0)`) the verifier knows
`m@ == old m@.insert(k, e)`, so it sees by itself that the key set gained `k` and nothing else.
Without the invariant nothing is known about `m@` after the loop. `#[trigger]` names the term that
makes the `forall` apply; without it Verus picks one and prints a note. Placeholders: tables
`0 .. n - 1` opened one per pass, `m: HashMap<u32, u32>`.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|t: u32\| #[trigger] m@.dom().contains(t) <==> t < i,` | ✗ postcondition `forall\|t: u32\| #[trigger] m@.dom().contains(t) <==> t < n,` · ✘ `m.view().dom().to_iset().contains(t)` |
| probe `assert(!m@.dom().contains(i));` | ✓ known |

**R6 · `invariant forall|t: u32| #[trigger] m@.dom().contains(t) ==> m@[t] <= i`** changes the
**goal list**: a bound on every value in the map, kept by each pass. In exchange the exec `*r + 1` on
a stored value cannot overflow, because `*r` is a value of the map (or the default 0) and `i` is
below the loop's end. Placeholders: `n` rounds, one guest per round sits at table `i % 4`, `m` maps
a table to its number of guests.

| Experiment | Verifier |
|---|---|
| off R6 `forall\|t: u32\| #[trigger] m@.dom().contains(t) ==> m@[t] <= i,` | ✗ overflow `*r = *r + 1;` · ✗ postcondition `forall\|t: u32\| #[trigger] m@.dom().contains(t) ==> m@[t] <= n,` · ✘ `(mut_ref_current(r)) + 1 < 4294967296` |

### Worked combinations

**W1 · R5 + R1:** a map from each customer to the number of their latest visit, whose keys are
exactly the customers in the log. Invariant: the keys are the customers in the scanned part
`v@.subrange(0, i as int)` (R5). Body: name the new visit as entry `i` of the part one longer (R1).
After the loop: the scanned part `v@.subrange(0, v.len() as int)` is `v@`, by `=~=`.

| Experiment | Verifier |
|---|---|
| off W1 `forall\|c: u32\| #[trigger] m@.dom().contains(c) <==> v@.subrange(0, i as int).contains(c),` | ✗ postcondition `forall\|c: u32\| #[trigger] m@.dom().contains(c) <==> v@.contains(c),` · ✘ `old(v).view().contains(c)` |
| off W1 `assert(v@.subrange(0, i + 1)[i as int] == v[i as int]);` | ✗ invariant maintained `forall\|c: u32\| #[trigger] m@.dom().contains(c) <==> v@.subrange(0, i as int).contains(c),` |
| off W1 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `forall\|c: u32\| #[trigger] m@.dom().contains(c) <==> v@.contains(c),` |

The exercise adds the values: a second invariant for the counts on the prefix, with the same
shape as W1's keys invariant (`m@[k] == count(prefix, k)` for every key `k` of `m`), kept by R2 in
the body; R3's lemma for a value that is new to the map, called as in R4; and R6's bound for the
`+ 1`.

## Traps

- **`contains` on the longer prefix is not found by itself** (R1). The keys invariant fails at the
  end of the body until the new element is named as an entry of the longer prefix.
- **A new key's count is not known to be 0.** `or_insert(0)` puts 0 under a new key, and the counts
  invariant needs `count(prefix, x) == 0` for it. That is an induction (R3), not something the
  verifier unfolds.
- **Call the absent-value lemma only when the key is new** (R4). Its `requires` `!s.contains(x)` is
  false when `x` is already a key; called unconditionally it gives "precondition not satisfied".
- **`*r + 1` has an overflow check.** That a count is at most `v.len()` is true but not known: keep a
  bound on every value of the map in the invariant (R6).
- **The loop ends with the prefix, not `v@`.** `v@.subrange(0, v.len() as int)` becomes `v@` only
  through `=~=` (W1); without it both postconditions fail.
- **No `assert` about `m` while the reference `r` from `m.entry(x)` is live** (E095): borrow error
  E0502. Put the proof block before `m.entry(x)`.
- **No `broadcast use` is needed.** With `u64` keys the HashMap view lemmas are already known at this
  pin. `m.get` plus `m.insert` (E061) works as well as the entry API.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove `s.contains(x)` from a known index | `assert(s[j] == x);` | R1 |
| unfold a last-element spec fn one step | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R2 |
| a fact for every prefix (induction) | `proof fn l(s, ..) requires .. ensures .. decreases s.len() { if s.len() > 0 { l(s.drop_last(), ..); } }` | R3 |
| use a lemma in one case only | `proof { if b { l(..); } }` | R4 |
| the keys of a map built by a loop | `invariant forall\|k\| #[trigger] m@.dom().contains(k) <==> P(k, i)` | R5 |
| a stored value cannot overflow on `+ 1` | `invariant forall\|k\| #[trigger] m@.dom().contains(k) ==> m@[k] <= i` | R6 |
| the scanned prefix is the whole sequence | `assert(v@.subrange(0, v.len() as int) =~= v@);` | W1 |
| add 1 to `x`'s entry, 0 if absent | `let r = m.entry(x).or_insert(0); *r = *r + 1;` | E095 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
