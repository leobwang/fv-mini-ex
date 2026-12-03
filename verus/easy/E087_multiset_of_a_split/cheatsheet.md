# E087 · Multiset of a split: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `requires`/`ensures`, `assert`; `Seq`
(`s[i]`, `s.len()`); multisets with `s.to_multiset()` and `m.count(x)` (E031, E053).
**New here:** `s.subrange(i, j)` and `a + b` on sequences, sequence extensionality (`=~=`),
`m.add(n)` on multisets, and vstd's concatenation lemma `lemma_multiset_commutative`.

- `s.subrange(i, j)` (for `0 <= i <= j <= s.len()`, all `int`) is the piece of `s` at positions
  `i, …, j - 1`; its length is `j - i`. So `s.subrange(0, k)` is the front of `s` before position
  `k`, and `s.subrange(k, s.len() as int)` the back from position `k` on.
- `a + b` is the concatenation of two sequences: `b`'s elements after `a`'s.
- `m.add(n)` is the multiset with the copies of both: `m.add(n).count(x) == m.count(x) + n.count(x)`.
  (`m.insert(x)` adds one copy of one value; `add` adds a whole multiset.)

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E087` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under the `ensures`) | the facts in force do not give the multiset equation | the missing step: the `=~=` assert (R1) or the lemma call (R2) |
| `datatype is opaque here` under `note: diagnostics via expansion` | the failed clause is an equality of two multisets (shown as `=~=`); the tree cannot split it further, and the note is not a separate error | as above |
| assertion failed | the asserted fact is not known there | the step that would supply it; a lemma call gives its fact only for the arguments passed |

In the tree an `==` between two multisets is shown as `=~=` (equal counts for every value), a
parameter `s` is shown as `old(s)` (its value on entry), and `s.len() as int` as `s.len()`.

---

## Part 1 · `lemma_split_multiset`

Statement: cut `s` at position `k` (`0 <= k <= s.len()`) into the front `s.subrange(0, k)` and the
back `s.subrange(k, s.len() as int)`. The front's multiset `add` the back's multiset is the
multiset of `s`: every value has as many copies in the two pieces together as in `s`. Sorting
proofs use this to cut a slice into parts and put the multisets back together.

### Two names for the same sequence

**R1 · `assert(t =~= u);` on sequences** changes the **context**. The verifier compares `t` and `u`
element by element: the same length and the same entry at every position (extensionality).
Afterwards `t == u` is known, so any term built from `t` (here `t.to_multiset()`) equals the same
term built from `u`. Without it, `s.subrange(i, j) + s.subrange(j, k)` and `s.subrange(i, k)` are
two different terms, and nothing about the first one's multiset carries over to the second.
An `==` between sequences written directly in an `assert` is also proved element by element (the
probe); it is the `==` buried inside `to_multiset(…)` in the `ensures` that is not.
Placeholders: `s: Seq<int>`, `i j k: int` with `0 <= i <= j <= k <= s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.subrange(i, j) + s.subrange(j, k) == s.subrange(i, k));` | ✓ known |
| off R1 `assert(s.subrange(i, j) + s.subrange(j, k) =~= s.subrange(i, k));` | ✗ postcondition `(s.subrange(i, j) + s.subrange(j, k)).to_multiset() == s.subrange(i, k).to_multiset(),` |

### The multiset of a concatenation

**R2 · `vstd::seq_lib::lemma_multiset_commutative(a, b);`** changes the **context**: it adds
`(a + b).to_multiset() == a.to_multiset().add(b.to_multiset())`, for the `a` and `b` passed and no
others. Despite its name, the lemma is about concatenation. The counting rule for `add`,
`m.add(n).count(x) == m.count(x) + n.count(x)`, is known without help (second probe). The lemma
group `group_to_multiset_ensures` from E031 covers `push`, `remove`, `insert` and `update`, but not
`+`, so switching it on does not give this fact (first probe). Placeholders: `a b: Seq<int>`,
`x: int`.

| Experiment | Verifier |
|---|---|
| probe `assert((a + b).to_multiset() == a.to_multiset().add(b.to_multiset())) by { broadcast use vstd::seq_lib::group_to_multiset_ensures; }` | ✗ unknown |
| probe `assert(a.to_multiset().add(b.to_multiset()).count(x) == a.to_multiset().count(x) + b.to_multiset().count(x));` | ✓ known |
| off R2 `vstd::seq_lib::lemma_multiset_commutative(a, b);` | ✗ postcondition `(a + b).to_multiset().count(x) == a.to_multiset().count(x) + b.to_multiset().count(x),` |
| probe `assert((a + b).to_multiset() == (b + a).to_multiset());` | ✗ unknown |

The last probe sits after the call: the lemma said nothing about `b + a`. A second call
`lemma_multiset_commutative(b, a)` would give it (W1 does that).

### Worked combinations

**W1 · R1 + R2:** `rotate1(s) = s.subrange(1, s.len() as int) + s.subrange(0, 1)`, `s` with its
first element moved to the back, has the multiset of `s`. R1 writes `s` as front + back. R2 is
called for front + back (that gives the multiset of `s`) and for back + front (that gives the
multiset of `rotate1(s)`). The two `add`s are equal because counts add up in either order.
Each of the three lines is needed.

| Experiment | Verifier |
|---|---|
| off W1 `assert(s =~= s.subrange(0, 1) + s.subrange(1, s.len() as int));` | ✗ postcondition `rotate1(s).to_multiset() == s.to_multiset(),` |
| off W1 `vstd::seq_lib::lemma_multiset_commutative(s.subrange(0, 1), s.subrange(1, s.len() as int));` | ✗ postcondition `rotate1(s).to_multiset() == s.to_multiset(),` |
| off W1 `vstd::seq_lib::lemma_multiset_commutative(s.subrange(1, s.len() as int), s.subrange(0, 1));` | ✗ postcondition `rotate1(s).to_multiset() == s.to_multiset(),` |

The exercise is the first two lines of W1, with the cut at `k` instead of at 1.

## Traps

- **The lemma group does not help here.** `broadcast use vstd::seq_lib::group_to_multiset_ensures;`
  alone leaves the exercise failing: none of its lemmas mention `+` (R2's first probe).
- **The lemma fires only on its arguments.** `lemma_multiset_commutative(a, b)` says nothing about
  `b + a` or about other pieces (R2's last probe); call it on exactly the pieces you need.
- **The lemma alone is not enough, and neither is the assert.** The lemma speaks about
  `(front + back).to_multiset()`, the `ensures` about `s.to_multiset()`; the `=~=` assert (R1)
  connects the two. Either line without the other fails.
- **`subrange` takes `int`.** `s.len()` is a `nat`; the back is `s.subrange(k, s.len() as int)`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the positions `i .. j-1` of `s` | `s.subrange(i, j)` | |
| a sequence equals its pieces glued | `assert(s =~= front + back);` | R1 |
| two sequences are equal, then use it inside a function | `assert(t =~= u);` first | R1 |
| multiset of a concatenation | `vstd::seq_lib::lemma_multiset_commutative(a, b);` gives `(a + b).to_multiset() == a.to_multiset().add(b.to_multiset())` | R2 |
| count in a sum of multisets | `m.add(n).count(x) == m.count(x) + n.count(x)` (automatic) | R2 |
| swap the two pieces | call the lemma for both orders | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
