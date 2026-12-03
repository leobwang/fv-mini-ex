# E053 · Multiset by hand: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `spec fn`, `proof fn` with `ensures`, `assert`. E031 (*Swap keeps the
multiset*): `s.to_multiset()` and `broadcast use` of a vstd lemma group. **New here:** the
`vstd::multiset::Multiset` type and its API: `Multiset::empty()`, `m.insert(x)`,
`Multiset::singleton(x)`, `m.add(n)`, and the observers `m.count(x)`, `m.len()`, `m.contains(x)`.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus E053` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause of `bag_facts`) | the multiset `bag` builds does not have the counts (or the length) that clause asks for | add or fix an `insert` in `bag` (R1) |
| note: function body check: not all errors may have been reported | Verus stopped after two failures in this function; other clauses may be false too | fix the two reported clauses, save, and look again |
| a ✔/✘ tree under `note: diagnostics via expansion` | the `ensures` split into its clauses; `✘` is a clause not proved | look at the `✘` clauses only: after two failures the rest are marked `✔` without being checked |

In the tree, `old(a)` is the parameter `a` as passed in, `clip(nat, e)` is `e` cast to `nat`, and an
`==` between two multisets is shown as `=~=` (the element-by-element comparison of R1).

---

## Part 1 · `bag`

Statement: `bag(a, b, c)` is the multiset holding one copy each of `a`, `b` and `c`, so every count
is `one_if(x == a) + one_if(x == b) + one_if(x == c)`, where `one_if(p)` is 1 when `p` holds and 0
otherwise. Then its length is 3, it contains `b`, and the order of the arguments does not matter.

### Building a multiset

**R1 · `Multiset::empty()` and `m.insert(x)`** change the **context**: for a multiset built from
them the verifier knows `count`, `len` and `contains` without help. `Multiset::empty()` has
`count(y) == 0` for every `y` and `len() == 0`. `m.insert(x)` has one more copy of `x` than `m`:
`count(x)` goes up by 1, every other count stays, and `len()` goes up by 1. `m.contains(y)` means
`m.count(y) > 0`. Inserting the same value twice keeps two copies, unlike a `Set`. Two built
multisets with the same counts are equal (`==`) whatever the order of the inserts.
`Multiset::singleton(x)` (one copy of `x`) and `m.add(n)` (every count of `m` plus that of `n`)
build the same values. Placeholders: `pair(x, y) = Multiset::empty().insert(x).insert(y)`, with
`x y: int`.

| Experiment | Verifier |
|---|---|
| off R1 `.insert(x)` | ✗ postcondition `pair(x, y).count(x) >= 1,` · ✗ postcondition `pair(x, x).count(x) == 2,` · ✘ `pair(old(x), old(y)).count(old(x)) >= 1` · ✘ `pair(old(x), old(x)).count(old(x)) == 2` |
| probe `assert(pair(x, y).count(y) == 1);` | ✗ unknown |
| probe `assert(x != y ==> pair(x, y).count(y) == 1);` | ✓ known |
| probe `assert(pair(x, y) == pair(y, x));` | ✓ known |
| probe `assert(pair(x, y) == Multiset::singleton(x).add(Multiset::singleton(y)));` | ✓ known |

Without the step, `pair(x, y)` is `{y}`: the `len() == 2` clause is false too, but Verus stops after
two failures. The first probe fails because `x` may equal `y`, and then `count(y)` is 2: that is why
`bag_facts` writes each count as a sum of `one_if` terms.

### Worked combinations

**W1 · R1 + `broadcast use` (E031):** a sequence's multiset `s.to_multiset()` is a multiset like any
other. `vstd::seq_lib::group_to_multiset_ensures` says that pushing `x` onto a sequence inserts one
copy of `x` into its multiset, so the multiset of a sequence built by `push` is the one R1 builds by
`insert`, and reordering the pushes leaves it the same (the "permutation" of later topics).
Placeholders: `s: Seq<int>`, `x y: int`.

| Experiment | Verifier |
|---|---|
| off W1 `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | ✗ postcondition `s.push(x).push(y).to_multiset() == s.to_multiset().insert(x).insert(y),` · ✗ postcondition `s.push(x).push(y).to_multiset().len() == s.len() + 2,` |
| probe `assert(s.push(x).push(y).to_multiset() == s.push(y).push(x).to_multiset());` | ✓ known |

The exercise needs only R1: `bag` is a chain of inserts, and `bag_facts` then verifies by itself.

## Traps

- **`insert` takes a value, `add` takes a multiset.** `Multiset::empty().add(a)` is a type error;
  write `.insert(a)`, or `.add(Multiset::singleton(a))`.
- **A multiset keeps repeats.** `bag(a, a, c)` has `count(a) == 2` and `len() == 3`. Do not try to
  avoid inserting a value twice.
- **`count` of a value is not 1 just because it was inserted once** (R1's first probe): another
  argument may be the same value. The spec's count clause is a sum for that reason.
- **`use vstd::multiset::Multiset;` is needed:** `Multiset` is not in `vstd::prelude`.
- **The checker does not force `insert`.** `Multiset::singleton(a).add(…)` chains verify too; the
  exercise is about building the multiset from the API, either way.
- **`bag_facts`' empty body is frozen**, inside the spec region: if it fails, change `bag`, not the
  lemma.
- **Verus reports at most two failures per function.** With the stub it reports the count and the
  len clauses; the `contains` clause is false too but appears only once those are fixed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the multiset type | `use vstd::multiset::Multiset;` then `Multiset<int>` | R1 |
| no copies at all | `Multiset::empty()` | R1 |
| one more copy of `x` | `m.insert(x)` | R1 |
| one copy of `x` alone | `Multiset::singleton(x)` | R1 |
| all copies of `m` and of `n` together | `m.add(n)` | R1 |
| how many copies of `x` / how many in all / at least one `x` | `m.count(x)` / `m.len()` / `m.contains(x)` | R1 |
| same counts, any order | `m1 == m2` (known for built multisets) | R1 |
| a sequence's multiset after `push` | `broadcast use vstd::seq_lib::group_to_multiset_ensures;` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
