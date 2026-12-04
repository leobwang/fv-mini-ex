# M176 · Learning switch never reflects: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `Vec` and its view `v@`, `Option`, enums and `match`, `spec fn`, `proof fn`, `&mut`
parameters and `&mut self` with `old(..)`/`final(..)` in `ensures`, sequence extensionality (`=~=`,
as in M037). **New here:** a search that scans from the end so that it follows a `drop_last` spec
fn, an induction lemma about `Seq::update`, lifting a one-value lemma with `assert forall`, unfolding
a spec fn on a pushed sequence, and keeping "no key twice" through a push.

**Terms.** A *learning bridge* (IEEE 802.1D) keeps a *MAC table*: which port each source address
was last seen on. *Learning* records the frame's source MAC `src` at its arrival port `in_port`.
*Forwarding* looks up the destination MAC `dst`: a known port other than `in_port` gets the frame
(`Port(q)`), a destination on `in_port` itself means the frame needs no forwarding (`Filter`), and
an unknown destination is sent on every other port (`Flood`). *Reflecting* would be sending a frame
back out of `in_port`; the last `ensures` says `handle` never does. A MAC address has 48 bits, so
`well_formed` asks for MACs below `2^48` (`0x1_0000_0000_0000`) and no MAC twice.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M176` checks that.
To try a step of the exercise itself, work on a copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition`, with `at this exit` under an early `return`) | what the verifier knows at that return does not imply the clause | an invariant (R1), an `=~=` (R1, R2, R4), a lemma call (R3) or a fact in the context (R5) |
| invariant not satisfied before loop | the invariant is false, or not known, at the start | an `=~=` before the loop: `v@.subrange(0, v.len())` is `v@` (R1) |
| invariant not satisfied at end of loop body | invariant + guard, then one pass of the body, do not give the invariant again | the `drop_last` `=~=` in the body (R1) |
| assertion failed (on an `assert forall`) | the body of the `by { }` block does not prove the fact for an arbitrary value | call the one-value lemma inside the block (R3) |
| note: while loop: not all errors may have been reported … | an error in a loop can hide errors after it in the same fn | fix the reported error, then run again |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees, for a `&mut` parameter `v`, `mut_ref_current(old(v))` is `old(v)` and
`mut_ref_future(old(v))` is `final(v)` (with `self` for `&mut self`). `v[k]` is
`v.view().index(k)`, `x.0` on an `Option` is its payload, and an `==` between two `Option`s or
sequences prints as `=~=`.

---

## Part 1 · `find`

Statement: return the position of key `k` in table `t`, with `lookup(t@, k)` equal to the port
stored there; or `None`, when `lookup(t@, k)` is `None` and no entry of `t` has key `k`.

### Searching the table

**R1 · a search that scans from the end** changes the **goal list** so that it follows the spec
fn's own recursion. `lookup` (the guide's `last_even`) looks at the last entry, then recurses on
`drop_last`. A loop with `i` going from `v.len()` down to 0 keeps "the answer for all of `v` is the
answer for `v[0..i]`". It starts true once the verifier knows that `v[0..len]` is `v` (an `=~=`
before the loop), and one pass keeps it once the verifier knows that `v[0..i]` without its last
entry is `v[0..i-1]` (an `=~=` in the body): then the spec fn unfolds one level, either to the hit
at `i - 1` or to `v[0..i-1]`. A hit returns `i - 1` early. A second invariant, "no match at `i` or
later", is what the `None` result promises. A search from the front would need a lemma about
distinct keys to connect its hit with `lookup`; from the back it needs none. Placeholders: the
guide's `last_even` (the last even element) over `v: &Vec<u32>`.

| Experiment | Verifier |
|---|---|
| probe `assert(last_even(v@.subrange(0, i as int)) == last_even(v@));` | ✗ unknown |
| off R1 `assert(v@.subrange(0, i as int) =~= v@);` | ✗ invariant on entry `last_even(v@) == last_even(v@.subrange(0, i as int)),` |
| off R1 `last_even(v@) == last_even(v@.subrange(0, i as int)),` | ✗ postcondition `return Some(i - 1);` · ✗ postcondition `None` · ✘ `!(last_even(old(v).view()) is None)` |
| off R1 `forall\|j: int\| i <= j < v.len() ==> v[j] % 2 != 0,` | ✗ postcondition `None => last_even(v@) is None` · ✘ `!(old(v).view().index(j) % 2 == 0)` |
| off R1 `assert(v@.subrange(0, i as int).drop_last() =~= v@.subrange(0, i - 1));` | ✗ invariant maintained `last_even(v@) == last_even(v@.subrange(0, i as int)),` |
| probe `assert(i == 0);` | ✓ known |

Without the first invariant both returns fail: the early `return Some(i - 1);` and the final
`None`. After the loop `i == 0` (the guard is false), so the first invariant says the answer is
the spec fn on an empty prefix, which is `None`.

## Part 2 · `handle`

Statement: learn `src` at `in_port` (well-formedness kept, every other MAC's lookup unchanged), then
return `Port(q)`, `Filter` or `Flood` according to `lookup` of `dst` in the updated table. The
lemma for the set-in-place case is yours to write above `impl Switch`.

### Setting an entry in place

**R2 · an induction lemma about `s.update(i, x)`** changes the **goal list**: `decreases s.len()`
and a recursive call on `s.drop_last()` give the fact for the shorter sequence. The verifier does
not see by itself how `update` and `drop_last` interact, so each case states it with `=~=`. When
`i` is not the last index they commute: `s.update(i, x).drop_last() =~= s.drop_last().update(i, x)`.
When it is, `s.update(i, x).drop_last() =~= s.drop_last()`. In the exercise the same two cases
appear, and `well_formed` supplies one more fact in the first case: the last key differs from `k`,
because keys are distinct. Placeholders: the guide's `total` (the sum of a `Seq<u32>`).

| Experiment | Verifier |
|---|---|
| off R2 `assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));` | ✗ postcondition `total(s.update(i, x)) == total(s) - s[i] + x,` |
| off R2 `r2_total_update(s.drop_last(), i, x);` | ✗ postcondition `total(s.update(i, x)) == total(s) - s[i] + x,` |
| off R2 `assert(s.update(i, x).drop_last() =~= s.drop_last());` | ✗ postcondition `total(s.update(i, x)) == total(s) - s[i] + x,` |

**R3 · `assert forall|i| P(i) implies Q(i) by { lemma(i); }`** changes the **context**: it lifts a
lemma about one value to the fact for every value. The exercise's `ensures` talks about every MAC
`k`, while the lemma of step 2 is about one `q`; lift it before the `set`, inside a `proof { }` block
(exec code cannot call a proof fn directly). Placeholders: R2's lemma, lifted over every index `i`.

| Experiment | Verifier |
|---|---|
| off R3 `r2_total_update(s, i, x);` | ✗ assertion `assert forall\|i: int\| 0 <= i < s.len() implies total(#[trigger] s.update(i, x)) == total(s) - s[i] + x by {` |

### Adding a new entry

**R4 · unfolding a spec fn on a pushed sequence** changes the **context**. After `v.push(x)`,
`v@` is the old `v@.push(x)`, but a spec fn that peels the last element unfolds on it only when the
verifier knows that the pushed sequence without its last element is the old one. One
`assert(v@.push(x).drop_last() =~= v@);` before the push supplies it. Placeholders: `total` over
`v: &mut Vec<u32>`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(v@.push(x).drop_last() =~= v@);` | ✗ postcondition `total(final(v)@) == total(old(v)@) + x,` |

**R5 · "no value twice" through a push** changes the **context** it needs: the pushed value must be
known to be fresh, and with that fact the verifier proves every new pair `(j, last)` distinct by
itself. In the guide the fact is a `requires`; in the exercise it is what the search's `None` case
promises (the second half of `find`'s `None` case, which R1's second invariant proves). Placeholders: the guide's `distinct` over `v: &mut Vec<u32>`.

| Experiment | Verifier |
|---|---|
| off R5 `forall\|j: int\| 0 <= j < old(v).len() ==> old(v)[j] != x,` | ✗ postcondition `distinct(final(v)@),` |

Overwriting an entry with the same key (`set` in step 3) keeps distinct keys with no step.

### Worked combination

**W1 · R1 + R4 + R5:** add `x` to a `Vec` of distinct values unless it is already there. Search
from the end with "`x` is not at `i` or later" as the invariant (R1); restate `distinct(v@)`,
because the early `return` inside the loop does not see the `requires`; when `x` is absent, push
it: `distinct` survives because `x` is fresh (R5), and `total` unfolds once (R4).

| Experiment | Verifier |
|---|---|
| off W1 `distinct(v@),` | ✗ postcondition `return;` · ✘ `distinct((mut_ref_future(old(v))).view())` |
| off W1 `forall\|j: int\| i <= j < v.len() ==> v[j] != x,` | ✗ postcondition `distinct(final(v)@),` · ✘ `distinct((mut_ref_future(old(v))).view())` |
| off W1 `assert(v@.push(x).drop_last() =~= v@);` | ✗ postcondition `total(final(v)@) == total(old(v)@) + x,` · ✘ `total((mut_ref_future(old(v))).view()) == total((mut_ref_current(old(v))).view()) + old(x)` |

The exercise puts the search in its own fn, `find`, so `handle` calls it instead of looping; it
adds the set-in-place branch (R2, R3) and a second search, for `dst`.

## Traps

- **Pushing without searching breaks `well_formed`.** A second entry for `src` makes keys repeat.
  Push only in the `None` case of `find`, whose second half ("no entry has key `k`") proves
  distinctness (R5). That half needs its own invariant in `find`'s loop (R1).
- **A search from the front** finds the first entry with the key, while `lookup` answers from the
  last. They agree only because keys are distinct, which takes a lemma. Scan from the end (R1).
- **`lookup` does not unfold on `t.update(..)` or on a pushed table by itself.** Each needs an `=~=`
  about its `drop_last` (R2, R4).
- **The lemma is about one `q`.** The `ensures` is about every `k`: lift it with `assert forall`
  inside `proof { }` (R3).
- **Learn before forwarding.** The forwarding answer is about the updated table: a frame with
  `dst == src` must be `Filter`, which only the updated table gives.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a search that follows a `drop_last` spec fn | `let mut i = t.len(); assert(t@.subrange(0, i as int) =~= t@); while i > 0 invariant i <= t.len(), f(t@) == f(t@.subrange(0, i as int)), … decreases i` | R1 |
| unfold one level in the search body | `assert(t@.subrange(0, i as int).drop_last() =~= t@.subrange(0, i - 1));` | R1 |
| what `None` promises | `invariant forall\|j: int\| i <= j < t.len() ==> !matches(t[j])` | R1 |
| a lemma about `s.update(i, x)` | `decreases s.len()`; `if i < s.len() - 1 { assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x)); lemma(s.drop_last(), …); } else { assert(s.update(i, x).drop_last() =~= s.drop_last()); }` | R2 |
| a one-value lemma for every value | `proof { assert forall\|q: T\| P(q) by { lemma(…, q); } }` | R3 |
| unfold a spec fn after a push | `assert(v@.push(x).drop_last() =~= v@); v.push(x);` | R4 |
| distinct keys after a push | the key is fresh: `forall\|j: int\| 0 <= j < v.len() ==> v[j].0 != k` known | R5 |
| set an entry in place | `self.macs.set(i, (src, in_port));` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
