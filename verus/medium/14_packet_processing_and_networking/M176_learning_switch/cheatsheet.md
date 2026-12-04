# M176 · Learning switch never reflects: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` loops with invariants and
`decreases`, `Vec` and its view `v@`, `Option`, enums and `match`, `spec fn`, `proof fn`, `&mut`
parameters and `&mut self` with `old(..)`/`final(..)` in `ensures`, sequence extensionality (`=~=`,
as in M037). **New here:** an induction lemma about `Seq::update`, lifting a one-value lemma with
`assert forall`, unfolding a spec fn on a pushed sequence, and keeping "no key twice" through a push.

**Terms.** A *learning bridge* (IEEE 802.1D) keeps a *MAC table*: which port each source address
was last seen on. *Learning* records the frame's source MAC `src` at its arrival port `in_port`.
*Forwarding* looks up the destination MAC `dst`: a known port other than `in_port` gets the frame
(`Port(q)`), a destination on `in_port` itself means the frame needs no forwarding (`Filter`), and
an unknown destination is sent on every other port (`Flood`). *Reflecting* would be sending a frame
back out of `in_port`; the last `ensures` says `handle` never does. A MAC address has 48 bits, held
in the low 48 bits of a `u64` with the first octet highest. The low bit of the first octet (bit 40
of the `u64`, the *I/G bit*) is 1 for a *group* address (multicast, or broadcast
`FF:FF:FF:FF:FF:FF`). `unicast(a)` says `a < 2^48` (`0x1_0000_0000_0000`) and
`(a / 0x100_0000_0000) % 2 == 0` (bit 40 is 0). A bridge never learns a group source and floods a
group destination without a lookup, so `handle` takes unicast addresses only. `well_formed` asks for
unicast MACs and no MAC twice.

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
| postcondition not satisfied (`failed this postcondition`) | what the verifier knows at the end of the fn does not imply the clause | an `=~=` (R1, R3), a recursive call (R1), a lemma call (R2) or a fact in the context (R4) |
| assertion failed (on a probe `assert(F);`) | `F` is not known at that point | the step that the probe sits before (R1, R3) |
| assertion failed (on an `assert forall`) | the body of the `by { }` block does not prove the fact for an arbitrary value | call the one-value lemma inside the block (R2) |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees, for a `&mut` parameter `v`, `mut_ref_current(old(v))` is `old(v)` and
`mut_ref_future(old(v))` is `final(v)` (with `self` for `&mut self`). `v[k]` is
`v.view().index(k)`, `x.0` on an `Option` is its payload, and an `==` between two `Option`s or
sequences prints as `=~=`.

---

## Part 1 · `handle`

Statement: learn `src` at `in_port` (well-formedness kept, every other MAC's lookup unchanged), then
return `Port(q)`, `Filter` or `Flood` according to `lookup` of `dst` in the updated table. The
lemma for the set-in-place case is yours to write above `impl Switch`.

**The given `find`.** `find(t, k)` returns `Some(i)` when `t[i]` is the *last* entry with key `k`,
and then `lookup(t@, k) == Some(t[i].1)`; it returns `None` when `lookup(t@, k)` is `None` and no
entry has key `k`. It has no `well_formed` requirement, so keys may repeat in its input: with
`t = [(5, 1), (5, 2)]`, `lookup(t, 5)` is `Some(2)`, the last entry. That is why `find` scans from
the end, the order in which `lookup` recurses; a scan from the front would return position 0 and
could not meet the `ensures`. In `handle` you only use its `ensures`.

### Setting an entry in place

**R1 · an induction lemma about `s.update(i, x)`** changes the **goal list**: `decreases s.len()`
and a recursive call on `s.drop_last()` give the fact for the shorter sequence. The verifier does
not see by itself how `update` and `drop_last` interact, so each case states it with `=~=`. When
`i` is not the last index they commute: `s.update(i, x).drop_last() =~= s.drop_last().update(i, x)`.
When it is, `s.update(i, x).drop_last() =~= s.drop_last()`. In the exercise the same two cases
appear, and `well_formed` supplies one more fact in the first case: the last key differs from `k`,
because keys are distinct. Placeholders: the guide's `total` (the sum of a `Seq<u32>`).

| Experiment | Verifier |
|---|---|
| off R1 `assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));` | ✗ postcondition `total(s.update(i, x)) == total(s) - s[i] + x,` |
| off R1 `r1_total_update(s.drop_last(), i, x);` | ✗ postcondition `total(s.update(i, x)) == total(s) - s[i] + x,` |
| probe `assert(total(s.update(i, x)) == total(s.drop_last()) + x);` | ✗ unknown |
| off R1 `assert(s.update(i, x).drop_last() =~= s.drop_last());` | ✗ postcondition `total(s.update(i, x)) == total(s) - s[i] + x,` |

The probe sits in the last-index case, before the `=~=`: `total` does not unfold on the updated
sequence until the verifier knows what its `drop_last` is.

**R2 · `assert forall|i| P(i) implies Q(i) by { lemma(i); }`** changes the **context**: it lifts a
lemma about one value to the fact for every value. The exercise's `ensures` talks about every MAC
`k`, while the lemma of step 1 is about one `q`; lift it before the `set`, inside a `proof { }` block
(exec code cannot call a proof fn directly). Placeholders: R1's lemma, lifted over every index `i`.

| Experiment | Verifier |
|---|---|
| off R2 `r1_total_update(s, i, x);` | ✗ assertion `assert forall\|i: int\| 0 <= i < s.len() implies total(#[trigger] s.update(i, x)) == total(s) - s[i] + x by {` |

### Adding a new entry

**R3 · unfolding a spec fn on a pushed sequence** changes the **context**. After `v.push(x)`,
`v@` is the old `v@.push(x)`, but a spec fn that peels the last element unfolds on it only when the
verifier knows that the pushed sequence without its last element is the old one. One
`assert(v@.push(x).drop_last() =~= v@);` before the push supplies it. Placeholders: `total` over
`v: &mut Vec<u32>`.

| Experiment | Verifier |
|---|---|
| probe `assert(total(v@.push(x)) == total(v@) + x);` | ✗ unknown |
| off R3 `assert(v@.push(x).drop_last() =~= v@);` | ✗ postcondition `total(final(v)@) == total(old(v)@) + x,` |

**R4 · "no value twice" through a push** changes the **context** it needs: the pushed value must be
known to be fresh, and with that fact the verifier proves every new pair `(j, last)` distinct by
itself. In the guide the fact is a `requires`; in the exercise it is the second half of `find`'s
`None` case. The other half of `well_formed`, "every MAC is unicast", needs `unicast(src)`, which is
a `requires` of `handle`. Placeholders: the guide's `distinct` over `v: &mut Vec<u32>`.

| Experiment | Verifier |
|---|---|
| off R4 `forall\|j: int\| 0 <= j < old(v).len() ==> old(v)[j] != x,` | ✗ postcondition `distinct(final(v)@),` |

Overwriting an entry with the same key (the `set` of `handle`'s step 2) keeps distinct keys and
unicast MACs with no step.

## Traps

- **Pushing without searching breaks `well_formed`.** A second entry for `src` makes keys repeat.
  Push only in the `None` case of `find`, whose second half ("no entry has key `k`") proves
  distinctness (R4).
- **`lookup` does not unfold on `t.update(..)` or on a pushed table by itself.** Each needs an `=~=`
  about its `drop_last` (R1, R3).
- **The lemma needs `well_formed(t)`.** Without distinct keys an earlier entry with key `k` could
  be hidden by a later one, and updating it would change nothing `lookup` sees.
- **The lemma is about one `q`.** The `ensures` is about every `k`: lift it with `assert forall`
  inside `proof { }` (R2).
- **Learn before forwarding.** The forwarding answer is about the updated table: a frame with
  `dst == src` must be `Filter`, which only the updated table gives.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a lemma about `s.update(i, x)` | `decreases s.len()`; `if i < s.len() - 1 { assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x)); lemma(s.drop_last(), …); } else { assert(s.update(i, x).drop_last() =~= s.drop_last()); }` | R1 |
| a one-value lemma for every value | `proof { assert forall\|q: T\| P(q) by { lemma(…, q); } }` | R2 |
| unfold a spec fn after a push | `assert(v@.push(x).drop_last() =~= v@); v.push(x);` | R3 |
| distinct keys after a push | the key is fresh: `forall\|j: int\| 0 <= j < v.len() ==> v[j].0 != k` known (`find`'s `None`) | R4 |
| set an entry in place | `self.macs.set(i, (src, in_port));` | |
| read a stored port | `let q = self.macs[j].1;` | |
| bit 40 of a `u64` as arithmetic | `(a / 0x100_0000_0000) % 2 == 0` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
