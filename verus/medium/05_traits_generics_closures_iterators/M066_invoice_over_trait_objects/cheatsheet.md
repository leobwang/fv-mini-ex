# M066 · Invoice total over trait objects: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, except
**R1**, which is **impl Parcel for Crate** (its `grams_exec`). **W1** is **w1_capped_weight** and **W2**
is **w2_prefix_at_least**. Toggle a step, save, and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, loops with invariants, `u32`/`u64`, `Vec`
and its view `v@`, `spec fn`, `proof fn`; M061: a trait with `spec fn` members and method
contracts, `impl Trait for S`; M037: a running total, unfolding a last-element spec fn with `=~=`;
E093: `for x in it: v.iter()` with the ghost position `it.index@`. **New here:** trait objects
`Box<dyn Trait>` and calls through them; a product bound by `nonlinear_arith`; `checked_add`.
The SKELETON's route also uses a lemma proved by induction (a recursive `proof fn`, R5) and called
before an early return (R6); the spec does not force it (see the `None` trap).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M066` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, pointing at an `ensures` in the trait, `at the end of the function body` of an impl's fn | that impl's body does not establish the trait's ensures for its type | fix the body; the impl does not restate the contract |
| possible arithmetic underflow/overflow on `a * b`, with ✘ `clip(u64, a) * clip(u64, b) < 18446744073709551616` | the solver has no bound on the product of two variables | an `assert(… <= K) by (nonlinear_arith);` just before (R1) |
| postcondition not satisfied, `failed this postcondition` … `at this exit` on a `return` inside the loop | at that early return the context does not give the clause | the fact the clause needs, often a lemma call just before (R6) |
| invariant not satisfied at end of loop body | invariant + guard at the start of the body, then the body, do not give the invariant again | the unfolding step in the body (R4) |
| postcondition not satisfied on a `proof fn`'s ensures | the lemma's body does not prove it | the recursive call (R5), the unfolding (R4) or a base case |
| note: while loop: not all errors may have been reported | Verus may not have listed every error in that loop's function | fix the listed ones and rerun |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |
| note: automatically chose triggers for this expression … low confidence | information about a `forall`, not an error; only the `verification results:: N verified, M errors` line counts | nothing |

In the trees `clip(u64, e)` is `e as u64`, `old(items)` is `items`, and `v.view()` is `v@`.

---

## Part 1 · `Flat`'s and `PerUnit`'s `cents_exec`

Statement: the frozen trait `LineItem` has `spec fn cents(&self) -> nat` (a price in integer cents,
no body in the trait) and `fn cents_exec(&self) -> (r: u64) ensures r == self.cents()`. `Flat`
has `cents() == cents` (a `u32` field), `PerUnit` has `cents() == qty * unit_cents` (two `u32`
fields), both frozen. Write the two `cents_exec` bodies; each must prove the trait's ensures, as in
M061.

### A product that fits

**R1 · `assert(x * y <= K) by (nonlinear_arith);`** changes the **goal list** of the exec product
after it. Exec `a * b` adds an overflow goal, and the solver proves no bound on a product of two
variables by itself, even when the factors' types make it obvious (`u16 * u16 < 2^32`). The assert
is proved by the nonlinear prover, from the type ranges of the machine-integer fields it mentions.
Afterwards the bound is known and the overflow goal goes. A plain `assert` of the same bound fails.
(`Letter`'s `grams_exec`, a widened field, needs nothing.) Placeholders: `Crate { n: u16, each: u16 }`
with `grams() == n * each`, read as a `u32`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.n * self.each <= 0xffff_ffff);` | ✗ unknown |
| off R1 `assert(self.n * self.each <= 0xffff_ffff) by (nonlinear_arith);` | ✗ overflow `self.n as u32 * self.each as u32` · ✘ `clip(u32, self.n) * clip(u32, self.each) < 4294967296` |

`PerUnit` is the same with `u32` fields and a `u64` product: `(2^32 - 1)^2 < 2^64`.

## Part 2 · `invoice_total`

Statement: `items` is a `Vec<Box<dyn LineItem>>`, a list of trait objects mixing `Flat` and
`PerUnit` items. `total(s)` (frozen) is the sum of `cents()` over `s`, peeling off the last
element. Return `Some(t)` with `t == total(items@)` when the total fits in a `u64`, and `None`
exactly when `total(items@) > u64::MAX`. The frozen `client` prices a flat fee of 250 plus 3 units
at 199 and must get `Some(847)`.

### Calls through a trait object

**R2 · a call through a trait object**, `b.grams_exec()` with `b: &Box<dyn Parcel>`, changes the
**context**: it adds the trait's ensures, `g == b.grams()`, and nothing else. Which impl runs is
decided at run time, so `b.grams()` has no body there: before the call nothing is known about it,
not even that it fits a `u32`, and after it only what the trait's ensures gives (the `u32` result
is what bounds it), not the bounds that `Letter`'s or `Crate`'s body would give. The step's result
is never used, so what the call adds is the fact alone. In spec code the `Box` is transparent:
`b.grams()` is the `grams()` of the boxed value, and `v@[i].grams()` works on a
`Vec<Box<dyn Parcel>>`. Placeholders: one parcel `b`, an `ensures` that bounds its weight.

| Experiment | Verifier |
|---|---|
| probe `assert(b.grams() <= 0xffff_ffff);` | ✗ unknown |
| off R2 `let _g = b.grams_exec();` | ✗ postcondition `b.grams() <= 0xffff_ffff,` |
| probe `assert(b.grams() <= 0xfffe_0001);` | ✗ unknown |

The first probe sits before the call. The last one sits after it: `0xfffe_0001` (that is
`0xffff * 0xffff`) bounds every `Parcel` in this file, `Letter` and `Crate` alike, but the
verifier does not look at the impls' bodies through `dyn`.

### Overflow as a value

**R3 · `match x.checked_add(y) { Some(s) => …, None => … }`** changes the **context** of each arm:
there is no overflow goal, `s == x + y` in the `Some` arm, and `x + y > u64::MAX` in the `None` arm
(the sum as an `int`, in spec code). So an overflow becomes a value the function can return.
Placeholders: `a b c: u64`, a running `s: u64`.

| Experiment | Verifier |
|---|---|
| probe `let bad: u64 = a + b;` | ✗ overflow `let bad: u64 = a + b;` · ✘ `a + b < 18446744073709551616` |
| probe `assert(s == a + b);` | ✓ known |
| probe `assert(s + c > u64::MAX);` | ✓ known |

### Unfolding the total

**R4 · `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));`** changes the **context**:
to unfold `weight(s.subrange(0, k + 1))` one element, the verifier needs "the longer prefix without
its last element is the shorter prefix", which it does not see by itself. This is M037's unfolding
step, on a sequence of trait objects. Placeholders: `s: Seq<Box<dyn Parcel>>`, `0 <= k < s.len()`.

| Experiment | Verifier |
|---|---|
| off R4 `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | ✗ postcondition `weight(s.subrange(0, k + 1)) == weight(s.subrange(0, k)) + s[k].grams(),` |

### A lemma by induction

**R5 · a `proof fn` that calls itself** changes the **context** of its own body: the recursive call
is the induction hypothesis, its `ensures` for the smaller argument. The `decreases` makes the
induction well-founded: every call must make the measure smaller ("could not prove termination"
otherwise). Here `weight` unfolds by itself once on `s`, and the call gives the fact for
`s.drop_last()`. Placeholders: `s: Seq<Box<dyn Parcel>>` whose parcels all weigh at least 1 gram.

| Experiment | Verifier |
|---|---|
| off R5 `r5_at_least(s.drop_last());` | ✗ postcondition `weight(s) >= s.len(),` |

### The lemma at the early exit

**R6 · a lemma call in a `proof { }` block before an early `return`** changes the **context** at
that return: the lemma's `ensures`, for the arguments given, are known there, and the function's
`ensures` is proved from them. Placeholders: `v: &Vec<Box<dyn Parcel>>`, R5's lemma.

| Experiment | Verifier |
|---|---|
| off R6 `proof { r5_at_least(v@); }` | ✗ postcondition `b ==> weight(v@) >= 3,` |

### Worked combinations

**W1 · R2 + R4 in a for-iterator loop:** the weight of `v` capped at `limit`, with a running weight
`acc: u64` in `for p in it: v.iter()`. Invariant: `acc` is the weight of the scanned prefix
`v@.subrange(0, it.index@)` while that fits in `limit`, and `limit` once it does not. Body: unfold
`weight` one element at `it.index@` (R4), read the parcel through the box (R2), add it with the
cap. After the loop, one `=~=` turns the scanned prefix into `v@` (M037). `p` is a
`&Box<dyn Parcel>`, and `*p == v@[it.index@]` is known by itself.

| Experiment | Verifier |
|---|---|
| off W1 `weight(v@.subrange(0, it.index@)) <= limit ==> acc == weight(v@.subrange(0, it.index@)),` | ✗ overflow `if g > limit - acc {` · ✗ invariant maintained `weight(v@.subrange(0, it.index@)) > limit ==> acc == limit,` · ✗ postcondition `weight(v@) <= limit ==> c == weight(v@),` · ✘ `0 <= limit - acc` |
| off W1 `weight(v@.subrange(0, it.index@)) > limit ==> acc == limit,` | ✗ overflow `if g > limit - acc {` · ✗ postcondition `weight(v@) > limit ==> c == limit,` · ✘ `0 <= limit - acc` |
| off W1 `assert(v@.subrange(0, it.index@ + 1).drop_last() =~= v@.subrange(0, it.index@));` | ✗ invariant maintained `weight(v@.subrange(0, it.index@)) <= limit ==> acc == weight(v@.subrange(0, it.index@)),` · ✗ invariant maintained `weight(v@.subrange(0, it.index@)) > limit ==> acc == limit,` |
| off W1 `assert(v@.subrange(0, v.len() as int) =~= v@);` | ✗ postcondition `weight(v@) <= limit ==> c == weight(v@),` · ✗ postcondition `weight(v@) > limit ==> c == limit,` · ✘ `c == weight(old(v).view())` · ✘ `c == old(limit)` |

With either half removed, `acc <= limit` no longer follows (the two halves give it together):
that is the overflow on `limit - acc`. `invoice_total` has W1's loop with `checked_add` (R3) in place of the
cap, a single invariant with no bound, and an early `return None` (R6).

**W2 · R4 + R5:** a fact about every prefix, by induction on its length `k`, downward to `0`. Each
call unfolds the prefix of length `k` (R4) and calls itself on `k - 1` (R5).

| Experiment | Verifier |
|---|---|
| off W2 `assert(s.subrange(0, k).drop_last() =~= s.subrange(0, k - 1));` | ✗ postcondition `weight(s.subrange(0, k)) >= k,` |
| off W2 `w2_prefix_at_least(s, k - 1);` | ✗ postcondition `weight(s.subrange(0, k)) >= k,` |

The exercise's lemma compares a prefix with the whole sequence. One way is upward, from `k` toward
`s.len()` (`decreases s.len() - k`), with the base case at `k == s.len()`, where the prefix `=~=`
the sequence. A downward version also works: recurse on `s.drop_last()` as R5 does
(`decreases s.len()`), after noting that its prefix of length `k` is `s`'s.

## Traps

- **A product of two variables never fits by itself** (R1). `self.qty as u64 * self.unit_cents as u64`
  overflows unless an `assert … by (nonlinear_arith)` bounds it first; a plain `assert` of the same
  bound fails.
- **Nothing is known about an item before its call** (R2). `items@[i].cents()` has no body through
  `dyn`: only the trait's `ensures` of `cents_exec` ties it to a value.
- **The `None` case is about the whole invoice.** At the overflow, only the prefix up to the current
  item is known to exceed `u64::MAX`; the lemma (R5, R6) lifts it to `total(items@)`. Call it in a
  `proof { }` block before `return None`. The other full solution has no early exit: keep scanning
  with a `bool` flag set at the overflow, and a second invariant, as in W1's two halves, saying that
  once the flag is set the scanned total is above `u64::MAX`; each unfolding (R4) keeps it true.
- **`total` does not unfold by itself** on the longer prefix (R4): without the step, the invariant is
  "not satisfied at end of loop body".
- **After the loop** the invariant talks about `items@.subrange(0, items.len())`; write
  `assert(items@.subrange(0, items.len() as int) =~= items@);` before `Some(acc)`.
- **`it.index@` is an `int`**, usable in asserts, invariants and `proof` blocks but not in exec code.
  A `usize` index needs `i as int` in `subrange`.
- **Build trait objects in a fn that returns `Box<dyn LineItem>`.** A box coerced to
  `Box<dyn LineItem>` inside a fn body and then pushed into a `Vec` loses the later facts about the
  `Vec` (`v@.len() == 1` fails). The frozen client uses `flat` and `per_unit` for this reason.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the product of two `u32`s as a `u64` | `assert(a * b <= u64::MAX) by (nonlinear_arith); a as u64 * b as u64` | R1 |
| a value through a trait object | `b.cents_exec()` with `b: &Box<dyn Trait>`; gives the trait's ensures only | R2 |
| an addition that may overflow | `match acc.checked_add(x) { Some(s) => acc = s, None => … }` | R3 |
| unfold a last-element spec fn one step | `assert(s.subrange(0, k + 1).drop_last() =~= s.subrange(0, k));` | R4 |
| a lemma by induction | `proof fn l(s, k) requires … ensures … decreases m { if … { l(s, k'); } }` | R5 |
| a lemma's fact at an early return | `proof { l(args); } return None;` | R6 |
| a running total over a Vec of trait objects | `for b in it: v.iter() invariant acc == f(v@.subrange(0, it.index@)),` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
