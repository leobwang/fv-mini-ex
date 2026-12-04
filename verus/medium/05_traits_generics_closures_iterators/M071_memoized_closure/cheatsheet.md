# M071 · Memoize a closure: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). The guide's struct **Tab** holds the methods of Part R:
**R1** is **r1_start**, **R2** is **r2_call**, **R3** is **r3_read** and **R4** is **r4_append**;
**W1** is **w1_value**, in a second `impl` block at the end. **R5**, **R6** and **R7** are the free
fns **r5_or_zero**, **r6_fill** and **r7_fill_tied**. Toggle a step, save, and watch the same errors
appear. Generic annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants, `Vec` and
its view `v@`, `spec fn`, `&mut` parameters with `old`/`final`; and E091: a closure literal with
its own `requires`/`ensures`, `f.requires((x,))` ("f may be called on x") and `f.ensures((x,), r)`
("r is a result f may return on x"), where `(x,)` is the one-element argument tuple. **New here:**
a generic struct with a closure field; calling a stored closure, `(self.g)(x)`; a struct predicate
that quantifies over the closure's `ensures` at stored values; a `&mut self` method that keeps that
predicate; an `ensures` with `matches`; a loop over a `&mut` parameter changed through a `&mut self`
method; an invariant that ties each output to a stored entry.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M071` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied on a clause about `final(self)` | at that return, what the body did to `self` does not give the clause | the missing update (R4), or the missing branch value (R5) |
| postcondition not satisfied on `… matches Some(v) ==> r == v` | a `Some` branch returns something other than its payload | return the payload in that branch (R5) |
| precondition not satisfied at `m.get(…)` / `t.r4_append()`, pointing at `self.wf()` / `old(self).ok()` | the struct's predicate is not known for its current value | in a loop: put the predicate in the invariant (R6) |
| precondition not satisfied at `m.get(…)`, pointing at `i < self.cache.len()` | the loop knows neither the cache length nor the bound on the queries | the invariants `m.cache.len() == old(m).cache.len()` and the restated `requires` (R6) |
| postcondition not satisfied on a clause about `old(m).f` / `old(t).g` | the loop's facts are about the current `m.f`, and nothing ties it to the caller's | the invariant `m.f == old(m).f` (R6) |
| postcondition not satisfied on `qs[j] == qs[k] ==> out[j] == out[k]` | each answer is *a* result of `f`, and two results need not agree | tie each answer to its cache slot (R7), and answer through `get` |
| error[E0599]: no method named `f` found for mutable reference `&mut Memo<F>` | a stored closure called as `self.f(x)`, which Rust reads as a method call | `(self.f)(x)` (R2) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the deepest `✘` part |

In the trees, `ClosureReq(f, (x))` is `f.requires((x,))` and `ClosureEns(f, (x), y)` is
`f.ensures((x,), y)`; `mut_ref_current(old(self))` is `old(self)` and `mut_ref_future(old(self))`
is `final(self)`; `clip(u32, k)` is `k as u32`.

---

## Part 1 · `new`

Statement: `Memo<F>` has a closure field `f` and a field `cache: Vec<Option<u64>>`. The frozen
`wf()` says `f` may be called on every `u64` and every `Some(v)` in slot `j` is a result of `f` on
`j`. `new(f, n)` returns a `Memo` holding `f` itself, with `n` slots that are all `None`, and
`wf()`.

### The closure goes into a field

**R1 · a struct literal with a closure field, `Tab { g, outs: … }`** changes the **context**: the
new value's field is `g` itself (`t.g == g`), so every fact known about `g` is a fact about `t.g`.
Here that is the `requires` "g may be called on every `u32`", which is `total()`. Moving `g` into
the struct loses nothing, and with no stored results the second half of `ok()` holds by itself.
Placeholders: `Tab<G: Fn(u32) -> u32> { g: G, outs: Vec<u32> }`, `total()`, `ok()`.

| Experiment | Verifier |
|---|---|
| off R1 `forall\|x: u32\| g.requires((x,)),` | ✗ postcondition `t.ok(),` · ✘ `t.total()` |
| probe `assert(t.g == g);` | ✓ known |
| probe `assert(t.total());` | ✓ known |

The probe `t.g == g` mentions `g` after it moved into `t`: spec code may name a moved value. In
`new`, `vec![None; n]` gives the `n` empty slots (length `n`, every entry `None`) with no loop.

## Part 2 · `get`

Statement: on `wf()` and `i < cache.len()`, return `r`, a result `f` may return on `i`. Slot `i`
holds `Some(r)` afterwards and every other slot is unchanged
(`final(self).cache@ == old(self).cache@.update(i as int, Some(r))`); on a filled slot `r` is its
value; `f` is unchanged and `wf()` holds again.

### Calling the stored closure

**R2 · a call of a stored closure, `(self.g)(x)`,** changes the **goal list**, then the
**context**, like any closure call: first the goal `self.g.requires((x,))`, which `total()` gives;
afterwards `self.g.ensures((x,), y)` is known. The parentheses matter: `self.g(x)` asks for a
*method* named `g` (rustc error E0599). The call makes `y` *a* result `g` may return on `x`, not
*the* result: the second probe asks whether every result equals `y`, and it is unknown.
Placeholders: `x: u32`, the result `y`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.g.requires((x,)));` | ✓ known |
| probe `assert(forall\|z: u32\| self.g.ensures((x,), z) ==> z == y);` | ✗ unknown |

### What a stored value means

**R3 · a predicate that quantifies over stored results, `ok()`,** changes the **context** where it
is required: reading `outs[k]` gives a value of which `g.ensures((k as u32,), …)` is known, from
`ok()`'s `forall` at `k`. A stored number carries no fact by itself: without `ok()` it is just some
`u32`. In `get`, `wf()` plays this part for a cached `Some(v)`. Placeholders: `k: usize` with
`k < outs.len()`.

| Experiment | Verifier |
|---|---|
| off R3 `self.ok(),` | ✗ postcondition `self.g.ensures((k as u32,), y),` |

### Storing a result keeps the predicate

**R4 · a `&mut self` method that calls the stored closure and stores the result** changes the
**goal list**: `final(self).ok()` and `final(self).g == old(self).g` are goals at the return. Both
come by themselves: the store does not touch `g`, the new entry is a result of `g` by the call's
`ensures`, and the old entries keep the fact `ok()` gave them at entry (the probe). What the store
changes must still be stated, since a caller knows only the `ensures`. Placeholders: `r4_append`
pushes `g`'s result on the next position, `outs.len() as u32`.

| Experiment | Verifier |
|---|---|
| off R4 `self.outs.push(y);` | ✗ postcondition `final(self).outs@ == old(self).outs@.push(y),` · ✘ `(mut_ref_future(old(self))).outs.view() =~= (mut_ref_current(old(self))).outs.view().push(y)` |
| probe `assert(self.ok());` | ✓ known |

`get` stores with `self.cache.set(i, Some(v))`, whose effect is `cache@.update(i, Some(v))`: the
same reasoning, at slot `i`.

### `matches` in an `ensures`

**R5 · `ensures o matches Some(v) ==> r == v`** changes the **goal list** per branch: on a
`Some(v)` it is the goal `r == v`, and on a `None` it holds by itself, so that branch may return
anything. `is` only tests the variant; `matches` also names the payload `v` for the rest of the
clause. Placeholders: `o: Option<u32>`.

| Experiment | Verifier |
|---|---|
| probe `return 5;` | ✗ postcondition `o matches Some(v) ==> r == v,` · ✘ `r == v` |
| probe `return 7;` | ✓ known |

The first probe is in the `Some` branch, the second in the `None` branch. In `get`, the last
`ensures` is this clause on the slot: a filled slot must return its value, not a new call's.

### Worked combination

**W1 · R2 + R3 + R4:** `w1_value(k)` returns the value at position `k`: read if stored (R3 says what
it is), otherwise computed and appended through `r4_append` (R4, whose call needs `total()`, R2).
Either way `ok()` and `g` are kept, and nothing needs an `assert`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.g.ensures((k as u32,), self.outs[k as int]));` | ✓ known |
| probe `assert(k == self.outs.len());` | ✓ known |

`get` has the same two branches, chosen by a `match` on the slot instead of an `if`. In its hit
branch the cache is unchanged, and the verifier sees by itself that this equals
`cache@.update(i, Some(v))` when slot `i` already holds `Some(v)`: no `=~=` is needed.

## Part 3 · `lookups`

Statement: for a `Memo` `m` with `wf()` and queries `qs` (each below the cache length), return
`out` with one answer per query: `out[k]` is a result of the caller's `f` on `qs[k]`
(`old(m).f.ensures((qs[k] as u64,), out[k])`), and equal queries get equal answers. The frozen
`client()` passes the closure `half`, whose `ensures y <= x` is a relation, and checks that the
two queries `4` get the same answer.

### The loop over a `&mut` parameter

**R6 · a loop over a `&mut` parameter that calls a `&mut self` method** changes the **context**:
inside the loop and at the return, only the invariant describes `t`, and the function's
`requires` is not known in the loop either. So the invariant restates the room bound and carries
`ok()` and the length, which `r4_append`'s `requires` and `ensures` talk about. It also carries
`t.g == old(t).g`: `r4_append`'s `ensures` speak of the current `t.g`, and that line makes them
facts about the caller's closure `old(t).g`, which the `ensures` mention. Placeholders: `n: u32`,
the output `w: Vec<u32>`.

| Experiment | Verifier |
|---|---|
| off R6 `t.ok(),` | ✗ precondition `let y = t.r4_append();` · ✘ `(mut_ref_current(tmp%)).ok()` |
| off R6 `t.g == old(t).g,` | ✗ invariant maintained `forall\|j: int\| 0 <= j < k ==> old(t).g.ensures(((old(t).outs.len() + j) as u32,), w[j]),` |
| off R6 `t.outs.len() == old(t).outs.len() + k,` | ✗ precondition `let y = t.r4_append();` · ✗ invariant maintained `forall\|j: int\| 0 <= j < k ==> old(t).g.ensures(((old(t).outs.len() + j) as u32,), w[j]),` · ✘ `spec_vec_len((mut_ref_current(tmp%)).outs) < 4294967295` |

Without the length, `r4_append`'s room `requires` fails, and its `ensures` speaks of
`outs.len() as u32`, which is then not the position the answers invariant names. In `lookups`, the
length is `m.cache.len() == old(m).cache.len()`, which with the restated bound gives `get`'s
`i < cache.len()`.

### Tie each output to a stored entry

**R7 · an invariant that ties each output to a stored entry** changes the **goal list**: it is
what proves an `ensures` that the outputs *are* stored values. The tie is kept by itself when the
method's `ensures` say exactly what happens to the old entries (here the push leaves them alone:
the first probe) and the new entry is the value just returned (the second probe). A tied output
then carries every fact known about stored entries. Placeholders: the same loop, with the outputs
`w[j]` at positions `old(t).outs.len() + j`.

| Experiment | Verifier |
|---|---|
| off R7 `forall\|j: int\| 0 <= j < k ==> t.outs[old(t).outs.len() + j] == w[j],` | ✗ postcondition `forall\|j: int\| 0 <= j < n ==> final(t).outs[old(t).outs.len() + j] == w[j],` · ✘ `(mut_ref_future(old(t))).outs.view().index(spec_vec_len((mut_ref_current(old(t))).outs) + j) == w.view().index(j)` |
| probe `assert(forall\|j: int\| 0 <= j < k ==> t.outs[old(t).outs.len() + j] == w[j]);` | ✓ known |
| probe `assert(t.outs[old(t).outs.len() + k] == y);` | ✓ known |

In `lookups` the stored entry of an answer is the cache slot of its query, and two equal queries
share one slot. `get` stores at that slot, and on a hit returns what the slot holds (its last
`ensures`, R5), so an earlier answer at the same slot stays tied.

## Traps

- **The cache promises only "a value f may return".** `f.ensures` is a relation (R2's second probe):
  two direct calls of `f` on the same argument are not known to agree. In `lookups`, equal queries
  get equal answers because of the cache: the second `get` finds `Some` and the last `ensures`
  pins it. Calling `(m.f)(qs[k] as u64)` for each query fails the last `ensures` of `lookups`.
  The client's `half` (`ensures y <= x`) is such a relation.
- **Write `(self.f)(x)`, not `self.f(x)`.** The second is a method call: rustc stops with E0599,
  "no method named `f` found for mutable reference `&mut Memo<F>`", and suggests the parentheses
  (R2).
- **The loop forgets everything about `m`** (R6): `wf()`, the cache length, and that `m.f` is still
  the caller's closure. Without `m.f == old(m).f`, the facts from `get` are about the current `m.f`,
  and the `ensures` about `old(m).f` fails.
- **The loop does not see `requires`.** Restate
  `forall|j: int| 0 <= j < qs.len() ==> qs[j] < old(m).cache.len()` in the invariant, or `get`'s
  `i < cache.len()` fails.
- **An answers invariant is not needed:** with the tie (R7) and `m.wf()`, the clause
  `old(m).f.ensures((qs[k] as u64,), out[k])` comes by itself.
- **Recomputing on a hit fails** the last `ensures` of `get`: a filled slot must return its value.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| put a closure into a struct | `Tab { g, outs: Vec::new() }`; then `t.g == g` and facts about `g` hold of `t.g` | R1 |
| `n` empty slots | `vec![None; n]` | R1 |
| call a stored closure | `let y = (self.g)(x);` needs `self.g.requires((x,))`, gives `self.g.ensures((x,), y)` | R2 |
| what a stored value is | a predicate `forall\|k\| … ==> self.g.ensures((k as u32,), self.outs[k])`, required by the method | R3 |
| store a result and keep the predicate | `self.outs.push(y);` / `self.cache.set(i, Some(y));` after the call; the predicate comes by itself | R4 |
| "on a `Some`, return its payload" | `ensures o matches Some(v) ==> r == v` | R5 |
| a loop that changes a `&mut` parameter | invariant: the restated `requires`, its predicate, its length, and `t.g == old(t).g` | R6 |
| outputs that are stored values | invariant `forall\|j\| 0 <= j < k ==> t.outs[old(t).outs.len() + j] == w[j]` | R7 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
