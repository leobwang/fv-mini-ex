# M210 · Store buffer forwarding: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` and `proof fn` with `requires`/`ensures`, `while` loops with
invariants and `decreases`, `assert`, `proof { }` blocks inside exec code, `Vec` and its view `v@`,
`Seq`, tuples (`e.0`, `e.1`), structs with spec fns, `&mut` parameters with `old`/`final`.
**New here:** induction lemmas over a spec fn that peels off the first entry, `reveal_with_fuel`,
`Seq::take`, a backward scan with an early `return`, a length lemma before `update` facts, a lemma
call about `old(self)` in a `&mut self` fn, `Vec::remove(0)`.

Symbols: a **store buffer** holds the stores a core has issued but not yet written to memory, in
order. **Store-to-load forwarding**: a load from address `a` takes the value of the youngest
buffered store to `a`, so the core sees its own stores before they reach memory. `apply(m, s)` is
memory `m` after the stores of `s` are written oldest first, and `view()` is `apply(mem@, stores@)`,
the memory the core sees. TSO (total store order, the x86 memory model) is about what *other*
cores see; the exercise has one core only. Seq notation: `s.push(x)` (x appended), `s.drop_first()`
(without `s[0]`), `s.take(i)` (the first `i` entries), `m.update(i, v)` (entry `i` replaced by `v`).

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M210` checks that.
To try a step of the exercise, copy `problem.rs`, edit the copy and run `tools/check-file <copy>`.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied, on an induction lemma | one case of the induction is missing a fact: the recursive call (R1), the `=~=` that lines up the sequences (R2), or the second unfolding in the base case (R3) | the missing step of that case |
| postcondition not satisfied, at a `return` inside a loop | the invariant plus the branch condition do not give the ensures there; in `load`, usually the `update` facts at `a` are missing | the length lemma (R6), or the restated `requires` (R5) |
| invariant not satisfied before loop | the invariant is false at the start: `take(len)` is not yet known to be the whole sequence | `assert(s.take(s.len() as int) =~= s);` before the loop (R4) |
| invariant not satisfied at end of loop body | one pass does not keep the invariant: `take(i)` was not split into `take(i - 1)` plus one entry, or the push lemma was not applied | R4's take assert, then the push lemma |
| precondition not satisfied, at `v[i - 1]` or at `set` | the index is not known to be below the length | `i <= v.len()` in the invariant (R5); the `well_formed` fact at index 0 (R8) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| `s =~= t` then `datatype is opaque here` in the tree | a failed equality of two sequences, compared element by element | the `=~=` assert or lemma that gives it |
| note: recommendation not met (pointing at `m.update(s[0].0 as int, …)` or into `seq.rs`) | information printed beside a real error: `update` recommends an index below the length | nothing; fix the real error |

In the trees Verus writes `s.take(i)` as `s.subrange(0, i)`, a parameter `d` as `old(d)`, and
`old(self)`/`final(self)` of a `&mut self` fn as `mut_ref_current(old(self))` and
`mut_ref_future(old(self))`.

---

## Part 1 · `lemma_apply_push`

Statement: `apply(m, s.push(x)) == apply(m, s).update(x.0 as int, x.1)`. A younger store `x`
appended to the buffer changes the result only at its own address. `apply` peels off the oldest
store, `s[0]`, while `push` adds at the other end, so the lemma needs an induction on `s` that
follows `apply`'s own recursion. `lemma_apply_len` above it (given, proved) is the same kind of
induction, without R2 and R3.

### The induction hypothesis

**R1 · a recursive call of the lemma** changes the **context**: it is the induction hypothesis.
Call it on exactly the arguments the spec fn recurses on (in the guide, `c` with `s[0]` cleared and
`s.drop_first()`; in the exercise, `m.update(s[0].0 as int, s[0].1)`, `s.drop_first()` and the
same `x`). `decreases s.len()` makes the call legal. Afterwards the claim is known for the shorter
sequence, and one unfolding of the spec fn finishes the proof. Placeholders: `wipe(c, s)`, a screen
`c: Seq<u8>` with the pixels listed in `s: Seq<u64>` set to 0, oldest first.

| Experiment | Verifier |
|---|---|
| probe `assert(wipe(c.update(s[0] as int, 0u8), s.drop_first()).len() == c.len());` | ✗ unknown |
| off R1 `r1_wipe_len(c.update(s[0] as int, 0u8), s.drop_first());` | ✗ postcondition `wipe(c, s).len() == c.len()` |

### Lining up the two sequences

**R2 · `assert(s.push(x).drop_first() =~= s.drop_first().push(x));`** changes the **context**. On
`s.push(x)`, a spec fn that peels off the first entry recurses on `s.push(x).drop_first()`. The
induction hypothesis talks about `s.drop_first().push(x)`. The two are the same sequence, but inside
a spec fn's argument the verifier sees that only after `=~=` (element by element). Needs
`s.len() > 0`. Placeholders: `last_odd(d, s)`, the last odd entry of `s: Seq<u32>`, or `d` when
there is none (it peels off `s[0]` like `apply`).

| Experiment | Verifier |
|---|---|
| probe `assert(s.push(x)[0] == s[0]);` | ✓ known |
| off R2 `assert(s.push(x).drop_first() =~= s.drop_first().push(x));` | ✗ postcondition `last_odd(d, s.push(x)) == last_odd(if s[0] % 2 == 1` |

Verus prints this clause cut short; the whole clause (r2_push_front's ensures) is
`last_odd(d, s.push(x)) == last_odd(if s[0] % 2 == 1 { s[0] } else { d }, s.drop_first().push(x))`.

### The base case

**R3 · `reveal_with_fuel(f, 2);`** changes the **context**: a recursive spec fn unfolds one level by
default. With `s` empty, `s.push(x)` has one entry, and the claim needs two unfoldings: one for `x`,
one for the empty rest. From this line on `f` unfolds two levels. In the exercise:
`reveal_with_fuel(apply, 2);` in the `s.len() == 0` branch.

| Experiment | Verifier |
|---|---|
| probe `assert(s.push(x).drop_first().len() == 0);` | ✓ known |
| off R3 `reveal_with_fuel(last_odd, 2);` | ✗ postcondition `last_odd(d, s.push(x)) == if x % 2 == 1 { x } else { d }` |

### Worked combination

**W1 · R1 + R2 + R3:** `last_odd(d, s.push(x))` is `x` when `x` is odd, else `last_odd(d, s)`.
Split on `s.len() == 0`: the base case takes fuel (R3); the step takes the recursive call (R1) and
the `=~=` (R2). The exercise's lemma has the same three lines, for `apply`.

| Experiment | Verifier |
|---|---|
| off W1 `reveal_with_fuel(last_odd, 2);` | ✗ postcondition `last_odd(d, s.push(x)) == if x % 2 == 1 { x } else { last_odd(d, s) }` |
| off W1 `w1_last_odd_push(if s[0] % 2 == 1 { s[0] } else { d }, s.drop_first(), x);` | ✗ postcondition `last_odd(d, s.push(x)) == if x % 2 == 1 { x } else { last_odd(d, s) }` |
| off W1 `assert(s.push(x).drop_first() =~= s.drop_first().push(x));` | ✗ postcondition `last_odd(d, s.push(x)) == if x % 2 == 1 { x } else { last_odd(d, s) }` |

## Part 2 · `load`

Statement: `load(a)` (with `a < mem.len()`) returns `r` with two properties. **Forwarding**: either
some `stores[i]` is `(a, r)` and no later store goes to `a`, or no store goes to `a` and `r` is
`mem[a]`. **View**: `r == view()[a]`. The code scans the buffer from the youngest store to the
oldest and returns the first value stored to `a`, else `mem[a]`. The proof has one invariant per
property: no store from `i` on (the scanned, younger part) goes to `a`; and
`view()[a] == apply(mem@, stores@.take(i))[a]`, which ties the view to the part not yet scanned.

### Prefixes

**R4 · `s.take(i)`** is the first `i` entries. Two `=~=` facts change the **context**:
`s.take(i + 1)` is `s.take(i).push(s[i])`, so a push lemma applies to it, and `s.take(s.len())` is
`s`. Both are true, but inside a spec fn's argument they are seen only after `=~=`. `s.take(0)` has
length 0 without help, so `apply(m, s.take(0))` unfolds to `m` by itself. Placeholders: `last_odd`,
`s: Seq<u32>`, `0 <= i < s.len()`.

| Experiment | Verifier |
|---|---|
| probe `assert(s.take(0).len() == 0);` | ✓ known |
| off R4 `assert(s.take(i + 1) =~= s.take(i).push(s[i]));` | ✗ postcondition `last_odd(d, s.take(i + 1)) == last_odd(d, s.take(i).push(s[i]))` · ✘ `last_odd(old(d), old(s).subrange(0, old(i) + 1))` |
| off R4 `assert(s.take(s.len() as int) =~= s);` | ✗ postcondition `last_odd(d, s.take(s.len() as int)) == last_odd(d, s)` · ✘ `last_odd(old(d), old(s).subrange(0, old(s).len())) == last_odd(old(d), old(s))` |

### Scanning from the end

**R5 · `while i > 0 … decreases i`** changes the **goal list** like any loop: the invariant must hold
before the loop, be kept by one pass, and give the ensures afterwards. Start at `i = n` and read
`v[i - 1]`, so `i <= n` (and `n <= v.len()`) keep the read in bounds. The invariant "no entry from
`i` up to `n` matches" describes the scanned, younger part. A `return` in the body ends the loop;
that path proves the ensures directly from the invariant and the branch condition. The function's
`requires` are not known inside the loop (loop isolation): restate what the body needs.
Placeholders: `v: &Vec<u8>`, the scan bound `n <= v.len()`, looking for the last 0.

| Experiment | Verifier |
|---|---|
| off R5 `n <= v.len(),` | ✗ precondition `if v[i - 1] == 0 {` |
| off R5 `forall\|j: int\| i <= j < n ==> v[j] != 0,` | ✗ postcondition `return Some(i - 1);` · ✗ postcondition `r is None ==> forall\|j: int\| 0 <= j < n ==> v[j] != 0` · ✘ `!(old(v).view().index(j) == 0)` |

In the exercise the scanned-part invariant says that no store from `i` on goes to `a`, with
`self.stores[j]` as its trigger. Without it, both returns fail the forwarding clause. That clause has
an `exists`, but it needs no step: its trigger is `self.stores[i]`, and the read `self.stores[i - 1]`
gives the verifier the index.

In the exercise the restated fact is `a < self.mem.len()`: without it the `update` facts at `a`
inside the loop fail (R6), so `return e.1` fails its postcondition.

### Update needs the length

**R6 · a length lemma call** changes the **context**. `t.update(i, v)[i] == v` is known only when
`0 <= i < t.len()` is known; `t.update(i, v)[j] == t[j]` for `j != i` needs no bound. When `t` is a
recursive spec fn's result (`apply(m, take(i - 1))` in the exercise), its length comes only from a
length lemma: `lemma_apply_len(m, t)` there, R1's `r1_wipe_len` here.

| Experiment | Verifier |
|---|---|
| off R6 `r1_wipe_len(c, s);` | ✗ postcondition `wipe(c, s).update(i, 9u8)[i] == 9` · ✘ `wipe(old(c), old(s)).update(old(i), 9).index(old(i)) == 9` |

Only the first clause fails: the second one needs no length.

### Worked combination

**W2 · R4 + R5 + W1:** `last_odd(0, v@)` by scanning from the end. Invariant:
`last_odd(0, v@) == last_odd(0, v@.take(i))`, since the scanned entries (from `i` on) are all even.
Before the loop `take(len)` is `v@` (R4). Each pass splits `take(i)` into `take(i - 1)` plus
`v[i - 1]` (R4) and applies W1 to it, and an odd `v[i - 1]` is returned at once (R5). After the
loop, `take(0)` is empty and `last_odd(0, take(0))` is 0 by itself. The exercise's `load` is this
loop with `apply`, `lemma_apply_push`, R6's length call, and R5's invariant about the scanned part.

| Experiment | Verifier |
|---|---|
| off W2 `assert(v@.take(i as int) =~= v@);` | ✗ invariant on entry `last_odd(0, v@) == last_odd(0, v@.take(i as int))` |
| off W2 `last_odd(0, v@) == last_odd(0, v@.take(i as int)),` | ✗ postcondition `return x;` · ✗ postcondition `r == last_odd(0, v@)` |
| off W2 `assert(v@.take(i as int) =~= v@.take(i - 1).push(x));` | ✗ postcondition `return x;` · ✗ invariant maintained `last_odd(0, v@) == last_odd(0, v@.take(i as int))` |
| off W2 `w1_last_odd_push(0, v@.take(i - 1), x);` | ✗ postcondition `return x;` · ✗ invariant maintained `last_odd(0, v@) == last_odd(0, v@.take(i as int))` |

Without the invariant, both returns fail: `return x;` inside the loop and the `0` after it.

## Part 3 · `store`

Statement: `store(a, v)` appends `(a, v)` and leaves `mem` alone; the view becomes
`view().update(a, v)`, and `well_formed` is kept.

**R7 · a lemma call about `old(self)` in a `&mut self` fn** changes the **context**. The ensures
compare `final(self)` (at the return) with `old(self)` (at the start). After `self.todo.push(p)` the
verifier knows `self.todo@ == old(self).todo@.push(p)` and that the other fields did not change,
but nothing about a spec fn of them. A lemma about the old value, called in a `proof` block, relates
the two. In the exercise one call does it: `lemma_apply_push(self.mem@, old(self).stores@, (a, v))`.
Placeholders: a `Screen` with pixels `px` and a list `todo` of pixels to clear; `shown()` is
`wipe(px@, todo@)`.

| Experiment | Verifier |
|---|---|
| probe `assert(self.todo@ == old(self).todo@.push(p));` | ✓ known |
| off R7 `r1_wipe_len(self.px@, self.todo@);` | ✗ postcondition `final(self).shown().len() == old(self).shown().len()` · ✘ `(mut_ref_future(old(self))).shown().len() == (mut_ref_current(old(self))).shown().len()` |
| off R7 `r1_wipe_len(old(self).px@, old(self).todo@);` | ✗ postcondition `final(self).shown().len() == old(self).shown().len()` |

## Part 4 · `drain_one`

Statement: with at least one store buffered, write the oldest store into `mem` and remove it. `mem`
becomes `old mem.update(s[0].0, s[0].1)` for the old stores `s`, the stores become
`s.drop_first()`, the view does not change, and `well_formed` is kept. There
is no proof to write: `apply` peels off the oldest store, so the old view is by definition
`apply(mem.update(s[0].0, s[0].1), s.drop_first())`, which is the new view.

**R8 · `q.remove(0)`** changes the **context**: it returns `old(q)[0]` and leaves
`q@ == old(q)@.remove(0)`, the rest shifted down by one. `c.set(k, x)` adds the **goal**
`k < c.len()`. A `forall` over `old(q)` in `requires` (the exercise's `well_formed`) gives it at
index 0, because the value returned is `old(q)[0]`. A `u64` known to be below a `usize` length
casts to `usize` exactly. Placeholders: `q: &mut Vec<u64>` (pixels to clear), `c: &mut Vec<u8>`.

| Experiment | Verifier |
|---|---|
| off R8 `forall\|i: int\| 0 <= i < old(q).len() ==> (#[trigger] old(q)[i]) < old(c).len(),` | ✗ precondition `c.set(p as usize, 0);` · ✗ postcondition `final(c)@ == old(c)@.update(old(q)[0] as int, 0u8)` |
| probe `assert(p == old(q)[0]);` | ✓ known |

## Traps

- **`apply` peels off the oldest store, `push` adds the youngest.** The two ends differ, so
  `apply(m, s.push(x))` needs the induction of Part 1; it does not unfold to anything useful by
  itself.
- **The base case needs fuel 2** (R3). Without it the empty case fails, even though the recursive
  case is right; the error is the same "postcondition not satisfied" for both.
- **`update` facts need the length** (R6). `apply(m, t).update(a, v)[a] == v` fails until
  `lemma_apply_len(m, t)` says `apply(m, t)` is as long as `m`, and `a < mem.len()` is known inside
  the loop (restate it: loop isolation, R5).
- **`take(i)` is not `take(i - 1).push(..)` until you say so** (R4), and the loop's start needs
  `take(len) =~= stores@` before the `while`.
- **`load` has two invariants, one per ensures clause.** The view invariant alone leaves the
  forwarding clause unproved at both returns; the scanned-part invariant alone leaves the view clause
  unproved at both.
- **In `store`, call the lemma on `old(self).stores@`**, the buffer before the push (R7).
  `self.stores@` after the push is the pushed sequence, which is the lemma's left side, not its
  argument.
- **`drain_one` is code only.** `pop()` removes the youngest store, not the oldest: the mem and
  stores clauses both fail. Use `remove(0)` (R8).
- **`u64` addresses index a `Vec` through `as usize`.** The cast is exact once the address is known
  to be below the length (`a < self.mem.len()`, or `well_formed` at index 0).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction hypothesis for a front-peeling spec fn | `lemma(m.update(s[0].0 as int, s[0].1), s.drop_first(), x);` under `if s.len() > 0`, with `decreases s.len()` | R1 |
| line up `s.push(x).drop_first()` with the hypothesis | `assert(s.push(x).drop_first() =~= s.drop_first().push(x));` | R2 |
| base case `s` empty: unfold twice | `reveal_with_fuel(apply, 2);` | R3 |
| the invariant holds before the scan | `assert(s.take(s.len() as int) =~= s);` | R4 |
| a backward scan with an early return | `while i > 0 invariant i <= len, <restated requires>, J decreases i { … return …; … i = i - 1; }` | R5 |
| no match in the scanned, younger part | `forall\|j: int\| i <= j < self.stores.len() ==> (#[trigger] self.stores[j]).0 != a` | R5 |
| split the prefix by one entry | `assert(s.take(i as int) =~= s.take(i - 1).push(e));` | R4 |
| apply a push lemma to that prefix | `lemma_apply_push(self.mem@, t, e);` with `t = s.take(i - 1)` | W1 |
| `update` facts at an index of a spec fn's result | `lemma_apply_len(self.mem@, t);` | R6 |
| the view after a push in `&mut self` | `proof { lemma_apply_push(self.mem@, old(self).stores@, (a, v)); }` | R7 |
| take the oldest entry out of a Vec | `let (a, v) = self.stores.remove(0);` | R8 |
| write a word at a `u64` address | `self.mem.set(a as usize, v);` | R8 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
