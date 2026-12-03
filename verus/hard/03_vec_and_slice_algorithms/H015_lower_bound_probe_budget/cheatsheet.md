# H015 · Lower-bound search within a probe budget: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there. Toggle its
step, save, and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `while` and `for` loops with invariants
and `decreases`, `u64` and `usize`, `Vec` and its view `v@`, `spec fn`, `proof fn`, `proof { }`
blocks, loop isolation (restate a `requires` in the invariant), `old(v)`/`final(v)` for a `&mut`
parameter, and M043's bisection: the window `[lo, hi)`, its two regions, `decreases hi - lo`, the
midpoint `lo + (hi - lo) / 2`. **New here:** a closed spec fn behind a module, a ghost budget
passed as `Tracked<&mut T>`, a budget invariant, one-level unfolding of a halving recursion, an
induction lemma whose two arguments shrink together, a lemma call before one branch of a loop.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus H015` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| precondition not satisfied, pointing at `old(p).left() > 0` in the oracle | at this probe the budget is not known to be positive | a budget invariant (R3) that covers the window |
| precondition not satisfied, pointing at `i < self.view().len()` in the oracle | the probed index is not known to be inside the array | restate `n == a.view().len()` in the invariant (R1) |
| invariant not satisfied at end of loop body (on the budget invariant) | after one pass, the budget left is not known to cover the new window | a lemma call before the move (W3), or a step that the unfolding covers (W1) |
| postcondition not satisfied (in a `proof fn`) | the lemma's body does not prove its `ensures` | a recursive call (R5), or an assert that unfolds one more level (R4) |
| error[E0616]: field `data` of struct `oracle::SortedArray` is private | code outside the module read a private field | use the module's fns (`a.len()`, `a.probe(..)`) |
| disallowed: constructor for an opaque datatype | code outside the module built a `Probes` (or a `Tokens`) | none: a budget cannot be made, only passed on (R2) |
| reveal/fuel statement is not allowed here because the function … is marked 'closed' | `reveal` on a closed spec fn | work from the module's `ensures` (R1) |
| error[E0507]: cannot move out of `*p` which is behind a mutable reference | `let tracked q = *p;` tried to take the budget out of the `&mut` | pass `Tracked(p)` on instead (R2) |
| error[E0308]: mismatched types (on `probes_needed(hi - lo)`) | `hi - lo` in spec code is an `int`, and `probes_needed` takes a `nat` | `probes_needed((hi - lo) as nat)` |
| possible arithmetic underflow/overflow | `(lo + hi) / 2` may leave `usize` | `lo + (hi - lo) / 2` |
| loop must have a decreases clause | a `while` without `decreases`; Verus stops before verifying | `decreases hi - lo` |
| note: recommendation not met | information beside a real error (an index in spec code not known to be in range), not an extra error | fix the real error |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only |

In the trees Verus writes `old(p)` for `p` at the start of the function and `clip(nat, e)` for
`e as nat`. `mut_ref_current(old(p))` is `old(p)` and `mut_ref_future(…)` is `final(p)`. At a
call, each argument is copied into a temporary written `tmp%`: under a failed probe precondition,
`tmp% < tmp%.view().len() ✔` is `mid < a.view().len()` (the index, then `a`), and
`(mut_ref_current(tmp%)).left() > 0 ✘` is `p.left() > 0` for the budget `p` as it is now.

---

## Part 1 · `lower_bound`

Statement: the module `oracle` hides a `SortedArray a`. `a.view()` is its contents, a `Seq<u64>`;
`a.len()` returns its length; `a.probe(i, Tracked(p))` returns `a.view()[i]` and spends one unit of
the budget `p`, a `Probes` token with `p.left()` units left. `probes_needed(n)` is `0` for `n == 0`
and `1 + probes_needed(n / 2)` otherwise: the number of binary digits of `n` (`probes_needed(5) ==
3`). With `sorted(a.view())` and `p.left() >= probes_needed(a.view().len())`, return `r` with every
entry left of `r` below `key` and every entry from `r` on at least `key`. The milestones are
`lemma_probes_mono` (`probes_needed` never goes down) and `lemma_halve` (a window of size at most
`w / 2` costs at least one probe less than one of size `w`).

### The module wall

**R1 · `pub closed spec fn` inside a `mod`** changes the **context** outside the module: there
`log.readings()` is only a name, its body is unknown, and the field behind it is private. Every fact
about it comes from the `ensures` of the module's fns: `let n = log.size();` gives
`n == log.readings().len()`. A loop forgets that fact (loop isolation), so the invariant restates it.
In the exercise `a.view()` and `p.left()` are closed in the same way. Placeholders: `log: &Log` with
`log.size()` and `log.at(i)`.

| Experiment | Verifier |
|---|---|
| off R1 `n == log.readings().len(),` | ✗ precondition `log.at(i)` |
| probe `let raw = log.entries[i];` | ✗ unknown: rustc stops with error E0616, field entries of struct meter::Log is private |

### Passing the budget on

**R2 · `Tracked(t): Tracked<&mut Tokens>`** is a ghost `&mut` parameter: only the verifier sees it,
and it costs nothing at run time. Passing it on, `spend(Tracked(t))`, adds `spend`'s `requires` on
`old(t)` to the **goal list**, and afterwards `t.count()` is `spend`'s `final(t).count()`. In the
`requires` the parameter is written bare (`t.count() >= 2`, the value on entry); in the `ensures`
`old(t)` and `final(t)`; in the body `t` is the current value and `old(t)` the value at the call.
Code outside `meter` cannot build a `Tokens`, so nothing can refill `t`. Placeholders: the budget
`t: Tokens` with `t.count()`, and `spend`, which uses one token.

| Experiment | Verifier |
|---|---|
| probe `assert(t.count() == old(t).count() - 1);` | ✓ known |
| off R2 `spend(Tracked(t));` | ✗ postcondition `final(t).count() == old(t).count() - 2` |
| probe `proof { let tracked extra = Tokens { n: 5 }; }` | ✗ unknown: Verus stops with "disallowed: constructor for an opaque datatype" |

**R3 · a budget invariant** changes the **goal list**: "the tokens left pay for the work left",
`t.count() >= (passes still to run)`. Each pass spends one token and leaves one pass fewer, so the
invariant is kept, and it gives `spend`'s `t.count() > 0` at every pass. In the exercise the work
left is the window: `probes_needed` of its size. Placeholders: `n: u64` passes, the counter
`i: u64`.

| Experiment | Verifier |
|---|---|
| off R3 `t.count() >= n - i,` | ✗ precondition `spend(Tracked(t));` |

### The halving recursion

**R4 · a recursive spec fn on `nat`** changes the **context** one level at a time: where
`digits(n)` appears and `n > 0` is known, `digits(n) == 1 + digits(n / 10)` is known. The call
`digits(n / 10)` stays folded until a line mentions it, so a second level needs an assert that names
it. In the exercise this is why going left is free: the new window is exactly `w / 2`, and
`probes_needed(w) == 1 + probes_needed(w / 2)` is the first level. Placeholders: `digits(n)`, the
number of decimal digits of `n` (`digits(0) == 0`).

| Experiment | Verifier |
|---|---|
| probe `assert(digits(n) == 1 + digits(n / 10));` | ✓ known |
| off R4 `assert(digits(n / 10) >= 1);` | ✗ postcondition `digits(n) >= 2` |

**R5 · an induction lemma** changes the **context** for every argument: a `proof fn` that calls
itself on a smaller argument (here `n / 10`), with `decreases n`, uses the fact for `n / 10` to prove
it for `n`. The base case `n == 0` unfolds by itself. `lemma_probes_mono(m, w)` has the same shape
with two arguments that shrink together: `m <= w` gives `m / 2 <= w / 2` by itself. Placeholders:
`r5_bound(n)`, which proves `digits(n) <= n`.

| Experiment | Verifier |
|---|---|
| off R5 `r5_bound(n / 10);` | ✗ postcondition `digits(n) <= n` |

### Worked combinations

**W1 · R2 + R3 + R4:** a loop drops one decimal digit of `y` per pass and spends one token, with the
budget invariant `t.count() >= digits(y as nat)`. One pass turns `digits(y)` into `digits(y / 10)`
exactly, which is R4's first level, so nothing else is needed. The probe adds `y = y / 2` after
`y = y / 10`: the new `y` is smaller than `y / 10`, the unfolding no longer covers it, and the
invariant fails. That is the exercise's right window, `hi - mid - 1`, which can be one less than
`w / 2`.

| Experiment | Verifier |
|---|---|
| off W1 `t.count() >= digits(y as nat),` | ✗ precondition `spend(Tracked(t));` |
| probe `y = y / 2;` | ✗ invariant maintained `t.count() >= digits(y as nat),` |

**W2 · R4 on two levels:** `w2_drop_two(n)` proves `digits(n / 100) + 1 <= digits(n)` for `n >= 1`.
The `ensures` unfolds `digits(n)` once; naming `digits(n / 10)` in an assert unfolds it once more,
and the verifier sees `n / 10 / 10 == n / 100` by itself. Its shape is `lemma_halve`'s: "the smaller
argument costs at least one less".

| Experiment | Verifier |
|---|---|
| off W2 `assert(digits(n / 10) >= digits(n / 100));` | ✗ postcondition `digits(n / 100) + 1 <= digits(n)` |

**W3 · W1 + W2:** drop two digits per pass and spend one token. The new `y` is `y / 100`, which the
one-level unfolding does not cover, so the lemma is called in a `proof { }` block before the move.
In the exercise `lemma_halve` is called the same way, before `lo = mid + 1`.

| Experiment | Verifier |
|---|---|
| off W3 `w2_drop_two(y as nat);` | ✗ invariant maintained `t.count() >= digits(y as nat)` |

The exercise combines them: M043's loop with R1's restated length, R3's budget invariant over the
window, R4's free unfolding for the left move, and W3's lemma call for the right move, with the
milestone lemmas proved as R5 and W2 are.

## Traps

- **The budget invariant mentions `p.left()`, not `old(p).left()`.** `old(p)` is the budget at the
  call, which never changes; with it the invariant says nothing about the probes already spent, and
  the probe's "precondition not satisfied" comes back.
- **`probes_needed` takes a `nat`.** `hi - lo` in spec code is an `int`: write
  `probes_needed((hi - lo) as nat)`, or rustc stops with E0308 "mismatched types".
- **With the window invariant, only the move to the right needs a lemma.** The left window,
  `mid - lo`, is exactly `(hi - lo) / 2`. The right one, `hi - mid - 1`, is one less when
  `hi - lo` is even, and the one-level unfolding says nothing about it (W1's probe). A different
  invariant needs no lemma at all: a ghost counter `c` that starts at `n` and is halved at the end
  of each pass (`proof { c = c / 2; }`), with `hi - lo <= c` and `p.left() >= probes_needed(c)`.
  Both new windows are at most `c / 2`, and each pass unfolds `probes_needed(c)` once.
- **The midpoint is `lo + (hi - lo) / 2`.** `(lo + hi) / 2` gives "possible arithmetic
  underflow/overflow". The lower middle, `lo + (hi - lo - 1) / 2`, also fits the budget; then the
  move to the left is the one that needs `lemma_halve`. A probe far from the middle can leave a
  window the budget does not cover: for `w == 5`, probing at `lo` leaves 4, and
  `probes_needed(4) == probes_needed(5) == 3`.
- **`n == a.view().len()` is forgotten inside the loop**, although neither `n` nor `a` changes
  (loop isolation). Without it the probe's index precondition fails.
- **`lemma_probes_mono` recurses on both arguments.** `lemma_probes_mono(m / 2, w / 2)` under
  `m > 0`, with `decreases w`: both `probes_needed` calls unfold one level, and the call relates
  the two inner ones. With an empty body the lemma's postcondition fails.
- **The budget cannot be forged.** `Probes { .. }`, `Tracked::assume_new()`, reading `p.n`,
  `reveal(Probes::left)` and moving out of `*p` are all rejected before verification. A linear scan
  can need `n` probes, and from `n == 3` on `probes_needed(n) < n`, so its probe's precondition
  fails.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the length of a closed array, inside a loop | `let n = a.len();` and `invariant n == a.view().len()` | R1 |
| pass a ghost `&mut` budget on | `a.probe(mid, Tracked(p))` | R2 |
| the budget before and after, in a body | `p.left()` now, `old(p).left()` at the call | R2 |
| the budget pays for the work left | `invariant p.left() >= probes_needed((hi - lo) as nat)` | R3 |
| one level of a recursive spec fn | nothing: `f(n) == 1 + f(n / 2)` is known where `f(n)` appears and `n > 0` | R4 |
| a second level | `assert(f(n / 2) …);` to name the inner call | R4 |
| an induction on a halving recursion | `proof fn l(m: nat, w: nat) requires m <= w … decreases w { if m > 0 { l(m / 2, w / 2); } }` | R5 |
| a lemma before a loop move | `proof { lemma(…); }` before `lo = mid + 1;` | W3 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
