# M200 · CLOCK eviction: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method or lemma whose name
starts with **Rn** there (W1 is `W1_first_zero`, W2 is `W2_bump_all`). Toggle its step and watch
the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` and `for` loops with
invariants, arrays, `if`, a `forall` quantifier in a spec; `modifies` and `old` (E011), the
`forall` statement (E024), a ghost parameter (E047), Euclidean `%` (E020), loops that fill an
array (M020). **New here:** `old(a[j])` and the frame invariant a loop that writes an array
needs; an index that wraps round a circle; a ghost out-parameter fed by a compiled counter; a
`forall` statement whose body names a witness term.

**Symbols.** Physical memory holds pages in **page frames** (page-sized slots); when it is full
and a new page arrives, the operating system picks one frame as the **victim** and evicts its
page. **CLOCK** (also "second chance") approximates least-recently-used eviction cheaply. The
`FRAMES = 8` frames sit in a circle. Each frame `f` has a **reference bit** `ref[f]`. It models
the x86 page-table entry's **Accessed bit**: the MMU (the address-translation hardware) sets it
on every access to the page, and only software (here `Evict`) clears it. The **hand** points at
one frame. To evict, the hand sweeps clockwise: a frame whose bit is set has been used
since the last sweep, so it gets a second chance (its bit is cleared and the sweep moves on); the
first frame with a clear bit is the victim. If every bit is set, one full turn clears them all and
the sweep stops back at the hand.

| Name | Meaning |
|---|---|
| `Fwd(h, e)` | the frame `e` steps clockwise from frame `h`; for `0 <= h < FRAMES` and `0 <= e <= FRAMES` it equals `(h + e) % FRAMES`. It is written as a case split, like the guide's `Seat` |
| offset `e` | how many steps from the hand: offset `e` is frame `Fwd(hand, e)` |
| `d` (ghost) | how far the sweep went: the victim is `Fwd(hand, d)`; `d == FRAMES` means every bit was set |
| `old(ref[f])` | the bit of frame `f` when `Evict` was called |

The ensures say: the offsets before `d` had their bit set and have it clear now; the offsets from
`d` on keep their bit; if `d < FRAMES` the victim's bit was clear on entry; and if `d == FRAMES`
every bit is clear now. Together they pin down `d`, the victim and the new bits. The problem
has no timing (no cycle counts): only the order of the sweep matters.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. The clause can be the line of a
related location, such as the `ensures` a postcondition error names. Every row is a result the
verifier really gives on `guide.dfy`; `tools/guide_sync.py dafny M200` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant or `assert` that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant again | a missing invariant (often the frame line, R1), or a fixed body |
| index out of range | `a[i]` with `i` not known to be in `0 .. a.Length - 1` | an invariant that places `i` (R2) and bounds the counter |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` | a witness `assert` in the body (R4) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| out-parameter 'd', which is subject to definite-assignment rules, might be uninitialized at this return point | a path ends without assigning `d` (ghost out-parameters too) | assign it on every path, here `d := k;` after the loop |
| assignment to array element (or: to non-ghost variable) is not allowed in this context, because the statement is in a ghost context | the loop guard (or an `if`) reads a ghost variable, so everything inside it is ghost and may not change compiled state | drive the loop with a compiled counter and copy it into the ghost one afterwards (R3) |

---

## Part 1 · `Evict`

Statement: sweep from the hand, clearing set bits, up to the first clear bit or one full turn;
return the victim, and as a ghost the distance `d`. The loop is a search like W1 that also writes
the array like W2, and the last `ensures` needs W2's `forall` statement after the loop.

### The frame invariant

**R1 · `old(a[j])` and a frame invariant** change the **context** at the loop head. `old(a[j])` is
`a[j]` when the method started; it may appear in `ensures`, invariants and asserts. A loop that
writes `a` makes the verifier forget **every** cell of `a` at the loop head, including the cells
the loop has not written yet. The invariant "the cells not written yet still hold their old value"
gives them back. Before the loop nothing has changed (the probe). Placeholders: `a: array<int>`,
the count `m` of cells zeroed.

| Experiment | Verifier |
|---|---|
| probe `assert forall j :: 0 <= j < a.Length ==> a[j] == old(a[j]);` | ✓ known |
| off R1 `invariant forall j :: i <= j < a.Length ==> a[j] == old(a[j])` | ✗ postcondition `ensures forall j :: m <= j < a.Length ==> a[j] == old(a[j])` |

In the exercise the frame line also feeds the swept-part invariant: to say "the bit just cleared
was set on entry", the loop needs the old value at the current offset, which only the frame line
gives.

### Going round the circle

**R2 · an index that wraps, `i := (i + 1) % SEATS`, with `invariant i == Seat(s, k)`** changes the
**context**: the invariant ties the index `i` to the number of steps `k` from the start `s`.
Without it the verifier knows nothing about `i` inside the loop or after it. With a literal
modulus the verifier sees by itself that one more step from `Seat(s, k)` is `Seat(s, k + 1)`, and
that the case split `Seat` agrees with `%` in range. It also knows, with nothing written, that
two different offsets below `SEATS` are two different seats: that is why writing the cell at
offset `k` keeps every fact about the other offsets, and why the frame invariant (R1) can be
stated by offset. A full turn comes back to the start (the first probe). Placeholders: the
guide's `SEATS = 5` seats, `Seat(s, e)` the seat `e` places on from `s`, start `s`, steps
`n <= SEATS`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant i == Seat(s, k)` | ✗ postcondition `ensures i == Seat(s, n)` |
| probe `assert Seat(s, SEATS) == s;` | ✓ known |
| probe `assert 0 <= i < SEATS;` | ✓ known |
| probe `assert Seat(s, k) == (s + k) % SEATS;` | ✓ known |

### The ghost distance

**R3 · a ghost out-parameter, `returns (r: int, ghost c: int)`,** changes the **goal list**: the
`ensures` may mention `c`, so its final value is a goal, and like every out-parameter it must be
assigned on every path (the guide assigns it first thing, so the step's error is only the
postcondition). Code cannot read `c`, so it cannot be the loop's counter: keep a compiled `k` and
copy it into `c` after the loop. Placeholders: `n: nat`, the result `r = 2 * n`.

| Experiment | Verifier |
|---|---|
| off R3 `c := k;` | ✗ postcondition `ensures c == n && r == 2 * n` |

### From offsets to every frame

**R4 · `forall j | R(j) ensures P(j) { assert … ; }`** changes the **context**: after it,
`forall j :: R(j) ==> P(j)` is known. Here the known fact is indexed by offset (`b[Seat(s, e)]`)
and the goal by seat (`b[j]`). The verifier uses a `forall` fact only at terms already in the
proof that match it (here `Seat(s, …)`), and it never solves for the offset of `j`. The `assert`
inside names that offset, `(j - s) % SEATS`, as a term, so the fact fires there. Dafny's `%` is
Euclidean (E020; the `x % m` row of [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md)):
for `m > 0` the result is in `0 .. m - 1` even when `x` is negative, so `(j - s) % SEATS` is an
offset in range even for `j < s` (in C, Java or Rust it would be negative). Placeholders:
`b: seq<int>` of length `SEATS`, start `s`.

| Experiment | Verifier |
|---|---|
| probe `assert b[Seat(s, 2)] == 0;` | ✓ known |
| probe `assert b[2] == 0;` | ✗ unknown |
| off R4 `assert j == Seat(s, (j - s) % SEATS);` | ✗ forall postcondition `ensures b[j] == 0` |

The two probes show the gap: offset 2 is known, seat 2 is not, until a term `Seat(s, …)` that
equals 2 is in the proof.

### Worked combinations

**W1 · R2 + R3:** find the first seat from `s`, going round, that holds 0. The `while` guard reads
the array and stops early; the ghost `dist` is copied from the compiled `k` at the end. After the
loop the negated guard says either `k == SEATS` or the seat reached holds 0 (the probe).

| Experiment | Verifier |
|---|---|
| off W1 `invariant 0 <= k <= SEATS && seat == Seat(s, k)` | ✗ postcondition `ensures 0 <= dist <= SEATS && seat == Seat(s, dist)` · ✗ postcondition `ensures 0 <= dist <= SEATS && seat == Seat(s, dist)` · ✗ index `while k < SEATS && a[seat] != 0` · ✗ invariant maintained `invariant forall e :: 0 <= e < k ==> a[Seat(s, e)] != 0` · ✗ index `invariant forall e :: 0 <= e < k ==> a[Seat(s, e)] != 0` |
| off W1 `invariant forall e :: 0 <= e < k ==> a[Seat(s, e)] != 0` | ✗ postcondition `ensures forall e :: 0 <= e < dist ==> a[Seat(s, e)] != 0` |
| probe `assert k < SEATS ==> a[seat] == 0;` | ✓ known |

**W2 · R1 + R2 + R4:** add 1 at every seat, going once round from seat `s`. Three invariants:
where the walk is (R2), the offsets done, and the offsets not reached with `old` (R1). After the
loop the facts are by offset and the `ensures` is by seat: a `forall` statement with R4's witness.

| Experiment | Verifier |
|---|---|
| off W2 `invariant i == Seat(s, k)` | ✗ invariant maintained `invariant forall e :: 0 <= e < k ==> a[Seat(s, e)] == old(a[Seat(s, e)]) + 1` · ✗ invariant maintained `invariant forall e :: k <= e < SEATS ==> a[Seat(s, e)] == old(a[Seat(s, e)])` · ✗ index `a[i] := a[i] + 1;` |
| off W2 `invariant forall e :: 0 <= e < k ==> a[Seat(s, e)] == old(a[Seat(s, e)]) + 1` | ✗ forall postcondition `ensures a[j] == old(a[j]) + 1` |
| off W2 `invariant forall e :: k <= e < SEATS ==> a[Seat(s, e)] == old(a[Seat(s, e)])` | ✗ invariant maintained `invariant forall e :: 0 <= e < k ==> a[Seat(s, e)] == old(a[Seat(s, e)]) + 1` |
| off W2 `assert j == Seat(s, (j - s) % SEATS);` | ✗ forall postcondition `ensures a[j] == old(a[j]) + 1` |

Without the frame line, the error is on the *other* invariant: the body reads `a[i]`, and only the
frame line says it still holds its old value.

The exercise is W1's loop with W2's writes and W2's `forall` statement.

## Traps

- **`d` is ghost.** A guard `while d < FRAMES && …` makes the whole loop a ghost context, and Dafny
  rejects it before verification: "assignment to array element is not allowed in this context,
  because the statement is in a ghost context" at `ref[i] := false`, and "assignment to non-ghost
  variable is not allowed in this context, because the statement is in a ghost context" at the
  assignments to `i` and `k`. Count with a compiled `k` and write `d := k;` after the loop.
- **Every out-parameter must be assigned, ghost ones too.** Without `d := k;` the solution gives
  five errors: four postconditions and "out-parameter 'd', which is subject to definite-assignment
  rules, might be uninitialized at this return point".
- **The loop writes `ref`, so it forgets every cell** (R1). Without the frame line the error is the
  postcondition about offsets `d .. FRAMES - 1` *and* "not maintained" on the swept-part line,
  which needs the old bit at the current offset.
- **A failed `ensures` is assumed afterwards.** Without the frame line, the clause
  `d < FRAMES ==> !old(ref[victim])` is not reported, though it fails too: fix the first error and
  run again.
- **Wrap the index.** `i := i + 1;` gives "this invariant could not be proved to be maintained by
  the loop" at `i == Fwd(hand, k)`. `(i + 1) % FRAMES`, `if i + 1 == FRAMES then 0 else i + 1` and
  `Fwd(hand, k + 1)` all verify.
- **The witness must be an offset in `0 .. FRAMES - 1`.** `Fwd` is a case split meant for
  `0 <= e <= FRAMES`, so `j - hand` (negative when `j < hand`) fails with "possible violation of
  postcondition of forall statement". `(j - hand) % FRAMES` and
  `if j >= hand then j - hand else j - hand + FRAMES` both work. The first works because Dafny's
  `%` is Euclidean (E020): `-3 % 8 == 5`, not `-3` as in C, Java or Rust.
- **The counter's bound is an invariant.** Without `0 <= k <= FRAMES`, `Fwd(hand, e)` for `e < k`
  is not known to be a frame: two "index out of range" errors on the swept-part line, plus the
  postcondition `d <= FRAMES`.
- **No `decreases` needed.** Dafny guesses `FRAMES - k` from the guard `k < FRAMES && …`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact (often a frame line or
  a witness term), not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the value of a cell on entry | `old(a[j])` (in `ensures`, invariants, asserts) | R1 |
| cells a loop has not written keep their value | `invariant forall e :: k <= e < N ==> a[F(e)] == old(a[F(e)])` | R1 |
| an index going round a circle | `i := (i + 1) % N;` with `invariant i == F(s, k)` | R2 |
| different offsets are different cells | nothing: known for offsets below the literal `N` | R2 |
| a ghost result from a loop | compiled counter `k` in the guard; `d := k;` after the loop | R3 |
| a fact by offset to a fact by index | `forall j \| 0 <= j < N ensures P(j) { assert j == F(s, (j - s) % N); }` | R4 |
| an offset back from an index | `(j - s) % N`: Euclidean, in `0 .. N - 1` even for `j < s` (E020) | R4 |
| a search that stops early | `while k < N && test(i)`; after it, `k < N ==> !test(i)` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
