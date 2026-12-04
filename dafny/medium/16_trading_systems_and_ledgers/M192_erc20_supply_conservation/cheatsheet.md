# M192 · ERC-20 supply conservation: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, sequences, `s[1..]` and the
update `s[i := v]`; classes with fields, `modifies this`, `old(field)` and a `ghost predicate
Valid() reads this` class invariant (E065, E067); the induction lemma for one updated entry of
a head-first sum, `Sum(s[i := v]) == Sum(s) - s[i] + v`, with its call on the tail (M043; R1
repeats it on lockers). **New here:** where a lemma call about a field goes (before the
assignment it describes), a lower bound that comes from a `nat`-valued function, maps with tuple
keys, and two single-entry updates in sequence.

**The ledger model** (the conventions of this topic). ERC-20 is Ethereum's standard interface
for a fungible token: every token is interchangeable, and the contract only keeps balances. The
exercise keeps five of its operations and nothing else: no events, and no `uint256` overflow
(`nat` is unbounded). Addresses are indices `0 .. |bal| - 1` into `bal: seq<nat>`, so each method
requires its addresses to be in range. `supply` is the number of tokens in existence, and the
class invariant `Valid()` says the books balance: `supply == Sum(bal)`, where `Sum` is head-first,
`s[0] + Sum(s[1..])`. An allowance `allow[(owner, spender)]` is how many of `owner`'s tokens
`spender` may still move with `TransferFrom`; a key that is absent means 0, which is how
`Allowance` reads it. A method that can fail returns `ok == false` and changes nothing exactly
when a balance or an allowance is too small: a refused request is a no-op, never a precondition.
Conservation is the safety property: `Transfer` and `TransferFrom` keep `supply`, only `Mint`
raises it and only `Burn` lowers it, by exactly `amt`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors a broken alternative causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M192` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a lemma call or `assert` that supplies the missing fact |
| Related location: this proposition could not be proved (at `supply == Sum(bal)` in `Valid`'s body) | the failing `ensures` is `Valid()`: `Sum` of the new `bal` is not known to equal the new `supply` | a `SumUpdate` call before each change to `bal` (R2) |
| value does not satisfy the subset constraints of 'nat' | a value stored into a `nat` (a field, a variable, a `seq<nat>` entry) is not known to be `>= 0`, here `supply - amt` | the fact that gives the bound, here the `SumUpdate` call before the subtraction (R3) |
| element might not be in domain | a map read `m[k]` where `k in m` is not known | read through a guarded function (`Allowance`) (R4) |
| a precondition for this call could not be proved | a lemma call whose `requires` (here `i < \|s\|`) is not known at its arguments | call it on an index that is in range |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `SumUpdate`

Statement: changing entry `i` of `s` to `v` changes the sum by `v - s[i]`:
`Sum(s[i := v]) == Sum(s) - s[i] + v`. Dafny's automatic induction does not prove it (the empty body
fails), so you write the induction yourself.

**R1 · a recursive lemma call** `R1_set(s[1..], i - 1, b);` changes the **context**: the lemma's
own `ensures` for the tail becomes known, which is the induction hypothesis. `Rented` (like `Sum`)
is head-first, so changing entry `i > 0` of `s` is changing entry `i - 1` of the tail `s[1..]`.
Dafny knows `s[i := b][1..] == s[1..][i - 1 := b]` by itself (the probe), so no extensionality
step is needed. At `i == 0` the tail is untouched and Dafny unfolds the function once on each
side by itself, so that case needs no step. The guide lemma carries `{:induction false}`, which
turns off Dafny's own induction: the call is then the only hypothesis, and toggling it shows the
error. In the exercise `Sum` plays `Rented`, and an entry's own value plays `Bit` of it; the
exercise's lemma has no attribute and still needs the call (see Traps). Placeholders:
`s: seq<bool>` (lockers, true = rented), `i: nat` with `i < |s|`, `b: bool`, `Bit(b)` = 1 for
true and 0 for false.

| Experiment | Verifier |
|---|---|
| probe `assert s[i := b][1..] == s[1..][i - 1 := b];` | ✓ known |
| off R1 `R1_set(s[1..], i - 1, b);` | ✗ postcondition `ensures Rented(s[i := b]) == Rented(s) - Bit(s[i]) + Bit(b)` |

## Part 2 · `Mint`

Statement: create `amt` new tokens at address `to`: `bal[to]` and `supply` both grow by `amt`,
the allowances stay, and `Valid()` holds again.

**R2 · a lemma call about a field** changes the **context**: its `ensures` at the value the field
has *at the call*. Call it before the assignment, while `row` still names the old row: it then says
what `Rented` of the updated row is, and `Inv()` for the new fields follows. After `row := …`, `row`
names the new row, and the same call would describe one more change to it. In the exercise the
failing `ensures` is `Valid()`, and the error has a second related location at
`supply == Sum(bal)` in `Valid`'s body. Placeholders: a `LockerBank` with fields `row: seq<bool>`
and `count: nat`, invariant `Inv()` = `count == Rented(row)`, a free locker `i`.

| Experiment | Verifier |
|---|---|
| probe `assert Rented(row[i := true]) == count + 1;` | ✗ unknown |
| off R2 `R1_set(row, i, true);` | ✗ postcondition `ensures Inv() && row == old(row)[i := true]` |

The probe sits before the step: without the lemma, the count of the updated row is unknown, even
though only one locker changes.

## Part 3 · `Burn`

Statement: destroy `amt` tokens at address `from`, if it holds that many: `bal[from]` and
`supply` both drop by `amt`. Otherwise `ok == false` and nothing changes.

**R3 · a lower bound from a `nat`-valued function** changes the **context**. `Rented` returns a
`nat`, so the lemma's equation `Rented(row[i := false]) == count - 1` also says `count - 1 >= 0`.
That is the fact a `nat` subtraction `count := count - 1` needs, and nothing else gives it: one
unfolding of `Rented` does not reach locker `i`. In the exercise the same call gives
`supply >= amt` for `supply := supply - amt`, since `Sum` is a `nat` too; so make the call before
the subtraction. Without it the exercise shows two errors (the guide entry has no subtraction, so
it shows one): "value does not satisfy the subset constraints of 'nat'" at `supply - amt`, and the
postcondition error on `Valid()`. Placeholders: the `LockerBank`, a rented locker `i`.

| Experiment | Verifier |
|---|---|
| probe `assert count >= 1;` | ✗ unknown |
| off R3 `R1_set(row, i, false);` | ✗ postcondition `ensures count >= 1` |

## Part 4 · `Transfer`

Statement: move `amt` tokens from `from` to `to` if `from` holds that many (`Moved(old(bal), bal,
from, to, amt)`); otherwise `ok == false` and nothing changes. `supply` and the allowances never
change. `from == to` is allowed, and then `bal` stays the same.

### Worked combinations

**W1 · R1 + R2, twice:** move a renter from locker `i` to locker `j`. Two single-entry updates,
one after the other, each with its own lemma call just before it, on the row as it is at that
moment: the second call already sees the first update. The count does not change. W1 is a method
outside the class, so it writes the fields of a parameter `b` and says `modifies b`; inside the
class that is `modifies this`. In the exercise each of the two changes to `bal` gets its own
call in the same way.

| Experiment | Verifier |
|---|---|
| off W1 `R1_set(b.row, i, false);` | ✗ postcondition `ensures b.Inv() && b.count == old(b.count)` |
| off W1 `R1_set(b.row, j, true);` | ✗ postcondition `ensures b.Inv() && b.count == old(b.count)` |

**W2 · a value read before an update is stale after it:** move one item from storage bin `i`
to bin `j`, where `i == j` is allowed and then nothing changes. The guide method reads bin `j`'s
count into `dst` up front; its step `dst := r[j];` re-reads it *after* the first update, so the
second write is right for every `i` and `j`. Without the step, `i = j = 0` and `s = [5]` give
`[6]`: the write used the count from before the item left. The probe makes the same mistake in
one expression, `s[i := s[i] - 1][j := s[j] + 1]`, where `s[j]` is read before `s[i]` drops.
Placeholders: `s: seq<int>` (items per bin, before the move), `i j: nat` in range, `r: seq<int>`
(the result: items per bin after the move, built up one update at a time), `dst: int` (bin `j`'s
count).

| Experiment | Verifier |
|---|---|
| off W2 `dst := r[j];` | ✗ postcondition `ensures forall k :: 0 <= k < \|s\| ==> r[k] == s[k] - (if k == i then 1 else 0) + (if k == j then 1 else 0)` |
| probe `r := s[i := s[i] - 1][j := s[j] + 1];` | ✗ postcondition `ensures forall k :: 0 <= k < \|s\| ==> r[k] == s[k] - (if k == i then 1 else 0) + (if k == j then 1 else 0)` |

`Transfer` is W1 on `bal` with W2's order: W2's bin `j` is the address `to`, and the amount it
receives is added to its balance as it stands after `from` has paid, never to a balance read
before that.

## Part 5 · `Approve`

Statement: set the allowance of `spender` over `owner`'s tokens to exactly `amt`, whatever it was;
every other allowance, `bal` and `supply` stay.

**R4 · a map update with a tuple key** `m2 := m2[(lv, bay) := p];` changes the **context**: the
key `(lv, bay)` is present with value `p` (the second probe), and every other key keeps its
membership and value. A *read* `m[k]` is allowed only where `k in m` is known. For a key that may
be absent, read through a guarded function: `Plate`'s `if (lv, bay) in m then … else 0`, as
`Allowance` does in the exercise. The first probe is the bare read `m[(lv, bay)]`: it fails with
"element might not be in domain". The guide's `m2` starts as a copy of `m` and is updated in
place, the way the exercise's map field is. Placeholders: a car park `m: map<(nat, nat), nat>`
from (level, bay) to the plate parked there, `Plate(m, lv, bay)` = the plate, or 0 for an empty
bay, `p` = the plate of the car that parks there now, `was` = the plate read before the update.

| Experiment | Verifier |
|---|---|
| probe `was := m[(lv, bay)];` | ✗ "element might not be in domain" at the read |
| off R4 `m2 := m2[(lv, bay) := p];` | ✗ postcondition `ensures m2 == m[(lv, bay) := p]` |
| probe `assert (lv, bay) in m2 && m2[(lv, bay)] == p;` | ✓ known |

The first probe fails because `(lv, bay) in m` is not known at the read: `m` is a parameter, and
nothing says which bays are taken.

## Part 6 · `TransferFrom`

Statement: `spender` moves `amt` of `owner`'s tokens to `to`. It succeeds exactly when both the
allowance `Allowance(owner, spender)` and `owner`'s balance are at least `amt`; then `bal` is
`Moved` from `owner` to `to`, and the allowance at `(owner, spender)` drops by `amt`. On failure
nothing changes. `supply` never changes.

No new entry: read the allowance through `Allowance` (R4), make `Transfer`'s two updates with
their lemma calls (W1, W2), then update the map at `(owner, spender)` (R4).

## Traps

- **Both updates in one expression break `from == to`.** `bal := bal[from := bal[from] - amt][to
  := bal[to] + amt];` reads `bal[to]` from before the first update. With `from = to = 0`,
  `bal = [5]`, `amt = 3` it gives `[8]`. The error is the postcondition on `Valid()`; W2 shows the
  same mistake on bins.
- **A lemma call describes the value at the call.** A `SumUpdate` call written *after* the `bal`
  assignment it is meant to describe is about one more change to the new `bal`, and `Valid()`
  fails as if the call were missing (R2).
- **`supply - amt` is a `nat` subtraction.** Nothing but `SumUpdate`'s equation says `supply >= amt`,
  so call it before `supply := supply - amt` (R3). Without it: "value does not satisfy the subset
  constraints of 'nat'".
- **`allow[(owner, spender)]` may be absent.** A direct read gives "element might not be in
  domain" (R4's first probe). Read through `Allowance`, which returns 0 for an absent key.
- **`<=` in a guard refuses an exact amount.** `if bal[from] <= amt { return false; }` refuses to
  move or burn a whole balance (`bal[from] = amt = 5`), and the postcondition on
  `ok <==> amt <= old(bal[from])` fails at that `return false`.
- **A failed `ensures` is assumed for the ones after it, so a later one can be hidden.** Dafny
  reports every `ensures` it cannot prove on a return path, but when it checks one it assumes the
  earlier ones. In the one-expression `Transfer` only `Valid()` is reported: with `Valid()`
  assumed, the two `SumUpdate` equations force `amt == 0` when `from == to`, and then `Moved`
  holds. Take `ensures Valid()` out of a copy and the same body fails on `Moved`. Fixing one error
  can reveal the next.
- **No `{:induction false}` on `SumUpdate`.** Dafny's automatic induction does not prove it (the
  empty body fails), so the spec carries no attribute. The guide's R1 lemma carries one so that its
  recursive call is a necessary step.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a head-first sum | `if \|s\| == 0 then 0 else s[0] + Sum(s[1..])` | R1 |
| induction for one changed entry `i` | `if i > 0 { R1_set(s[1..], i - 1, b); }`; `i == 0` needs no step | R1 |
| the tail of an updated sequence | `s[i := v][1..] == s[1..][i - 1 := v]` for `i > 0`, known with no step | R1 |
| keep an invariant across a field update | the lemma call on the field just before the assignment (`R1_set(row, i, true);`) | R2 |
| a `nat` subtraction `x - a` on a sum | the lemma whose equation shows `x - a >= 0`, called before it | R3 |
| read a map with a default | `if k in m then m[k] else 0` (here `Allowance`) | R4 |
| write one map entry | `m2 := m2[(lv, bay) := p];` | R4 |
| move one item from bin `i` to bin `j` (also `i == j`) | `r := s[i := s[i] - 1]; dst := r[j]; r := r[j := dst + 1];` | W2 |
| a value that an update may change | read it after the update, never into a variable before it | W2 |
| a refused request | `if <too small> { return false; }` first; the state is untouched there | |
| try a checkpoint | edit a copy, then `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
