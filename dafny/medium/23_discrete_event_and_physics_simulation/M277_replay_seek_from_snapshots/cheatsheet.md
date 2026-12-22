# M277 · Replay seek: restore a periodic snapshot and re-simulate: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma or method whose name
starts with **Rn** there (R1 is `R1_unfold`, R2 `R2_more`, W1 `W1_tail`, and so on). Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas and lemma calls, `requires`/`ensures`, `for` loops with
invariants, sequences and slices `s[..k]`, `s[k..]`, maps `m[k]`. **New here:** a recursive function
that takes elements off the front while the proof adds one at the end, an induction whose start
value changes on the way, ghost parameters, a map described by a `forall` over its keys, and a loop
over a slice whose invariant speaks about the whole sequence.

**Symbols.** A **replay** stores the inputs of a run. The simulator is **deterministic**: the same
state and the same input always give the same next state, so the inputs are enough to rebuild every
state. To **seek** is to jump to a frame without playing the run from the start.

| Name | Meaning |
|---|---|
| `State`, `Input` | the state of the simulator and one input; plain `int`s here |
| `step(s, x)` | the next state, from the state `s` and the input `x`; `step` is a parameter that is itself a function, and nothing more is known about it |
| `Sim(step, s, xs)` | the state after the inputs `xs`, in order, starting from `s` |
| `s0`, `log` | the start state and all inputs of the run; ghost in `Seek` |
| frame `f` | the state after the first `f` inputs: `Sim(step, s0, log[..f])`; frame 0 is `s0` |
| `K` | the distance between two snapshots, 4 frames |
| `snaps`, `Recorded(…)` | the saved states; `snaps[f]` is frame `f` for every multiple `f` of `K` up to `\|log\|` |
| `t`, `t / K * K` | the frame to jump to, and `t` rounded down to a multiple of `K` |
| `tail` | the inputs from frame `t / K * K` up to `t`, fewer than `K` of them |

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M277` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | in a lemma: the unfolding assert (R1) or the recursive call (R2). In a method with a loop: an invariant (W3) |
| this invariant could not be proved to be maintained by the loop | the invariant at `i`, then the body, do not give the invariant at `i + 1` | rewrite the longer prefix, then call the lemma (R5, W2) |
| this loop invariant could not be proved on entry | the invariant is not known at `i = 0` | the wrong start value, or a prefix of the wrong length (W3) |
| element might not be in domain | `m[k]` where `k in m` is not known | look up a key that the `forall` covers (R3) |
| out-parameter 's', which is subject to definite-assignment rules, might be uninitialized at this return point | a path reaches the end without assigning the result | assign it (only the stub does this) |
| ghost variables such as s0 are allowed only in specification contexts | code reads a ghost parameter | compute the value from the real parameters (R4) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| lower bound out of range | a slice `s[1..]` where `s` may be empty | the case distinction `if s != []` (W1) |
| Verification of 'Seek' timed out after 30 seconds | the verifier gave up without an answer: the method is **not proved**, exactly as with an error, but no `ensures` is named | here, a wrong or unfinished body, not a slow one: the placeholder `s := 0;` does it (Traps) |

---

## Part 1 · `SimSnoc`

Statement: simulating `xs` and then one more input `x` is one more `step` from where `xs` ended. It
sounds like the definition, but `Sim` is defined at the other end: it takes the **first** input off
and goes on with the rest. A loop that replays inputs adds them at the **end**, so it needs this
lemma for every pass.

### Unfolding at the front

**R1 · `assert (xs + ys)[1..] == xs[1..] + ys;`** changes the **context**. The verifier unfolds
`Level(w, xs + ys)` by itself: the first element is `xs[0]`, and the recursive call is about
`(xs + ys)[1..]` (both probes). But that slice and `xs[1..] + ys` are different texts to it. The
assert makes it compare the two element by element (extensionality), and then it knows they are the
same sequence. Placeholders: `xs ys: seq<int>` with `xs != []`, `w: int`; `Level(w, ds)` applies the
changes `ds` one by one to the start value `w`, `Pour(w, d)` applies one change `d`.

| Experiment | Verifier |
|---|---|
| probe `assert (xs + ys)[0] == xs[0];` | ✓ known |
| probe `assert Level(w, xs + ys) == Level(Pour(w, xs[0]), (xs + ys)[1..]);` | ✓ known |
| off R1 `assert (xs + ys)[1..] == xs[1..] + ys;` | ✗ postcondition `ensures Level(w, xs + ys) == Level(Pour(w, xs[0]), xs[1..] + ys)` |

### Induction with a changing start value

**R2 · a recursive lemma call at a changed start value** changes the **context**: the lemma's
`ensures` for the shorter list becomes known (the induction hypothesis). Which start value? The one
in the unfolded definition. `Level(w, ds)` goes on as `Level(Pour(w, ds[0]), ds[1..])`, so a call at
`w` would add a true fact about the wrong run. This works because the lemma is stated for **every**
start value. The call stands under `if ds != []`, because `ds[0]` and `ds[1..]` need a first
element; with `ds == []` both sides are just the start values, and nothing needs writing. The call
also adds a termination goal, which `decreases |ds|` settles. The attribute `{:induction false}`
turns off Dafny's automatic induction, which would make this call for you. Placeholders: start
values `w <= v`, a list `ds: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert Level(w, ds) == Level(Pour(w, ds[0]), ds[1..]);` | ✓ known |
| probe `assert Level(w, ds) <= Level(v, ds);` | ✗ unknown |
| off R2 `R2_more(Pour(w, ds[0]), Pour(v, ds[0]), ds[1..]);` | ✗ postcondition `ensures Level(w, ds) <= Level(v, ds)` |

### Worked combination

**W1 · R1 + R2:** the changes `ys` after any changes `xs` leave at least what they would leave in a
tank that was empty before them. Induction on `xs`, the list that stands at the front:

- **`xs == []`:** `xs + ys` is `ys` (an extensionality assert again), and R2's lemma compares the
  start values `0` and `w`.
- **`xs != []`:** unfold one element off the front (R1), then call the lemma at the start value after
  that element (R2). `ys` is carried along unchanged.

| Experiment | Verifier |
|---|---|
| off W1 `assert xs + ys == ys;` | ✗ postcondition `ensures Level(0, ys) <= Level(w, xs + ys)` |
| off W1 `R2_more(0, w, ys);` | ✗ postcondition `ensures Level(0, ys) <= Level(w, xs + ys)` |
| off W1 `assert (xs + ys)[1..] == xs[1..] + ys;` | ✗ postcondition `ensures Level(0, ys) <= Level(w, xs + ys)` |
| off W1 `W1_tail(Pour(w, xs[0]), xs[1..], ys);` | ✗ postcondition `ensures Level(0, ys) <= Level(w, xs + ys)` |

The exercise has the same plan with one difference: its case `xs == []` closes with nothing written.

## Part 2 · `Seek`

Statement: return frame `t`. Code cannot start from `s0`, because `s0` and `log` are ghost. It has
the snapshot at frame `t / K * K` and the inputs `tail` from there up to `t`. The work is to say, in
the invariant, which frame of the **whole** run the variable `s` holds.

### Restoring the snapshot

**R3 · a `forall` about the keys of a map** changes the **context**. A lookup `m[k]` has the goal
`k in m`. `Labels(m, n)` supplies it, together with the value, for every key it covers: in range and
divisible by 3. `x / 3 * 3` is `x` rounded down to a multiple of 3. For a constant divisor the
verifier knows its range and its remainder with no step (the first two probes), so the lookup at
`x / 3 * 3` needs nothing written. The lookup at `x` itself is not covered (the last probe). In the
exercise `K` is a constant, so the same holds for `t / K * K`. Placeholders: `m: map<int, int>`,
`0 <= x <= n`.

| Experiment | Verifier |
|---|---|
| probe `assert x - 2 <= x / 3 * 3 <= x;` | ✓ known |
| probe `assert x / 3 * 3 % 3 == 0;` | ✓ known |
| probe `assert x in m;` | ✗ unknown |
| off R3 `requires Labels(m, n)` | ✗ postcondition `ensures x / 3 * 3 in m && m[x / 3 * 3] == 2 * (x / 3 * 3)` · ✗ postcondition `ensures x / 3 * 3 in m && m[x / 3 * 3] == 2 * (x / 3 * 3)` |

The two errors are the two conjuncts: the key, and its value.

### Ghost parameters

**R4 · `ghost book` (a ghost parameter)** changes the **goal list**. Contracts, invariants, asserts
and lemma calls may use it; compiled code may not, so `v := book[from + i];` is rejected before
verification. The value must come from a real parameter, and a `requires` says how the two are
related: `part` is a slice of `book`. From that the verifier knows `part[i] == book[from + i]` with
no step. Placeholders: `book part: seq<int>`, `from i: nat`.

| Experiment | Verifier |
|---|---|
| off R4 `requires part == book[from .. from + \|part\|]` | ✗ postcondition `ensures v == book[from + i]` |

### Growing a prefix by one

**R5 · `assert s[..k + 1] == s[..k] + [s[k]];`** changes the **context**. A fact about a sum
`u + [x]` applies only to a sequence written as such a sum, and `s[..k + 1]` is not. The assert
(extensionality) says it is one. Here the fact is the built-in
`multiset(u + v) == multiset(u) + multiset(v)`; in W2 and in the exercise it is a lemma's `ensures`.
Placeholders: `s: seq<int>`, `k: nat` with `k < |s|`.

| Experiment | Verifier |
|---|---|
| off R5 `assert s[..k + 1] == s[..k] + [s[k]];` | ✗ postcondition `ensures multiset(s[..k + 1]) == multiset(s[..k]) + multiset{s[k]}` |

### Worked combinations

**W2 · R5 + a lemma call:** W1's lemma speaks about `Level(w, xs + ys)`. To use it on a prefix of
`s`, write the prefix as a sum (R5), then call the lemma with exactly the two parts of that sum. One
without the other proves nothing: the call alone gives a fact about `s[..k] + [s[k]]`, and the
assert alone gives no fact about `Level`.

| Experiment | Verifier |
|---|---|
| off W2 `assert s[..k + 1] == s[..k] + [s[k]];` | ✗ postcondition `ensures Level(0, [s[k]]) <= Level(w, s[..k + 1])` |
| off W2 `W1_tail(w, s[..k], [s[k]]);` | ✗ postcondition `ensures Level(0, [s[k]]) <= Level(w, s[..k + 1])` |

**W3 · R4 + a loop over a part:** the ledger `book` is ghost, its entries from `from` up to `to` are
the real parameter `part`, and `low0` is a bound for the entries before `from`. The loop index `i`
counts entries of `part`. The invariant is about `book`, and says how much of `book` is done:
`from + i` entries.

- **At `i == 0`** that is `from` entries, which is what the `requires` about `low0` gives.
- **One pass** adds the entry `book[from + i]`, which the code reads as `part[i]`.
- **At `i == |part|`** it is `to` entries, the goal.

| Experiment | Verifier |
|---|---|
| off W3 `invariant forall j :: 0 <= j < from + i ==> low <= book[j]` | ✗ postcondition `ensures forall j :: 0 <= j < to ==> low <= book[j]` |
| probe `assert part[i] == book[from + i];` | ✓ known |
| probe `assert from + \|part\| == to;` | ✓ known |

The exercise joins the two: a loop like W3's, whose body takes the two steps of W2.

## Traps

- **Calling `SimSnoc` at `s` in its own induction.** The recursive call type-checks and terminates,
  but it is about a run that skipped the first input. The postcondition still fails (R2).
- **Induction from the wrong end.** A recursive call on `xs[..|xs| - 1]` looks natural, because the
  lemma is about the end of the list. It does not help: `Sim` unfolds at the front, and the
  postcondition still fails.
- **`{:induction false}` is part of the frozen spec.** Without it Dafny would make the recursive call
  by itself, and the extensionality assert under `if xs != []` would be enough to prove `SimSnoc`.
- **Counting frames from the snapshot.** The invariant "`s` is `tail[..i]` simulated from the
  snapshot" is true and is maintained, with the same two steps on `tail`. After the loop it does
  not give the postcondition, which counts from `s0`. Tie `s` to the whole run (W3).
- **Forgetting the offset.** With a prefix of length `i` in the invariant, the loop starts at frame 0
  while `s` holds the snapshot. Three errors: the invariant on entry, the invariant maintained, and
  the postcondition.
- **Restoring the wrong key.** `Recorded` covers only multiples of `K`, so `snaps[t]` gives "element
  might not be in domain" (R3). Rounding **up**, to `(t / K + 1) * K`, gives the same error among
  others: that frame may lie past the end of the log.
- **`s := 0;` as a placeholder.** It silences the definite-assignment error of the stub, but instead
  of the postcondition error you wait 30 seconds for a time-out. Nothing is wrong with your machine
  or with `SimSnoc`. Other placeholders (`s := 7;`, or the restored snapshot with no loop) give the
  postcondition error within a second. Start from the snapshot (R3).
- **A ghost variable in a lookup.** `ghost var base := t / K * K;` followed by `snaps[base]` in code
  is rejected: "ghost variables such as base are allowed only in specification contexts". Use a plain
  `var`.
- **`Sim` is ghost too.** `s := Sim(step, snaps[…], tail);` is rejected: "a call to a ghost function
  is allowed only in specification contexts". Writing your own compiled copy of `Sim` does work, but
  you then prove that the copy equals `Sim` and that `Sim` splits over `xs + ys`. That is more work
  than the loop.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| unfold a front-recursive function on a sum | `assert (xs + ys)[1..] == xs[1..] + ys;`, under `if xs != []` | R1, W1 |
| the induction hypothesis when the start value moves | call the lemma at the start value the definition goes on with | R2 |
| `x` rounded down to a multiple of a constant `d` | `x / d * d` | R3 |
| a lookup `m[k]` allowed by a `forall` over keys | use a key the `forall` covers; no step | R3 |
| a value that is ghost | read it from the real parameter that a `requires` ties to it | R4 |
| a prefix as "shorter prefix plus one element" | `assert s[..k + 1] == s[..k] + [s[k]];` | R5 |
| a lemma about `u + [x]` on a prefix | that assert, then the lemma at `s[..k]` and `s[k]` | W2 |
| a loop over a slice, with a goal about the whole | the invariant over the whole, up to offset `+ i` | W3 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
