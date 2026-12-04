# H051 · UTF-8 validation by automaton: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or method **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, methods, `requires`/`ensures`, `while` loops with
invariants, arrays, sequences and slices, datatypes and `match`. From M086: the byte newtype, the
frozen RFC 3629 decoder `DecodeOne` and its `Option<(int, nat)>` result (`.value.1` is the number
of bytes read). From M080: `{:induction false}` and an induction hypothesis written as a call on
`s[1..]`. **New here:** how far the verifier unfolds a recursive function by itself, and how to
push it further; an absorbing state and the induction it needs; an induction hypothesis on a slice
of variable length (strong induction); a loop invariant about the part not yet read; and frozen
code with an open line for invariants.

**Words.** An **automaton** (a deterministic finite automaton, DFA) is a finite set of states
with a step function: `Step(st, x)` is the state after reading byte `x` in state `st`. **Running**
it over `b` means stepping once per byte from the front; `Run(st, b)` is the last state. A state is
**absorbing** when no input leaves it (`Reject` here). **Strong induction** on a sequence proves
the statement for `b` from the statement for any shorter sequence, not only for `b[1..]`. A
**suffix** of `b` is a slice `b[k..]`; a **prefix** is `b[..k]`. The **unfolding horizon** is how
many calls deep the verifier expands a recursive function from a term it has seen (about two).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors a broken alternative gives |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H051` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of that path the verifier does not know the `ensures`. For an `ensures A ==> B` it does not say which case of `A` failed | the step that brings the missing fact: an intermediate term (R1), a lemma call on a tail (R2), the induction hypothesis (R3) |
| assertion might not hold | the asserted fact is not known there; for a recursive function, often a term beyond the unfolding horizon | assert a term in between first (R1) |
| cannot prove termination; try supplying a decreases clause | the recursive call's argument is not known to be smaller: for a sequence, not a slice that drops at least one element | guard the call so the slice start is at least 1 (R3) |
| destructor 'value' can only be applied to datatype values constructed by 'Some' | `.value` is read where `Some?` is not known | put the call under `if F(b).Some? { … }` |
| a precondition for this call could not be proved | the callee's `requires` (here `\|b\| > 0`) is not known at the call | call it under the matching `if` |
| this invariant could not be proved to be maintained by the loop | one pass of the body does not keep the invariant; for a front-recursive function, often an invariant about the prefix `a[..i]` | state it about what is left, `a[i..]` (R4) |
| lower bound out of range | a slice `a[i..]` where `0 <= i <= a.Length` is not known | a bound invariant (R4) |
| a call to a ghost function is allowed only in specification contexts | code calls `Run` or `DecodeAll`; they are ghost | use them in invariants and lemmas only |

---

## Part 1 · `DfaAgrees` (with the milestones `RunReject` and `OneChar`)

Statement: running the automaton from `Accept` over `b` ends in `Accept` exactly when `DecodeAll(b)`
is `Some`, that is, when `b` is valid UTF-8. The lemma carries `{:induction false}`: the induction
hypothesis is a call you write. The proof reads `b` one character at a time: `OneChar` says that the
automaton, started in `Accept`, reads one character exactly as `DecodeOne` does, and `RunReject`
says that `Reject` absorbs.

### How deep the verifier looks

**R1 · `assert` of an intermediate term** changes the **context**. On a symbolic sequence the
verifier unfolds `Go(g, s)` about two calls deep from each `Go` term that appears in the proof:
`Go(Shut, s)` is known to equal `Go(Push(Shut, s[0]), s[1..])` and the next one, but not the run
after three elements. Asserting the run after two elements adds a new term, and the verifier
unfolds two more calls from it. Placeholders: `s: seq<int>` with `|s| >= 4`; the gate `Go`, `Push`.

| Experiment | Verifier |
|---|---|
| probe `assert Go(Shut, s) == Go(Push(Push(Push(Shut, s[0]), s[1]), s[2]), s[3..]);` | ✗ unknown |
| off R1 `assert Go(Shut, s) == Go(Push(Push(Shut, s[0]), s[1]), s[2..]);` | ✗ postcondition `ensures Go(Shut, s) == Go(Push(Push(Push(Push(Shut, s[0]), s[1]), s[2]), s[3]), s[4..])` |

The probe sits before the step, so it shows the horizon from `Go(Shut, s)` alone: three calls is
already too far. A 4-byte character is past the horizon of a run term on its own.

### A state no input leaves

**R2 · `{:induction false}` and the call `L(s[1..]);`** change the **context**. The call adds the
lemma's own `ensures` at the shorter tail, the induction hypothesis. That `Jam` stays `Jam` over
any sequence is such an induction: unfolding alone covers only the first two elements. Without
`{:induction false}` Dafny would make the call by itself and the step would teach nothing.
Placeholders: `s: seq<int>`, the state `Jam`.

| Experiment | Verifier |
|---|---|
| off R2 `R2_jam(s[1..]);` | ✗ postcondition `ensures Go(Jam, s) == Jam` |

`RunReject` is this lemma for `Reject`.

### Induction on a jump of variable length

**R3 · a recursive call on `s[k..]`** changes the **context**: the lemma's `ensures` at `s[k..]`,
for a `k` that is not a constant. Dafny accepts the call with no `decreases` clause when it knows
`k >= 1`: the slice drops at least one element, so it is smaller. Separately, the slice itself is
well-formed only when `0 <= k <= |s|` is known. Here `k = s[0]`, and the guard supplies both. Placeholders: `s: seq<int>`; `Hops(s)`, the number of hops in `s` read as
a list of jumps.

| Experiment | Verifier |
|---|---|
| probe `R3_hops(s);` | ✗ termination `R3_hops(s);` |
| probe `if \|s\| > 0 && 0 <= s[0] <= \|s\| { R3_hops(s[s[0]..]); }` | ✗ termination `if \|s\| > 0 && 0 <= s[0] <= \|s\| { R3_hops(s[s[0]..]); }` |
| off R3 `R3_hops(s[s[0]..]);` | ✗ postcondition `ensures Hops(s) <= \|s\|` · ✗ postcondition `if \|s\| > 0 && 1 <= s[0] <= \|s\| {` |

The second probe allows `k == 0`, a "slice" equal to `s`: the message is the same. In `DfaAgrees`,
`k` is `DecodeOne(b).value.1`, the bytes of one character, and `DecodeOne`'s `ensures` gives
`1 <= k <= |b|` wherever `DecodeOne(b).Some?` is known.

### Worked combination

**W1 · R1 + R2:** the gate jams on its fourth element, so it ends in `Jam` whatever follows. The
verifier must see four calls deep (R1's intermediate term) and then follow `Jam` over the rest
(R2's lemma, called on the tail right after the jam, `s[4..]`). Placeholders: `s` with
`s[0..4] = 1, 0, 1, 5`.

| Experiment | Verifier |
|---|---|
| off W1 `assert Go(Shut, s) == Go(Push(Push(Shut, s[0]), s[1]), s[2..]);` | ✗ postcondition `ensures Go(Shut, s) == Jam` |
| off W1 `R2_jam(s[4..]);` | ✗ postcondition `ensures Go(Shut, s) == Jam` |

The call need not be on the exact tail where the jam starts. The lemma's fact
`Go(Jam, s[k..]) == Jam` is a `Go` term like any other, and `Push(Jam, x)` is `Jam`, so it unfolds
to the tails up to about two elements on. Measured by editing W1's second step: `R2_jam(s[2..]);`
or `R2_jam(s[3..]);` in its place also verifies; `R2_jam(s[1..]);` does not (the same
postcondition error: `s[4..]` is three elements on).

When the bad element can sit at any of several places, the run enters the stuck state on one
of several tails. Count which tails those are, and how far one call's fact reaches, before you
place the call.

---

## Part 2 · `Validate`

Statement: `ok` is true exactly when `a[..]` is valid UTF-8. The code is frozen: one pass that steps
the automaton, then the call `DfaAgrees(a[..])` and `ok := st == Accept`. You write only the loop
invariants, on the open line between the `while` header and the body.

### An invariant about what is left

**R4 · a suffix-form invariant** changes the **goal list** (as every invariant does: true on entry,
kept by one pass, used after the loop). `Total` recurses from the front, like `Run`. One pass moves
`a[i]` from the part not yet read into `acc`, and that is exactly one unfolding of `Total(a[i..])`:
"what I have, plus what is left, is the whole". The prefix form `acc == Total(a[..i])` would need
`Total(a[..i + 1])` split at its last element, which a front recursion does not give. Placeholders:
`a: array<int>`, the running sum `acc`, the ghost `Total`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant acc + Total(a[i..]) == Total(a[..])` | ✗ postcondition `ensures acc == Total(a[..])` |
| probe `invariant acc == Total(a[..i])` | ✗ invariant maintained `invariant acc == Total(a[..i])` |
| probe `assert a[i..][1..] == a[i + 1..];` | ✓ known |
| probe `assert Total(a[i..]) == 0;` | ✓ known |

The last two probes are why R4 needs no further step: the tail of `a[i..]` is `a[i + 1..]` with no
help, and after the loop (`i == a.Length`) the part left is empty. The bound invariant
`0 <= i <= a.Length` keeps `a[i..]` well-formed; without it the error is "lower bound out of
range".

---

## Traps

- **`{:induction false}` on `DfaAgrees`.** Without it, Dafny's automatic induction supplies the
  hypothesis on `b[n..]` by itself, and `if |b| > 0 { OneChar(b); }` is a whole proof. A lemma
  you add with `DfaAgrees`'s statement and no attribute verifies the same way under `./check`.
  That is why the GOAL's review rules ask for `{:induction false}` on every lemma you add and
  forbid any other `{:induction …}` attribute. `RunReject` without the attribute verifies with an
  empty body, for the same reason.
- **The unfolding horizon is about two calls.** A 3- or 4-byte character is past it. The fix is a
  term in between (R1), not a longer `assert` of the end result: that assert fails for the same
  reason.
- **`Reject` hides the rest of the run.** After a bad byte the run goes on over the rest of `b`,
  and only `RunReject` says where it ends. A call on a tail too early does not reach a run that
  jams late (W1's last measurement). Guarded calls on every tail that exists are a safe default,
  and fewer calls work when their facts reach the other tails.
- **Guard every call.** `OneChar(b)` needs `|b| > 0`; the recursive call reads
  `DecodeOne(b).value.1`, which needs `DecodeOne(b).Some?`. The first gives "a precondition for this
  call could not be proved", the second "destructor 'value' can only be applied to datatype values
  constructed by 'Some'".
- **An `ensures A ==> B` that fails does not say which case failed.** `OneChar`'s two ensures are
  separate clauses, so each failing one is reported on its own; inside one clause, find the bad
  case with a probe under an `if` on the bytes.
- **The prefix-form invariant fails.** `st == Run(Accept, a[..i])` is true but not maintained,
  because `Run` does not peel off its last byte. Describe the part not yet read (R4).
- **The open line takes invariants only.** Statements written there would end the `while` header
  early and change what the frozen code means. `Run` and `DecodeAll` are ghost, so the shortcut
  `st := Run(Accept, a[..]);` is rejected ("a call to a ghost function is allowed only in
  specification contexts"). A compiled helper that decodes the array instead is not rejected by
  `./check`, but it skips R4: the GOAL's review rules forbid any statement on that line.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| see a front-recursive run four steps deep | assert the run after two steps: `assert F(g, s) == F(P(P(g, s[0]), s[1]), s[2..]);` (`F` runs the step `P` from the front; needs `\|s\| >= 2`) | R1 |
| an absorbing state stays put | `lemma {:induction false} L(s) ensures F(Dead, s) == Dead { if \|s\| > 0 { L(s[1..]); } }` | R2 |
| follow a run past the state it is stuck in | `L(s[k..]);` on the tail right after the bad element, or on a tail up to about two elements before it | W1 |
| an induction hypothesis on a variable-length tail | `L(s[k..]);` where `k >= 1` (termination) and `k <= \|s\|` (slice) are known; no `decreases` needed | R3 |
| use `.value` of an `Option` result | under `if F(b).Some? { … F(b).value.1 … }` | *Reading the verifier output* |
| a loop over a front-recursive spec | `invariant 0 <= i <= a.Length` and `invariant <done so far> ⊕ F(a[i..]) == F(a[..])` | R4 |
| make the recursive call required | `lemma {:induction false} L(…)` | R2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;`; on a scratch copy outside a problem folder: `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <file>` | |
