# E139 · Untouched blocks survive a crash: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, recursive functions, datatypes,
sequences, slices `s[1..]`, `s[..k]` and update `s[i := v]`. **New here:** the crash model this
topic uses (a disk as a sequence of blocks, an operation as a planned sequence of single-block
writes, a crash after any prefix of them), induction on a sequence by a recursive lemma call under
`{:induction false}`, a `decreases` clause for a lemma whose first parameter changes, and a lemma
call on a prefix.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E139` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (the `if` branch, or the end of the lemma) the context does not give the `ensures` | the missing lemma call: the induction call (R1) or the call on the prefix (R3) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure, the parameters in order; here the first parameter (the disk) is a new value, not a smaller one | `decreases` on the parameter that does shrink, after `// END SPEC` (R2) |
| index out of range | `ws[0]` where `ws` may be empty | put the recursive call under `if \|ws\| > 0` (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| Verification out of resource | on a lemma about a recursive function, often Dafny's own induction attempt failing | `{:induction false}`, then read the real error |

---

## Part 1 · `Untouched`

Statement: a **disk** `d: Disk` is a `seq<Blk>` with `Blk = int`: block `a` (for `0 <= a < |d|`)
holds `d[a]`. A **write** `Write(addr, val)` overwrites block `addr` with `val`. An operation is a
planned sequence `ws` of writes, and `InBounds(d, ws)` says every write addresses a block of `d`.
`Apply(d, ws)` performs the writes front to back: no writes leave `d`; otherwise apply `ws[0]`
(`d[ws[0].addr := ws[0].val]`) and continue with `ws[1..]`. It keeps the length (its `ensures`).
`Untouched` says that a block `a` that no write of `ws` addresses keeps its contents. Every crash
problem in this topic uses the same `Write`, `Disk`, `InBounds`, `Apply` and `Crash`.

### Induction on the write plan

**R1 · a recursive lemma call `L(s[1..]);`** changes the **context**: the lemma's own `ensures`
at `s[1..]` becomes known (the induction hypothesis). The call adds goals: its argument is smaller
(R2 is about that) and the lemma's `requires` hold at `s[1..]`. A `requires` of the form "every
element of `s` …" passes to `s[1..]` by itself (first probe). The call sits under
`if |s| > 0`, because `s[1..]` and `s[0]` need a first element; the other path, the empty
sequence, is the base case. `{:induction false}` turns off Dafny's automatic induction, which would
otherwise assume the hypothesis by itself: the exercise's lemma carries it so that the empty body
fails and you write the call. Placeholders: `Total(ns)`, the sum of `ns` peeled from the front
(`ns[0] + Total(ns[1..])`); `requires` every element of `ns` is 0; `ensures Total(ns) == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert forall i: nat :: i < \|ns[1..]\| ==> ns[1..][i] == 0;` | ✓ known |
| probe `assert ns[0] == 0;` | ✓ known |
| probe `assert Total(ns[1..]) == 0;` | ✗ unknown |
| off R1 `R1_zeros(ns[1..]);` | ✗ postcondition `ensures Total(ns) == 0` |

The probes show that the call's precondition and the first element's fact are free; the
hypothesis is not, until the call.

### A termination measure for the plan

**R2 · `decreases s`** (on a function or lemma) changes the **goal list**: every recursive call
must make `s` smaller, in place of Dafny's default measure, the parameters in order compared
lexicographically. `Apply` and the exercise's lemma take the disk FIRST, and the recursive call
passes a new disk (the old one after one write), which is not smaller. So the default measure fails
at the call. `ws[1..]` is shorter than `ws`, so `decreases ws` holds. The line goes after the
contract and before the body; in the exercise that is after `// END SPEC`, which you may edit.
`Apply`'s own definition carries the same clause. Placeholders: `Add(x, ns)`, start from `x: nat`
and add `ns[0], ns[1], …` in order (the running value is the first parameter and it grows);
`ensures Add(x, ns) >= x`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases ns` | ✗ termination `R2_grows(x + ns[0], ns[1..]);` |
| probe `assert Add(x, ns) == Add(x + ns[0], ns[1..]);` | ✓ known |

The probe shows that one unfolding of a front-recursive function is free: `Apply(d, ws)` likewise
unfolds by itself to `Apply` of the disk after `ws[0]`, with `ws[1..]`.

### Worked combination

**W1 · R1 + R2:** a row of lamps `l` (`l[j]` true means lamp `j` is on); `Run(l, ps)` presses the
buttons `ps[0], ps[1], …` in order, and pressing `p` flips lamp `p`. A lamp `j` whose button is
never pressed keeps its state. Split on `|ps| > 0`; in the branch, call the lemma on the row after
the first press and `ps[1..]` (R1). That row is a new row, not a smaller one, so the measure is the
presses (R2).

| Experiment | Verifier |
|---|---|
| off W1 `decreases ps` | ✗ termination `W1_unpressed(l[ps[0] := !l[ps[0]]], ps[1..], j);` |
| probe `assert Run(l, ps) == Run(l[ps[0] := !l[ps[0]]], ps[1..]);` | ✓ known |
| probe `assert l[ps[0] := !l[ps[0]]][j] == l[j];` | ✓ known |
| off W1 `W1_unpressed(l[ps[0] := !l[ps[0]]], ps[1..], j);` | ✗ postcondition `ensures Run(l, ps)[j] == l[j]` |

The exercise has the same shape, with a write `d[ws[0].addr := ws[0].val]` for a press.

## Part 2 · `CrashUntouched`

Statement: the **crash model**. Each write is atomic (no block is ever half written), and writes
reach the disk in program order (as if a barrier followed every write). So a crash after `k`
writes, for any `0 <= k <= |ws|`, leaves exactly `Crash(d, ws, k) = Apply(d, ws[..k])`: the first
`k` writes happened, the rest never did. `CrashUntouched` says that a block no write addresses
survives every crash point unchanged.

### A lemma call on a prefix

**R3 · a lemma call on a prefix `L(s[..k]);`** changes the **context**: the lemma's `ensures` at
`s[..k]` becomes known. Its `requires` at `s[..k]`, when they say "every element …", follow by
themselves from the same fact about all of `s` (first probe). A non-recursive function such as
`TotalUpto`, or the exercise's `Crash`, unfolds by itself (second probe), so the call's `ensures`
is then exactly the goal. Placeholders: `TotalUpto(ns, k) = Total(ns[..k])`, `requires k <= |ns|`
and every element of `ns` is 0; `ensures TotalUpto(ns, k) == 0`.

| Experiment | Verifier |
|---|---|
| probe `assert forall i: nat :: i < \|ns[..k]\| ==> ns[..k][i] == 0;` | ✓ known |
| probe `assert TotalUpto(ns, k) == Total(ns[..k]);` | ✓ known |
| off R3 `R1_zeros(ns[..k]);` | ✗ postcondition `ensures TotalUpto(ns, k) == 0` |

## Traps

- **`{:induction false}` is why the empty body fails.** Without the attribute and with the
  `decreases` clause, Dafny's automatic induction proves `Untouched` with an empty `if` (and
  with no `decreases` it runs out of resource trying). With it, the hypothesis exists only where
  you call the lemma (R1).
- **The default measure starts with the disk.** The recursive call passes a different disk, so
  without `decreases ws` the call fails with "cannot prove termination; try supplying a decreases
  clause". `decreases ws` and `decreases |ws|` both work. Write it after `// END SPEC`, not inside
  the spec region (R2).
- **Guard the call.** Calling `Untouched` on `ws[1..]` outside `if |ws| > 0` gives "index out of
  range" at `ws[0]`. The base case, no writes, needs no step: `Apply(d, [])` is `d`.
- **The crash point matters.** In `CrashUntouched`, calling `Untouched(d, ws, a)` on the whole plan
  is a valid call that gives the wrong fact: it is about the disk after every write, and the goal
  is about the disk after `k` of them. The postcondition still fails. Call it on `ws[..k]` (R3).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows: here, a missing call or a missing measure.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a sequence `s` | `if \|s\| > 0 { L(…, s[1..], …); }` in a lemma `L` | R1 |
| turn off Dafny's own induction | `lemma {:induction false} L(…)` | R1 |
| base case (empty plan) | the `\|s\| == 0` path: no call | R1 |
| a recursive call whose first argument changes | `decreases s` after the contract (after `// END SPEC`) | R2 |
| a fact about a prefix | `L(s[..k]);`: "every element" `requires` pass to the prefix by themselves | R3 |
| unfold `Crash` | nothing: `Crash(d, ws, k)` is `Apply(d, ws[..k])` by itself | R3 |
| frame lemma: an untouched element keeps its value | R1 + R2 together | W1 |
| crash model in this topic | `Apply(d, ws)` front to back; a crash after `k` writes is `Apply(d, ws[..k])` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
