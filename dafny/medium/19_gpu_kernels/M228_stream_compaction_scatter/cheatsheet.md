# M228 · Scan-based stream compaction scatters without races: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, sequences and slices `s[..k]`, sets
and set comprehensions, `forall` in specs, helper lemmas called from a proof; the topic's race
model (Access, Conflict, RaceFree) and the `forall` statement that lifts a per-pair lemma
(M223). **New here:** induction you write yourself under `{:induction false}`, a slice of a
slice (extensionality), unfolding a back-recursive function, and lifting a fact over ordered
pairs only.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M228` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, with "Related location: this proposition could not be proved" at `forall a, b :: a in ph && b in ph ==> !Conflict(a, b)` | some pair of scatter writes could not be shown to go to different addresses: the verifier lacks a fact about `Pos` for all pairs | the `Pos` fact as a helper, lifted to all pairs `t < u` (R4) |
| a postcondition could not be proved on this return path (related location: an `ensures` of an inductive lemma) | the step case lacks the induction hypothesis, or a function did not unfold because two slices look different | the recursive call (R1), or a slice-of-slice step (R2) |
| the same, pointing at an `if` or `else` line | the error belongs to that branch of a case split | the missing step in that branch |
| a precondition for this call could not be proved (at a recursive call) | the smaller argument does not meet the lemma's `requires`; often a `requires` that is too strong for the induction | weaken the `requires` so that the smaller case meets it |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `ScatterRaceFree`

Statement: the scatter phase writes `out[Pos(f, t)]` from every flagged thread `t`
(`0 <= t < |f|`, `f[t]`), where `Pos(f, t) = Count(f[..t])` is the number of true flags before
`t`: the exclusive scan of the flags. `ScatterStep(f)` is the set of these writes, one set
comprehension. Prove that no two of them conflict. Every access is a write, so a conflict needs
two different flagged threads with the same `Pos`. The fact that rules this out: from a flagged
thread on, `Pos` strictly increases. It needs an induction, so it is a helper lemma of your own.

### Induction you write yourself

**R1 · `{:induction false}` with a recursive call** changes the **context**. Dafny normally tries
an induction on a lemma's parameters by itself, so a simple inductive lemma can verify with an
empty body. `{:induction false}` turns that off: nothing about shorter arguments is known. A call
of the lemma on a smaller argument (`R1_induct(r[..|r| - 1]);`) is the induction hypothesis: it
adds the lemma's `ensures` there. `FilterLength` and `ScatterCorrect` carry the attribute, so
their hypotheses come only from your calls. A helper of your own may leave it off, but the
helper in step 1 still needs its explicit call. The probe shows that before the call the shorter case is
unknown. Placeholders: `r: seq<int>`, `Wet(r)` = the number of entries `> 0`.

| Experiment | Verifier |
|---|---|
| probe `assert Wet(r[..\|r\| - 1]) <= \|r\| - 1;` | ✗ unknown |
| off R1 `R1_induct(r[..\|r\| - 1]);` | ✗ postcondition `ensures Wet(r) <= \|r\|` |

### A slice of a slice

**R2 · `assert s[..n][..d] == s[..d];`** changes the **context**. `Wet(r[..n][..d])` and
`Wet(r[..d])` are two different terms to the verifier, although the two sequences are equal. It
knows their lengths and their elements (the probes), but it does not compare two sequences unless
asked. The assert makes it compare them element by element (extensionality), and afterwards the
two terms are equal. Two uses: with `n = u` and `d = u - 1` it lets `Count(f[..u])` unfold to
`Count(f[..u - 1])` plus the flag `f[u - 1]` (the definition unfolds `f[..u]` to
`f[..u][..u - 1]`); with `n = |f| - 1` it says that `Pos` of a thread in the shorter flag
sequence is its `Pos` in the whole one. Placeholders: `r: seq<int>`, `0 <= d <= n <= |r|`.

| Experiment | Verifier |
|---|---|
| probe `assert \|r[..n][..d]\| == d;` | ✓ known |
| probe `assert forall i :: 0 <= i < d ==> r[..n][..d][i] == r[i];` | ✓ known |
| off R2 `assert r[..n][..d] == r[..d];` | ✗ postcondition `ensures Line(r[..n], d) == Line(r, d)` |

### Ordered pairs are enough

**R4 · `forall t, u | t < u ensures A(t) < A(u) { … }`** changes the **context**: afterwards
`forall t, u :: t < u ==> A(t) < A(u)` is known. For a goal about every pair of members of a set
(`RaceFree`, the guide's `Clean`) that is enough. The verifier tries both orders of the two
members by itself, so the pairs with `u < t` need no second `forall` (the probe after it is
known). In the guide the address `Seat` is `opaque`, so that it is a black box, as `Pos` is to
the verifier until your induction: everything about it comes from the `forall` statement, whose
body reveals it. Placeholders: `busy: seq<bool>` of length `N`, `Seat(t) = 3 * t + 1`.

| Experiment | Verifier |
|---|---|
| off R4 `forall t, u \| 0 <= t < u < N ensures Seat(t) < Seat(u) { reveal Seat(); }` | ✗ postcondition `ensures Clean(set t \| 0 <= t < N && busy[t] :: Op(t, Seat(t), true))` |
| probe `assert forall t, u :: 0 <= u < t < N ==> Seat(t) != Seat(u);` | ✓ known |

### Worked combinations

**W1 · R1 + R2:** `Line(r, d) = Wet(r[..d])` never decreases: `t <= u` gives
`Line(r, t) <= Line(r, u)`. Induction on `u` (`decreases u`): when `t < u`, the slice step with
`n = u`, `d = u - 1` unfolds `Wet(r[..u])` one day, and the call at `u - 1` is the hypothesis.
The exercise's helper is the strict version: `Pos(f, t) < Pos(f, u)` when `t` is flagged and
`t < u`. Its base case is `u == t + 1`, where the flag of `t` adds 1, and its recursive call is
made only when `u - 1 > t`.

| Experiment | Verifier |
|---|---|
| off W1 `assert r[..u][..u - 1] == r[..u - 1];` | ✗ postcondition `ensures Line(r, t) <= Line(r, u)` |
| off W1 `W1_line_mono(r, t, u - 1);` | ✗ postcondition `ensures Line(r, t) <= Line(r, u)` |

**W2 · R4 + W1:** day `d` stamps its record into cell `Stamp(r, d) = Line(r, d) + d`, and the
stamps are `Clean`. For `t < u`, `Line(r, t) <= Line(r, u)` (W1) and `t < u` give different
cells. One `forall` statement lifts W1 over the ordered pairs; the other order and the set
comprehension need no step.

| Experiment | Verifier |
|---|---|
| off W2 `forall t, u \| 0 <= t < u <= \|r\| ensures Line(r, t) <= Line(r, u) { W1_line_mono(r, t, u); }` | ✗ postcondition `ensures Clean(set d \| 0 <= d < \|r\| :: Op(d, Stamp(r, d), true))` |

## Part 2 · `FilterLength`

Statement: `|Filter(x, f)| == Count(f)`: the filter keeps exactly as many elements as there are
true flags. `Filter` and `Count` both peel off the last element, at the same slices.

### Unfolding a back-recursive function

**R3 · a call on a nonempty sequence, `Diary(r)`,** changes the **context**: it unfolds one level
by itself, to `Diary(r[..|r| - 1])` plus the last entry if it is kept. An index into a
concatenation `A + B` below `|A|` is an index into `A`, and index `|A|` is `B[0]`, with no step.
What does not come by itself is anything that needs an induction, such as the length of a
`Diary` (the last probe): that is R1's job. No step: every probe is either known or unknown.
Placeholders: `r: seq<int>` with `|r| > 0` and its last entry `> 0`; `Diary(r)` = the entries
`> 0`, in order.

| Experiment | Verifier |
|---|---|
| probe `assert Diary(r) == Diary(r[..\|r\| - 1]) + [r[\|r\| - 1]];` | ✓ known |
| probe `assert Diary(r)[\|Diary(r[..\|r\| - 1])\|] == r[\|r\| - 1];` | ✓ known |
| probe `assert \|Diary(r[..\|r\| - 1])\| > 0 ==> Diary(r)[0] == Diary(r[..\|r\| - 1])[0];` | ✓ known |
| probe `assert \|Diary(r)\| == Wet(r);` | ✗ unknown |

`FilterLength` is R1 on `Filter` and `Count`: one recursive call on the two shorter sequences.
Unlike `Count(f[..u])` in Part 1, `Count(f)` unfolds at `f[..|f| - 1]` with no slice step, because
that slice is written in the definition itself.

## Part 3 · `ScatterCorrect`

Statement: for a flagged thread `t`, its write lands inside `Filter(x, f)`
(`Pos(f, t) < |Filter(x, f)|`) on the slot that holds `x[t]`. With `FilterLength`, the slots are
`0 .. Count(f) - 1`, and with Part 1 no two threads share one, so the scatter writes exactly
`Filter(x, f)`. No new entries: an induction on `|f|` (R1) that splits on where `t` is, with
`n = |f|`.

- `t < n - 1`: the recursive call at the same `t` on `x[..n - 1]`, `f[..n - 1]` gives the slot in
  the shorter `Filter`, and `Filter(x, f)` starts with that shorter `Filter` (R3). What is
  missing is `Pos(f[..n - 1], t) == Pos(f, t)`: a slice of a slice (R2).
- `t == n - 1`: `Filter(x, f)` ends with `x[t]` (R3), at index `|Filter(x[..n - 1], f[..n - 1])|`,
  which `FilterLength` says is `Count(f[..n - 1]) = Pos(f, t)`.

## Traps

- **The helper requires the flag of `t` only.** A natural first statement, "for flagged
  `t < u`, `Pos(f, t) < Pos(f, u)`", also requires `f[u]`. Then the induction breaks: the call at
  `u - 1` must show `f[u - 1]`, which may be false, and Dafny reports "a precondition for this
  call could not be proved". Let `u` be any index up to `|f|`; the race lemma then uses it only
  at flagged `u`.
- **`{:induction false}` is why the hypotheses must be your calls.** Without it Dafny proves
  `FilterLength` with an empty body, and in `ScatterCorrect` it would supply the hypothesis for
  the shorter sequences without your recursive call (the case split and the other two steps are
  still needed). With it, each hypothesis is a call you write (R1). A helper of your own may
  omit the attribute.
- **`Count(f[..u])` does not unfold by itself.** Its definition talks about `f[..u][..u - 1]`, not
  `f[..u - 1]`; the slice step (R2) makes them the same term. The same holds for `Pos` in the
  shorter sequence in `ScatterCorrect`.
- **One call is one pair.** A call of the helper at one pair in the race lemma
  (`if |f| >= 2 && f[0] { PosMono(f, 0, 1); }`) leaves the same postcondition error as none: the
  pairs that matter are the threads behind two arbitrary accesses, so lift the helper with a
  `forall` statement (R4).
- **Race freedom is about the phase, not the order.** The proof never runs the threads. It is the
  license to run the scatter synchronously: every thread reads memory as it was before the phase,
  and all writes land together.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** Look for the missing fact: a recursive call, a
  slice step, or a lifted helper.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the induction hypothesis under `{:induction false}` | `L(x[..\|x\| - 1], f[..\|f\| - 1]);`, the lemma on the shorter sequences | R1 |
| induction on an index | `decreases u` and a call at `u - 1`, made only when `u - 1` is still in range | R1, W1 |
| unfold `Count(f[..u])` one element | `assert f[..u][..u - 1] == f[..u - 1];` | R2 |
| `Pos` in a prefix is `Pos` in the whole | `assert f[..n][..t] == f[..t];` (`t <= n`) | R2 |
| the last-element case of a back-recursive function | it unfolds by itself on a nonempty sequence; index into `A + B` freely | R3 |
| a strict-increase fact as a fact about all pairs | `forall t, u \| 0 <= t < u <= \|f\| && P(t) ensures A(t) < A(u) { L(f, t, u); }` | R4, W2 |
| race freedom of a one-write-per-thread phase | the address strictly increasing on ordered pairs; the other order is by itself | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
