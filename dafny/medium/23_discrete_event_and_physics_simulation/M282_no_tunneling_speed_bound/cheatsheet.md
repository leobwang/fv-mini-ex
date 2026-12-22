# M282 · No tunneling: a speed bound below the wall thickness: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the lemma whose name starts with
**Rn** there (R1 is `R1_witness`, R2 `R2_ends`, R3 `R3_switch`, R4 `R4_best_up`, R5 `R5_literal`,
W1 `W1_best_last`). Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, sequences and slices `s[1..]`,
`forall` and `exists` in specs. **New here:** how the verifier finds the witness of an `exists`,
induction on a sequence through its second element, a case split before the recursive call, a helper
lemma of your own with its own `decreases`, and a sequence literal as a witness.

**Symbols.** The simulation moves the object once per **frame** and looks at its position only then;
one such position is a **sample**. An object **tunnels** when its samples start before the wall, end
behind it and are never in it.

| Name | Meaning |
|---|---|
| `xs` | the samples, one integer position per frame |
| `lo..hi` | the wall, both ends included: `hi - lo + 1` positions thick |
| `vmax` | the speed bound, in positions per frame |
| `SpeedOK(xs, vmax)` | consecutive samples differ by at most `vmax`, in either direction |
| `vs` | the requested velocities, one per frame, any integers |
| `Clamp(v, vmax)` | `v` cut to the range `-vmax..vmax` |
| `Path(x, vs, vmax)` | the samples from the start `x` under the clamped velocities; one entry more than `vs` |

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M282` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma does not imply that `ensures`. For an `exists`: no term in the proof is a witness, or the one you gave fails a condition | a witness (R1, R5), or a lemma call that supplies the fact (R2, R3) |
| a precondition for this call could not be proved (+ related location: the clause) | the called lemma's `requires` is not known for these arguments; the last related location says which part | a case split before the call (R3), or a lemma of your own before it (W1) |
| cannot prove termination; try supplying a decreases clause | the recursive call does not make the default measure smaller | `decreases` on what shrinks (R4) |
| decreases expression at index 0 must be bounded below by 0 | the default measure starts with an `int` parameter, and nothing says it is `>= 0` | the same `decreases` clause (R4) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `Detect`

Statement: if consecutive samples differ by at most `vmax`, and `vmax` is at most the thickness of
the wall, then samples that start before the wall and end behind it have one inside it.

It is a discrete intermediate-value theorem: a sequence with small steps cannot get from one side
to the other without landing in between. The proof has to find the frame, and the speed bound says
something about one step at a time only.

### The witness of an `exists`

**R1 · mentioning a witness** changes the **context**. To prove `exists i :: P(i)` the verifier
needs an `i`, and it tries only terms that occur in the proof. In the guide every index of `s` would
do, but none occurs, so the obvious goal fails. A line that mentions `s[1]` supplies `i = 1`; so
does an `if` whose condition mentions `s[1]`. Placeholders: `s: seq<int>` with three positive
elements.

| Experiment | Verifier |
|---|---|
| off R1 `assert s[1] > 0;` | ✗ postcondition `ensures exists i :: 0 <= i < \|s\| && s[i] > 0` |

### Induction along the sequence

**R2 · a recursive lemma call on `s[1..]`** changes the **context**: the lemma's `ensures` for the
shorter sequence, the induction hypothesis, becomes known. A predicate about neighbours gives the
first two elements at once (first probe) and says nothing about the two ends of a long sequence
(third probe). That `s[1..]` still satisfies the predicate needs no step (second probe). `R2_ends`
carries `{:induction false}`, which turns off Dafny's automatic induction: without it Dafny would
make this call by itself. Placeholders: `s: seq<int>`; `Up(s)` says that no element is smaller than
the one before it.

| Experiment | Verifier |
|---|---|
| probe `assert \|s\| >= 2 ==> s[0] <= s[1];` | ✓ known |
| probe `assert Up(s[1..]);` | ✓ known |
| probe `assert s[0] <= s[\|s\| - 1];` | ✗ unknown |
| off R2 `if \|s\| >= 2 { R2_ends(s[1..]); }` | ✗ postcondition `ensures s[0] <= s[\|s\| - 1]` |

**R3 · a case split before the recursive call** changes the **goal list**: one goal per case. The
recursive call is allowed only where the shorter sequence satisfies the `requires`; without the
split the call fails (second probe). In the case where it is not allowed, the place you are looking
for is right at the front, and the `if` has mentioned it (R1). After the call the verifier knows an
`exists` about `b[1..]`; index `i` there is index `i + 1` in `b`, and it makes that shift with no
step (last probe). Placeholders: `b: seq<bool>`, a row of switch readings with the first one off and
the last one on; the claim is that somewhere an off is followed by an on.

| Experiment | Verifier |
|---|---|
| probe `assert \|b\| >= 2;` | ✓ known |
| probe `R3_switch(b[1..]);` | ✗ unknown |
| off R3 `R3_switch(b[1..]);` | ✗ postcondition `ensures exists i :: 0 <= i < \|b\| - 1 && !b[i] && b[i + 1]` |
| probe `assert exists i :: 1 <= i < \|b\| - 1 && !b[i] && b[i + 1];` | ✓ known |

`R3_switch` has no `{:induction false}`, and its step is still necessary: automatic induction does
not find this call. The same holds for `Detect`.

## Part 2 · `ClampSafe`

Statement: whatever velocities the player asks for, if they are clamped to a `vmax` from `0` to the
thickness of the wall, an object that starts before the wall and ends behind it is seen in the wall
in some frame. So the engine does not have to trust its input: the clamp supplies the hypothesis of
`Detect`.

**R4 · `decreases |xs|` on a lemma of your own** changes the **goal list**. A property of every entry
of a recursive function takes an induction that follows the function: the same case split, and the
same arguments in the recursive call. That call must make the measure smaller. The default measure
is the parameters in order, so `m` is compared first, and the next `m` may be larger. With
`decreases |xs|` the only question is whether `xs` gets shorter. Placeholders: `Best(m, xs)` lists
the best score so far when the old record is `m` and the new scores are `xs`.

| Experiment | Verifier |
|---|---|
| off R4 `decreases \|xs\|` | ✗ termination `if xs != [] { R4_best_up(if xs[0] > m then xs[0] else m, xs[1..]); }` · ✗ termination `if xs != [] { R4_best_up(if xs[0] > m then xs[0] else m, xs[1..]); }` |

**W1 · R2 + R4:** the last best score is at least the old record. `R2_ends` says it about every
sequence that satisfies `Up`, so apply it to the sequence `Best(m, xs)`. Its `requires` is a fact
about all entries of a recursive function. The verifier unfolds the first entries (first probe),
not all of them (second probe), so your own lemma has to come first.

| Experiment | Verifier |
|---|---|
| probe `assert Best(m, xs)[0] == m;` | ✓ known |
| probe `assert Up(Best(m, xs));` | ✗ unknown |
| off W1 `R4_best_up(m, xs);` | ✗ precondition `R2_ends(Best(m, xs));` |
| off W1 `R2_ends(Best(m, xs));` | ✗ postcondition `ensures m <= Best(m, xs)[\|xs\|]` |

## Part 3 · `Tight`

Statement: for every wall, at one position per frame more than its thickness, some samples start
before the wall, end behind it and are never in it. So the bound in `Detect` cannot be relaxed.

**R5 · a sequence literal as the witness** changes the **context**. The verifier does not invent a
sequence. Naming one, `var s := [x, y, x];`, is enough: it then checks each condition of the
`exists` on the literal, at every index, with no further step. The entries may use the lemma's
parameters. Placeholders: `x != y`; `Differ(s)` says that neighbours are different, which does not
make all elements different.

| Experiment | Verifier |
|---|---|
| off R5 `var s := [x, y, x];` | ✗ postcondition `ensures exists s: seq<int> :: \|s\| >= 2 && Differ(s) && s[0] == s[\|s\| - 1]` |
| probe `assert Differ(s);` | ✓ known |
| probe `assert s[0] != s[2];` | ✗ unknown |

## Traps

- **"Before the wall" is strict.** Standing on `lo` is being in the wall. A split that sends that
  sample to the recursive call fails at the call's precondition.
- **An `ensures` with `exists` does not say which condition failed.** The error points at the whole
  `exists`. Assert the conditions one by one on your witness: the first failing `assert` names the
  problem.
- **The order of two lemma calls matters.** A call's precondition is checked with what is known at
  that line. Your own lemma called after `Detect` instead of before it gives the same two
  precondition errors as not calling it.
- **Asserting a fact is not proving it.** `assert SpeedOK(Path(x, vs, vmax), vmax);` fails:
  "assertion might not hold", twice. It is true, and it needs an induction, so it needs a lemma.
- **Do not repeat `Detect`'s induction inside `ClampSafe`.** The recursive call starts from another
  `x`, and the lemma's default measure starts with `x`: "cannot prove termination". `Detect` already
  is about every sequence, so apply it.
- **`Clamp` with a negative `vmax` is not a clamp.** For `vmax = -1` it returns `-1` for `v = 5`, and
  no step has a size of at most `-1`. A lemma about all clamped paths needs a hypothesis on `vmax`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a witness for `exists i` over the indexes of `s` | a line, or an `if` condition, that mentions `s[t]` at the witness `t` | R1 |
| from neighbours to the two ends | a recursive call on `s[1..]` | R2 |
| a recursive call that is allowed in one case only | `if c { L(s[1..]); }`, with `c` the `requires` of the shorter call | R3 |
| an `exists` about `s[1..]` as one about `s` | nothing: the index shift is known | R3 |
| a property of every entry of a recursive function | a lemma of your own that recurses as the function does | R4 |
| a recursion in which an earlier parameter changes | `decreases \|xs\|` | R4 |
| a lemma about every sequence, for one special sequence | first a lemma for its `requires`, then the call | W1 |
| a witness for `exists s: seq<int>` | `var s := [ … ];`, with entries that use the parameters | R5 |
| try a checkpoint | copy the file, run `tools/check-file <copy>` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
