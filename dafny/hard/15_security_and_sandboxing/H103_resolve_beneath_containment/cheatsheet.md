# H103 · RESOLVE_BENEATH paths cannot escape: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, `if`, sequences and slices, datatypes and
`match`, ghost functions; a hand-written induction with `{:induction false}` and a call on `p[1..]`
from the state after one item, and generalizing a fixed start into an arbitrary one (M173); the
path model of M172 and M173 (`Seg`, `Step`, `Resolve`, `JailStep`, `Jail`) and M174's
front-recursive `Depth` and `Beneath`. **New here:** generalizing the *hypothesis* along with the
start (a slack term), a forall statement that moves a quantified hypothesis to the tail,
extensionality between a prefix of `p` and a prefix of `p[1..]`, instantiating a `forall`
hypothesis by mentioning a term, carrying a conclusion about every prefix through the induction,
and proving an `exists` with a concrete witness.

**Symbols.** A directory is a `seq<string>` of names from the real root (`[]` is the root).
`Seg`: `Dot` (stay), `Up` (`".."`, at `[]` stays at `[]`), `Name(n)`. `Step(cur, s)` does one
`Seg` `s`, and `Resolve(cur, p)` does all of `p` from `cur`, first `Seg` first. `JailStep(root, cur, s)`
is `Step` except that `Up` at `cur == root` stays at `root`; `Jail(root, cur, p)` is the same fold
with `JailStep` (chroot). `D(s)`: `+1` for `Name`, `-1` for `Up`, `0` for `Dot`. `Depth(p)`:
`D(p[0]) + Depth(p[1..])`, `0` on `[]`. `Beneath(p)`: `Depth(p[..k]) >= 0` for every
`k = 0 … |p|`. `u <= v` on sequences: `u` is a prefix of `v`. The **slack** of a start `cur` under
`root` is `|cur| - |root|`, the number of names `cur` has below `root`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny H103` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end of the lemma (or of the branch it points to, such as `if \|p\| > 0 {`) does not imply that `ensures` | the recursive call, the general lemma's call (W1), or the asserts of a witness (R4) |
| a precondition for this call could not be proved | the caller does not know the callee's `requires` at these arguments; at the recursive call, usually "the next start is still under root" or "the tail's prefixes, with the new slack" | R1's assert at `k = 1`, or the forall statement (R3) |
| Related location: this proposition could not be proved (inside `Beneath`) | the `requires Beneath(p)` of a call, at the tail, does not hold: the tail of a `Beneath` path need not be `Beneath` | generalize with a slack (W1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| possible violation of postcondition of forall statement | the body of `forall k \| R(k) ensures Q(k) { … }` does not prove `Q(k)` for an arbitrary `k` | the extensionality assert (R2) or a lemma call in the body |
| cannot prove termination; try supplying a decreases clause | a recursive call whose arguments are not known to be smaller; in this exercise, a call of the frozen `BeneathContained` from its own body, which has no `decreases` | do not recurse on the spec lemma: call the general lemma (W1), which has its own `decreases \|p\|` |
| lower bound out of range / upper bound below lower bound or above length of sequence | a slice such as `p[1..][..k - 1]` at a `k` where it does not exist (here `k = 0`) | leave that `k` out of the forall statement's range |

---

## Part 1 · `BeneathContained`

Statement: if `Beneath(p)`, then resolving `p` from a directory `root` in the ordinary way gives
the same result as resolving it inside a chroot jail at `root` (the jail's clamp is never needed),
the directory after every prefix of `p` has `root` as a prefix, so does the result, and the
result is exactly `Depth(p)` names longer than `root`. This is
why RESOLVE_BENEATH is a sound sandbox: a path that passes M174's one-pass check cannot leave the
start directory, at any point of its resolution, without any jail.

### Instantiating a hypothesis

**R1 · `assert x + Total(s[..1]) >= 0;`** changes the **context**. A `forall k` hypothesis is used
only at terms that are already in the proof (ANNOTATION_EFFECTS, *Quantifiers and triggers*).
The goal `x + s[0] >= 0` does not mention `s[..1]`, so the hypothesis is never used at `k = 1`.
The assert mentions it; after that `Total(s[..1])` unfolds to `s[0]` by itself. The second probe
shows the same gap at the other end: `s[..|s|]` is not the term `s`. Placeholders: `x: int`,
`s: seq<int>` nonempty, `Total` (front-recursive sum) as in M174's guide.

| Experiment | Verifier |
|---|---|
| probe `assert Total(s[..1]) == s[0];` | ✓ known |
| probe `assert x + Total(s) >= 0;` | ✗ unknown |
| off R1 `assert x + Total(s[..1]) >= 0;` | ✗ postcondition `ensures x + s[0] >= 0` |

### A prefix of the tail

**R2 · `assert s[..k + 1][1..] == s[1..][..k];`** changes the **context**. `Total(s[..k + 1])`
unfolds by itself to its first element plus `Total(s[..k + 1][1..])`. The verifier does not see
that `s[..k + 1][1..]` is the prefix of length `k` of the tail `s[1..]`, even though the lengths
are known to match. The assert makes it compare the two element by element, and then the tail's
prefix can be used. Placeholders: `s: seq<int>`, `k` with `0 <= k < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert Total(s[..k + 1]) == s[0] + Total(s[..k + 1][1..]);` | ✓ known |
| probe `assert \|s[..k + 1][1..]\| == \|s[1..][..k]\|;` | ✓ known |
| off R2 `assert s[..k + 1][1..] == s[1..][..k];` | ✗ postcondition `ensures Total(s[..k + 1]) == s[0] + Total(s[1..][..k])` |

### A fact for every k

**R3 · `forall k | R(k) ensures Q(k) { … }`** changes the **context**. The body proves `Q(k)` for
an arbitrary `k` with `R(k)`, using any step at that `k` (here a call of R2's lemma); afterwards
`forall k :: R(k) ==> Q(k)` is known. That is how a hypothesis about every prefix of `s` becomes a
hypothesis about every prefix of `s[1..]`, which a recursive call on `s[1..]` needs as its
`requires`. Placeholders: `s: seq<int>` nonempty, R2's lemma.

| Experiment | Verifier |
|---|---|
| off R3 `R2_tail(s, k);` | ✗ forall postcondition `ensures Total(s[..k + 1]) == s[0] + Total(s[1..][..k])` |

### Worked combination

**W1 · R1 + R2 + R3:** `Above(b, x, s)` is the walk over `s` from level `x`, floored at `b` (M173's
guide). If every running total of `s` is at least `0` (`NeverBelow(s)`), the walk from `b` never
meets the floor: `Above(b, b, s) == b + Total(s)`. `NeverBelow(s)` is not inherited by `s[1..]`
(`[1, -1]` has it, `[-1]` does not), so the claim cannot be proved by induction as stated. The
general lemma starts at any `x >= b` and adds the slack `x - b` to every running total. Its proof
moves the hypothesis to the tail with a forall statement whose body is R2's assert (R3), gets the
first number's bound from R1's assert at `k = 1`, which keeps the next start at or above `b`, and
calls itself on `s[1..]` from `x + s[0]`. The fixed start is the general lemma at `x = b`, slack
`0`.

| Experiment | Verifier |
|---|---|
| off W1 `assert s[..k + 1][1..] == s[1..][..k];` | ✗ forall postcondition `ensures x + s[0] - b + Total(s[1..][..k]) >= 0` |
| off W1 `assert x - b + Total(s[..1]) >= 0;` | ✗ precondition `W1_gen(b, x + s[0], s[1..]);` |
| off W1 `W1_gen(b, x + s[0], s[1..]);` | ✗ postcondition `ensures Above(b, x, s) == x + Total(s)` |
| off W1 `W1_gen(b, b, s);` | ✗ postcondition `ensures Above(b, b, s) == b + Total(s)` |

The exercise is W1 on paths (a start `cur` under `root` for `x >= b`, the slack `|cur| - |root|`
for `x - b`, `Depth` for `Total`, `Jail`'s clamp at `root` for the floor, plain `Resolve` for the
unfloored sum; the tail's forall statement is the milestone `TailPrefixes`; `root <=` the result
and its length ride along on the same induction) with one change that needs proof of its own:
a conclusion about **every prefix** of `p`, the directory after `p[..k]` is under `root`. W1 has
no such conclusion. It is proved by a second forall statement, after the recursive call, whose
body is an R2-style assert relating a prefix of `p` to a prefix of `p[1..]`; that assert puts in
the term at which the recursive call's own every-prefix conclusion is used (R1).

## Part 2 · `ContainedNotBeneath`

Statement: some nonempty `root` and some path `p` resolve to a directory under `root` although
`Beneath(p)` fails. So `Beneath` is strictly stronger than "ends under root": RESOLVE_BENEATH also
refuses paths that leave the start directory and come back, because during the walk the process
would have stood (and could have looked) outside it.

### A witness

**R4 · an `exists` goal** changes the **goal**: the verifier needs a witness, and it never invents
one. `var s := …;` puts the witness into the proof. A negated `forall` inside (`!NeverBelow(s)`)
needs one index where the `forall` fails, and that term must be in the proof too: the assert about
`s[..1]` puts it in. Some values of recursive functions on a literal the verifier works out by
itself (first probe); others need their own assert. Placeholders: `s: seq<int>`, `Total`,
`NeverBelow`.

| Experiment | Verifier |
|---|---|
| probe `assert Total(s) == 0;` | ✓ known |
| probe `assert !NeverBelow(s);` | ✗ unknown |
| off R4 `assert Total(s[..1]) == -1;` | ✗ postcondition `ensures exists s: seq<int> :: \|s\| > 0 && Total(s) == 0 && !NeverBelow(s)` |

In the exercise both functions need an assert on the witness: `Resolve` on a path with a
`Name(…)` is not worked out by itself, and the failing prefix of `p` needs its `Depth` asserted.

## Traps

- **Induction on `BeneathContained` itself fails.** A body that calls it on `p[1..]` from the next
  directory gives three postcondition errors, "cannot prove termination; try supplying a decreases
  clause", and "a precondition for this call could not be proved" with the related location
  inside `Beneath`: the tail of a `Beneath` path need not be `Beneath`.
- **Generalizing only the start is not enough.** A `Gen` from any `cur` under `root` that still
  `requires Beneath(p)` fails the same way at its recursive call. The hypothesis must move with
  the start: add the slack to every prefix depth.
- **The first `Seg`'s bound is not known by itself.** Asserting `|cur| - |root| + D(p[0]) >= 0`
  directly gives "assertion might not hold": the hypothesis is used only at a prefix term the
  proof mentions (R1). Leaving the `k = 1` step out gives the precondition error `root <= cur` at
  the recursive call (an `Up` might be clamped, or leave `root`).
- **Order matters in `Gen`.** The `k = 1` assert must come before the recursive call. After it, the
  call's `requires root <= cur` is not known where the call is checked.
- **The every-prefix conclusion needs its own forall statement.** Without one: the postcondition
  error at `Gen`'s `if`, related location that `ensures`. Placed before the recursive call, or with
  an empty body block: "possible violation of postcondition of forall statement" (the induction
  hypothesis is not there yet, or it is never used at a prefix of `p[1..]`). With `k = 0` in the
  range, the body's slice of `p[1..]` one shorter than `k` does not exist: "lower bound out of
  range" and "upper bound below lower bound or above length of sequence".
- **`TailPrefixes` needs the extensionality step** (R2). A forall statement whose body has no
  step gives "possible violation of postcondition of forall statement": `Depth` of the longer
  prefix unfolds, but not to a prefix of `p[1..]`.
- **`Gen` carries `{:induction false}`** so that its call on `p[1..]` is the only induction
  hypothesis. Its empty body fails with or without the attribute; Dafny's own induction does not
  find the start after one `Seg`.
- **The witness must leave root and come back.** One `Up` from a one-name root ends at `[]`, which
  is not under the root; the root `[]` violates `|root| > 0`. Both give the postcondition error.
  Asserting `!Beneath(p)` instead of the failing prefix's `Depth` gives "assertion might not hold".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use a `forall k` hypothesis at one `k` | `assert … F(s[..1]) …;` (mention the term) | R1 |
| the prefix of length `k + 1`, first element dropped, is a prefix of the tail | `assert s[..k + 1][1..] == s[1..][..k];` | R2 |
| a fact for every `k` from a fact at one `k` | `forall k \| R(k) ensures Q(k) { step at k }` | R3 |
| a hypothesis that is not inherited by the tail | add a slack (how far the start is from the bound) to it, generalize the start, induct | W1 |
| the fixed start | the general lemma at slack `0` | W1 |
| an `exists` goal | `var w := …;` and an assert for each fact about `w` the verifier does not work out | R4 |
| a negated `forall` on a witness | assert the failing instance (`assert F(s[..1]) == -1;`) | R4 |
| a conclusion about every prefix, by induction | after the recursive call, a forall statement over the nonempty prefixes; in its body relate the prefix, first item dropped, to a prefix of the tail | R2, R3 |
| the `requires` of a recursive call | supply each one before the call (R1's assert, R3's forall statement) | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
