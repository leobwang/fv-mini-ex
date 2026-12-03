# M009 · Opaque function: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, methods, `requires`/`ensures`, `for` loops with invariants,
sequences. **New here:** `opaque` definitions and `reveal`, interface lemmas (the only facts a
caller gets about an opaque predicate, unless the caller reveals it), building a sequence by
appending (`r := r + [v]` with a length invariant), and a loop invariant over an opaque predicate.

Why opaque at all: a predicate whose body is a big quantifier is unfolded into every proof that
mentions it, which slows the verifier and lets quantifiers fire where they are not wanted. An
`opaque` predicate keeps its body out of every proof, and callers reason through a few lemmas
instead, proved once with `reveal`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M009` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | in a lemma about an opaque predicate: `reveal` it (R1); in a caller: the interface lemma that gives the fact (R2) |
| a precondition for this call could not be proved (+ related location: the `requires`) | at the call, the caller does not know the lemma's `requires` for these arguments | an earlier lemma call that supplies it (R2), or call the lemma before the assignment that changes its argument (R4) |
| this loop invariant could not be proved on entry | the invariant is not known before the first pass | the interface lemma that gives it for the start value (R4) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then the body, do not give the invariant again | the interface lemma for one pass, on the old value (R4) |
| assertion might not hold | the asserted fact is not known there | for a fact inside an opaque body: it is not known outside a `reveal`, by design |
| index out of range | `r[k]` with `k` not known to be below `\|r\|` | a length invariant such as `\|r\| == i` (R3) |

---

## Part 1 · `AllNonNegSnoc`

Statement: if every element of `s` is non-negative and `x >= 0`, every element of `s + [x]` is.
The predicate is opaque, so the lemma's body must reveal it.

**R1 · `reveal Small();`** changes the **context**: from that line on, the body of the opaque
predicate is known, for every `Small(...)` in the context and in the goals, so the `requires` and
the `ensures` now say something about `x`. Before the reveal, `Small(x)` is a fact about a name
only. A reveal does not leak out of a lemma body (to its callers) or out of an
`assert F by { … }`. Placeholders:
`opaque predicate Small(x: int) { 0 <= x < 100 }`, a lemma from `Small(x)` to `Small(x / 2)`.

| Experiment | Verifier |
|---|---|
| probe `assert x < 100;` | ✗ unknown |
| off R1 `reveal Small();` | ✗ postcondition `ensures Small(x / 2)` |
| probe `assert 0 <= x;` | ✓ known |

The first probe sits before the reveal, the second after it. `R1_local` shows the reveal for one
fact only, `assert F by { reveal Small(); }`: the probe after it asks for another value of `Small`,
and the body is hidden again.

| Experiment | Verifier |
|---|---|
| off R1 `assert Small(7) by { reveal Small(); }` | ✗ postcondition `ensures Small(7)` |
| probe `assert Small(8);` | ✗ unknown |

## Part 2 · `AllNonNegEmpty`

Statement: the empty sequence satisfies `AllNonNeg`. The same single step as Part 1 (R1): once the
body is revealed, a `forall` over the indices of `[]` holds by itself.

## Part 3 · `Abses`

Statement: return a sequence `r` of the same length as `a`, whose elements are non-negative (as
`AllNonNeg(r)`, the opaque predicate) and each equal to `a[i]` or `-a[i]`. The method uses the two
lemmas, not the predicate's body.

### Reasoning through an interface

**R2 · calling an interface lemma `L(x);`** changes the **context**: `L`'s `ensures` at `x` becomes
known at the call, and nothing else. The body of the opaque predicate stays hidden in the caller,
even though the lemma revealed it inside its own body. Chaining calls is how a caller derives new
facts: the second call below needs the first call's `ensures` as its `requires`. Placeholders:
`R1_half` from R1, a lemma from `Small(x)` to `Small(x / 4)`.

| Experiment | Verifier |
|---|---|
| off R2 `R1_half(x);` | ✗ precondition `R1_half(x / 2);` |
| off R2 `R1_half(x / 2);` | ✗ postcondition `ensures Small(x / 4)` |
| probe `assert x / 4 < 100;` | ✗ unknown |

The probe is the point of R2: after both calls `Small(x / 4)` is known, yet `x / 4 < 100`, which is
its body, is not.

### Building the sequence

**R3 · `r := r + [v]`** changes the **context**: the new `r` is one element longer, keeps every old
element at its index, and has `v` last. A loop that builds `r` by appending carries `|r| == i`.
Without it the verifier knows nothing about `r`'s length after the first pass, so the postcondition
on the length fails and `r[k]` in the other invariant may be out of range. Placeholders: `n: nat`,
the rule `r[k] == 2 * k`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant \|r\| == i` | ✗ postcondition `ensures \|r\| == n` · ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> r[k] == 2 * k` · ✗ index `invariant forall k :: 0 <= k < i ==> r[k] == 2 * k` |
| probe `assert r[i] == 2 * i;` | ✓ known |

### The invariant over an opaque predicate

**R4 · `invariant AllBelow(r, b)`, an invariant over an opaque predicate,** changes the **goal
list** as any invariant does (on entry, maintained, used after the loop). Its goals can be met only
through the interface lemmas: one call before the loop proves it on entry, and one call **on the
old `r`, before the append**, proves it is maintained. Inside the loop `AllBelow(r, b)` is known,
but its body is not. Placeholders: `opaque ghost predicate AllBelow(s, b)` (every element of `s` is
below `b`) with its interface lemmas `BelowNil(b)` and `BelowAppend(s, b, x)`, and a loop that
appends `0` (with `b > 0`) `n` times.

| Experiment | Verifier |
|---|---|
| off R4 `BelowNil(b);` | ✗ invariant on entry `invariant AllBelow(r, b)` |
| off R4 `invariant AllBelow(r, b)` | ✗ postcondition `ensures AllBelow(r, b)` · ✗ precondition `BelowAppend(r, b, 0);` |
| probe `assert forall k :: 0 <= k < \|r\| ==> r[k] < b;` | ✗ unknown |
| probe `assert AllBelow(r + [0], b);` | ✗ unknown |
| off R4 `BelowAppend(r, b, 0);` | ✗ invariant maintained `invariant AllBelow(r, b)` |

The first probe is the body of `AllBelow(r, b)`, unknown although `AllBelow(r, b)` itself is known.
The second is the fact for the next `r`, unknown until the lemma call below it.

### Worked combination

**W1 · R2 + R3 + R4:** keep the elements of `a` that are below `b`, in order. One element per kept
index, so the length invariant is a bound, `|r| <= i`, not an equation. Before the loop the empty
lemma; in the body, when `a[i]` is kept, the append lemma on the old `r`, then the append.

| Experiment | Verifier |
|---|---|
| off W1 `BelowNil(b);` | ✗ invariant on entry `invariant AllBelow(r, b)` |
| off W1 `invariant \|r\| <= i` | ✗ postcondition `ensures \|r\| <= a.Length` |
| off W1 `invariant AllBelow(r, b)` | ✗ postcondition `ensures AllBelow(r, b)` · ✗ precondition `BelowAppend(r, b, a[i]);` |
| off W1 `BelowAppend(r, b, a[i]);` | ✗ invariant maintained `invariant AllBelow(r, b)` |

The exercise is W1 with one element per index (`|r| == i`, as in R3), the absolute value as the
appended element, and the exercise's own two lemmas.

## Traps

- **Call the append lemma before the append.** After `r := r + [v]`, the name `r` means the new
  sequence, so `AllNonNegSnoc(r, v)` would need `AllNonNeg` of the new `r`. In the exercise that
  order gives "a precondition for this call could not be proved", with the related location on
  `AllNonNeg(s)` in the lemma's `requires`.
- **A reveal does not leak.** Revealing inside a lemma (or in `assert F by { reveal P(); }`) makes
  the body known only inside that block. A caller of the lemma learns its `ensures`, nothing more
  (R2's probe, and the probe in `R1_local`).
- **Knowing `AllNonNeg(r)` is not knowing its body.** At the top of the loop body in `Abses`,
  where `AllNonNeg(r)` is an invariant, `assert forall k :: 0 <= k < |r| ==> r[k] >= 0;` fails
  with "assertion might not hold" (R4's first probe shows the same). That is the design: the method needs only
  `AllNonNeg(r)` itself, which is what the postcondition asks for.
- **Without `|r| == i` the forall invariant cannot even be checked:** `r[k]` may be out of range.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove a fact about an opaque predicate's body | `reveal P();` in the lemma body | R1 |
| reveal for one fact only | `assert F by { reveal P(); }` | R1 |
| a fact about an opaque predicate in a caller | call the interface lemma: `L(x);` | R2 |
| derive a new fact from lemmas | chain calls, each `requires` met by an earlier `ensures` | R2 |
| build a sequence one element per pass | `r := r + [v];` with `invariant \|r\| == i` | R3 |
| an opaque invariant on entry | the "empty" interface lemma before the loop | R4 |
| an opaque invariant maintained | the "append" interface lemma on the old `r`, before `r := r + [v];` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
