# M027 · Dedup a sorted sequence: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, loops with invariants, `for` loops,
sequences, slices `s[..k]` and membership `x in s`. **New here:** appending to a sequence and
reading its last element, an element-set invariant (`<==>`), a last-element invariant with a start
part, and keeping a sequence strictly increasing while appending.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M027` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant that carries the fact through the loop (R2, R3, R4) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | another invariant that supplies the missing fact (R3), or a stronger guard |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the invariant at `i = 0` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range | `s[k]` with `k` not known to be in `0 .. \|s\| - 1`; `s[\|s\| - 1]` with `s` possibly empty | a `\|s\| > 0` guard, invariant or `requires` |

---

## Part 1 · `Dedup`

Statement: given a sorted sequence `a` (nondecreasing: `Sorted(a)`), return `r` that is strictly
increasing and has exactly the same elements as `a` (`x in r` exactly when `x in a`).

### Building the result

**R1 · `t := t + [v];` (append)** changes the **context**: afterwards `|t|` is one larger, its last
element `t[|t| - 1]` is `v`, every earlier element is unchanged, and `x in t` holds exactly when `x`
was in `t` before or `x == v`. Reading the last element `s[|s| - 1]` needs `|s| > 0`: the verifier
reports "index out of range" otherwise. Placeholders: `s: seq<int>`, `v: int`.

| Experiment | Verifier |
|---|---|
| probe `var last := s[\|s\| - 1];` | ✗ index `var last := s[\|s\| - 1];` |
| off R1 `t := t + [v];` | ✗ postcondition `ensures \|t\| == \|s\| + 1 && t[\|t\| - 1] == v` |
| probe `assert forall k :: 0 <= k < \|s\| ==> t[k] == s[k];` | ✓ known |
| probe `assert forall x :: x in t <==> x in s \|\| x == v;` | ✓ known |

### The element set

**R2 · an element-set invariant `forall x :: x in out <==> (x in s[..i] && P(x))`** changes the
**goal list**: "out holds exactly the wanted elements of the part already scanned". Both directions
of `<==>` matter: nothing is missing (`⇐`) and nothing extra (`⇒`). One pass keeps it with no help:
the verifier splits `x in s[..i + 1]` into `x in s[..i] || x == s[i]` by itself, and after the loop
it sees `s[..|s|] == s` by itself. (Unfolding a *recursive function* on `s[..i + 1]` is different
and needs an extensionality step; see M020's R3.) Placeholders: `s: seq<int>`, the filter
`P(x) = x > 0`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall x :: x in out <==> x in s[..i] && x > 0` | ✗ postcondition `ensures forall x :: x in out <==> x in s && x > 0` |
| probe `assert forall x :: x in s[..i + 1] <==> x in s[..i] \|\| x == s[i];` | ✓ known |
| probe `assert s[..\|s\|] == s;` | ✓ known |

### The last element

**R3 · a last-element invariant** changes the **goal list**: it remembers what the last element of
`out` is, in terms of the pass before. It has two parts, and each is needed:
start `i == 0 ==> |out| == 0` (nothing appended yet) and afterwards
`i > 0 ==> |out| > 0 && out[|out| - 1] == (the value of pass i - 1)`. The loop forgets everything
about `out` that is not in an invariant, even that `out` is still empty when the loop runs zero
times: here no other invariant says anything about `out` at `i = 0`. (In the exercise one does, but
the verifier does not use it that way; see Traps.) Placeholders: `n: nat`; pass `i` appends `i / 2` when `i` is even.

| Experiment | Verifier |
|---|---|
| off R3 `invariant i == 0 ==> \|out\| == 0` | ✗ postcondition `ensures n == 0 ==> \|out\| == 0` |
| off R3 `invariant i > 0 ==> \|out\| > 0 && out[\|out\| - 1] == (i - 1) / 2` | ✗ postcondition `ensures n > 0 ==> \|out\| > 0 && out[\|out\| - 1] == (n - 1) / 2` |
| probe `assert i % 2 == 1 ==> (i - 1) / 2 == i / 2;` | ✓ known |

### Strictly increasing

**R4 · a strictly-increasing invariant `forall p, q :: 0 <= p < q < |out| ==> out[p] < out[q]`**
changes the **goal list**. Appending `v` keeps it exactly when `v` is larger than the last element
(or `out` is empty): the verifier chains `out[p] < out[|out| - 1] < v` by itself. Appending a `v`
that only *differs* from the last element does not keep it: the first probe appends on `!=` and
breaks the invariant. Placeholders: `s: seq<int>`; `out` keeps the records of `s` (each element
larger than all kept before it).

| Experiment | Verifier |
|---|---|
| off R4 `invariant forall p, q :: 0 <= p < q < \|out\| ==> out[p] < out[q]` | ✗ postcondition `ensures forall p, q :: 0 <= p < q < \|out\| ==> out[p] < out[q]` |
| probe `if \|out\| > 0 && s[i] != out[\|out\| - 1] { out := out + [s[i]]; }` | ✗ invariant maintained `invariant forall p, q :: 0 <= p < q < \|out\| ==> out[p] < out[q]` |
| probe `assert forall p :: 0 <= p < \|out\| ==> out[p] < s[i];` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3 + R4:** the positions where a new run of equal elements starts in `s`
(`RunStart(s, k)`: position 0, and every `k` with `s[k] != s[k - 1]`). Three invariants: `out` is strictly increasing (R4);
`out` holds exactly the run starts among the positions already scanned (R2); the last element of
`out` is below `i` (R3, as a bound instead of an equation), so appending `i` (R1) keeps `out`
strictly increasing.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall p, q :: 0 <= p < q < \|out\| ==> out[p] < out[q]` | ✗ postcondition `ensures forall p, q :: 0 <= p < q < \|out\| ==> out[p] < out[q]` |
| off W1 `invariant forall k :: k in out <==> k < i && RunStart(s, k)` | ✗ postcondition `ensures forall k :: k in out <==> RunStart(s, k)` |
| off W1 `invariant \|out\| > 0 ==> out[\|out\| - 1] < i` | ✗ invariant maintained `invariant forall p, q :: 0 <= p < q < \|out\| ==> out[p] < out[q]` |

The last row is the point of W1: without the R3-style invariant, the verifier does not show that
the new element is larger than everything already in `out`. The bound does follow from the
element-set invariant (the last element of `out` is in `out`, so it is below `i`), but the verifier
does not draw that conclusion by itself; the bound invariant hands it over. In the exercise the same
role is played by an R3 invariant with an equation, together with the sortedness of `a`.

## Traps

- **"Differs" is not "larger".** The guard compares `a[i]` with `r`'s last element by `!=`, but
  strictly increasing needs `<`. The gap is closed only by knowing that `r`'s last element is the
  element scanned last (R3) and that `a` is sorted. Without either part of the R3 invariant, the
  strictly-increasing invariant is "not maintained".
- **The start part of the last-element invariant is needed, though it looks implied.** At `i = 0`
  the element-set invariant says nothing is in `r`, which means `r` is empty, but the verifier does
  not derive `|r| == 0` from "nothing is in `r`" (`assert i == 0 ==> |r| == 0;` at the top of the
  body fails without the start part). So in the first pass it cannot rule out a last element of `r`
  larger than `a[0]`. The explicit start part `i == 0 ==> |r| == 0` supplies the fact; so would an
  `assert |r| > 0 ==> r[|r| - 1] in r;` at the top of the body, which names `r`'s last element and
  lets the element-set invariant rule it out.
- **`r[|r| - 1]` needs `|r| > 0`.** Put `|r| == 0 ||` before the comparison in the guard, and
  `|r| > 0` inside the afterwards part of the R3 invariant, or reading the last element is
  "index out of range".
- **No extensionality step is needed here.** Membership in `a[..i + 1]` splits into `a[..i]` and
  `a[i]` by itself, and `a[..|a|] == a` is seen by itself (R2 probes), so no
  `assert a[..i + 1] == a[..i] + [a[i]];` or `assert a[..|a|] == a;` is needed.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| append one element | `r := r + [v];` | R1 |
| the last element | `r[\|r\| - 1]`, only where `\|r\| > 0` is known | R1 |
| "r holds exactly the scanned elements (that pass P)" | `invariant forall x :: x in r <==> x in a[..i] && P(x)` | R2 |
| membership in a one-longer prefix | nothing: `x in a[..i + 1]` splits by itself | R2 |
| remember r's last element | `invariant i == 0 ==> \|r\| == 0` and `invariant i > 0 ==> \|r\| > 0 && r[\|r\| - 1] == …` | R3 |
| r stays strictly increasing | `invariant forall p, q :: 0 <= p < q < \|r\| ==> r[p] < r[q]`; append only values above the last | R4 |
| turn "differs from the last" into "larger than the last" | a fact about the input (sorted) + the last-element invariant | R3, R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
