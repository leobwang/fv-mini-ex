# M021 · Filter into a fresh array: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
arrays, sequences, slices `s[..k]` and `+` on sequences; M020 (allocating with `new`, unfolding a
last-element recursive function on a prefix). **New here:** an array whose length is a count
computed first, an array slice that equals a sequence, an induction lemma that drops the last
element, and a lemma call that supplies an array index bound.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M021` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | an invariant, `assert` or lemma call that supplies the missing fact |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for `i + 1` | a step in the body (R2), or a stronger invariant |
| this loop invariant could not be proved on entry | the invariant is false before the first pass | fix the start values, or the invariant at `i = 0` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| index out of range | `b[j]` with `j` not known to be in `0 .. b.Length - 1` | a bound in an invariant, or a lemma call before the write (R5) |
| upper bound below lower bound or above length of array | a slice `b[..j]` (here inside an invariant) with `j` not known to be `<= b.Length` | an invariant `j <= b.Length` (or `j <= n` with `n == b.Length`) listed before it |

---

## Part 1 · `FilterPositives`

Statement: return a fresh array `b` whose contents `b[..]` are exactly `Pos(a[..])`, the positive
elements of `a` in order. `b` must have exactly the right length, so count first, then allocate
and fill.

`Pos` is a `ghost function`: contracts, invariants, asserts and lemmas may mention it, but the
method's compiled code cannot call it. So `b` cannot be built from `Pos(a[..])` directly; the loops
compute the count and the elements themselves, and `Pos` appears only in what they prove.

The guide works on its own function `Evens(s)`: the even elements of `s`, in order. Like `Pos`, it
is ghost and peels off the **last** element: `Evens(s)` is `Evens(s[..|s| - 1])`, plus
`[s[|s| - 1]]` when that last element is even.

### Allocating after counting

**R1 · `r := new int[c]`** changes the **context**: afterwards `r.Length == c` and `fresh(r)`. The
length is fixed at that moment; an array never grows. So when the length must be exactly a count,
compute the count first and allocate after it. In the guide the count `c` arrives already
computed, as a parameter with `requires c == |Evens(s)|` (in the exercise, pass 1 computes it). A
first allocation with the upper bound `|s|` stands for a wrong guess; the step allocates again with
the count `c`. Placeholders: `s: seq<int>`, `c: nat` with `c == |Evens(s)|`.

| Experiment | Verifier |
|---|---|
| probe `assert r.Length == \|s\|;` | ✓ known |
| off R1 `r := new int[c];` | ✗ postcondition `ensures fresh(r) && r.Length == \|Evens(s)\|` |
| probe `assert r.Length == c;` | ✓ known |

### Unfolding on a growing prefix

**R2 · `assert s[..k + 1][..k] == s[..k];`** changes the **context**. A recursive function on
sequences that peels off the last element (`Evens` in the guide, `Pos` in the exercise) unfolds
`Evens(s[..k + 1])` by itself, but to `Evens(s[..k + 1][..k])` plus the last element's
contribution. The verifier does not see that `s[..k + 1][..k]` is `s[..k]`. The assert makes it
compare the two sequences element by element (extensionality). After it, `Evens(s[..k + 1])` is
`Evens(s[..k])` plus the last element if it is even. Placeholders: `s: seq<int>`, `k: nat` with
`k < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert Evens(s[..k + 1]) == Evens(s[..k + 1][..k]) + (if s[k] % 2 == 0 then [s[k]] else []);` | ✓ known |
| off R2 `assert s[..k + 1][..k] == s[..k];` | ✗ postcondition `ensures Evens(s[..k + 1]) == Evens(s[..k]) + (if s[k] % 2 == 0 then [s[k]] else [])` |

The probe is the gap: the unfolding happens, but on the wrong text, until the step.

### The array slice as a sequence

**R3 · `invariant r[..i] == t`** (an array slice equal to a sequence) changes the **goal list** like
any invariant. The slice `r[..i]` is the sequence of `r`'s first `i` elements as they are now, so
the invariant says "the part written so far *is* this sequence". Writing `r[i] := v` makes
`r[..i + 1] == r[..i] + [v]` known by itself, and `|r[..i]| == i` is known, so the invariant also
pins down how many elements were written. Placeholders: `s: seq<int>`, `r` of length `|s|`.

| Experiment | Verifier |
|---|---|
| off R3 `invariant r[..i] == s[..i]` | ✗ postcondition `ensures r[..] == s` |
| probe `assert \|r[..i]\| == i;` | ✓ known |
| probe `assert r[..i + 1] == r[..i] + [s[i]];` | ✓ known |
| probe `assert r[..] == r[..\|s\|];` | ✓ known |

### The prefix lemma

**R4 · a recursive lemma call `L(s[..|s| - 1]);`** is a proof by induction on `|s|` that drops the
**last** element, the way `Evens` (and `Pos`) are defined. The call changes the **context** of the
case `|s| > 0`: the lemma's `ensures` at `s[..|s| - 1]` becomes known (the induction hypothesis).
Dafny tries such an induction by itself on simple lemmas; `{:induction false}` switches that off,
so the guide shows the call at work. Placeholders: `s: seq<int>`.

| Experiment | Verifier |
|---|---|
| probe `assert \|Evens(s[..\|s\| - 1])\| <= \|s\| - 1;` | ✗ unknown |
| off R4 `R4_len(s[..\|s\| - 1]);` | ✗ postcondition `ensures \|Evens(s)\| <= \|s\|` |

### Writing within bounds

**R5 · a lemma call before an array write** changes the **context** so the index check passes.
Writing `r[e]` is a goal `0 <= e < r.Length`. When `e` is the length of a spec function's result
(`e == |Evens(s)|` here, `j == |Pos(a[..i])|` in the exercise), nothing relates it to `r.Length`
until a lemma says so: call it just before the write. Placeholders: `s: seq<int>`, `r` with
`r.Length == |s| + 1`, `e: nat` with `e == |Evens(s)|`, `modifies r`.

| Experiment | Verifier |
|---|---|
| probe `assert e < r.Length;` | ✗ unknown |
| off R5 `R4_len(s);` | ✗ index `r[e] := 0;` |

### Worked combinations

**W1 · R2 + R4:** a prefix `s[..i]` has at most `i` even elements, by induction on `i`. Case
`i > 0`: unfold `Evens(s[..i])` one element (R2 with `i - 1` for `k`), then the induction
hypothesis at `i - 1` (R4). Case `i == 0`: `s[..0]` is empty. The exercise's lemma has the same
two steps, but its induction drops the last element of `s` and keeps `i` fixed.

| Experiment | Verifier |
|---|---|
| probe `assert Evens(s[..i]) == Evens(s[..i - 1]) + (if s[i - 1] % 2 == 0 then [s[i - 1]] else []);` | ✗ unknown |
| off W1 `assert s[..i][..i - 1] == s[..i - 1];` | ✗ postcondition `ensures \|Evens(s[..i])\| <= i` |
| off W1 `W1_prefix(s, i - 1);` | ✗ postcondition `ensures \|Evens(s[..i])\| <= i` |

**W2 · R3 + R2 + R5:** copy the even elements of `a`, in order, to the front of a buffer `r` as
long as `a`; `k` counts them. Two indices: `i` reads `a`, `k` writes `r`, and `k` falls behind `i`.
Invariants: a bound so that `r[..k]` makes sense (`k <= a.Length`, not a step: without it the slice
in the next invariant is reported as "upper bound … above length of array"), and the front of `r`
is the answer so far (R3). Body: unfold `Evens` one element (R2), then W1 at `i + 1` gives
`k < r.Length` (R5). After the loop, `a[..a.Length]` is `a[..]`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant r[..k] == Evens(a[..i])` | ✗ postcondition `ensures r[..k] == Evens(a[..])` · ✗ index `r[k] := a[i];` |
| off W2 `assert a[..i + 1][..i] == a[..i];` | ✗ invariant maintained `invariant r[..k] == Evens(a[..i])` · ✗ index `r[k] := a[i];` |
| probe `assert \|Evens(a[..i + 1])\| <= i + 1;` | ✗ unknown |
| off W2 `W1_prefix(a[..], i + 1);` | ✗ index `r[k] := a[i];` |
| off W2 `assert a[..a.Length] == a[..];` | ✗ postcondition `ensures r[..k] == Evens(a[..])` |

Without the slice invariant the write fails too: `k == |Evens(a[..i])|` comes only from the length
of `r[..k]`, and W1 bounds `|Evens(a[..i + 1])|`, not `k`. The exercise's pass 2 has the same
shape with a buffer of exactly the right size, so its bound needs a different lemma (SKELETON
step 3).

## Traps

- **`Pos` is ghost: compiled code cannot call it.** `new int[|Pos(a[..])|]` in the method body is
  rejected before verification ("a call to a ghost function is allowed only in specification
  contexts"). `var s := Pos(a[..]);` makes `s` a ghost variable, so a later `new int[|s|]` or
  `b[i] := s[i]` is rejected too ("ghost variables such as s are allowed only in specification
  contexts"). Compute the count and the elements with loops; mention `Pos` only in invariants,
  asserts and lemmas.
- **The array's length is fixed at `new`** (R1). You cannot allocate first and grow `b` later: count
  in a first pass, then allocate exactly `n`.
- **Writing `b[j]` needs `j < b.Length`**, and `j == |Pos(a[..i])|` says nothing about `b.Length`
  by itself. The prefix lemma, called just before the write, supplies it (R5). Without the call:
  "index out of range".
- **A slice in an invariant needs its bound listed first.** Without `j <= n` the invariant
  `b[..j] == …` is reported as "upper bound below lower bound or above length of array", and the
  write `b[j] := a[i]` as "index out of range".
- **The verifier does not unfold `Pos(a[..i + 1])` by itself** (R2). Without the step, an invariant
  about `Pos(a[..i])` is "not maintained", even though it is true. Both passes need it.
- **The prefix lemma drops the last element of `s`, not of the prefix.** Induct on `|s|` with `i`
  fixed; the case `i == |s|` needs `s[..i] == s` as its own extensionality step.
- **Dafny proves the prefix lemma by automatic induction** even without the recursive call. That is
  fine in the exercise; the guide's lemmas carry `{:induction false}` so that their recursive call
  is a step you can toggle.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a new array of exactly the counted length | count in pass 1, then `b := new int[n];` | R1 |
| unfold a last-element recursive function one step | `assert s[..k + 1][..k] == s[..k];`, first in the loop body | R2 |
| "the part written so far is this sequence" | `invariant b[..j] == F(a[..i])`, after `invariant j <= n` | R3 |
| induction that drops the last element | `lemma L(s) { if \|s\| > 0 { L(s[..\|s\| - 1]); } }` | R4 |
| switch off Dafny's automatic induction | `lemma {:induction false} L(…)` | R4 |
| an index bound that only a lemma knows | call the lemma just before `b[j] := …` | R5 |
| a prefix lemma by induction on `i` (drop the prefix's last element) | `assert s[..i][..i - 1] == s[..i - 1];` then `L(s, i - 1);` | W1 |
| a prefix lemma by induction on `\|s\|` (drop `s`'s last element, `i` fixed) | `assert s[..\|s\| - 1][..i] == s[..i];` then `L(s[..\|s\| - 1], i);` | R4, R2 |
| read index `i`, write index `j <= i` | two invariants: the bound, and `b[..j] == F(a[..i])` | W2 |
| turn `a[..a.Length]` into `a[..]` | `assert a[..a.Length] == a[..];` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
