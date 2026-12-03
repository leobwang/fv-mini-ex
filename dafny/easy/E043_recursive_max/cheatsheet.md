# E043 · Recursive maximum: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is function or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** functions whose body is one expression, `if … then … else …` expressions,
`requires`/`ensures`, a function that calls itself on `s[1..]`, sequences `s`, their length `|s|`
and slices `s[1..]` (all elements but the first), and a `lemma` (a method that is only proof: its
`requires` are its context, its `ensures` its goals). The exercise has no lemma; R4 uses an empty
one only as a place to state `requires` and `ensures`. **New here:** using a recursive function's own
`ensures` through its recursive call, the base case of a function on a nonempty sequence, the let
expression `var m := e; body`, and membership `x in s`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny E043` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on some branch of the body, the value returned does not satisfy that `ensures`, from what the verifier knows there | return a different value on that branch, or add an `ensures` that the recursive call then supplies (R1) |
| function precondition could not be proved (+ related location: the `requires`) | a call, often the recursive one, is made where its `requires` is not known | a base case that sends the bad inputs elsewhere (R2) |
| cannot prove termination; try supplying a decreases clause | a call on an argument that is not smaller, e.g. `F(s)` inside the body of a recursive function `F` | call `F` only on a smaller argument such as `s[1..]` (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `SeqMax`

Statement: for a nonempty sequence `s`, `SeqMax(s)` is at least every element `s[i]`, and it is
itself one of the elements (`SeqMax(s) in s`). It must be defined by recursion.

### The recursive call knows its ensures

**R1 · a recursive function `F`'s `ensures`** changes the **context** at each recursive call. While it
proves `F`'s `ensures` for `s`, the verifier knows `F`'s `ensures` for every recursive call, here
at `s[1..]`: this is induction, done for you. It never knows them for `s` itself; that would be
circular, and a call `F(s)` inside `F` is a termination error. So one `ensures` may lean on
another `ensures` of the same function through the call. `Total(s)` adds up a sequence of
naturals; its second `ensures` ("total 0 means all zeros") needs the first one ("the total is not
negative") at `s[1..]`. Placeholders: `s: seq<nat>`, the result type `int`.

| Experiment | Verifier |
|---|---|
| off R1 `ensures R1_Total(s) >= 0` | ✗ postcondition `ensures R1_Total(s) == 0 ==> forall i :: 0 <= i < \|s\| ==> s[i] == 0` |
| probe `assert R1_Total(s[1..]) >= 0;` | ✓ known |
| probe `assert R1_Total(s) >= 0;` | ✗ termination `assert R1_Total(s) >= 0;` |

Without the first `ensures`, `s[0] + Total(s[1..]) == 0` does not force `s[0] == 0`: the tail's
total might be negative, as far as the verifier knows. In SeqMax each `ensures` is needed at
`s[1..]` to prove the same `ensures` at `s`.

### The base case of a nonempty sequence

**R2 · `if |s| == 1 then … else …`** under `requires |s| > 0` changes the **context** of the else
branch: there `|s| >= 2`, so the recursive call on `s[1..]` meets its `requires |s[1..]| > 0`, and
`s[1]` exists. The empty sequence needs no case: the `requires` rules it out. Placeholders:
`s: seq<int>`, `Last(s)` the last element `s[|s| - 1]`.

| Experiment | Verifier |
|---|---|
| off R2 `if \|s\| == 1 then s[0] else` | ✗ precondition `requires \|s\| > 0` |
| probe `assert \|s[1..]\| > 0;` | ✓ known |

### Naming a value inside an expression

**R3 · the let expression `var y := e; body`** changes the **context** of `body`: there the name
`y` is known to equal `e`. A function body has no statements, so no assignment statement; the `:=`
in a let only names a value inside the expression, so `body` can use it several times without
writing `e` again. The semicolon is part of the expression, and `body` may span lines.
Placeholders: `x: int`, the clamped value `y`. The step `if y > 100 then 100 else` is a use of `y`,
not the let itself: the let gives only `y == e`, which bounds `y` below by 0 (first probe) but not
above (second probe), so the upper bound must come from that comparison. Its off row shows what is
missing without it; the let does not fix that error.

| Experiment | Verifier |
|---|---|
| probe `assert y >= 0;` | ✓ known |
| probe `assert y <= 100;` | ✗ unknown |
| off R3 `if y > 100 then 100 else` | ✗ postcondition `ensures 0 <= R3_Clamp(x) <= 100` |

### Membership

**R4 · `x in s`** says `x` is one of the elements of `s`: `s[i] == x` for some index `i`, with no
index written. It is a fact like any other: in `requires` it adds to the **context**, in `ensures`
it is a **goal**. The verifier knows by itself that an element of a slice `s[1..]` is an element of
`s`, and, with a fact about every `s[i]`, it gets the fact for `x`. Placeholders: `s: seq<int>`
with all elements positive, `x: int`.

| Experiment | Verifier |
|---|---|
| off R4 `requires x in s[1..]` | ✗ postcondition `ensures x in s` |
| probe `assert x in s;` | ✓ known |
| probe `assert x == s[1];` | ✗ unknown |

Without the step, neither `ensures` follows from the remaining `requires` (`x` could be any int),
yet only `x in s` is reported: after a failure the
verifier assumes that `ensures` and goes on, and `x in s` with all elements positive gives `x > 0`.
The last probe: `x` is some element of the tail, but which one is not known.

### Worked combinations

**W1 · R2 + R3 + R1:** `Rises(s)` counts the places where `s` goes up (`s[k] < s[k + 1]`); a
nonempty sequence has fewer rises than elements. Base case: one element, no rise (R2). Otherwise
name the rises of the tail with a let, `var r := Rises(s[1..]);` (R3). Its `ensures` at `s[1..]` is
known, `r < |s| - 1` (R1), and adding at most one rise keeps the bound for `s`.

| Experiment | Verifier |
|---|---|
| off W1 `if \|s\| == 1 then 0 else` | ✗ precondition `requires \|s\| > 0` |
| probe `assert r < \|s\| - 1;` | ✓ known |
| probe `assert r < \|s\| - 2;` | ✗ unknown |

The exercise has the same shape with a different combination at the end: compare `s[0]` with the
tail's value, and both `ensures`, with R4 for the membership one.

## Traps

- **The base case is `|s| == 1`, not `|s| == 0`.** With `requires |s| > 0` an empty-sequence case
  can never run, and the else branch then calls `SeqMax(s[1..])` on a one-element `s`: "function
  precondition could not be proved".
- **The ensures being proved is known only at the recursive calls** (R1), never for `s` itself.
  Asserting it about `SeqMax(s)` inside the body is a termination error.
- **A let is a convenience here, not a proof step.** Writing `SeqMax(s[1..])` twice verifies
  too; the let keeps the body short and readable.
- **Only the first failing `ensures` on a path may be reported.** After an error the verifier
  assumes that clause; fix it and the next one can appear.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| use the function's own `ensures` on the smaller input | nothing: it is known at the call `F(s[1..])` | R1 |
| an `ensures` that needs a helper fact at `s[1..]` | add the helper as another `ensures` of the same function | R1 |
| base case of a nonempty sequence | `requires \|s\| > 0`, then `if \|s\| == 1 then s[0] else …` | R2 |
| name a value inside a function body | `var m := F(s[1..]); body using m` | R3 |
| "x is one of the elements" | `x in s` (no index) | R4 |
| from the tail to the whole sequence | `x in s[1..]` gives `x in s` by itself | R4 |
| the larger of two values | `if a >= b then a else b` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
