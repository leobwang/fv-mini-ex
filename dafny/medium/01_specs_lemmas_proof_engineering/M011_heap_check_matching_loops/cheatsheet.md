# M011 · Heap check: matching loops: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
arrays and `a[..]`; triggers, explicit `{:trigger …}` and forall statements (M010); induction by a
recursive lemma call (M001). **New here:** the matching-loop warning and what an explicit trigger
does about it, a loop that checks a quantified property and returns early, a lemma that recurses
on a computed index (the parent), and a forall statement whose block calls a lemma.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails) or the errors or warning it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M011` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| Warning: Triggers were added to this quantifier that may introduce matching loops … then "Compilation failed because warnings were found and --allow-warnings is false" | Dafny's heuristic judged that the trigger it picked, say `a[k]`, matches a term that each instance creates, such as `a[(k - 1) / 2]`, so one instance fires the next; warnings are errors here, so the file fails although every proof went through. The heuristic warns for some index shapes and not others (Traps) | an explicit `{:trigger a[k]}` right after `forall k` (R1, W1) |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at that return does not imply that `ensures` | an invariant (R2), or a lemma call that supplies the missing fact (R3) |
| Verification out of resource (+ the name of the lemma) | the verifier ran out of its budget before finishing; here, a matching loop kept unrolling a chain it could not close | supply the fact it was hunting for, usually a lemma call (R4); do not raise the limit |
| possible violation of postcondition of forall statement | the block of a `forall` statement does not prove its `ensures` | the lemma call at the forall's variable (R4) |
| cannot prove termination; try supplying a decreases clause | a recursive call is not shown to make the measure smaller | a guard that stops where the argument stops shrinking (R3) |
| assertion might not hold | the asserted fact is not known at that point | the step that would supply it |

All the termination messages are kind `termination` in the experiment tables.

---

## Part 1 · `CheckHeap`

Statement: return `true` exactly when `a[..]` is a max-heap: every element at index `i > 0` is at
most its parent, the element at `(i - 1) / 2`.

### Matching loops and explicit triggers

**R1 · a matching loop and an explicit `{:trigger}`** changes the **context**. With trigger
`s[k]`, the instance at `k := t` is added when a term `s[t]` occurs, and that instance contains the
term `s[(t + 1) / 2]`, which matches the trigger again: one instance breeds the next. Dafny notices
and warns ("Triggers were added to this quantifier that may introduce matching loops"), an error
under the checker (first probe). The check is a heuristic: it warns for this shape and for
`(k - 1) / 2`, but not for every parent index (Traps). Writing `{:trigger s[k]}` yourself silences the warning but keeps
the loop: it says "I know, and I accept it". Here the loop is useful: from one mention of `s[9]`
the verifier chains `9 -> 5 -> 3 -> 2 -> 1` by itself (second probe). For an index `j` it knows
nothing about, the chain has no end it can see and it gives up (third probe); that needs induction
(R3). Placeholders: `UpHalf(s)` says `s[(k + 1) / 2] <= s[k]` for `1 < k < |s|`, with
`{:trigger s[k]}`.

| Experiment | Verifier |
|---|---|
| probe `ghost predicate R1_NoTrigger(s: seq<int>) { forall k :: 1 < k < \|s\| ==> s[(k + 1) / 2] <= s[k] }` | ✗ the warning "Triggers were added to this quantifier that may introduce matching loops" (an error here) |
| probe `assert s[1] <= s[9];` | ✓ known |
| probe `assert s[1] <= s[j];` | ✗ unknown |

The same holds for `IsHeap`: `s[0] >= s[6]` and even `s[0] >= s[100]` verify with an empty body,
because the loop walks up to the root. Only an arbitrary index needs a proof.

### A loop that checks a property

**R2 · a loop that checks a quantified property and returns early** changes the **goal list**.
The postcondition `ok <==> forall k :: …` gives one goal per return. At `return false` the property
must fail: the element that failed the test is the counterexample, and the test already mentions
it, so its instance fires with no help (first probe). At the final `return true` the property must
hold, and only the invariant "every index scanned so far passes" carries that out of the loop.
Placeholders: `R2_NoZero(a)` returns whether no element of `a` is `0`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant forall k :: 0 <= k < i ==> a[k] != 0` | ✗ postcondition `ensures ok <==> forall k :: 0 <= k < a.Length ==> a[k] != 0` |
| probe `assert !(forall k :: 0 <= k < a.Length ==> a[k] != 0);` | ✓ known |
| probe `assert forall k :: 0 <= k < a.Length ==> a[k] != 0;` | ✓ known |

The postcondition error points at the `ensures` and at the final `return true;`: the early return
is fine without the invariant.

### Worked combination

**W1 · R1 + R2:** check whether `a[..]` satisfies `UpHalf`. One loop over every index, returning
`false` at the first index that fails the test (R2). Invariant: every index scanned so far passes,
which is `UpHalf`'s body over `a` with `|s|` replaced by `i` (R2). It mentions `a[k]` and
`a[(k + 1) / 2]`, so it needs the explicit trigger (R1): the probe adds the same invariant without
one.

| Experiment | Verifier |
|---|---|
| off W1 `invariant forall k {:trigger a[k]} :: 1 < k < i ==> a[(k + 1) / 2] <= a[k]` | ✗ postcondition `ensures ok <==> UpHalf(a[..])` |
| probe `invariant forall k :: 1 < k < i ==> a[(k + 1) / 2] <= a[k]` | ✗ the warning "Triggers were added to this quantifier that may introduce matching loops" (an error here) |

`CheckHeap` follows W1's pattern on the heap's parent; its SKELETON gives the order.

## Part 2 · `RootMax`

Statement: in a non-empty heap, the root `s[0]` is `>=` every element.

### Induction along a computed index

**R3 · a lemma that calls itself at a computed smaller index, `L(s, (k + 1) / 2);`** changes the
**context**: `L`'s `ensures` at that index become known (the induction hypothesis). The recursion
is not `k - 1`, but Dafny's default measure (the arguments, here `k`) still works: `(k + 1) / 2 < k`
whenever `k > 1`, which the `if` guarantees, so no `decreases` clause is needed. The guard must stop
where the index stops shrinking: at `k = 1`, `(k + 1) / 2` is `1` again (last probe). Dafny's
automatic induction does not find this proof by itself: without the call the lemma fails.
Placeholders: `R3_Down(s, k)` says `s[1] <= s[k]` for `1 <= k < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert s[(k + 1) / 2] <= s[k];` | ✓ known |
| probe `assert s[1] <= s[(k + 1) / 2];` | ✗ unknown |
| off R3 `R3_Down(s, (k + 1) / 2);` | ✗ postcondition `ensures s[1] <= s[k]` |
| probe `lemma R3_Stuck(s: seq<int>, k: int) requires UpHalf(s) && 1 <= k < \|s\| ensures s[1] <= s[k] { if k > 0 { R3_Stuck(s, (k + 1) / 2); } }` | ✗ termination `R3_Stuck(s, (k + 1) / 2);` |

The first probe is one instance of `UpHalf` (the goal mentions `s[k]`); the second is what the
recursive call adds.

### A forall statement that calls the lemma

**R4 · a forall statement whose block calls a lemma, `forall k | R(k) ensures Q(k) { L(k); }`**,
changes the **goal**: `Q(k)` is proved for one arbitrary `k` in the range, using `L` at that `k`,
and then `forall k :: R(k) ==> Q(k)` is known. Without the call the block is empty, and the matching
loop of R1 keeps unrolling the chain from the arbitrary `k` until the verifier runs out of
resources: that is what a matching loop costs. Placeholders: `R4_All(s)` says `s[1] <= s[k]` for
every `1 <= k < |s|`.

| Experiment | Verifier |
|---|---|
| off R4 `R3_Down(s, k);` | ✗ out of resource `lemma R4_All(s: seq<int>)` |

`RootMax` combines R3 and R4 on the heap's parent; its SKELETON gives the order.

## Traps

- **Warnings are errors.** `CheckHeap`'s invariant written without a trigger verifies, but Dafny
  warns about the matching loop, and the checker treats the warning as an error ("Compilation
  failed because warnings were found"). W1's probe shows the same thing on `UpHalf`'s invariant;
  the fix is W1's: choose the trigger yourself. The same goes for any other quantifier you write
  over `(k - 1) / 2`, such as a compiled `forall` expression.
- **No warning does not mean the chaining works.** The matching-loop check is a heuristic. It
  warns for `s[(k - 1) / 2]` and `s[(k + 1) / 2]`, but not for `s[k / 2]`, which is also a parent
  index, nor for `s[k - 1]`. There Dafny picks a trigger by itself, silently, and the free chaining
  of R1 does not happen: from `forall k :: 0 < k < |s| ==> s[k / 2] >= s[k]`, the fact
  `s[1] >= s[8]` does not verify with an empty body.
- **The explicit trigger does not remove the loop.** It only accepts it. The loop is tolerable here
  because every chain ends at the root (the index shrinks), and it even helps: fixed indices need no
  proof (R1). Its cost shows when the verifier hunts for a fact it cannot reach: an empty forall
  block in `RootMax` gives "Verification out of resource (RootMax)", not a named error (R4).
- **Other triggers.** `{:trigger a[(k - 1) / 2]}` also silences the warning and verifies. Hiding the
  parent behind a function, `a[Parent(k)]` with `function Parent(k: int): int { (k - 1) / 2 }`,
  makes the warning go away but breaks the proof: Dafny then picks the trigger `Parent(k)`, which
  `IsHeap` never mentions, and the final `return true` fails with "a postcondition could not be
  proved on this return path".
- **Accepted shortcuts.** The invariant `IsHeap(a[..i])` also verifies: `IsHeap` already carries
  the trigger. So does a one-line body that assigns a compiled `forall` expression to `b`, provided
  that quantifier carries the trigger too. Both still rely on the trigger decision; the SKELETON's
  loop is the route the guide teaches.
- **Write the counterexample test with `i > 0`.** `for i := 1 to a.Length` fails on an empty array
  ("lower bound must not exceed upper bound"); start at 0 and test `i > 0 && …`.
- **A fixed index is not an arbitrary one.** `s[0] >= s[100]` verifies by itself (the loop chains
  100 -> 49 -> 24 -> 11 -> 5 -> 2 -> 0), but `s[0] >= s[i]` for a variable `i` needs the induction
  (R3).
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| silence a matching-loop warning, knowingly | `forall k {:trigger a[k]} :: … a[f(k)] … a[k] …` | R1, W1 |
| a fact at a fixed index of a looping quantifier | nothing: the loop chains it (`s[1] <= s[9]`) | R1 |
| check a quantified property in a loop | `for i := 0 to n invariant forall k :: 0 <= k < i ==> P(k) { if !P(i) { return false; } } return true;` | R2, W1 |
| induction along a computed index | `if k > 1 { L(s, (k + 1) / 2); }` (the default measure works when the index shrinks) | R3 |
| a guard for that recursion | stop where the index stops shrinking (`k > 1` for `(k + 1) / 2`: at `k = 1` it is `1` again) | R3 |
| a lemma for every index | `forall k \| R(k) ensures Q(k) { L(s, k); }` | R4 |
| out of resource with an empty block | a matching loop is unrolling; add the lemma call | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
