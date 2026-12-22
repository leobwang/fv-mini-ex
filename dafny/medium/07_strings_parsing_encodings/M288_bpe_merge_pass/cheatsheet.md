# M288 · One BPE merge pass: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method or lemma **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, sequences
and slices `s[..k]`, `s[k..]`, recursive functions, and a lemma that calls itself. **New here:** an
invariant about the work that is still to do, a loop that steps by 1 or 2, an append lemma for a
function that peels the last element, and an induction with a function's own cases.

**Words.** A **tokenizer** turns text into a list of numbers. A **token id** is such a number (a
`nat`), and the **vocabulary** `vocab` gives its bytes: `vocab[t]`, where a byte is an int in 0 .. 255.
`InVocab(vocab, ids)` says that every id in `ids` is an index of `vocab`. **Decoding** a list of ids
glues their bytes together; `Decode` is defined from the last id, as a detokenizer appends to its
output buffer. **BPE** (byte-pair encoding) builds long tokens out of short ones: a **merge** replaces a
pair of neighbouring ids `a, b` by one id `m` whose bytes are those of `a` followed by those of `b`.
One **merge pass** does this from left to right without overlaps: with `a = 1`, `b = 2`, `m = 9`,
`[1, 2, 3, 1, 2]` becomes `[9, 3, 9]`. With `a = b = 1`, `[1, 1, 1]` becomes `[9, 1]`: the middle 1
is already used up.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M288` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| out-parameter 'r', which is subject to definite-assignment rules, might be uninitialized at this return point | the method can return without assigning `r`. The untouched stub of `MergePass` gives this | assign it first: `r := [];`. Then the postcondition error takes its place |
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what is known at the end of that path does not imply that `ensures`. In a lemma the error marks the branch that fails | a loop: the remaining-work invariant (R1). A lemma: the recursive call, a helper call or an `assert` in that branch (R5, R6, R7) |
| this invariant could not be proved to be maintained by the loop | invariant + guard, then one pass of the body, do not give the invariant again | the wrong form of invariant (R1), or a step that does not match what was emitted (R2) |
| cannot prove termination; try supplying a decreases clause for the loop | one pass of the body need not bring the loop closer to its end | move the position forward on every path (R2) |
| lower bound out of range | a slice `s[i..]` where `i <= \|s\|` is not known | the bound, as an invariant of its own, first (R1) |
| index out of range | `s[j]` with `j` not known to be below `\|s\|` | the bounds test to the left of the read (R3) |
| function precondition could not be proved (+ related location: the `requires`) | a function is applied where its `requires` is not known | the same `requires` on your lemma (R4) |
| a precondition for this call could not be proved (+ related location: the `requires`) | a lemma is called where its `requires` is not known | first the call that supplies the fact (R7) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `MergePass`

Statement: return `ApplyMerge(ids, a, b, m)`, computed by one loop. `ApplyMerge` is a `ghost
function`: specs and invariants may use it, compiled code may not. It peels the front of the list,
one id or two at a time.

### The invariant

**R1 · a remaining-work invariant `out + F(s[i..]) == F(s)`** changes the **goal list**. It says:
what is written so far, followed by what `F` still has to produce from position `i` on, is the whole
answer. It holds at the start (`out` is empty, `s[0..]` is `s`). One pass moves one unfolding of
`F(s[i..])` into `out`: `F` peels the front, so the verifier sees this with no `assert`. After the
loop `s[i..]` is empty and `out` is the answer. The slice `s[i..]` needs `i <= |s|`, so that bound is
an invariant too, written first. Placeholders: `Evens(s)`, the even elements of `s` in order, for
`F`.

| Experiment | Verifier |
|---|---|
| probe `invariant \|s[i..]\| <= \|s\|` | ✗ lower bound out of range, on the slice s[i..] |
| off R1 `invariant out + Evens(s[i..]) == Evens(s)` | ✗ postcondition `ensures out == Evens(s)` |
| probe `invariant out == Evens(s[..i])` | ✗ invariant maintained `invariant out == Evens(s[..i])` |
| probe `assert Evens(s[i..]) == [];` | ✓ known |

The first probe stands above the bound: an invariant may use only the invariants written before it.
Without the bound anywhere, the remaining-work invariant itself gets that error. The probe with
`s[..i]` is the form most loops use ("`out` is right for the scanned part"). It is
true, but growing `s[..i]` at the back does not match a function that peels the front, so the
verifier cannot carry it through one pass. For two-element steps there is a second reason (R2).

**R2 · `i := i + 2` under that invariant** changes the **goal**. After the step the invariant is
about `s[i + 2..]`, the list that a function using up two elements recurses on. Emit one result,
then step over exactly the elements it used up. Placeholders: `PairSums(s)`, which is `s[0] + s[1]`,
`s[2] + s[3]`, and so on; a last single element is dropped.

| Experiment | Verifier |
|---|---|
| probe `assert i + 2 <= \|s\|;` | ✓ known |
| probe `i := i + 1; continue;` | ✗ invariant maintained `invariant out + PairSums(s[i..]) == PairSums(s)` |
| off R2 `i := i + 2;` | ✗ termination `while i + 1 < \|s\|` |
| probe `assert PairSums([1, 2]) == [3];` | ✓ known |
| probe `assert PairSums([1, 2][..1]) + PairSums([1, 2][1..]) == [3];` | ✗ unknown |
| probe `assert PairSums([1, 2][..1]) + PairSums([1, 2][1..]) == [];` | ✓ known |

The second probe steps by 1 instead of 2 (`continue` skips the step below it): `out` holds the sum of
two elements, but only one of them was stepped over, so the invariant fails. With no step at all, the
loop never ends, and that is the one error Dafny reports.

The last three probes show what a cut does: between the two elements of a pair, it loses the pair.
So the answer for `s[..i]` followed by the answer for `s[i..]` need not be the answer for `s`. The
remaining-work invariant makes no claim about `s[..i]`.

### The test in the body

**R3 · `A && B`** changes the **context**: `A` is known while `B` is checked, never the other way
round. So the test that position `i + 1` exists stands to the left of the read `s[i + 1]`.
Placeholders: a list `s`, a position `i < |s|`.

| Experiment | Verifier |
|---|---|
| probe `same := s[i] == s[i + 1] && i + 1 < \|s\|;` | ✗ index `same := s[i] == s[i + 1] && i + 1 < \|s\|;` |
| off R3 `i + 1 < \|s\| &&` | ✗ index `s[i] == s[i + 1];` |

---

## Part 2 · `MergePreservesDecode`

Statement: if every id is in the vocabulary and `vocab[m] == vocab[a] + vocab[b]`, then the merged
list is in the vocabulary too, and it decodes to the same bytes. The first `ensures` comes first
because the second applies `Decode` to the merged list, and `Decode` requires `InVocab`.

`ApplyMerge` works at the front of the list and `Decode` at the back. The bridge is a lemma you
state yourself: what `Decode` gives on two lists glued together.

### The append lemma

**R4 · a function with `requires`, used in a lemma's statement,** changes the **goal list**: every
application must have its `requires` known, in the `ensures` too. So the lemma asks for the same
condition on each list it mentions. The condition for `u + v` then follows by itself.
Placeholders: `Halves(s)`, every element divided by 2, which requires `AllEven(s)`.

| Experiment | Verifier |
|---|---|
| off R4 `requires AllEven(u) && AllEven(v)` | ✗ precondition `ensures \|u\| == 0 ==> Halves(u + v) == Halves(v)` · ✗ precondition `ensures \|u\| == 0 ==> Halves(u + v) == Halves(v)` |
| probe `assert AllEven(u + v);` | ✓ known |

The two errors are the two applications, `Halves(u + v)` and `Halves(v)`.

**R5 · an append lemma, by induction on the list at the back,** changes the **context** of whoever
calls it: `F(u + v)` in terms of `F(u)` and `F(v)`. Its own proof follows `F`. When `F` peels the
last element, the last element of `u + v` is `v`'s, so the recursive call keeps `u` and shortens
`v`. Each case needs one extensionality step (`assert` of an equation between lists, which makes the
verifier compare them element by element): with `v` empty, `u + v` is `u`; otherwise, `u + v` without
its last element is `u` followed by `v` without its last element. Placeholders: `Rev(s)`, the list
backwards. `Rev` swaps the order, so `Rev(v)` comes first; a function that keeps the order has the
part for `u` first.

| Experiment | Verifier |
|---|---|
| off R5 `assert u + v == u;` | ✗ postcondition `ensures Rev(u + v) == Rev(v) + Rev(u)` |
| probe `assert Rev(u + v[..\|v\| - 1]) == Rev(v[..\|v\| - 1]) + Rev(u);` | ✗ unknown |
| off R5 `R5_append(u, v[..\|v\| - 1]);` | ✗ postcondition `ensures Rev(u + v) == Rev(v) + Rev(u)` |
| off R5 `assert (u + v)[..\|u + v\| - 1] == u + v[..\|v\| - 1];` | ✗ postcondition `ensures Rev(u + v) == Rev(v) + Rev(u)` |

The probe is the induction hypothesis: unknown before the recursive call, which supplies it.

**R6 · an append lemma used on a list `s` that is not written as a sum** changes the **context** in
two steps. The call gives `F` of the text `[s[0], s[1]] + t`. The `assert` says that this text is
`s`, and then the fact is about `F(s)`. Placeholders: `s` with at least two elements, `t == s[2..]`.

| Experiment | Verifier |
|---|---|
| off R6 `R5_append([s[0], s[1]], t);` | ✗ postcondition `ensures Rev(s) == Rev(t) + Rev([s[0], s[1]])` |
| probe `assert Rev([s[0], s[1]] + t) == Rev(t) + Rev([s[0], s[1]]);` | ✓ known |
| probe `assert Rev(s) == Rev(t) + Rev([s[0], s[1]]);` | ✗ unknown |
| off R6 `assert s == [s[0], s[1]] + t;` | ✗ postcondition `ensures Rev(s) == Rev(t) + Rev([s[0], s[1]])` |

### The induction

**R7 · a recursive lemma call in each case of a function** changes the **context**: the lemma's
`ensures` hold of the list in the call. Copy the function's cases, and in each one call the lemma on
the list that the function recurses on (`s[2..]` here, because `PairSums` uses up two elements). The
verifier unfolds the function by itself; the fact about the shorter list is what it lacks. The
lemma carries `{:induction false}`, so nothing supplies that fact but your call. Placeholders:
`|PairSums(s)| == |s| / 2`.

| Experiment | Verifier |
|---|---|
| probe `assert \|PairSums(s)\| == 1 + \|PairSums(s[2..])\|;` | ✓ known |
| probe `assert \|PairSums(s[2..])\| == \|s[2..]\| / 2;` | ✗ unknown |
| off R7 `R7_cases(s[2..]);` | ✗ postcondition `ensures \|PairSums(s)\| == \|s\| / 2` |

### Worked combination

**W1 · R5 + R6 + R7:** two functions that work at opposite ends of a list agree. `Flip` and `Rev`
both give the list backwards; `Flip` peels the first element and `Rev` the last. The induction
follows `Flip` (R7). That settles `Flip(s)`. `Rev(s)` is still unknown, because `Rev` does not unfold
at the front: the append lemma splits it there (R5, R6).

| Experiment | Verifier |
|---|---|
| off W1 `W1_two_ends(s[1..]);` | ✗ postcondition `ensures Flip(s) == Rev(s)` |
| probe `assert Flip(s) == Rev(s[1..]) + [s[0]];` | ✓ known |
| probe `assert Rev(s) == Rev(s[1..]) + [s[0]];` | ✗ unknown |
| off W1 `R5_append([s[0]], s[1..]);` | ✗ postcondition `ensures Flip(s) == Rev(s)` |
| off W1 `assert s == [s[0]] + s[1..];` | ✗ postcondition `ensures Flip(s) == Rev(s)` |

In the exercise both sides of the equation are a `Decode`, so each case needs the append lemma twice:
once for the merged list and once for `ids`.

## Traps

- **The scanned-part invariant is true but not provable alone.** `r == ApplyMerge(ids[..i], a, b, m)`
  fails with "this invariant could not be proved to be maintained by the loop". It also allows an `i`
  between an `a` and the `b` after it. Your loop never stops there, but the invariant does not say
  so, and from there one pass breaks it: with `a = 1`, `b = 2`, `m = 9`, the merge of `[1]` is `[1]`
  and the merge of `[1, 2]` is `[9]`. Say what is left, not what is done (R1, R2).
- **`ApplyMerge` is ghost.** `r := ApplyMerge(ids, a, b, m);` is rejected before verification: "a call
  to a ghost function is allowed only in specification contexts".
- **Two ways around the loop verify, and skip the exercise.** A `MergePass` that calls itself on
  `ids[2..]` or `ids[1..]` needs no invariant. A compiled copy of `ApplyMerge`, with a lemma that the
  two are equal, needs no loop. `./check` accepts both; the review rule in the GOAL does not.
- **`{:induction false}` on every lemma you add.** `MergePreservesDecode` carries it. Without the
  attribute Dafny finds the induction hypotheses by itself: both recursive calls could be left out,
  and so could the one in the append lemma. (Empty bodies would still fail.)
- **Induction on the wrong list.** An append lemma for `Decode` that shortens `u` from the front fails
  with "a postcondition could not be proved on this return path": `Decode` does not unfold there.
  Shorten `v` from the back (R5).
- **The recursive call comes first.** The helper call on the merged list needs `InVocab` of the
  merged rest, and only the recursive call supplies it. In the other order: "a precondition for this
  call could not be proved".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| an invariant for a function that peels the front | `invariant out + F(s[i..]) == F(s)` | R1 |
| the slice `s[i..]` in range | `invariant i <= \|s\|`, first | R1 |
| use up two elements in one pass | emit one result, then `i := i + 2;` | R2 |
| read the next element safely | `i + 1 < \|s\| && s[i + 1] == …` | R3 |
| state a lemma about a function with `requires P` | `requires P(u) && P(v)` | R4 |
| `F(u + v)` for an `F` that peels the last element | a lemma by induction on `v`: `L(u, v[..\|v\| - 1]);` | R5 |
| its two list equations | `assert u + v == u;` and `assert (u + v)[..\|u + v\| - 1] == u + v[..\|v\| - 1];` | R5 |
| use it on a list `s` | `L([s[0], s[1]], t);` then `assert s == [s[0], s[1]] + t;` | R6 |
| an induction hypothesis under `{:induction false}` | a recursive call, on the list the function recurses on | R7 |
| functions that work at opposite ends | induction along the front one, append lemma for the back one | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
