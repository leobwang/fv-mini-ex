# E139 · Block bitmap as a set: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is the method, function or lemma
**Rn** there. Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods with `requires`/`ensures`, arrays and their contents `a[..]`,
sets, and the set comprehension `set x | R` (E013). **New here:** a set comprehension as the
*meaning* of a bitmap, ghost functions, `modifies` and `old(a[..])` in a set-valued `ensures`,
and sizes of sets built with `+ {x}` and `- {x}`. Also the block model that this topic's
bitmap and fsck problems share: a disk has `NB = 16` blocks numbered `0 .. NB - 1`, a **block
bitmap** is a `seq<bool>` or `array<bool>` of length `NB`, `bm[b]` true means block `b` is
**allocated** (in use), and the ghost function `Used` turns a bitmap into the set of allocated
block numbers.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a quoted message for a probe that is rejected on purpose |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E139` checks that. To try a SKELETON
checkpoint, edit a copy of `problem.dfy` and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, pointing at the method body (+ related location: the set `ensures`) | after the body, the set of allocated blocks is not the one the `ensures` names | write the right value into the right entry of `bm` (R2) |
| a postcondition could not be proved on this return path (+ related location: a size `ensures`) | the size of `A + {x}` (or `A - {x}`) is not known, because `x` might already be in `A` (or not in it) | the `requires` that says so (R3); in the exercise it is frozen |
| index out of range, pointing at `s[k]` in a comprehension | `k` is bounded, but `s` is not known to be that long | a `requires \|s\| == …` on the function (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |
| assignment might update an array element not in the enclosing context's modifies clause | the method writes an array its `modifies` does not list | list it in `modifies` (the exercise's `modifies bm` is frozen) |
| a call to a ghost function is allowed only in specification contexts | compiled code calls a ghost function such as `Used` | change the bitmap in code; leave `Used` to the specs (R2) |
| the result of a set comprehension must be finite, but Dafny's heuristics can't figure out how to produce a bounded set of values for 'b' | the range of `set b \| R` does not bound `b` (a resolution error: nothing is verified) | a typed bound variable `b: nat` and a bound `b < NB` (Traps) |

---

## Part 1 · `MarkUsed`

Statement: the bitmap `bm` has `bm.Length == NB`, block `b < NB` is free (`!bm[b]`), and
`MarkUsed` allocates it. Afterwards the set of allocated blocks is the old set plus `b`, and the
number of allocated blocks has gone up by one. Both are stated through `Used`, the frozen ghost
function `Used(bm) = set b: nat | b < NB && bm[b]`: the method sees the bitmap, the `ensures`
sees the set.

### The bitmap's meaning

**R1 · a set comprehension as the meaning of a bool sequence**, `set k: nat | k < N && s[k]`,
changes the **context**: for every `c` the verifier knows `c in Taken(s) <==> c < SEATS && s[c]`,
with no step. The conjunct `k < SEATS` bounds `k`, so the set is finite, and together with
`requires |s| == SEATS` it keeps `s[k]` in range. The **size** `|Taken(s)|` is not known: nothing
ties it to how many entries are true. A `ghost function` may be used in specs, asserts and
lemmas only. Placeholders: the guide's row of `SEATS = 8` theatre seats, a booking chart
`s: seq<bool>` (`s[k]` true when seat `k` is booked), and its meaning `Taken(s)`, the set of
booked seat numbers; the probes sit in `R1_members(s)`, with seat 2 booked and seat 3 free.

| Experiment | Verifier |
|---|---|
| off R1 `requires \|s\| == SEATS` | ✗ index `set k: nat \| k < SEATS && s[k]` |
| probe `assert 2 in Taken(s);` | ✓ known |
| probe `assert 3 !in Taken(s);` | ✓ known |
| probe `assert 8 !in Taken(s);` | ✓ known |
| probe `assert \|Taken(s)\| >= 1;` | ✗ unknown |

Members are known in both directions, seats outside `0 .. 7` included. The last probe is the
gap R3 closes: the set contains seat 2, yet its size is not known to be at least 1. So the
exercise's count `ensures` is never proved by counting `true` entries; it comes from the set
equation and the size rules of R3. `Used` is R1's `Taken` with `NB` for `SEATS`.

### One write, before and after

**R2 · one write `a[k] := v` in a method with `modifies a`** changes the **context**: afterwards
`a[..] == old(a[..])[k := v]`, where `old(e)` is the value of `e` when the method started. So an
`ensures` can compare the meaning after the call, `Taken(a[..])`, with the meaning before,
`Taken(old(a[..]))`. Writing an array that `modifies` does not list is an error, and a ghost
function cannot be called from compiled code: the code changes the chart, never the set.
Placeholders: `R2_write(a, b, k)`, two charts `a b: array<bool>` of length `SEATS`, `modifies a`
only, seat `k < SEATS`; the probes sit after `a[k] := true;`.

| Experiment | Verifier |
|---|---|
| probe `assert a[..] == old(a[..])[k := true];` | ✓ known |
| probe `assert a[..] == old(a[..]);` | ✗ unknown |
| probe `b[0] := true;` | ✗ "assignment might update an array element not in the enclosing context's modifies clause" |
| probe `a[0] := k in Taken(a[..]);` | ✗ "a call to a ghost function is allowed only in specification contexts" |

The last two are rejected on purpose. The last one is the reason the exercise has no shortcut:
code cannot read `Used`, let alone assign it.

### Set equations and sizes

**R3 · set equations and sizes** change the **goal**. An equation between sets, `A == B + {x}`,
is proved member by member with no step. A size is known only through the operators:
`|A + {x}| == |A| + 1` needs `x !in A`, and `|A - {x}| == |A| - 1` needs `x in A`. Placeholders:
`A: set<nat>`, `x: nat`, in the lemmas `R3_add` and `R3_remove`.

| Experiment | Verifier |
|---|---|
| off R3 `requires x !in A` | ✗ postcondition `ensures \|A + {x}\| == \|A\| + 1` |
| probe `assert (A + {x}) - {x} == A;` | ✓ known |
| off R3 `requires x in A` | ✗ postcondition `ensures \|A - {x}\| == \|A\| - 1` |
| probe `assert (A - {x}) + {x} == A;` | ✓ known |

The two steps are why the exercise's `requires` say `!bm[b]` and `bm[b]`: allocating a block
that is already allocated would leave the set, and so the count, unchanged.

### Worked combination

**W1 · R1 + R2 + R3:** book two neighbouring seats `k` and `k + 1`. The chart changes in two
entries, its meaning gains two seats, and the booked count goes up by 2 only when both seats
were free.

| Experiment | Verifier |
|---|---|
| off W1 `requires !a[k] && !a[k + 1]` | ✗ postcondition `ensures \|Taken(a[..])\| == \|Taken(old(a[..]))\| + 2` |
| probe `assert Taken(a[..]) == Taken(old(a[..])) + {k};` | ✓ known |

The probe sits between the two writes: after one write the meaning has gained one seat, with no
step. Without the `requires`, only the count fails: the set equation holds either way.
`MarkUsed` is W1 with one block instead of two seats.

## Part 2 · `MarkFree`

Statement: the mirror image. Block `b < NB` is allocated (`bm[b]`), and `MarkFree` releases it:
the set loses `b` and the count goes down by one.

### Worked combination

**W2 · R2 + R3 with `-`:** move a booking from seat `i` to seat `j`. The meaning loses `i` and
gains `j`; the count stays the same only when `j` was free.

| Experiment | Verifier |
|---|---|
| off W2 `requires !a[j]` | ✗ postcondition `ensures \|Taken(a[..])\| == \|Taken(old(a[..]))\|` |
| probe `assert Taken(a[..]) == Taken(old(a[..])) - {i};` | ✓ known |

The probe sits after the first write, `a[i] := false;`: the meaning has lost seat `i`. That
half of W2 is `MarkFree`.

## Traps

- **`Used` is ghost.** `bm[b] := b !in Used(bm[..]);` is rejected before verification ("a call
  to a ghost function is allowed only in specification contexts"). Write a plain `bool` into
  the bitmap; the `ensures` are about the set.
- **The wrong value or the wrong entry.** Writing into `bm[b]` the value the other method
  writes, or leaving the body empty, gives "a postcondition could not be proved on this return
  path" on the set `ensures`. Only that one is reported: a failed `ensures` is assumed
  afterwards, and the count follows from it.
- **The count needs the `requires`.** `|A + {x}| == |A| + 1` holds only for `x !in A` (R3). The
  frozen `!bm[b]` (in `MarkUsed`) and `bm[b]` (in `MarkFree`) are what make the count
  `ensures` true; double allocation would leave the count unchanged.
- **The size of a comprehension is not known by itself** (R1's last probe). Counting comes from
  set equations and the size rules for `+ {x}` and `- {x}`, never from looking at the entries.
- **Bound variables in this topic's specs carry a type.** `set b | b < NB && bm[b]` (no `: nat`)
  makes `b` an `int`, unbounded below, and the file does not resolve: "the result of a set
  comprehension must be finite, but Dafny's heuristics can't figure out how to produce a
  bounded set of values for 'b'". The same goes for dropping `b < NB`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| the meaning of a bitmap | `ghost function Used(s: seq<bool>): set<nat> requires \|s\| == N { set b: nat \| b < N && s[b] }` | R1 |
| is block `c` allocated? (in specs) | `c in Used(s)`, which is `c < N && s[c]` | R1 |
| the bitmap after and before a method | `Used(bm[..])` and `Used(old(bm[..]))` | R2 |
| what one write does to the contents | `a[..] == old(a[..])[k := v]` (known with no step) | R2 |
| permission to write the bitmap | `modifies bm` (in the signature) | R2 |
| the set gains or loses one element | `A + {x}`, `A - {x}`; equations proved member by member | R3 |
| the size after gaining or losing `x` | `\|A\| + 1` needs `x !in A`; `\|A\| - 1` needs `x in A` | R3 |
| allocate / free block `b` | change entry `b` of the bitmap, never the set | W1, W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
