# M248 · Iterative path walk: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `while` loops with invariants, sequences
and slices `s[i..]`, datatypes and `match`, maps (`k in m`, `m[k]`). **New here:** the file-system
model of this topic (inode table, `Lookup`, `Walk`), a bound invariant for a `while` loop, the
"what is left gives the same answer" invariant for a front-recursive spec function, `return` inside
a loop, and `match` on the result of a compiled function.

**The model.** `type Ino = nat` (an inode number), `type Name = string` (one path component), and
`const ROOT: Ino := 0` (the root directory). `datatype Option<T> = None | Some(v: T)`: Dafny's
standard library is not available here, so the problem defines its own. An inode is
`Dir(entries)`, where `entries: map<Name, Ino>` maps each name in the directory to an inode
number, or `File(size)`. The file system is the inode table `FS = map<Ino, Inode>`. A path is a
`seq<Name>`, already split on `/` (so `/usr/bin` is `["usr", "bin"]`). `Lookup(fs, d, n)` is one
directory lookup; `Walk(fs, cur, p)` is the whole path, defined by recursion on the first name.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M248` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that `return` (or the end of the method) the known facts do not give the `ensures` | an invariant that carries the missing fact out of the loop (R2) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for the next pass | handle the case that breaks it, often by leaving the loop with `return` (R3) |
| lower bound out of range | a slice `s[i..]` where `i <= \|s\|` is not known | a bound invariant `i <= \|s\|` (R1) |
| cannot prove termination; try supplying a decreases clause for the loop | the loop's guessed measure `\|p\| - i` does not go down | increase `i` on every pass that does not return |
| a call to a ghost function is allowed only in specification contexts | compiled code calls a `ghost function` (rejected before verification) | compute the value in code (with `Lookup`); keep the ghost function in invariants |

---

## Part 1 · `Resolve`

Statement: return exactly `Walk(fs, ROOT, p)`: `Some(c)` when following the names of `p` from the
root, one directory lookup at a time, ends at inode `c`, and `None` when some lookup fails (the
name is missing, or the inode reached so far is a file or not in the table). `Walk` is a
`ghost function`, so the code cannot call it; it must do the walk itself, in one `while` loop
that calls `Lookup`. The loop is the iterative version of the recursion in `Walk`: the
variables `cur` and `i` are `Walk`'s arguments `cur` and `p[i..]` part-way through.

### The loop and its bound

**R1 · `while i < |s|` with `invariant i <= |s|`** changes the **goal list**. After the loop the
verifier knows only the invariants and the negated guard `i >= |s|`. With the bound, that is
`i == |s|`, so `s[i..]` is empty. Dafny knows `i >= 0` by itself (it starts at 0 and only grows),
but never `i <= |s|`. In the exercise the bound has a second job: the main invariant mentions
`p[i..]`, which is defined only for `i <= |p|`, so without the bound that invariant is itself an
error ("lower bound out of range"). Placeholders: `s: seq<int>`, the counter `i`.

| Experiment | Verifier |
|---|---|
| off R1 `invariant i <= \|s\|` | ✗ postcondition `ensures i == \|s\|` |
| probe `assert i >= \|s\|;` | ✓ known |
| probe `assert s[i..] == [];` | ✓ known |

**R2 · a "what is left gives the same answer" invariant
`invariant Total(0, s) == Total(acc, s[i..])`** changes the **goal list**. `Total(acc, s)` recurses
on the **front** of its sequence and carries the work done so far in its first argument
(`Total(acc + s[0], s[1..])`), like `Walk(fs, c, p[1..])` carries the directory reached so far. So
a loop that reads `s` front to back is that recursion part-way through: its state `(acc, i)` is
the call `Total(acc, s[i..])`, and that call has the same answer as the whole run. At `i = 0` both
sides are the same call. One pass replaces `Total(acc, s[i..])` by its unfolding
`Total(acc + s[i], s[i + 1..])`, which is the invariant for the new `acc` and `i`. At `i = |s|`
the right side is `Total(acc, [])`, which is `acc`. The verifier unfolds the function on a suffix
by itself: `s[i..][0]` is `s[i]` and `s[i..][1..]` is `s[i + 1..]` with no assert (the probes).
Placeholders: `s: seq<int>`, the running total `acc`, the ghost function `Total`.

| Experiment | Verifier |
|---|---|
| off R2 `invariant Total(0, s) == Total(acc, s[i..])` | ✗ postcondition `ensures acc == Total(0, s)` |
| probe `assert s[i..][1..] == s[i + 1..];` | ✓ known |
| probe `assert Total(acc, s[i..]) == Total(acc + s[i], s[i + 1..]);` | ✓ known |
| probe `assert Total(acc, s[i..]) == acc;` | ✓ known |

The last probe sits after the loop: with R1's bound, `s[i..]` is empty there, so the invariant
turns into the postcondition.

### Leaving the loop early

**R3 · `return e;` inside a loop** changes the **goal list**. It ends the method on the spot, so
every `ensures` is a goal at that `return`, and the invariant is **not** checked on that pass.
The code after `if c { return e; }` knows `!c` (the two probes: the same fact is unknown before
the `if` and known after it). This is how a loop handles a case where the answer is already
decided and the invariant could not be kept: here a negative element makes the answer `false`.
Placeholders: `s: seq<int>`, the result `ok`.

| Experiment | Verifier |
|---|---|
| probe `assert 0 <= s[i];` | ✗ unknown |
| off R3 `if s[i] < 0 { return false; }` | ✗ invariant maintained `invariant forall k :: 0 <= k < i ==> s[k] >= 0` |
| probe `assert s[i] >= 0;` | ✓ known |

### Matching on a lookup

**R4 · `match F(x) { case Bad => … case Ok(v) => … }`** on the result of a compiled function
changes the **context**. In each case the verifier knows `F(x)` equals that constructor, with `v`
naming the field in `Ok(v)`. It also knows `F`'s body, so it knows why that case happened:
`Price(m, k)` is `Ok(v)` only when `k in m` and `v == m[k]`. Code may call `Price` because it is
a `function`; a `ghost function` (`Total`, the exercise's `Walk`) may appear only in specs,
invariants and asserts. `if o.Bad? { … } else { … o.val … }` works as well. R4 has no step to
toggle (the code cannot be written without the `match`); its two probes show what each case knows.
Placeholders:
`m: map<int, int>`, `k: int`, the compiled function `Price`.

| Experiment | Verifier |
|---|---|
| probe `assert k !in m;` | ✓ known |
| probe `assert k in m && v == m[k];` | ✓ known |

### Worked combination

**W1 · R1 + R2 + R3:** run `Checked`, the version of `Total` that gives `Bad` at the first
negative element, with a loop. The invariant is R2's with `Checked` for `Total`, the bound is
R1's, and the body returns `Bad` as soon as the next element is negative (R3): that is exactly the
case where `Checked(acc, s[i..])` is `Bad`, so returning `Bad` there meets the `ensures`.

| Experiment | Verifier |
|---|---|
| off W1 `invariant Checked(0, s) == Checked(acc, s[i..])` | ✗ postcondition `ensures r == Checked(0, s)` |
| off W1 `if s[i] < 0 { return Bad; }` | ✗ invariant maintained `invariant Checked(0, s) == Checked(acc, s[i..])` |

Without the early return, the loop goes on past a negative element: `Checked(acc, s[i..])` was
`Bad`, but `Checked(acc + s[i], s[i + 1..])` need not be, so the invariant breaks. The exercise has
the same shape, with `cur` for `acc`, `Lookup` (and a `match`, R4) for the test, and `None` for
`Bad`.

## Traps

- **`Walk` is ghost.** `r := Walk(fs, ROOT, p);` is rejected before verification ("a call to a
  ghost function is allowed only in specification contexts"). The code calls `Lookup`; `Walk`
  belongs in the invariant.
- **Copying `Walk` skips the exercise.** A compiled recursive copy of `Walk` with
  `ensures W(fs, cur, p) == Walk(fs, cur, p)` (or a recursive helper method with
  `ensures r == Walk(fs, cur, p)`) verifies with no loop at all, and `./check` passes it: neither
  the spec nor the checker can forbid a helper. The GOAL's "one `while` loop, no recursion" is on
  you: write the loop, as a kernel does to keep its stack small. The point of the exercise is the
  R2 invariant, which a recursive copy never needs.
- **The walk so far is the wrong invariant.** `Walk(fs, ROOT, p[..i]) == Some(cur)` is true while
  the loop runs, but it is "not maintained": `Walk` on `p[..i + 1]` starts again at `ROOT` and
  peels off the first name, so the verifier sees no link to `cur`. It also says nothing once a
  lookup fails. Follow the recursion instead: what is left, from `cur` (R2).
- **The bound invariant.** Without `i <= |p|`, the slice `p[i..]` in the main invariant is an
  error ("lower bound out of range"), and after the loop `i == |p|` is not known.
- **No slice assert is needed.** `Walk(fs, cur, p[i..])` unfolds to `Lookup(fs, cur, p[i])` and
  `Walk(fs, c, p[i + 1..])` by itself (R2's probes). A last-element recursion such as a prefix sum
  is different: there `assert s[..k + 1][..k] == s[..k];` is needed.
- **A failed lookup must leave the loop.** On `None`, return at once (R3). Falling through to
  `i := i + 1` breaks the invariant: `Walk` from `cur` was `None`, but the walk of the rest from
  the same `cur` need not be.
- **Forgetting `i := i + 1`** gives "cannot prove termination; try supplying a decreases clause
  for the loop": Dafny's guessed measure `|p| - i` never goes down.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a loop over the positions of `p` | `var i := 0; while i < \|p\| invariant i <= \|p\| { … i := i + 1; }` | R1 |
| `i == \|p\|` after the loop, and `p[i..]` defined in invariants | `invariant i <= \|p\|` | R1 |
| iterate a front-recursive spec function `F(x, s)` | `invariant F(x0, s) == F(x, s[i..])`, and one step of `F` per pass | R2 |
| unfold `F(x, s[i..])` one element | nothing: it unfolds to `s[i]` and `F(_, s[i + 1..])` by itself | R2 |
| stop as soon as the answer is known | `if c { return e; }` (or `return e;` in a `match` case) | R3 |
| use the result of a compiled lookup | `match Lookup(fs, d, n) { case None => … case Some(c) => … }` | R4 |
| a spec function the code must not call | `ghost function` | R4 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
