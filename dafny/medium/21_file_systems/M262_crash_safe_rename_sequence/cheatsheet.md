# M262 · Crash-safe rename: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, recursive functions, datatypes,
sequences, slices `s[1..]`, `s[..k]`, concatenation `p + q` and update `s[i := v]`, an
induction on a sequence by a recursive lemma call on `s[1..]` under `{:induction false}`, and
`decreases` on a lemma whose first parameter changes (all E140; R1 reviews the last one).
**New here:** extensionality asserts for a concatenation (its tail, its empty case, a cut at a
point `k`, a prefix split off its first element), `{:fuel}` on a helper lemma for a fixed plan of
four writes, and an induction over a sequence of operations whose crash point moves back by one
operation's writes.

**The model.** This topic's crash model: a disk `d: Disk` is a `seq<Blk>`, and block `a` (for
`0 <= a < |d|`) holds `d[a]`. Here a block is a datatype, not an int:
`Blk = Free | Entry(ino) | NoIntent | Intent(src, dst, ino)`, where `ino: Ino` (a `nat`) is an
inode number. Block `JRNL = 0` is the journal: `NoIntent`, or one rename intent. Every other block
is a directory block with one slot: `Free`, or `Entry(ino)`, a name for inode `ino`. A write
`Write(addr, val)` overwrites block `addr` with `val`; `InBounds(d, ws)` says every write of the
plan `ws` addresses a block of `d`. `Apply(d, ws)` performs the writes front to back: no writes
leave `d`, otherwise apply `ws[0]` (`d[ws[0].addr := ws[0].val]`) and continue with `ws[1..]`.
Each write is atomic and writes reach the disk in program order, so a crash after `k` writes
leaves exactly `Crash(d, ws, k) = Apply(d, ws[..k])`.

**Rename.** `RenameOp(src, dst)` moves the entry in slot `src` to slot `dst`. `CanRename(d, o)`:
both are directory blocks (`0 < src, dst < |d|`), different, `src` holds an entry and `dst` is
free. `Rename(d, o) = d[dst := d[src]][src := Free]` is the rename done at once, the abstract
operation. `ValidOps(d, ops)` says each op can run in its turn, and `Renames(d, ops)` runs them
all, front to back. The two slots are different blocks, so no single atomic write can move the
entry: writing `dst` first leaves two names for one file after a crash, writing `src` first leaves
none. The fix is an **intent journal** (a one-record redo log). `RenamePlan(d, o)` is 4 writes:

| Write | Block | New contents | A crash right after it |
|---|---|---|---|
| 1 | `JRNL` | `Intent(src, dst, ino)` | the intent is on disk: recovery finishes the rename |
| 2 | `dst` | `Entry(ino)` | recovery redoes the write to `dst` and finishes |
| 3 | `src` | `Free` | recovery redoes both writes (they are absolute, so redoing is harmless) |
| 4 | `JRNL` | `NoIntent` | the rename is complete; recovery does nothing |

`Plan(d, ops)` is the plans of the ops back to back (`4 * |ops|` writes; each plan is computed on
the disk its op runs on). `Recover(d)` runs at mount: if the journal holds an intent, it writes
`Entry(ino)` into `dst` and `Free` into `src` and clears the journal; otherwise it returns `d`.
Write 1 is the **commit point**: a crash after `k` writes counts `(k + 3) / 4` renames as done
(`k = 1 .. 4` count one, `k = 5 .. 8` two, and so on).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M262` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (an `if` branch, or the end of the lemma) the known facts do not give the `ensures` | the missing slice assert, lemma call or induction hypothesis on that path |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure, the parameters in order; here the first parameter (a disk, a floor) is a new value, not a smaller one | `decreases` on the parameter that does shrink, after `// END SPEC` (R1) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it; for a fixed plan of several writes, a `{:fuel}` helper (R4) |

---

## Part 1 · `ApplyConcat`

Statement: applying `p + q` to `d` gives the same disk as applying `p`, then applying `q` to the
result. It is what lets a crash in the middle of a later rename be read as "the earlier renames in
full, then a crash of the rest". It needs the induction of E140 (a recursive call on the disk after
the first write and `p[1..]`) plus two facts about `p + q` that the verifier does not see alone.

### Termination when the first argument changes (review of E140)

**R1 · `decreases ms` on a lemma** changes the **goal list**. Every recursive call gets a
termination goal. With no `decreases`, Dafny compares the parameters in order, first one first.
When the call passes a new value as the first argument (the floor `f + ms[0]` here, the disk after
one write in the exercise), that value is not smaller and the goal fails. `decreases ms` compares
only the sequence, and `ms[1..]` is a part of `ms`. In the exercise the line goes on its own after
`// END SPEC`, before the body, since the header is frozen. Placeholders: `Ride(f, ms)`, the floor
an elevator reaches from floor `f` after the moves `ms` (front to back); `Sum(s)`, the sum of `s`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases ms` | ✗ termination `R1_decreases(f + ms[0], ms[1..]);` |

The guide makes the floor and moves `nat` so that this is the only message. With an `int` first
argument Dafny adds a second one, "decreases expression at index 0 must be bounded below by 0".

### Two facts about a concatenation

**R2 · `assert p + q == q;` and `assert (p + q)[1..] == p[1..] + q;`** change the **context**.
A function that peels the front unfolds on `p + q` into `(p + q)[0]` and the function on
`(p + q)[1..]`, while the induction hypothesis talks about `p[1..] + q`. The two are the same
elements but different text, and the verifier compares sequences element by element only when an
assert asks it to (extensionality). The base case needs the same help: `p` is a variable of
length 0, not the literal `[]`, so `p + q == q` is not seen. Placeholders: `Sum`, `p q: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R2 `assert p + q == q;` | ✗ postcondition `ensures Sum(p + q) == Sum(p) + Sum(q)` |
| off R2 `assert (p + q)[1..] == p[1..] + q;` | ✗ postcondition `ensures Sum(p + q) == Sum(p) + Sum(q)` |

`ApplyConcat` is R2 with `Apply` for `Sum`. `Apply` carries a disk where `Sum` carries nothing, so
the recursive call is on the disk after `p[0]`, and it needs R1.

## Part 2 · `CrashSafe`

Statement: for a disk with an empty journal and a valid op sequence, a crash after any
`k <= 4 * |ops|` writes of `Plan(d, ops)` followed by `Recover` gives `Renames(d, ops[..(k + 3) / 4])`,
and that prefix of `ops` is valid. The proof is an induction on `ops`. The crash point `k` falls
either inside the first rename's 4 writes or after them, and the second case moves to the other
ops with `k - 4`.

### Cutting the plan at the crash point

**R3 · `assert (p + q)[..k] == p[..k];` (for `k <= |p|`) and
`assert (p + q)[..k] == p + q[..k - |p|];` (for `k >= |p|`)** change the **context**. They say
what the first `k` elements of a concatenation are: a cut inside `p`, or all of `p` and a cut
inside `q`. Both are extensionality asserts, like R2. After the second, R2's lemma (in the
exercise, `ApplyConcat`) splits the function at the seam. Placeholders: `Sum`, `p q: seq<int>`,
the cut `k`.

| Experiment | Verifier |
|---|---|
| off R3 `assert (p + q)[..k] == p[..k];` | ✗ postcondition `ensures Sum((p + q)[..k]) == Sum(p[..k])` |
| off R3 `assert (p + q)[..k] == p + q[..k - \|p\|];` | ✗ postcondition `ensures Sum((p + q)[..k]) == Sum(p) + Sum(q[..k - \|p\|])` |

In the exercise `p` is the first rename's plan `p1` (4 writes) and `q` is the plan of the others,
so the cut is at `k` when `k <= 4` and after `p1` with `k - 4` otherwise.

### One rename: a fixed plan of four writes

**R4 · `{:fuel Ride, 4}` on a lemma** changes the **context** inside that lemma only. On a symbolic
argument, a recursive function unfolds two levels by itself, too few for a fixed plan of four
moves cut at any `k <= 4`. With the attribute the verifier computes every cut with no steps.
4 is the least value that works for `Ride` here: `{:fuel Ride, 3}` fails (measured). The value a
goal needs is not simply its number of steps, so find it by measuring: start at the number of
steps and raise it by one until the lemma verifies. The attribute goes between `lemma` and the
lemma's name. A frozen header cannot take it, so it goes on a helper lemma of your
own, which the frozen lemma calls. Placeholders: `Ride`, a 4-move trip `[t, t, -t, -t]` with
`t >= 0` (two floors up, two down), the cut `k`.

| Experiment | Verifier |
|---|---|
| off R4 `{:fuel Ride, 4}` | ✗ postcondition `ensures Ride(f, [t, t, -t, -t][..k]) >= f` |

The exercise's helper is the same shape, with an empty body and two `ensures` (Recover after the
first `k` writes of `RenamePlan(d, o)` for `1 <= k <= 4`, and `Apply` of the whole plan), but it
needs `{:fuel Apply, 5}`, one more than `Ride`. With `{:fuel Apply, 4}` the cuts `k = 1, 2, 3`
verify and `k = 4` does not (measured): there all four writes are applied, the last one clears the
journal, and `Recover` must find `NoIntent` and leave a disk equal to `Rename(d, o)`. Keep both
`ensures` in one helper: the first one alone fails even with `{:fuel Apply, 6}`
(measured), because the `k = 4` case needs the whole-plan term that the second one puts into the
proof.

### A prefix of the op sequence

**R5 · `assert s[..n] == [s[0]] + s[1..][..n - 1];`** (for `1 <= n <= |s|`) changes the
**context**: a prefix of `s` is its first element followed by a prefix of the rest. After it, a
function that peels the front unfolds on `s[..n]` into `s[0]` and the function on
`s[1..][..n - 1]`, which is what an induction hypothesis on `s[1..]` talks about. Placeholders:
`Sum`, `s: seq<int>`, `n`.

| Experiment | Verifier |
|---|---|
| off R5 `assert s[..n] == [s[0]] + s[1..][..n - 1];` | ✗ postcondition `ensures Sum(s[..n]) == s[0] + Sum(s[1..][..n - 1])` |

In the exercise `s` is `ops`, `n` is `(k + 3) / 4` and `n - 1` is `(k - 1) / 4`: the verifier
does that division arithmetic by itself (the divisor is a literal). `Renames` and `ValidOps` both
peel the front, so after the assert both unfold one op.

### Worked combinations

**W1 · R3 + R4:** a 4-move trip followed by more moves `q`, cut at `k <= 4`. The R3 assert cuts
inside the trip, and a call of the R4 lemma at `k` gives the floor. The probe shows why the
helper is needed: the same fact asserted in a lemma with no fuel attribute is not proved.

| Experiment | Verifier |
|---|---|
| off W1 `assert ([t, t, -t, -t] + q)[..k] == [t, t, -t, -t][..k];` | ✗ postcondition `ensures Ride(f, ([t, t, -t, -t] + q)[..k]) >= f` |
| probe `assert Ride(f, [t, t, -t, -t][..k]) >= f;` | ✗ unknown |
| off W1 `R4_trip(f, t, k);` | ✗ postcondition `ensures Ride(f, ([t, t, -t, -t] + q)[..k]) >= f` |

This is the exercise's `k <= 4` case, with `Recover(Crash(…))` for `Ride` and the rename helper
for `R4_trip`.

**W2 · R3 + R5, by induction:** the first `2 * n` entries of `Dbl(s)` (every element of `s`
written twice) sum to twice the first `n` elements of `s`. The cut falls after the first block of
two (R3), R5 peels the first element off `s[..n]`, and the recursive call at `(s[1..], n - 1)` is
the induction hypothesis. `Sum` unfolds two levels by itself, which covers a literal block of two,
so the sum splits at the seam with no lemma call (the probe). A plan of four disk writes is past
that reach: in the exercise the split is `ApplyConcat` (R2).

| Experiment | Verifier |
|---|---|
| off W2 `assert Dbl(s)[..2 * n] == [s[0], s[0]] + rest[..2 * n - 2];` | ✗ postcondition `ensures Sum(Dbl(s)[..2 * n]) == 2 * Sum(s[..n])` |
| probe `assert Sum([s[0], s[0]] + rest[..2 * n - 2]) == 2 * s[0] + Sum(rest[..2 * n - 2]);` | ✓ known |
| off W2 `assert s[..n] == [s[0]] + s[1..][..n - 1];` | ✗ postcondition `ensures Sum(Dbl(s)[..2 * n]) == 2 * Sum(s[..n])` |
| off W2 `W2_blocks(s[1..], n - 1);` | ✗ postcondition `ensures Sum(Dbl(s)[..2 * n]) == 2 * Sum(s[..n])` |

The exercise's `k > 4` case has this shape with three differences: the crash point need not fall
on a block boundary (so the op prefix has length `(k + 3) / 4`, not `n`), the first block is
applied to a disk (so the call is `ApplyConcat`, plus the helper at 4 for the disk after the first
rename), and the induction hypothesis starts from that new disk (so it needs R1).

## Traps

- **Both lemmas carry `{:induction false}`.** Dafny's automatic induction is off, so the
  induction hypothesis is known only at your own recursive call. Every learner induction lemma in
  this topic is written that way.
- **The `decreases` lines go after `// END SPEC`.** The headers are frozen; each needs its
  clause on a line of its own before the body: `decreases p` for `ApplyConcat`, `decreases |ops|`
  for `CrashSafe`. Without it: "cannot prove termination; try supplying a decreases clause" (R1).
- **The rename's crash table needs `{:fuel}`, on a helper.** Asserting "Recover after the first
  `k` writes of `RenamePlan(d, o)` is `Rename(d, o)`" inside `CrashSafe` gives "assertion might
  not hold": four writes are more than the two levels `Apply` unfolds by itself. A helper with
  `{:fuel Apply, 5}` and an empty body proves it (R4, W1). `{:fuel Apply, 4}` proves the
  whole-plan fact and the cuts `k = 1, 2, 3`, but not the crash fact at `k = 4`.
- **Keep both facts in one helper.** The crash fact alone fails, even with more fuel; stated
  together with "Apply of the whole plan is `Rename(d, o)`", both verify.
- **`k = 0` is not a commit.** A helper with `0 <= k` instead of `1 <= k` fails: after no
  writes, `Recover` returns `d`, not `Rename(d, o)`. The commit point is the intent write, so
  `CrashSafe` handles `k == 0` on its own (no rename counts, and it needs no step).
- **Cut the plan where the crash happened.** `ApplyConcat(d, p1, rest)` on all of `rest` is about
  the disk after every write. The crash left only the first `k - 4` writes of `rest`: call it on
  `rest[..k - 4]`, which the R3 assert introduced.
- **The op prefix.** The induction hypothesis is about `ops[1..][..(k - 1) / 4]` and the goal about
  `ops[..(k + 3) / 4]`. Without the R5 assert linking them, both `ensures` fail at the `else`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a recursive lemma call whose first argument is a new value | `decreases <the sequence that shrinks>` after `// END SPEC` | R1 |
| unfold a front-peeling function on `p + q` | `assert (p + q)[1..] == p[1..] + q;` | R2 |
| `p + q` when `\|p\| == 0` | `assert p + q == q;` | R2 |
| the first `k` elements of `p + q`, `k <= \|p\|` | `assert (p + q)[..k] == p[..k];` | R3 |
| the first `k` elements of `p + q`, `k >= \|p\|` | `assert (p + q)[..k] == p + q[..k - \|p\|];`, then the concatenation lemma | R3 |
| a fixed plan of 4 steps, cut at any `k <= 4` | `lemma {:fuel F, n} Helper(…)` with an empty body, called at `k`; measure `n` (4 for `Ride`, 5 for `Apply`) | R4 |
| a prefix of `s` as its first element and a prefix of the rest | `assert s[..n] == [s[0]] + s[1..][..n - 1];` | R5 |
| a crash inside the first operation | cut at `k` (R3), call the helper at `k` | W1 |
| a crash after the first operation | cut after it (R3), concatenation lemma, helper at 4, induction at `k - 4`, op prefix (R5) | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
