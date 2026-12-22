# M260 · Two-block journaled transaction: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma (or method) **Rn** there.
Toggle its step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas with `requires`/`ensures`, recursive functions, datatypes,
`for` loops with invariants, sequences, slices `s[1..]`, `s[..k]` and update `s[i := v]`.
**New here:** a "one more element at the back" lemma for a function that peels the front
(sequence extensionality on `(s + [x])[1..]`), a `decreases` clause for a lemma whose first
argument changes, rewriting `s[..k + 1]` as `s[..k] + [s[k]]`, a loop inside a lemma that
proves a `forall` one point at a time, per-phase invariants for a fixed plan, and a witness for
an `exists`.

**The model.** The crash model of this topic. A disk `d: Disk` is a `seq<Blk>` with
`Blk = int`: block `a` (for `0 <= a < |d|`) holds `d[a]`. A write `Write(addr, val)` overwrites
block `addr` with `val`. An operation is a planned `seq<Write>`, and `InBounds(d, ws)` says every
write of `ws` addresses a block of `d`. `Apply(d, ws)` performs the writes front to back: no
writes leave `d`; otherwise apply `ws[0]` (`d[ws[0].addr := ws[0].val]`) and continue with
`ws[1..]`. Each write is atomic (no block is ever half written) and writes reach the disk in
program order, so a crash after `k` writes (`0 <= k <= |ws|`) leaves exactly
`Crash(d, ws, k) = Apply(d, ws[..k])`. All memory is lost; recovery sees only the crashed disk.

**The journal.** A physical block journal (ext4's jbd2, reduced to one transaction of two
blocks, no checksums, no log wrap) on a 5-block disk:

| Block | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|
| holds | A (home) | B (home) | A (journal copy) | B (journal copy) | commit flag (1 = committed) |

`TX(a, b)` sets A to `a` and B to `b` in six writes: journal copies, commit, homes, clear.
`Recover(r)`: if the flag is 1, copy blocks 2 and 3 home and clear the flag; otherwise leave `r`
alone. The disk at each crash point of `TX` (the block contents after `k` writes):

| k | after write | block 0 | block 1 | block 2 | block 3 | block 4 | `Recover` gives homes |
|---|---|---|---|---|---|---|---|
| 0 | none | d[0] | d[1] | d[2] | d[3] | 0 | (d[0], d[1]) |
| 1 | `Write(2, a)` | d[0] | d[1] | a | d[3] | 0 | (d[0], d[1]) |
| 2 | `Write(3, b)` | d[0] | d[1] | a | b | 0 | (d[0], d[1]) |
| 3 | `Write(4, 1)` (commit) | d[0] | d[1] | a | b | 1 | (a, b) |
| 4 | `Write(0, a)` | a | d[1] | a | b | 1 | (a, b) |
| 5 | `Write(1, b)` | a | b | a | b | 1 | (a, b) |
| 6 | `Write(4, 0)` | a | b | a | b | 0 | (a, b) |

Each column of this table is one invariant of the exercise's loop (R5).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M260` checks that. To try a step of the
exercise, copy `solution.dfy` or your own file and run `tools/check-file <copy>` on it.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (the `if` branch, the loop exit, the end of the lemma) the known facts do not give the `ensures` | the missing call or assert (R1, R3, R6), or an invariant that carries the fact out of the loop (R4) |
| this invariant could not be proved to be maintained by the loop | invariant + guard at the start of the body, then the body, do not give the invariant for the next pass | the step that links point `k + 1` to point `k` (R3), or a missing block invariant (R5) |
| cannot prove termination; try supplying a decreases clause | a recursive call does not shrink the default measure, the parameters in order; here the first parameter (the disk) is a new value, not a smaller one | `decreases` on the plan, after `// END SPEC` (R2) |
| index out of range | `cur[i]` where `\|cur\|` is not known: the loop forgets everything about `cur` that no invariant says | the invariant `cur == Crash(…)`, which gives the length through `Apply`'s `ensures` |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `ApplySnoc`

Statement: one write `w` added at the BACK of a plan is the same as performing the plan and then
`w`: `Apply(d, ws + [w]) == Apply(d, ws)[w.addr := w.val]`. `Apply` peels writes from the front,
so this fact about the back needs an induction. Part 2 uses it to step from crash point `k` to
crash point `k + 1`.

### A lemma about the back of a front-recursive function

**R1 · `assert (s + [x])[1..] == s[1..] + [x];`** changes the **context**. A function that
peels the front (`Total` here, `Apply` in the exercise) unfolds by itself on `s + [x]`, but to
its tail `(s + [x])[1..]` (first probe). The induction hypothesis, the lemma at `s[1..]`, talks
about `s[1..] + [x]`, and the verifier does not see that these are the same sequence (second
probe). The assert makes it compare them element by element (extensionality); then the
recursive call `L(s[1..], x)` gives exactly what is missing. Both sit under `if |s| > 0`; the
empty case needs no step. `{:induction false}` turns off Dafny's automatic induction, so the
hypothesis exists only where you call it. Placeholders: `Total(ns)`, the sum of `ns` peeled from
the front (`ns[0] + Total(ns[1..])`); `ensures Total(ns + [x]) == Total(ns) + x`.

| Experiment | Verifier |
|---|---|
| probe `assert Total(ns + [x]) == ns[0] + Total((ns + [x])[1..]);` | ✓ known |
| probe `assert Total((ns + [x])[1..]) == Total(ns[1..] + [x]);` | ✗ unknown |
| off R1 `assert (ns + [x])[1..] == ns[1..] + [x];` | ✗ postcondition `ensures Total(ns + [x]) == Total(ns) + x` |
| off R1 `R1_snoc(ns[1..], x);` | ✗ postcondition `ensures Total(ns + [x]) == Total(ns) + x` |

### A termination measure for the plan

**R2 · `decreases s`** (on a function or lemma) changes the **goal list**: every recursive call
must make `s` smaller, in place of Dafny's default measure, the parameters in order compared
lexicographically. `Apply` and `ApplySnoc` take the disk FIRST, and the recursive call passes a
new disk (the old one after one write), which is not smaller. So the default measure fails at the
call. `ws[1..]` is shorter than `ws`, so `decreases ws` holds. The line goes after the contract
and before the body; in the exercise that is after `// END SPEC`, which you may edit.
Placeholders: `Till(c, ts)`, a cash till that starts at `c` and takes the payments `ts[0], ts[1],
…` in order (the running value is the first parameter and it changes);
`ensures Till(c, ts) == c + Total(ts)`.

| Experiment | Verifier |
|---|---|
| off R2 `decreases ts` | ✗ termination `R2_till(c + ts[0], ts[1..]);` |
| probe `assert Till(c, ts) == Till(c + ts[0], ts[1..]);` | ✓ known |

The probe shows that one unfolding of a front-recursive function is free: `Apply(d, ws + [w])`
likewise unfolds by itself to `Apply` of the disk after `ws[0]`.

## Part 2 · `AtomicDurable`

Statement: start from any 5-block disk `d` whose commit flag is clear (`d[4] == 0`: no committed
transaction is waiting to be replayed). At every crash point `k <= 6` of `TX(a, b)`, recovery
leaves the homes holding the old pair `(d[0], d[1])` or the new pair `(a, b)`, never a mix
(atomicity). More precisely, recovery gives the state of the writes that are committed: before
`k = 3` the commit write has not landed, so the homes hold the old pair (the transaction is
invisible); from `k = 3` on they hold the new pair (durability). `Home(r, x, y)` says blocks 0
and 1 of `r` hold `x` and `y`; `AllOrNothing(r, d, a, b)` is
`Home(r, d[0], d[1]) || Home(r, a, b)`. The lemma has one `ensures` for each of the three
claims; the first follows from the other two.

### From one crash point to the next

**R3 · `assert s[..k + 1] == s[..k] + [s[k]];` with a call of the back lemma** changes the
**context**. A lemma about "one more element at the back" (R1, `ApplySnoc`) is stated for
`s[..k] + [s[k]]`, while the next prefix is written `s[..k + 1]`; the verifier does not see that
they are the same sequence (probe). The assert says so, and the call `L(s[..k], s[k])` then gives
the prefix of length `k + 1` from the prefix of length `k`. In the exercise this turns
`Crash(d, t, k + 1)` into `Crash(d, t, k)` with `t[k]` applied. Placeholders: `ns: seq<int>`,
`k < |ns|`; `ensures Total(ns[..k + 1]) == Total(ns[..k]) + ns[k]`.

| Experiment | Verifier |
|---|---|
| probe `assert Total(ns[..k + 1]) == Total(ns[..k] + [ns[k]]);` | ✗ unknown |
| off R3 `R1_snoc(ns[..k], ns[k]);` | ✗ postcondition `ensures Total(ns[..k + 1]) == Total(ns[..k]) + ns[k]` |
| off R3 `assert ns[..k + 1] == ns[..k] + [ns[k]];` | ✗ postcondition `ensures Total(ns[..k + 1]) == Total(ns[..k]) + ns[k]` |

### A loop over the crash points

**R4 · a loop in a lemma, with invariants `cur == F(k)` and `forall j: nat :: j < k ==> P(j)`**,
changes the **goal list**. A lemma's body is ghost, so it may hold a `for` loop; the loop proves a
`forall k` ensures one point at a time. The variable `cur` carries the value at the current point
`k`, advanced one step per pass (R3). Facts about `cur` (here `cur >= 0`; in the exercise, the
block invariants of R5) let the pass prove `P` at `k`, and the last invariant collects `P` at
every point already passed. After the loop (`k = n`) the passed points are `j < n`, and the facts
about `cur` cover the last point `n`, so the `forall` ensures needs no step. Placeholders: `ns`
with every element `>= 0`; `ensures forall k: nat :: k <= |ns| ==> Total(ns[..k]) >= 0`.

| Experiment | Verifier |
|---|---|
| off R4 `invariant cur == Total(ns[..k])` | ✗ postcondition `ensures forall k: nat :: k <= \|ns\| ==> Total(ns[..k]) >= 0` · ✗ invariant maintained `invariant forall j: nat :: j < k ==> Total(ns[..j]) >= 0` |
| off R4 `invariant cur >= 0` | ✗ postcondition `ensures forall k: nat :: k <= \|ns\| ==> Total(ns[..k]) >= 0` · ✗ invariant maintained `invariant forall j: nat :: j < k ==> Total(ns[..j]) >= 0` |
| off R4 `invariant forall j: nat :: j < k ==> Total(ns[..j]) >= 0` | ✗ postcondition `ensures forall k: nat :: k <= \|ns\| ==> Total(ns[..k]) >= 0` |
| probe `assert Total(ns[..k]) >= 0;` | ✓ known |

The probe sits in the body, before the step: the point `k` being passed is already covered by
`cur`'s invariants, which is what lets the pass add it to the passed points.

### What each block holds at crash point k

**R5 · per-phase invariants `x == (if 1 <= k < 3 then 1 else 0)`** change the **goal list**.
When a loop runs a FIXED plan, each variable is written at known passes, so at the head of pass
`k` (passes `0 .. k - 1` done) its value is a function of `k` alone: the old value before its
write, the written value after. A variable written twice (set, then cleared, like the commit
flag) gets a range. Without such an invariant the loop forgets the variable's value. In the
exercise there is one invariant per block, and each is a column of the table under *The
journal*. Placeholders: a kettle; pass 0 turns the `lamp` on, pass 1 fills it to `level` 2,
pass 2 turns the lamp off, pass 3 does nothing; `ensures lamp == 0 && level == 2`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant lamp == (if 1 <= k < 3 then 1 else 0)` | ✗ postcondition `ensures lamp == 0 && level == 2` |
| off R5 `invariant level == (if k >= 2 then 2 else 0)` | ✗ postcondition `ensures lamp == 0 && level == 2` |
| probe `assert k == 2 ==> lamp == 1;` | ✓ known |

### Worked combination

**W1 · R3 + R4 + R5:** a parking garage with 5 spaces and a fixed day of events
`P = [3, 2, -4, 1]` (cars in, cars out). After `k` events it holds `Total(P[..k])` cars; prove it
is never negative and never over 5. One loop over the points (R4), one R3 step per pass, and the
exact count at point `k` as a per-phase invariant (R5), written as a table lookup
`[0, 3, 5, 1, 2][k]`. Unlike the exercise, the loop checks the point it has just reached
(`j <= k`), not the one it is leaving.

| Experiment | Verifier |
|---|---|
| off W1 `invariant cur == Total(p[..k])` | ✗ invariant maintained `invariant forall j: nat :: j <= k ==> 0 <= Total(p[..j]) <= 5` |
| off W1 `invariant cur == [0, 3, 5, 1, 2][k]` | ✗ invariant maintained `invariant forall j: nat :: j <= k ==> 0 <= Total(p[..j]) <= 5` |
| off W1 `invariant forall j: nat :: j <= k ==> 0 <= Total(p[..j]) <= 5` | ✗ postcondition `ensures forall k: nat :: k <= 4 ==> 0 <= Total([3, 2, -4, 1][..k]) <= 5` |
| off W1 `R3_prefix(p, k);` | ✗ invariant maintained `invariant cur == Total(p[..k])` |

The exercise has the same three parts with a disk for the count: `cur == Crash(d, t, k)`, five
block invariants, and the passed points for the old-pair and the new-pair `ensures` (the
AllOrNothing `ensures` follows from those two at the loop exit, with no invariant of its own).

## Part 3 · `NoJournalBreaks`

Statement: without the journal it goes wrong. `Direct(a, b)` writes the two homes in place,
`[Write(0, a), Write(1, b)]`, and there is no recovery. If `a != d[0]` and `b != d[1]`, some
crash point leaves a disk that is neither the old pair nor the new one. (If `a == d[0]`, the mix
`(a, d[1])` is just the old pair; if `b == d[1]`, it is just the new pair `(a, b)`. In either
case no crash point is a mix, which is why the `requires` rules both out.)

### A witness for an exists

**R6 · a witness `assert P(t);` before an `exists` goal** changes the **context**. The verifier
never invents a witness: it tries only terms already in the proof (probe: the `exists` is not
known yet). Asserting the property at a concrete point puts the term in, and the `exists`
follows. In the guide the list is a literal, so its total at the point unfolds by itself. In the
exercise the disk `d` is not a literal, so the disk at the crash point first needs the R3 step
(at `k = 0`, from `Crash(…, 0)`, which is `d`). Placeholders: `After(ns, k) = Total(ns[..k])`,
not recursive, as `Crash` is; the list `[4, 2, -9, 1]`;
`ensures exists k: nat :: k <= 4 && After([4, 2, -9, 1], k) < 0`.

| Experiment | Verifier |
|---|---|
| probe `assert exists k: nat :: k <= 4 && After(p, k) < 0;` | ✗ unknown |
| off R6 `assert After(p, 3) < 0;` | ✗ postcondition `ensures exists k: nat :: k <= 4 && After([4, 2, -9, 1], k) < 0` |

## Traps

- **`{:induction false}` on `ApplySnoc`.** It turns off Dafny's automatic induction. Without it,
  Dafny assumes the hypothesis by itself, and the extensionality assert alone proves the lemma:
  the recursive call would teach nothing. With it, the hypothesis exists only where you call the
  lemma (R1).
- **The default measure starts with the disk.** `ApplySnoc`'s recursive call passes a different
  disk, so without `decreases ws` it fails with "cannot prove termination; try supplying a
  decreases clause". Write it after `// END SPEC`, not inside the spec region (R2).
- **The tail of `ws + [w]` is not `ws[1..] + [w]` to the verifier** until you assert it (R1).
  Without the assert the induction call is made but does not fit: the postcondition fails at the
  `if`.
- **The step lemma on the prefix, not on the whole plan.** In the loop, call
  `ApplySnoc(d, t[..k], t[k])`. `ApplySnoc(d, t, t[k])` is a valid call about the disk after
  every write plus one more, and `cur == Crash(d, t, k)` is then "not maintained".
- **`t[..k + 1]` and `t[..k] + [t[k]]` are different text** to the verifier (R3). Without the
  rewrite, the `ApplySnoc` call's ensures does not reach `Crash(d, t, k + 1)`, and the same
  invariant fails.
- **Every block needs its invariant.** The loop forgets everything about `cur` that no invariant
  says. A missing block shows up as the passed-points invariants being "not maintained", not at
  the block itself. Without `cur == Crash(…)` even the length of `cur` is forgotten: "index out
  of range" on every `cur[i]`.
- **The flag must start clear.** The `requires d[4] == 0` matters: with a set flag, crash point
  0 would replay whatever stale copies blocks 2 and 3 hold.
- **The witness is not found for you** (R6). Computing the disk at `k = 1` is not enough: the
  `exists` needs `assert !AllOrNothing(Crash(d, p, 1), d, a, b);`, with exactly the term the
  `ensures` uses.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a
  probe can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows: here, usually a missing step or a missing invariant.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a fact about the back of a front-recursive function | induction: `if \|s\| > 0 { assert (s + [x])[1..] == s[1..] + [x]; L(…, s[1..], x); }` | R1 |
| turn off Dafny's own induction | `lemma {:induction false} L(…)` | R1 |
| a recursive call whose first argument changes | `decreases s` after the contract (after `// END SPEC`) | R2 |
| crash point `k + 1` from crash point `k` | `ApplySnoc(d, t[..k], t[k]); assert t[..k + 1] == t[..k] + [t[k]];` | R3 |
| unfold `Crash` | nothing: `Crash(d, ws, k)` is `Apply(d, ws[..k])` by itself | R3 |
| prove `forall k :: k <= n ==> P(k)` one point at a time | `for k := 0 to n` in the lemma, `invariant forall j: nat :: j < k ==> P(j)` | R4 |
| a `forall` ensures implied by two others (AllOrNothing from the two pairs) | nothing: invariants for the two give it at the loop exit | R4 |
| the value at the current point | a variable `cur`, `invariant cur == F(k)`, advanced one step per pass | R4 |
| a variable a fixed plan writes at known passes | `invariant x == (if k >= i then new else old)`, a range for set-then-cleared | R5 |
| prove `exists k :: P(k)` | `assert P(t);` at a concrete `t`, with the same term as the `ensures` | R6 |
| atomic commit in this model | the commit is ONE block write; recovery replays the journal copies only when it landed | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
