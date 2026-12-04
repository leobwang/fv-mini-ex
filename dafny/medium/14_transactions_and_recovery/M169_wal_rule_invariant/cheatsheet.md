# M169 · Log before page: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, sequences and slices `s[..k]`, maps,
datatypes with destructors and datatype update `d.(f := v)`. M127's state-machine obligations
(Init ⇒ Inv, Inv ∧ step ⇒ Inv′, Inv ⇒ Safe) help but are not needed.
**New here:** sequence extensionality for a prefix of an appended sequence and of a cut
sequence, under a recursive spec function and under `in`; a `forall` statement that lifts a
one-key lemma to every key of a map; `match` on a step datatype in a lemma; helper lemmas of
your own after `END SPEC`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M169` checks that. To try a SKELETON
checkpoint, copy `problem.dfy`, edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path, at a `case` line (related location: one conjunct of `Inv`) | in that step, the verifier cannot show that conjunct of the next state | a step in that case: a `forall` statement over the pages (R3), or an extensionality assert (R1) |
| the same, at the lemma's opening `{` | there is no `match` yet, or the failing conjunct is not tied to one case | split on the step (R4) |
| the same, at a helper lemma's `{`, related location the body of `Reflects` | `Val(L′[..n], p)` and `Val(L[..n], p)` are different terms to the verifier | the extensionality assert (R1, R2) |
| assertion might not hold | the asserted fact is not known at that point | the step that would supply it |
| a precondition for this call could not be proved (related location: the helper's `requires`) | a helper is called where its `requires` is not known: the cut helper over the cache pages, whose `n` may exceed `flushed` | call it over the map whose conjunct of `Inv` gives the `requires` (the disk pages: `n <= flushed`) |

---

## Part 1 · `InvSafe` and `InvStep`

The domain. A database cannot write every change to disk at once, so it keeps pages in a
**buffer pool** (the cache, in memory) and writes them back later. To survive a crash it first
appends each change to a **log**, and forces (flushes) the log to disk before anything depends on
it. That is **write-ahead logging** (WAL), and its two rules are the guards of this machine:
a page may be written to disk only after every log record it reflects is durable (WritePage:
`n <= flushed`, "log before page"), and a commit may be acknowledged to the client only after its
Commit record is durable (Ack). A crash loses the memory: the cache and the log tail that was
never flushed. What survives is the durable log, the disk and the acknowledgements already sent.
Safe says that this surviving state makes sense: every disk page is explained by the durable log,
and every acknowledged commit is in it, so recovery (M170, M171) has what it needs.

The field `n` of a page copy is a log **prefix length**: the copy reflects exactly page `p`'s own
records in `log[..n]`, so `n = 0` means none (the all-zero start). ARIES, the standard log-based
recovery algorithm, numbers records by **log sequence number** (LSN). With record `log[i]` at LSN
`i`, `n` is ARIES's pageLSN + 1 (pageLSN: the LSN of the last record the copy reflects) and
`flushed` is flushedLSN + 1 (flushedLSN: the LSN of the last durable record), so the WAL test
pageLSN <= flushedLSN is `n <= flushed` here. Update gives the new cache copy `n = |log| + 1`: it reflects the record
just appended (LSN `|log|`). `Val(L, p)` replays `L` on page `p` and
peels off the last record, like M020's `Sum`.

Statement: `Inv` is frozen and `InitInv` is proved. Prove `InvSafe` (`Inv ⇒ Safe`) and
`InvStep` (`Inv` and an enabled step `st` give `Inv` of `Apply(s, st)`). Every proof step is about
one fact: the log changed, by an append (Update, CommitTx) or a cut (CrashStep, and the durable
prefix in Safe), and a page copy or a commit about a shorter prefix must carry over. `./check`
accepts your own helper lemmas after `END SPEC`.

### Prefixes of a changed sequence

**R1 · `assert (s + [x])[..n] == s[..n];`** (for `n <= |s|`) changes the **context**. Appending
`x` leaves the first `n` elements alone, but the verifier treats `(s + [x])[..n]` and `s[..n]` as
different terms: it knows their lengths and their elements, not that they are equal. The assert
compares them element by element (extensionality). Afterwards a function of one is the same
function of the other, and `y in` one is `y in` the other. What it does know by itself is that
a slice of the full length of a sequence is that sequence: `(s + [x])[..|s| + 1] == s + [x]`
(it also knows `(s + [x])[..|s|] == s`). That is why Update's new cache copy needs no
step: its `n` is `|log| + 1`, the full length of the new log `log + [r]`, so `Val` of that slice is
`Val` of the new log, which unfolds to the record just appended. Placeholders: `s: seq<int>`, `x`, `n <= |s|`, the guide's `LastAbove(s, b)`
(the last element of `s` above `b`, or 0), and any `y`. In the exercise: `L + [r]` with `n` a
page copy's `pg.n` for the pages, and `n = flushed` for the acked commits.

| Experiment | Verifier |
|---|---|
| probe `assert (s + [x])[..\|s\|] == s;` | ✓ known |
| probe `assert (s + [x])[..\|s\| + 1] == s + [x];` | ✓ known |
| probe `assert \|(s + [x])[..n]\| == n;` | ✓ known |
| off R1 `assert (s + [x])[..n] == s[..n];` | ✗ postcondition `ensures LastAbove((s + [x])[..n], b) == LastAbove(s[..n], b)` · ✗ postcondition `ensures y in s[..n] ==> y in (s + [x])[..n]` |

One assert gives both postconditions: the recursive function's and the membership's.

**R2 · `assert s[..f][..n] == s[..n];`** (for `n <= f <= |s|`) changes the **context** the same
way, for a cut instead of an append: `s` cut to its first `f` elements and then to its first `n`
is `s` cut to `n`. Again the verifier knows the lengths and the elements, and the assert makes
the equation it can rewrite with. Placeholders: `s: seq<int>`, `n <= f <= |s|`, `LastAbove`. In
the exercise: `L[..f]` is the durable prefix `log[..flushed]`, and `n` a disk page's `pg.n`.

| Experiment | Verifier |
|---|---|
| probe `assert \|s[..f][..n]\| == n;` | ✓ known |
| probe `assert s[..f][..f] == s[..f];` | ✓ known |
| off R2 `assert s[..f][..n] == s[..n];` | ✗ postcondition `ensures LastAbove(s[..f][..n], b) == LastAbove(s[..n], b)` |

### One key, then every key

**R3 · `forall b | b in m { L(b); }`** changes the **context**: it runs the lemma `L` at an
arbitrary key `b` of `m`, and afterwards `forall b :: b in m ==> (L's ensures at b)` is known. It
is how a fact about one key (a helper lemma) becomes the fact about every key that a `forall` in a
postcondition asks for. The body is a single lemma call, so the statement needs no `ensures`.
Placeholders: `m: map<int, nat>` with every value at most `|s|`, the R1 lemma as `L`. In the
exercise: `m` is the cache or the disk, `L` your helper at `(q, m[q])`.

| Experiment | Verifier |
|---|---|
| off R3 `forall b \| b in m { R1_append(s, x, m[b], b, 0); }` | ✗ postcondition `ensures forall b :: b in m ==> LastAbove((s + [x])[..m[b]], b) == LastAbove(s[..m[b]], b)` |

### One goal per step

**R4 · `match a { case Write(x) => … case _ => }`** in a lemma changes the **goal list**: one goal
per constructor. In each case the constructor's fields have names, and `Do(pd, a)` unfolds to that
case. A case that fails is reported at its own `case` line, so you see which step breaks the
invariant. `case _ =>` stands for every constructor not listed: put there the steps the verifier
proves by itself. Placeholders: the guide's notepad `Pad(s, pins)`, whose pins each remember
`LastAbove` of a prefix, `Good(pd)` (every pin is still right), and the steps
`Act = Write(x) | Wipe`. In the exercise: `st: Step`, with Update, CommitTx and CrashStep listed
and FlushLog, WritePage and Ack in `case _`.

| Experiment | Verifier |
|---|---|
| probe `assert a == Write(x);` | ✓ known |
| probe `assert Do(pd, a) == pd.(s := pd.s + [x]);` | ✓ known |
| probe `assert Good(pd.(s := pd.s + [x]));` | ✗ unknown |
| off R4 `forall b \| b in pd.pins { R1_append(pd.s, x, pd.pins[b].length, b, 0); }` | ✗ postcondition `ensures Good(Do(pd, a))` |
| probe `assert !a.Write?;` | ✓ known |

The first two probes are what the `match` itself gives: inside the case, `a` is `Write(x)` with
its field named `x`, and `Do(pd, a)` has unfolded to the Write branch. The third is the goal of
the Write case, before its step: the old pins about a prefix of `s` are not yet facts about a
prefix of `s + [x]`. Without the `match` (measured on a copy, body emptied) the same postcondition
is reported once, at the lemma's opening `{`, with no case to say which step broke it; and the
step cannot even be written, since `a.x` outside the case gives "destructor 'x' can only be
applied to datatype values constructed by 'Write'".

### Worked combination

**W1 · R4 + R2 + R3:** a step `Cut(f)` that keeps only the first `f` numbers, allowed only when
every pin's length is at most `f`. A cut is a step like any other, one more case of the `match`;
the case lifts R2 over the pins with an R3 `forall`. The pins' lengths are known to fit the cut
sequence by themselves (the probe): only the value needs the step.

| Experiment | Verifier |
|---|---|
| probe `assert forall b :: b in pd.pins ==> pd.pins[b].length <= \|pd.s[..f]\|;` | ✓ known |
| off W1 `forall b \| b in pd.pins { R2_cut(pd.s, f, pd.pins[b].length, b); }` | ✗ postcondition `ensures Good(Do2(pd, a))` |

The exercise has W1's shape twice: CrashStep is W1's Cut (the log cut to `flushed`, lifted over
the disk pages, which become the cache), and Update and CommitTx are R4's Write (the log
appended, lifted over the cache and the disk pages). `InvSafe` is W1's case on its own: one
`forall` over the disk pages.

## Traps

- **A case can be silent.** Each conjunct of `Inv` is reported once, at one case where it fails.
  With the four cases empty, CommitTx and CrashStep get the errors and Update gets none; Update's
  three errors appear once the other two are fixed. Do not conclude that a silent case is done.
- **CommitTx appends too.** It is easy to treat it as harmless: it adds no page, but every page
  copy and every acked commit is now about a prefix of a longer log, exactly as in Update.
- **The acked conjunct is a separate fact.** The page `forall`s do not carry
  `Commit(t) in log[..flushed]` over. It needs its own R1 assert at `n = flushed`, in each
  appending case.
- **The crash is just a step.** Its new cache is the old disk, so Inv's cache conjunct after a
  crash is the disk conjunct before it, cut to `flushed`. The disk conjunct's `n <= flushed` is
  what makes your cut helper's `requires` hold.
- **A full-length slice is free, a shorter one is not.** A slice of the full length of a
  sequence is that sequence, and the verifier knows it: `(s + [x])[..|s| + 1] == s + [x]` and
  `s[..f][..f] == s[..f]`. `(s + [x])[..n]` and `s[..f][..n]` for a smaller `n` need the assert.
  Update's new cache copy has `n = |log| + 1`, the full length of the new log, so it needs
  nothing; the old copies (smaller `n`) need the `forall`.
- **Helpers go after `END SPEC`.** `./check` accepts your own lemmas there; a helper inside a spec
  region changes the frozen text and fails the check.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a function of a prefix, after an append | `assert (s + [x])[..n] == s[..n];` | R1 |
| `y in` a prefix, after an append | the same assert | R1 |
| a function of a prefix, after a cut to `f >= n` | `assert s[..f][..n] == s[..n];` | R2 |
| a fact about every key of a map, from a one-key lemma | `forall q \| q in m { L(q, m[q]); }` | R3 |
| one goal per step of a machine | `match st case A(x) => … case _ =>` | R4 |
| a cut step's case | a `forall` over the map, calling the cut helper | W1 |
| a helper lemma of your own | after `END SPEC`, with `requires`/`ensures` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
