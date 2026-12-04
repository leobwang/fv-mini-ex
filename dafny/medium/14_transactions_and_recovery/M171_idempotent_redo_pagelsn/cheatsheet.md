# M171 · Crash during redo: pageLSN makes redo idempotent: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive functions with `decreases`,
sequences, maps and map comprehensions, datatypes and datatype update `d.(f := v)`.
**New here:** automatic induction and the `decreases` it follows, generalizing a lemma to a middle
point, lifting a per-key lemma over a map with a forall statement, naming a witness with `:|`
inside a forall statement, and proving an `exists` by a lemma call that supplies the witness.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M171` checks that. To try a SKELETON
checkpoint, copy `problem.dfy`, edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`), on a lemma with an empty body | automatic induction did not give the `ensures`: the statement is not general enough, or the induction hypothesis it needs is not at a smaller argument | generalize to a middle point (R2), or give the lemma the function's `decreases` (R1) |
| a postcondition could not be proved on this return path, on a lemma that should follow from another | a lemma call is missing, or a map equation was not reduced to one equation per key | the call (R2, R5), or a forall statement over the keys (R3) |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` at the arbitrary key | the lemma call that gives it (R4, W1) |
| a precondition for this call could not be proved (+ related location: the callee's `requires`) | the caller does not know the callee's `requires` at these arguments | call first the lemma that proves it (in the exercise, `Covered` before `Skip`), or prove the `forall` the `requires` asks for with a forall statement |
| Related location: this proposition could not be proved | points into the body of a predicate used by the failing `requires` (here MidRedo's `forall` conjunct) | the step that proves that conjunct |
| cannot establish the existence of LHS values that satisfy the such-that predicate | a `:\|` asks for a value the context does not say exists | `:\|` only on a known `exists`, e.g. one from a `requires` (R4) |

---

## Part 1 · `CrashDuringRedo`

The domain. ARIES-style recovery (ARIES: Algorithms for Recovery and Isolation Exploiting
Semantics, the standard database recovery algorithm) *repeats history*: after a crash it redoes
the log's updates on the pages that reached disk. A page on disk may already reflect some of those updates (it was
written back after them). Here every update is an increment, `Upd(p, delta)` adds `delta`, so
redoing one twice gives the wrong value. That is why each page carries a **pageLSN** (LSN: log sequence number, here the record's index
in the log `L`): the copy
`Page(val, n)` reflects all of its own log records in `L[..n]`, and redo applies record `i` to page
`p` only if `L[i]` is `p`'s record and `n <= i`, then sets `n := i + 1`. Recovery writes redone
pages back to disk at any time, page by page, and a crash can strike in the middle. The disk after
such a crash holds, for each page, the page after SOME prefix `m` of the redo pass
(`Partial(s0.disk[p], p, L, m)` with `L = s.log`), with a different `m` for each page (`m = 0`:
the page was not written back yet). The theorem says that recovery from
there gives the same result as the first recovery would have: the increments below `m` are already
in the page, and the pageLSN turns them into no-ops. Without the test `pg.n <= i` the theorem is
false (see Traps). The given `Crash(s)` keeps the log and the disk and drops the cache, so the
cache's contents play no role.

Statement: `Recover(Crash(s)) == Recover(s0)` whenever `MidRedo(s0, s)`. Both sides are `State`s
built by `Recover`, with the same log and the same page ids, so the work is one equation per page.

### Proving a helper by induction

**R1 · `decreases |s| - i` on a lemma** changes the **context**. With an empty body, Dafny proves
a lemma by **automatic induction**: it assumes the lemma's own `ensures` at every argument that is
smaller under the lemma's `decreases`. The default measure is the parameters in order. For a lemma
about a function that counts up (`Run(x, s, i)` is defined from `Run(_, s, i + 1)`) the hypothesis
it needs is at `i + 1`, which is not smaller by default, so it is not assumed. Writing the
function's own measure `|s| - i` makes `i + 1` smaller. In the exercise `RedoFrom` counts up, so a
helper whose statement runs `RedoFrom` from `k` to `m` needs `decreases m - k`. Placeholders:
`Run(x, s, i)`, the running max of `x` and `s[i..]`; `ensures x <= Run(x, s, i)`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases \|s\| - i` | ✗ postcondition `ensures x <= Run(x, s, i)` |
| probe `assert i < \|s\| ==> Max(x, s[i]) <= Run(Max(x, s[i]), s, i + 1);` | ✓ known |

The probe is the induction hypothesis at `i + 1`, with `Max(x, s[i])` for `x`: automatic induction
assumes it for every value of the other parameters.

**R2 · a lemma stated at an arbitrary middle point `m`** changes the **context** where it is
called. A statement about the whole sequence is often not provable by induction as it stands: the
hypothesis at a smaller argument says nothing useful about it. Generalize it to every `m`. For a
function that counts down on `m` (`Upto` peels off `s[m - 1]`, like the exercise's `Partial`),
automatic induction on `m` then proves it with an empty body and no `decreases`. Call it at the end
point. Placeholders: `Upto(x, s, m)`, the running max of `x` and `s[..m]`;
`R2_mid`: `Run(x, s, 0) == Run(Upto(x, s, m), s, m)`; `R2_ends`: the same at `m = |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert 0 < m ==> Run(x, s, 0) == Run(Upto(x, s, m - 1), s, m - 1);` | ✓ known |
| probe `assert Run(x, s, 0) == Upto(x, s, \|s\|);` | ✗ unknown |
| off R2 `R2_mid(x, s, \|s\|);` | ✗ postcondition `ensures Run(x, s, 0) == Upto(x, s, \|s\|)` |
| probe `assert Run(Upto(x, s, \|s\|), s, \|s\|) == Upto(x, s, \|s\|);` | ✓ known |

The first probe (in `R2_mid`) is its induction hypothesis at `m - 1`. The second, before the call,
shows the end-point fact is not known without it. The last shows the other half of the call's use:
`Run` from `|s|` is its start value, by unfolding once.

### Lifting to every page

**R3 · `forall k | k in d { L(k); }`** changes the **context**: it runs the lemma `L` at an
arbitrary key `k`, and afterwards `forall k :: k in d ==> (L's ensures at k)` is known. That is
enough for an equation between two map comprehensions over the same keys: the verifier compares
them key by key with no further step. Placeholders: `d: map<int, int>`, the two maps
`map k | k in d :: Run(d[k], s, 0)` and `map k | k in d :: Upto(d[k], s, |s|)`.

| Experiment | Verifier |
|---|---|
| off R3 `forall k \| k in d { R2_ends(d[k], s); }` | ✗ postcondition `ensures (map k \| k in d :: Run(d[k], s, 0)) == (map k \| k in d :: Upto(d[k], s, \|s\|))` |
| probe `assert forall k :: k in d ==> Run(d[k], s, 0) == Upto(d[k], s, \|s\|);` | ✓ known |

In the exercise the two maps are inside two `State`s built by `Recover`, with the same log and
cache; the datatype equation reduces to the map equation by itself.

**R4 · `var i :| P(k, i);` inside a forall statement** changes the **context**. A `requires` of the
form `forall k :: k in d ==> exists i :: P(k, i)` gives, at the forall statement's `k`, an `exists`
whose witness has no name. `var i :| P(k, i);` names one: afterwards `P(k, i)` is known and `i` can
be a lemma argument. With more than one statement in its body, the forall statement needs its own
`ensures` (otherwise nothing is concluded). Placeholders: `requires` each `d[k]` is
`Run(k, s, i)` for some `i`; `ensures forall k :: k in d ==> k <= d[k]`.

| Experiment | Verifier |
|---|---|
| probe `assert exists i :: 0 <= i <= \|s\| && d[k] == Run(k, s, i);` | ✓ known |
| probe `var bad :\| 0 <= bad <= \|s\| && d[k] == Upto(k, s, bad);` | ✗ unknown: "cannot establish the existence of LHS values that satisfy the such-that predicate" |
| off R4 `R1_up(k, s, i);` | ✗ forall postcondition `ensures k <= d[k]` |

The second probe fails at the `:|` line itself ("cannot establish the existence of LHS values …"):
`:|` names a witness only of an `exists` the verifier knows.

### Worked combination

**W1 · R4 + R3:** an equation between a map comprehension and a map, key by key, when each key's
value comes with an `exists`. The forall statement has an `ensures` (two statements in its body),
names the witness (R4) and calls a lemma at it; the map equation follows key by key (R3).
Placeholders: `ensures (map k | k in d :: Max(k, d[k])) == d`.

| Experiment | Verifier |
|---|---|
| off W1 `R1_up(k, s, i);` | ✗ forall postcondition `ensures Max(k, d[k]) == d[k]` |
| probe `assert (map k \| k in d :: Max(k, d[k])).Keys == d.Keys;` | ✓ known |

The exercise has the same shape with three calls in the body: two helpers about `s0`'s page at the
named `m`, which give the third helper's `requires` and the split at `m`, and one about `s`'s page.

## Part 2 · `RecoverTwice`

Statement: `Recover(Crash(Recover(s))) == Recover(s)`: a crash right after recovery, then recovery
again, changes nothing. `Recover(s)` is `s` at the end of its own redo pass, so this is
`CrashDuringRedo` with `m = |s.log|` for every page. What is left is proving `MidRedo`'s
`forall … exists`.

**R5 · a lemma call before an `exists` goal** changes the **context**. The verifier never invents
a witness: it tries only terms already in the proof. A lemma whose `ensures` mentions the witness
term puts it in, and the `exists` is found with no `assert`. Inside a forall statement whose body
is that single call, the `forall … exists` is found the same way, with no `ensures` line.
Placeholders: `ensures exists m :: 0 <= m <= |s| && Run(x, s, 0) == Upto(x, s, m)`; the call
`R2_ends(x, s)` mentions `Upto(x, s, |s|)`.

| Experiment | Verifier |
|---|---|
| probe `assert exists m :: 0 <= m <= \|s\| && Run(x, s, 0) == Upto(x, s, m);` | ✗ unknown |
| off R5 `R2_ends(x, s);` | ✗ postcondition `ensures exists m :: 0 <= m <= \|s\| && Run(x, s, 0) == Upto(x, s, m)` |

## Traps

- **The end-to-end statement does not prove itself.** `RedoFrom(Partial(pg, p, L, m), p, L, 0) ==
  RedoFrom(pg, p, L, 0)` with an empty body fails, and so does `RedoFrom(RedoFrom(pg, p, L, 0), p, L,
  0) == RedoFrom(pg, p, L, 0)`. Split it into facts that automatic induction proves: the pass split
  at `m` (R2), the pageLSN after `m` records, and "reflected records are no-ops".
- **`decreases` is part of the statement for a count-up lemma.** A helper about `RedoFrom(pg, p, L,
  k)` with an empty body and no `decreases m - k` fails with "a postcondition could not be proved"
  even though it is true (R1). A recursive call `Skip(pg, p, L, k + 1, m);` does not help without
  the `decreases` either: it then fails termination.
- **Covered is about the original page, Skip about the crashed one.** The crashed page is
  `Partial(s0.disk[p], p, L, m)`, so the pageLSN fact is proved about `Partial` of `s0`'s page, and
  the no-op fact is used on `s.disk[p]`. Without the pageLSN fact, the no-op lemma's `requires` is
  "a precondition for this call could not be proved".
- **Without the pageLSN test both theorems are false.** With `Step` changed to `if L[i].p == p
  then Page(pg.val + L[i].delta, i + 1) else pg`, the log `[Upd(0, 1)]` and the disk page
  `Page(0, 0)` give a counterexample: recovery gives `Page(1, 1)`, a crash after it (or after the
  first record, the same page) and recovery again give `Page(2, 1)`. The verifier proves both
  counterexample lemmas, and only `Skip` fails ("a postcondition could not be proved"): the no-op
  fact is exactly what the pageLSN buys.
- **The pageLSN rule is `pg.n <= i`, not `<`.** `n` counts records: `n = i` means record `i` is not
  reflected yet. There is no `-1` sentinel: a page that reflects nothing has `n = 0`.
- **Pages crash independently.** MidRedo picks one `m` per page, so name `m` inside the forall
  statement, at `p`, not once outside it.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier one was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| prove a count-up helper by automatic induction | empty body plus `decreases m - k` (the function's own measure) | R1 |
| a fact about the whole pass that induction cannot do directly | a lemma at an arbitrary middle point `m`, called at the end point | R2 |
| one equation per page for a map equation | `forall p \| p in d { L(p); }`, or with `ensures` for a longer body | R3 |
| name the witness of a per-key `exists` | `var m :\| P(p, m);` inside the forall statement | R4 |
| a forall statement with several statements | `forall p \| p in d ensures Q(p) { var m :\| …; L1(…); L2(…); }` | W1 |
| prove an `exists` | call a lemma whose `ensures` mentions the witness term | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
