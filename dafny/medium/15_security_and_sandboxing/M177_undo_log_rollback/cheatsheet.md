# M177 · Undo log restores the file tree: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, recursive ghost functions, sequences and
slices `s[..k]`, `s[k..]`, datatypes and `match`, maps; `{:induction false}` with a recursive
lemma call as the induction hypothesis (M032). **New here:** map update and removal and map
equality (a before-image undoes a write), a spec function that peels off the LAST element of a
sequence unfolded on a sequence with one element put in FRONT, `decreases` on a lemma whose
state argument changes, induction on a front-recursive function that returns a pair, and a
bridging lemma between a front-first producer and a back-first consumer.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M177` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at that point (the body's `{`, or the `if` whose branch ends there) the context does not imply that `ensures` | the lemma call that supplies the missing fact: the induction hypothesis (R3, R4), a helper (W1), or the R2 step |
| cannot prove termination; try supplying a decreases clause | a recursive lemma call is not smaller under the default measure, the parameters in order, because the first parameter (the state) changes | `decreases \|log\|` on the lemma (R3) |
| decreases expression at index 0 must be bounded below by 0 (with related location: the lemma's first parameter) | the same default measure: its first component is an `int` that may be negative. It comes with the error above when the state is an `int` (the guide), not when it is a map (the exercise) | `decreases \|log\|` (R3) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `RollbackRestores`

Statement: for every starting tree `fs` and every sequence of agent ops, rolling back the whole log
that `Run` produced, starting from the tree `Run` produced, gives back `fs` exactly.

**The model.** A `Path` is a list of names and an `FS` maps each file's path to its contents
(directories are implicit). The agent may send any sequence of `Op`s: `Write(p, data)` creates or
overwrites the file `p`, `Delete(p)` removes it (nothing happens if `p` is absent). Before each op,
the log records the op's **before-image**: `Restore(p, old contents)` if `p` was a file,
`Remove(p)` if it was not. `Run` applies the ops oldest first and builds its log front-first: the
record for `ops[0]` goes in **front** of the log of the rest. `Rollback` applies the records
newest first: it peels off the **last** record and recurses on the rest. Bridging those two
directions is the exercise. There is no crash here (H106 adds crashes), no commit record and no
redo (transactions are topic 14).

### Undoing one op

**R1 · map update `m[k := v]` and removal `m - {k}`** change the **context**: `k` is a key of
`m[k := v]` with value `v`, `k` is not a key of `m - {k}`, and every other key keeps its membership
and value. Two maps are equal when they have the same keys with the same values, and the verifier
checks that key by key with no step. So a write is undone by its before-image: write the old value
back when `k` was a key, remove `k` when it was not. Removing `k` restores `m` only when `k` was
absent, which is why the log needs a `Remove` record and not only `Restore`. In the exercise,
undoing one op with its own record needs no step at all. Placeholders: `m: map<int, int>`,
`k v: int`, `w = m[k := v]`.

| Experiment | Verifier |
|---|---|
| off R1 `requires k !in m` | ✗ postcondition `ensures m[k := v] - {k} == m` |
| probe `assert w[k] == v;` | ✓ known |
| probe `assert k in m ==> w[k := m[k]] == m;` | ✓ known |
| probe `assert w - {k} == m;` | ✗ unknown |

### A record in front, consumed from the back

**R2 · `assert ([a] + log)[..|log|] == [a] + log[..|log| - 1];`** changes the **context**. A
function that peels off the **last** element (`Unwind` in the guide, `Rollback` in the exercise)
unfolds on `[a] + log` to its last record, which is known with no step, and the front part
`([a] + log)[..|log|]`. The verifier does not see by itself that this front part is again "one
record in front of a log", `[a] + log[..|log| - 1]`, so a lemma about "record in front of a log"
cannot be applied to it. The assert makes it compare the two sequences element by element
(extensionality). Placeholders: `x a: int`, `log: seq<int>` with `|log| > 0`, `Unwind` = add the
records to `x` newest first.

| Experiment | Verifier |
|---|---|
| probe `assert ([a] + log)[\|log\|] == log[\|log\| - 1];` | ✓ known |
| off R2 `assert ([a] + log)[..\|log\|] == [a] + log[..\|log\| - 1];` | ✗ postcondition `ensures Unwind(x, [a] + log) == Unwind(x + log[\|log\| - 1], [a] + log[..\|log\| - 1])` |

**R3 · induction on a log whose state argument changes** (`decreases |log|` and a recursive call).
`decreases |log|` changes the **goal list**: without it the measure is the parameters in order,
the state `x` first, and the recursive call passes `x + log[|log| - 1]`, which is not smaller. With
it, the call only has to shorten the log. The recursive call changes the **context**: it is the
induction hypothesis, and under `{:induction false}` nothing else supplies it. Placeholders:
`x d: int`, `log: seq<int>`.

| Experiment | Verifier |
|---|---|
| off R3 `decreases \|log\|` | ✗ termination `R3_shift(x + log[\|log\| - 1], d, log[..\|log\| - 1]);` |
| off R3 `R3_shift(x + log[\|log\| - 1], d, log[..\|log\| - 1]);` | ✗ postcondition `ensures Unwind(x + d, log) == Unwind(x, log) + d` |

With the `decreases` off there are two errors at the call: "cannot prove termination" and "decreases
expression at index 0 must be bounded below by 0" (the `int` `x` may be negative). In the exercise
the state is a map, so only the first one appears.

### The induction on the ops

**R4 · induction on a front-recursive function that returns a pair.** For `|ks| > 0`,
`Bump(x, ks)` unfolds by itself: its `.0` is the `.0` of the recursive result
`Bump(x + ks[0], ks[1..])`, and its `.1` is that result's log with one record put in front. That
changes the **context** with no step (the probe). The induction hypothesis is the lemma at the
recursive call's own arguments, `(x + ks[0], ks[1..])`: a recursive call, which changes the
**context**. Like R3 it needs `decreases |ks|`, since `x` changes. Placeholders: `x: int`,
`ks: seq<int>`, `Bump` = add `ks` to `x` oldest first, logging `-k` for each `k`.

| Experiment | Verifier |
|---|---|
| probe `assert Bump(x, ks).1 == [-ks[0]] + Bump(x + ks[0], ks[1..]).1;` | ✓ known |
| off R4 `R4_log_length(x + ks[0], ks[1..]);` | ✗ postcondition `ensures \|Bump(x, ks).1\| == \|ks\|` |

### Worked combinations

**W1 · R2 + R3:** `Unwind` of a log with one record `a` put in front. `Unwind` undoes newest
first, so the front record is applied **last**: `Unwind(x, [a] + log)` is `Unwind(x, log)`
followed by `+ a`. Induction on the log (R3), and in the case `|log| > 0` the R2 step splits
`[a] + log` so that the induction hypothesis applies to its front part.

| Experiment | Verifier |
|---|---|
| off W1 `decreases \|log\|` | ✗ termination `W1_front_last(x + log[\|log\| - 1], a, log[..\|log\| - 1]);` |
| off W1 `assert ([a] + log)[..\|log\|] == [a] + log[..\|log\| - 1];` | ✗ postcondition `ensures Unwind(x, [a] + log) == Unwind(x, log) + a` |
| off W1 `W1_front_last(x + log[\|log\| - 1], a, log[..\|log\| - 1]);` | ✗ postcondition `ensures Unwind(x, [a] + log) == Unwind(x, log) + a` |

The exercise's helper is W1 with a file tree for the counter and one undo record applied by
`ApplyUndo` instead of `+ a`. Its main lemma is R4's induction, with that helper called in the
case `|ops| > 0`; what is left is undoing one op (R1), which needs no step.

## Traps

- **Front-first producer, back-first consumer.** Inducting on `ops` alone gets stuck: `Run`
  builds its log as "record + log of the rest", and `Rollback` unfolds that term from the other
  end. Without a helper about that term, the case `|ops| > 0` fails with
  "a postcondition could not be proved on this return path" at its `if`, even with the induction
  hypothesis called.
- **The front record is undone last.** A helper that undoes the front record first (applies it to
  the state and then rolls back the rest) is false: Dafny reports the postcondition error on the
  helper, and the main lemma still fails.
- **The default measure includes the state.** A helper whose first parameter is the tree, which
  changes in its recursive call, gives "cannot prove termination; try supplying a decreases
  clause" at that call. Put a `decreases` on the log's length (R3), or order the parameters so the
  log comes first.
- **Rollback of "record + log" does not unfold by itself into "record + shorter log".** Without
  the R2 sequence-equality step the helper fails with the postcondition error at its
  `if |log| > 0`.
- **`{:induction false}` is on the spec lemma** so that its induction hypothesis is a call you
  write: with automatic induction Dafny would supply it, and the exercise would only be the helper.
  Your own helper may leave the attribute off, but automatic induction still needs a measure it
  can use: with the tree as first parameter and no `decreases`, the helper fails with only the
  postcondition error at its `if |log| > 0`, and no termination error points at the cause.
  With `decreases |log|` (or the log as first parameter) automatic induction supplies the
  helper's recursive call, but never the R2 step.
- **Undoing one op needs nothing.** The before-image and map equality key by key (R1) are known
  to the verifier; a lemma for one op is allowed but redundant.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| undo a map write | the before-image: `m[k := old value]` if `k` was a key, `m - {k}` if not; equality is automatic | R1 |
| unfold a last-element-recursive function on `[a] + log` | `assert ([a] + log)[..\|log\|] == [a] + log[..\|log\| - 1];` in the case `\|log\| > 0` | R2 |
| a lemma whose state argument changes in its recursive call | `decreases \|log\|` | R3 |
| induction hypothesis under `{:induction false}` | a recursive call on a shorter log or `ks[1..]` | R3, R4 |
| unfold a front-recursive pair-valued function one step | nothing: `F(x, ks).1 == [r] + F(x', ks[1..]).1` is known for `\|ks\| > 0` | R4 |
| bridge a front-first log and a back-first consumer | a helper lemma: the consumer on `[a] + log` in terms of the consumer on `log` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
