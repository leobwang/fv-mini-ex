# M246 · Pipe: in order, EOF, EPIPE: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn_…** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes and the update syntax `d.(f := v)`, ghost predicates, lemmas
with `requires`/`ensures`, recursive lemma calls, sequences and slices `s[..k]`, `s[k..]`, and a
state machine given as `Init`/`Next`/`IsTrace` predicates. **New here:** ghost history fields in a
datatype, the sequence prefix `a <= b` and the rest of a prefix, and an inductive invariant built on
a history equation. **Used again:** induction along a run, and a `forall` statement that collects a
per-index lemma.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M246` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | what the verifier knows at the end does not imply that `ensures` | a lemma call or `assert` that supplies the missing fact |
| … + Related location: this proposition could not be proved (inside a predicate's body) | the part of the predicate that fails. For an invariant step it is the line of `Safety` some step BROKE, not the conjunct that is missing | ask which step breaks it from which state; add the fact that rules that state out (R1) |
| … one error per conjunct of the invariant, in the trace lemma (at most 5 are listed) | the lemma knows nothing about `t[k - 1]` | the recursive call (R3) |
| … related location `ensures exists c :: …` | the verifier found no witness for the `exists` | assert the property at a concrete term (R2) |
| Warning: Could not find a trigger for this quantifier (on a `forall` statement) | the statement has an empty body and concludes nothing; warnings fail the checker | put the lemma call in its body (R4) |

---

## Part 1 · `Inv`

Statement: yours to write. A predicate on one state that holds at `Init`, is kept by every `Next`
step, and gives `Safety`. `Safety` (readers get the written bytes in order, the buffer is bounded,
`Eof` only with every write end closed and every byte delivered, `EPIPE` only without a reader) is
not kept by the steps on its own: it never says which bytes `buf` holds, and `Read` moves bytes from
`buf` to `delivered`.

A **ghost field** (`ghost written: seq<int>` in a constructor) exists only for the proof: specs,
predicates and lemmas may read it, compiled code may not. `written` and `delivered` record the
past, so the invariant can say what happened before. Every predicate in this exercise is ghost,
so nothing changes for you except that the fields cost nothing at run time.

**R1 · a history equation** changes the **context**. A safety property often fails to survive one
step only from states that no run reaches. Dafny does not know which states are reachable: it
checks the step from every state that satisfies the hypothesis, such as a jar holding coins nobody
dropped. Ghost history fields record the past, and an equation between the history and the real
state ("every coin dropped was taken out or is still in the jar": `taken + coins == dropped`) rules
the unreachable states out. Then every step keeps the property. Dafny splits `JNext` into its steps
and names each step's hidden amount `n` by itself. When the equation is missing, the related
location is the body of the property a step BROKE (`Fair`), not the fact that is missing.
Placeholders: the jar `Jar(coins, dropped, taken, slips)`, the steps `Drop`, `Take`, the safety
property `Fair` (`taken <= dropped`).

| Experiment | Verifier |
|---|---|
| off R1 `requires j.taken + j.coins == j.dropped` | ✗ postcondition `ensures Fair(j')` |
| probe `assert j.coins <= j.dropped;` | ✓ known |
| probe `assert j'.taken + j'.coins == j'.dropped;` | ✓ known |
| probe `assert j.coins == 0;` | ✗ unknown |

The second probe is the point: the equation is not only enough for `Fair`, it is kept by both steps
itself. The third shows that the lemma may start from any state the hypotheses allow. In the
exercise, ask the same question of `Read`: from which states does moving `buf[..m]` to the back of
`delivered` keep `delivered <= written`, and keep `Eof` honest?

**R2 · `a <= b` on sequences** changes the **goal**: `a` is a prefix of `b`, that is
`|a| <= |b|` and `a == b[..|a|]`. Prefix facts that follow from `+` and slices are automatic:
`a <= a + c`, a sequence cut at `m` and glued back (`b[..m] + b[m..] == b`), and regrouping
`(a + b[..m]) + b[m..] == a + b`. The other direction is not: from `a <= b`, Dafny never invents
the rest `c` with `b == a + c`. Name it: the rest is `b[|a|..]`. Placeholders: `a b: seq<int>`
with `a <= b`, a cut point `m <= |b|`.

| Experiment | Verifier |
|---|---|
| probe `assert a == b[..\|a\|];` | ✓ known |
| probe `assert a <= a + [7];` | ✓ known |
| probe `assert b[..m] + b[m..] == b;` | ✓ known |
| probe `assert (a + b[..m]) + b[m..] == a + b;` | ✓ known |
| off R2 `assert b == a + b[\|a\|..];` | ✗ postcondition `ensures exists c :: b == a + c` |

In the exercise, `delivered <= written` leaves a rest of `written`. Which bytes are those, and
where are they now?

## Part 2 · `Safe`

Statement: every state of every trace satisfies `Safety`. Prove it through `Inv`: `Inv` holds at
every index of the trace (a helper lemma, by induction on the index), and `Inv` gives `Safety`.

**R3 · a recursive call on `k - 1`** changes the **context**: it is the induction hypothesis,
`JInv(t[k - 1])`. `JTrace` already links `t[k - 1]` to `t[k]` by `JNext`, so with the hypothesis
Dafny checks the last step by itself (R1's argument). At `k == 0`, `JInit` gives `JInv` with no
step. Dafny does not do this induction on its own: without the call, every conjunct of `JInv`
fails, one error each. Placeholders: `t: seq<Jar>`, `k: nat`, the invariant `JInv`.

| Experiment | Verifier |
|---|---|
| off R3 `R3_trace(t, k - 1);` | ✗ postcondition `j.taken <= j.dropped` · ✗ postcondition `ensures JInv(t[k])` |
| probe `assert JNext(t[k - 1], t[k]);` | ✓ known |

The row is two errors, one for each conjunct of `JInv` (the first points into `Fair`'s body). The
probe shows the link is already known: the missing piece is the hypothesis, not the step.

**R4 · `forall k | R(k) { L(k); }`** changes the **context**: `L`'s `ensures` at every `k` with
`R(k)` becomes known. The body is a single lemma call, so the statement needs no `ensures` of its
own. With an empty body it concludes nothing, and Dafny also warns "Could not find a trigger for
this quantifier" on the `forall` line, which fails the checker. Placeholders: `t: seq<Jar>`, the
per-index lemma `R3_trace`.

| Experiment | Verifier |
|---|---|
| off R4 `R3_trace(t, k);` | ✗ postcondition `ensures forall k :: 0 <= k < \|t\| ==> Fair(t[k])` |

`JInv(t[k])` gives `Fair(t[k])` with no step: Dafny unfolds `JInv` by itself.

### Worked combination

**W1 · R2 + R3** for a history that only grows, a property between two points of a run rather than
an invariant at one: the slips at an earlier index `i` are a prefix of the slips at a later index
`j`. Induction on `j`, stopping at `i` (R3). One step grows `slips` by `+ [n]` or leaves it alone,
and prefix is transitive, both automatic (R2), so the last step needs nothing.

| Experiment | Verifier |
|---|---|
| off W1 `W1_grows(t, i, j - 1);` | ✗ postcondition `ensures t[i].slips <= t[j].slips` |
| probe `assert t[j - 1].slips <= t[j].slips;` | ✓ known |

The exercise's `Safe` uses R3 the same way at one index, with `Inv` in place of the prefix.

## Traps

- **`Inv := Safety` does not work.** Safety is not inductive: `Read` from a state where `buf` holds
  a byte no write put there breaks `delivered <= written`, and `Read` on an empty `buf` with no
  writer, from a state where a written byte is in neither `delivered` nor `buf`, breaks the `Eof`
  line. Those states are unreachable, and `Inv` must say why. Measured: 2 errors in the trace
  lemma, one per broken line of `Safety`.
- **The related location is the broken line of `Safety`, not the missing conjunct.** Read it as
  "some step breaks this from a state your `Inv` still allows", and find that state.
- **Counting is not enough.** A conjunct about lengths only (how many bytes are delivered,
  buffered and written) still allows a `buf` with the right number of wrong bytes: 1 error, related
  location the `delivered <= written` line of `Safety`.
- **Do not leave `Safety` out of `Inv`.** The history fact alone does not give the buffer bound or
  the `EPIPE` line; the error then moves to `Safe`.
- **The trace lemma needs its recursive call.** Dafny does not do this induction by itself: an empty
  body makes every part of `Inv` fail; Dafny lists the first 5 errors (its limit per lemma).
- **An empty `forall` statement** gives a trigger warning, and warnings fail the checker.
- **Why `Write` tests `n <= 0`, not `n == 0`.** `CAP - |buf|` is negative only in a state with an
  overfull buffer. No run reaches one, but a ghost predicate must be well-formed in every state:
  with `n == 0`, Dafny rejects `Write` itself ("value does not satisfy the subset constraints of
  'nat'" at `Bytes(n)`). So `Write` returns `EAGAIN` for any `n <= 0`, and moves bytes only when
  `n > 0`. Reading the spec, treat `n <= 0` as "the buffer is full".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a property the steps keep | `ghost predicate Inv(s) { && Safety(s) && (history fact) }` | R1 |
| tie a ghost history to the real state | an equation: what happened == what was used up + what is still here | R1 |
| find a missing conjunct | read the related location as "a step broke this"; find the state | R1 |
| `a` is a prefix of `b` | `a <= b`, i.e. `\|a\| <= \|b\| && a == b[..\|a\|]` | R2 |
| the rest of a prefix | `b[\|a\|..]`, with `b == a + b[\|a\|..]` | R2 |
| cut a sequence and glue it back | `b[..m] + b[m..] == b` (automatic) | R2 |
| the invariant at every index of a run | `lemma L(t, k) requires IsTrace(t) && k < \|t\| ensures Inv(t[k]) { if k > 0 { L(t, k - 1); } }` | R3 |
| a per-index lemma for every index | `forall k \| 0 <= k < \|t\| { L(t, k); }` | R4 |
| a history only grows along a run | induction on the later index, `if i < j { L(t, i, j - 1); }` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
