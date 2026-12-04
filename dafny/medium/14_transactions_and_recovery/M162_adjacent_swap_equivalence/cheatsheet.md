# M162 · Swapping non-conflicting neighbours: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, lemmas, `requires`/`ensures`, `if`, sequences and slices
`s[..k]`, maps, tuples, datatypes with destructors (`h[i].t`), and a lemma that calls itself on a
smaller argument (an induction). M161 (the same `Op` and `Conflict`).
**New here:** `decreases` on a state-passing function or lemma, an append lemma by induction on
the first part, splitting a sequence into named parts, comparing two states with one `assert`,
and a `forall` statement that proves an `ensures forall`.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M162` checks that. To try a SKELETON
checkpoint, copy `problem.dfy`, edit the copy, and run `tools/check-file <copy>`.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of the lemma, or of one `if` branch of it, the context does not imply that `ensures` | the missing assert or lemma call in that branch (R2, R3, R4) |
| possible violation of postcondition of forall statement | the block of a `forall … ensures Q(t) { … }` does not prove `Q(t)` for an arbitrary `t` | the lemma calls at `t` inside the block (R5) |
| cannot prove termination; try supplying a decreases clause | a recursive call (of a function or a lemma) does not shrink the default measure, the parameters in order | `decreases \|s\|` on the argument that shrinks (R1) |
| assertion might not hold | the asserted fact is not known there | the `requires` or step that would supply it (W2) |
| Verification out of resource | the verifier gave up searching, usually while unfolding a recursive function on its own; the goal is not shown false | restore the missing assert that hands it the unfolding (the slice assert of R2), or keep `{:induction false}` |

---

## Part 1 · `SwapEquiv`

The domain. A database runs the operations of several transactions one at a time, interleaved.
Two histories are **equivalent** when, from every starting database, they leave the same final
state and every transaction reads the same values, in the same order. A serial history runs each
transaction's operations together, one transaction after another. The classic test for
"equivalent to some serial history" is conflict serializability: build the precedence graph (M161)
and check that it has no cycle. The precedence graph has an edge `t -> u` when an operation
of `t` conflicts with a later operation of `u`. The reason the test works is this exercise. Two neighbouring
operations of different transactions that do not conflict (different keys, or both reads) can be
swapped without changing anything anyone sees. An acyclic graph lets you sort the history into a
serial one by such swaps alone (H096 does that). Two operations of the SAME transaction are never
swapped: a transaction's program order is fixed. They also never `Conflict` (the definition asks
for different transactions), so `!Conflict` alone does not exclude them, and the lemma needs the
separate `requires h[i].t != h[i + 1].t`. Without it the lemma is false: `Write(t, k, 1)` next
to `Write(t, k, 2)` do not conflict, yet swapping them changes `Final`. (Some same-transaction
swaps change nothing, such as two writes to different keys; the lemma simply does not cover them.)

Statement: `Final(db, h)` and `ReadsOf(db, h, t)` run `h` front to back, handing the state on
(state-passing). `SwapEquiv` says that `Swap(h, i)` and `h` agree on both, for every `db` and every
`t`. `FinalAppend` is given: cutting a run into `p` then `q` means running `q` from the state `p`
ends in. You write the same lemma for `ReadsOf` (as a helper after `SwapEquiv`'s closing brace), cut `h` around the
pair, and show the pair commutes.

### Recursion that hands a state on

**R1 · `decreases |s|` on a state-passing function** changes the **goal list**. Without a
`decreases`, Dafny measures a recursive call by the parameters in order, first parameter first. In
a state-passing function the first parameter is the state, and the call changes it, so that
measure need not go down. `decreases |s|` measures by the
sequence alone, which the call shortens. A lemma that inducts over such a function (`FinalAppend`,
your helper) needs the same clause. Placeholders: the state `y: int`, the sequence `s: seq<int>`;
`R1_Peak(y, s)` is the largest of `y` and the elements of `s`.

| Experiment | Verifier |
|---|---|
| off R1 `decreases \|s\|` | ✗ termination `R1_Peak(if s[0] > y then s[0] else y, s[1..])` · ✗ termination `function R1_Peak(y: int, s: seq<int>): int` |

**R2 · an append lemma by induction on the first part `p`** changes the **context** of each
branch. Three steps, all needed:

- `p` empty: `assert p + q == q;`. The verifier does not simplify `[] + q` to `q` by itself.
- `p` not empty: `assert (p + q)[1..] == p[1..] + q;`. After it, `Run(y, p + q)` unfolds one
  element, to `Run(y + p[0], p[1..] + q)` (the first probe, which is unknown before the assert).
- the recursive call at the **next state** `y + p[0]` and the shorter `p[1..]`: the induction
  hypothesis. It must pass the state the first element left, not `y`.

`Run(y, p)` itself unfolds one element with no step (the second probe). The guide lemma carries
`{:induction false}`, so Dafny does not induct by itself and each step shows its error.
Placeholders: `Run(y, s)`, a counter that starts at `y` and adds each element of `s`. In the
exercise this is the given `FinalAppend`, with `Apply(db, p[0])` as the next state.

| Experiment | Verifier |
|---|---|
| off R2 `assert p + q == q;` | ✗ postcondition `ensures Run(y, p + q) == Run(Run(y, p), q)` |
| probe `assert Run(y, p + q) == Run(y + p[0], p[1..] + q);` | ✗ unknown |
| off R2 `assert (p + q)[1..] == p[1..] + q;` | ✗ postcondition `ensures Run(y, p + q) == Run(Run(y, p), q)` |
| off R2 `R2_RunAppend(y + p[0], p[1..], q);` | ✗ postcondition `ensures Run(y, p + q) == Run(Run(y, p), q)` |
| probe `assert Run(y, p) == Run(y + p[0], p[1..]);` | ✓ known |

### Cutting the history around the pair

**R3 · `assert s == x + (u + r);`** (splitting a sequence into named parts) changes the
**context**: afterwards `s` and the concatenation are the same value, so a lemma's fact about
`Run(y, x + (u + r))` is a fact about `Run(y, s)`. The two-part split `s[..i] + s[i..]` is known by
itself (the probe). A split into three parts, with the middle one written element by element, is
not. Write the parts in the shape the lemma call takes: `x + (u + r)`, not `(x + u) + r`.
Placeholders: `s: seq<int>`, a position `i` with `i + 1 < |s|`.

| Experiment | Verifier |
|---|---|
| probe `assert s == s[..i] + s[i..];` | ✓ known |
| off R3 `assert s == s[..i] + ([s[i], s[i + 1]] + s[i + 2..]);` | ✗ postcondition `ensures Run(y, s) == Run(Run(y, s[..i]), [s[i], s[i + 1]] + s[i + 2..])` |

In the exercise you need two such asserts: one for `h`, and one for `Swap(h, i)`, whose definition
`h[..i] + [h[i + 1], h[i]] + h[i + 2..]` groups as `(x + [b, a]) + r`.

### The pair itself

**R4 · `assert m[j := u][k := w] == m[k := w][j := u];`** (two states are equal) changes the
**context**. The verifier proves two maps equal key by key once asked, but it does not compare two
states by itself: without the assert, `Fill` run from one state and `Fill` run from the other are
unrelated values. After it, every function of one state is that function of the other.
Placeholders: bins `m: map<nat, int>`, two different bins `j != k`; `Fill(m, s)` runs a sequence of
Puts from the state `m` (state-passing, like `Run`).

| Experiment | Verifier |
|---|---|
| probe `assert m[j := u][k := w][j] == u;` | ✓ known |
| off R4 `assert m[j := u][k := w] == m[k := w][j := u];` | ✗ postcondition `ensures Fill(m[j := u][k := w], s) == Fill(m[k := w][j := u], s)` |

### Every transaction at once

**R5 · `forall y ensures Q(y) { … }`** (a forall statement) changes the **goal**: to prove an
`ensures forall y :: Q(y)`, prove `Q(y)` for an arbitrary `y` inside the block, where lemma calls
at `y` are allowed. The block may hold several calls. Afterwards `forall y :: Q(y)` is known, and
the verifier uses it at any value (the probe). Placeholders: `s: seq<int>`, the lemma
`R2_RunAppend` called twice at `y`.

| Experiment | Verifier |
|---|---|
| off R5 `R2_RunAppend(y, s, s);` | ✗ forall postcondition `forall y ensures Run(y, s + s) == Run(Run(y, s), s)` |
| off R5 `R2_RunAppend(y, s, [0]);` | ✗ forall postcondition `forall y ensures Run(y, s + s) == Run(Run(y, s), s)` |
| probe `assert Run(5, s + [0]) == Run(5, s);` | ✓ known |

### Worked combinations

**W1 · R1 + R2 on an output function:** what all of `p + q` shows is what `p` shows, then what `q`
shows when it starts in the state that `p` **ends** in, `Run(y, p)`. The same three steps as R2.
`Marks(y, p)` unfolds one element by itself (the probe). Placeholders: `Marks(y, s)`, the counter's
value at each `0` of `s`, in order. Your helper is this lemma, for `ReadsOf` and `Final`.

| Experiment | Verifier |
|---|---|
| off W1 `assert p + q == q;` | ✗ postcondition `ensures Marks(y, p + q) == Marks(y, p) + Marks(Run(y, p), q)` |
| off W1 `assert (p + q)[1..] == p[1..] + q;` | ✗ postcondition `ensures Marks(y, p + q) == Marks(y, p) + Marks(Run(y, p), q)` |
| off W1 `W1_MarksAppend(y + p[0], p[1..], q);` | ✗ postcondition `ensures Marks(y, p + q) == Marks(y, p) + Marks(Run(y, p), q)` |
| probe `assert Marks(y, p) == (if p[0] == 0 then [y] else []) + Marks(y + p[0], p[1..]);` | ✓ known |

**W2 · R4 for a step function with an `if`, inside a state-passing run:** two neighbouring Puts
commute when they do not clash (different bins, or one of them leaves the bins alone).
`Fill(m, [e1, e2] + r)` unfolds the two Puts by itself (the probe). Then one assert that the two
states are equal, written with `Put`, finishes the proof: the verifier splits `Put`'s `if` cases by
itself. Without the `requires` the two states can differ, and the assert fails. Placeholders: bins
`m`, entries `e1 e2: (nat, int)`, the rest `r`. In the exercise the step function is `Apply`, its
cases are `Read`/`Write`, and the `requires` is "different transactions and no conflict".

| Experiment | Verifier |
|---|---|
| off W2 `requires e1.0 != e2.0 \|\| e1.1 == 0 \|\| e2.1 == 0` | ✗ assertion `assert Put(Put(m, e1), e2) == Put(Put(m, e2), e1);` |
| probe `assert Fill(m, [e1, e2] + r) == Fill(Put(Put(m, e1), e2), r);` | ✓ known |
| off W2 `assert Put(Put(m, e1), e2) == Put(Put(m, e2), e1);` | ✗ postcondition `ensures Fill(m, [e1, e2] + r) == Fill(m, [e2, e1] + r)` |

The exercise: cut `h` at `x` with R3, run the given `FinalAppend` and your W1-style helper across
the cut, settle the pair with one W2-style assert, and put the per-transaction calls in an R5 block.

## Traps

- **The second part starts where the first part ends.** In the helper, `q` runs from
  `Final(db, p)`, not from `db`. Started from `db` the helper is false: its `else` branch fails,
  and so does the `forall` in `SwapEquiv`.
- **`decreases |p|` on the helper.** The state comes first and changes in the recursive call, so
  without it the call gives "cannot prove termination". `FinalAppend` shows the clause.
- **The recursive call passes the next state.** `ReadsAppend(Apply(db, p[0]), p[1..], q, t)`, not
  `db`: with `db` the `else` branch fails.
- **With or without `{:induction false}` on your helper.** With it (as in `FinalAppend`), the
  recursive call is needed. Without it Dafny inducts by itself and the call becomes optional, but
  the two asserts are still needed: without the slice assert the helper runs out of resource.
- **The verifier never compares two states by itself.** The pair's two orders give
  `Apply(Apply(d, a), b)` and `Apply(Apply(d, b), a)`, different terms until you assert them equal
  (R4, W2). Without that assert the first `ensures` and the `forall` block both fail.
- **Grouping matters.** `Swap(h, i)` groups as `(h[..i] + [h[i + 1], h[i]]) + h[i + 2..]`. Assert it
  equal to `x + ([b, a] + r)`, the shape your lemma calls take (R3).
- **The calls for the reads go inside the `forall` block.** They need a particular `t`, and outside
  the block there is none (R5).
- **`FinalAppend` is given, and your helper is allowed.** `./check` accepts your own declarations
  after `END SPEC`; only the spec regions are frozen.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with what
  it knows. Look for the missing fact, not a bug in the statement.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| recursion that hands a state on | `decreases \|s\|` on the function and on its lemmas | R1 |
| an append lemma, empty case | `if \|p\| == 0 { assert p + q == q; }` | R2 |
| an append lemma, other case | `assert (p + q)[1..] == p[1..] + q;` then `L(next state, p[1..], q);` | R2 |
| outputs over `p + q` | `ensures Out(st, p + q) == Out(st, p) + Out(Run(st, p), q)` | W1 |
| cut a sequence around positions `i, i + 1` | `assert s == s[..i] + ([s[i], s[i + 1]] + s[i + 2..]);` | R3 |
| two orders give the same state | `assert Step(Step(d, a), b) == Step(Step(d, b), a);` | R4, W2 |
| prove `ensures forall t :: Q(t)` | `forall t ensures Q(t) { L1(t); L2(t); }` | R5 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
