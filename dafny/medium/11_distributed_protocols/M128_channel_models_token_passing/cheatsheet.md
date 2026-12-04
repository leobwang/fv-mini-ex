# M128 · The channel model decides safety: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: lemmas, `requires`/`ensures`, datatypes and datatype update
`d.(f := v)`, sequences and slices `s[1..]`, `exists`/`forall`. From M127: a protocol as a state
machine (`Init`, named steps, `Next`), the obligations `InitInv`, `InvStep`, `InvSafe`, and the
proof pattern for `InvStep` (split `Next` with `if exists`, name the step's parameters with `:|`).
From E109: a witness built from datatype literals, and asserting the entries that break a
`forall`. From E024: the `forall` statement with an `ensures`. **New here:** induction on a sequence through a recursive lemma call, evaluating a
function on a literal, multisets as a channel, lower bounds from a `nat`-valued function, and a
behavior (a whole run) as a witness.

**Symbols.** A *multiset* (bag) `multiset<Msg>` is a set that counts copies: `m[x]` is the number
of copies of `x`, `|m|` the total number of copies, `multiset{}` the empty bag, `m + multiset{x}`
adds a copy and `m - multiset{x}` removes one. `CountTrue(h)` is the number of `true` entries of
`h`. A *behavior* `b: seq<SetState>` is a run: `b[0]` satisfies `SetInit` and each `b[k + 1]`
follows `b[k]` by one `SetNext` step (`IsBehavior(b)`).

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails), or the errors listed |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M128` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`, and the conjunct of `Inv` that failed) | on that path, what the verifier knows does not give the `ensures` | the lemma call or `assert` that supplies the missing fact |
| a postcondition … reported at the opening `{` of an `exists` lemma | no witness was found: the verifier tried the terms in the proof and none worked | assert the witness's facts (R5) |
| assertion might not hold (+ related location: a line of the predicate) | the asserted fact is not known; the related line is the part that fails | a step before it, or a different value |
| possible violation of postcondition of forall statement | the body of a `forall` statement does not prove its `ensures` for an arbitrary choice of the bound variables | the missing lemma call inside the body (in `InvSafe`, both `CountTrueUpdate` calls are needed) |
| a precondition for this call could not be proved | a lemma is called where its `requires` is not known, e.g. an index out of range | call it at the right argument (W1's probe) |

---

## Part 1 · `CountTrueUpdate`

Statement: setting entry `i` of `h` to `v` changes `CountTrue` by removing `h[i]`'s count and
adding `v`'s. `CountTrue` peels off `h[0]`, so the proof is an induction on `h` through its tail
`h[1..]`. The lemma carries `{:induction false}`, so Dafny does not try an induction of its own:
the recursive call is yours.

### Induction on a sequence

**R1 · a recursive lemma call `L(s[1..]);`** changes the **context**: `L`'s `ensures` at the tail
becomes known. That is the induction hypothesis. One unfolding of the function on `s` (the
verifier does it by itself) then reduces the goal for `s` to the hypothesis for `s[1..]`. The
guide lemma carries `{:induction false}`, which turns off Dafny's automatic induction: without
it, Dafny proves `Pos(s) <= |s|` alone and the step would teach nothing. Placeholders:
`s: seq<int>`, `Pos(s)` = the number of positive entries.

| Experiment | Verifier |
|---|---|
| off R1 `R1_induct(s[1..]);` | ✗ postcondition `ensures Pos(s) <= \|s\|` |

**W1 · R1 at a shifted index:** adding 1 at index `i` of `s` adds 1 to `Sum(s)`. In the tail
`s[1..]` the same entry sits at index `i - 1`, so that is where the recursive call goes. At
`i == 0` the head changes and one unfolding of `Sum` suffices, so that case needs no line.
Calling at `i` instead fails twice: the call's `requires` (at the last index `i` is out of range
in the tail), and the postcondition.

| Experiment | Verifier |
|---|---|
| off W1 `W1_bump(s[1..], i - 1);` | ✗ postcondition `ensures Sum(s[i := s[i] + 1]) == Sum(s) + 1` |
| probe `W1_bump(s[1..], i);` | ✗ precondition `requires 0 <= i < \|s\|` |

The exercise is W1 with `CountTrue` for `Sum` and any `v` for `s[i] + 1`.

## Part 2 · `InitInv`

Statement: `Init` (node 0 holds, the bag is empty) satisfies `Inv`.

**R2 · a function on a literal argument** changes the **context**: once the term
`Pos([3, -1, 4])` appears, the verifier evaluates it all the way, as a calculator would. On a
variable `s` it unfolds `Pos` only a step or two, even when it knows `s == [3, -1, 4]`. So assert
the value on the literal; the fact then carries over to `s`. There is no probe: a line that
mentions the literal term anywhere in the lemma, even after the probe, lets the verifier evaluate
it. Placeholders: `s` with `requires s == [3, -1, 4]`.

| Experiment | Verifier |
|---|---|
| off R2 `assert Pos([3, -1, 4]) == 2;` | ✗ postcondition `ensures Pos(s) == 2` |

In the exercise, `Init` gives `s.held == [true, false, false]`, but `assert CountTrue(s.held) == 1;`
fails ("assertion might not hold"). Assert it on the literal.

## Part 3 · `InvSafe` and `InvStep`

Statement of `InvSafe`: a state with exactly one token has at most one holder. Statement of
`InvStep`: from a state with exactly one token (one holder, or one message in the bag), every
`Pass` and every `Receive` leads to a state with exactly one token.

**R3 · multiset operations** change the **context** with no steps: adding `multiset{x}` adds one
copy, removing `multiset{x}` removes one (when `x in m`), and `|m|` moves by 1. A removed `x` may
still be in `m`: another copy can remain. This is the consume-on-receive channel: a received message
loses one copy, so a single token cannot be received twice. Placeholders: `m: multiset<int>`,
`x` with `requires x in m`.

| Experiment | Verifier |
|---|---|
| probe `assert \|m + multiset{x}\| == \|m\| + 1;` | ✓ known |
| probe `assert \|m - multiset{x}\| == \|m\| - 1;` | ✓ known |
| probe `assert (m - multiset{x})[x] == m[x] - 1;` | ✓ known |
| probe `assert x !in m - multiset{x};` | ✗ unknown |

**R4 · a lemma call at a chosen value, read as a lower bound** changes the **context**. The call
`PosSnoc(s, x)` gives the equation `Pos(s + [x]) == Pos(s) + 1`. `Pos` returns a `nat`, so
`Pos(s) >= 0` is known, and the equation becomes a lower bound on the other side. Without the
call the verifier has no equation at all. Placeholders: `s: seq<int>`, `x > 0`, the given lemma
`PosSnoc(s, x)`: `Pos(s + [x]) == Pos(s) + (if x > 0 then 1 else 0)`.

| Experiment | Verifier |
|---|---|
| probe `assert Pos(s + [x]) >= 1;` | ✗ unknown |
| off R4 `PosSnoc(s, x);` | ✗ postcondition `ensures Pos(s + [x]) >= 1` |

In the exercise the same reading proves `InvSafe`: inside a `forall` statement over two holders,
clearing `i` and then `j` (for `i != j`) gives `CountTrue(s.held) - 2`, a `nat`, so
`CountTrue(s.held) >= 2`, which `Inv` rules out. With only one of the two calls, the `forall`'s
`ensures` fails ("possible violation of postcondition of forall statement"). In the `Receive(m)`
branch of `InvStep` you need it once: `m` is in the bag, so `CountTrue(s.held) == 0`, and a holder
`m.dst` would make it at least 1. Calling `CountTrueUpdate(s.held, m.dst, false)` gives the
equation that shows it.

## Part 4 · `SetChannelUnsafe`

Statement: over the set channel, where a receive never removes, some run ends with two holders.
The run: 0 passes to 1, 1 receives `Token(1)`, 1 passes to 2, 2 receives `Token(2)`, 1 receives
`Token(1)` again. The last step is the duplicate delivery that the multiset channel forbids.

**R5 · a run as a witness** changes the **context**: `var t := [Row(..), Row(..), …];` names the
run, and one `assert` per step states the step predicate at its two neighbouring states and its
parameter. The verifier tries `t` for the `exists`, but it never guesses a step's parameter, so
without those asserts the `forall` over `n` inside `IsRun` does not close. With them it closes on
its own; `assert IsRun(t);` is not needed. Placeholders: the guide's toy machine `Row(v)` with
two counters, `Inc(r, r', k)` (add 1 to counter `k`) and `Flip`, runs starting at `[0, 1]`.

| Experiment | Verifier |
|---|---|
| probe `assert IsRun(t);` | ✗ unknown |
| off R5 `assert Inc(t[0], t[1], 0);` | ✗ postcondition `ensures exists t: seq<Row> :: IsRun(t) && t[\|t\| - 1].v == [1, 2]` |
| off R5 `assert Inc(t[1], t[2], 1);` | ✗ postcondition `ensures exists t: seq<Row> :: IsRun(t) && t[\|t\| - 1].v == [1, 2]` |

### Worked combination

**W2 · R5 + a broken `forall`:** a run `[0, 1]`, `[1, 1]`, `[2, 1]` (two `Inc` steps at `k = 0`)
that ends out of order. `!Ordered(last)` is "some pair of entries is decreasing": assert the
pair, so the verifier has the terms `t[2].v[0]` and `t[2].v[1]` to try (as in E109).

| Experiment | Verifier |
|---|---|
| off W2 `assert Inc(t[0], t[1], 0);` | ✗ postcondition `ensures exists t: seq<Row> :: IsRun(t) && !Ordered(t[\|t\| - 1])` |
| off W2 `assert Inc(t[1], t[2], 0);` | ✗ postcondition `ensures exists t: seq<Row> :: IsRun(t) && !Ordered(t[\|t\| - 1])` |
| off W2 `assert t[2].v[0] > t[2].v[1];` | ✗ postcondition `ensures exists t: seq<Row> :: IsRun(t) && !Ordered(t[\|t\| - 1])` |

The exercise is W2 with six states and five steps; the breaking pair is two `true` entries of
the last `held`.

## Traps

- **The two channels give the same protocol different fates.** Over the multiset, `Inv`
  (holders plus messages in flight is exactly 1) is inductive, so mutual exclusion holds. Over
  the set, a token is never used up: an old token can be received again after its node passed the
  lock on. Epochs (M127) are how real protocols survive duplication.
- **Dafny does not evaluate `CountTrue(s.held)` from `s.held == [true, false, false]`.** Assert
  the value on the literal itself (R2).
- **The recursive call goes at `i - 1`, not `i`.** At `i` the call's `requires` fails at the last
  index, and the hypothesis is about the wrong entry. `CountTrueUpdate` carries
  `{:induction false}`, which turns off Dafny's automatic induction, so its empty body fails and
  the call is the proof. (Dafny's automatic induction would not find this one anyway: it does not
  try the hypothesis at `i - 1`.)
- **A `forall` statement needs its `ensures`.** Without it Dafny warns "the conclusion of the body
  of this forall statement will not be known outside the forall statement" (warnings fail the
  check), and `InvSafe`'s postcondition fails as if the body were empty.
- **`Receive` needs two calls.** The first call (at `false`) is only there for its lower bound:
  without it, `!s.held[m.dst]` is not known ("assertion might not hold" if you assert it), and
  `CountTrue` of the new `held` could be 0 as far as the verifier knows.
- **A missing step assert in the run shows up only at the `ensures`,** as "a postcondition could
  not be proved", reported at the lemma's opening brace. The error does not say which step. Check
  each step: a wrong one fails on its own assert, with the related location the line of the step
  predicate that does not hold.
- **Each state in the run needs 3 `held` entries.** `SetPass` and `SetReceive` require `SetWF`;
  a short literal makes the step's assert fail.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a sequence through its tail | `if \|s\| > 0 { L(s[1..]); }` (`if i > 0 { L(h[1..], i - 1, v); }` for an index) | R1, W1 |
| the value of a recursive function on a known literal | `assert F([true, false, false]) == 1;` | R2 |
| sizes of a bag after send / receive | nothing: `\|m + multiset{x}\| == \|m\| + 1`, `\|m - multiset{x}\| == \|m\| - 1` (if `x in m`) | R3 |
| "entry k is true, so the count is at least 1" | call the update lemma at `false`: `L(h, k, false);` (the result is a `nat`) | R4 |
| "at most one holder" from "the count is at most 1" | a `forall` statement over two holders with `ensures i == j`; for `i != j`, clear both with the update lemma at `false` (the second call on the result of the first) | R4, E024 |
| split a `Next` step and name its parameters | `if exists i: Node, j: Node :: Pass(…) { var i: Node, j: Node :\| …; } else { var m: Msg :\| …; }` | M127 |
| a run as a witness | `var b := [S(..), …];` then one `assert Step(b[k], b[k + 1], params);` per step | R5 |
| show a `forall` fails at the end of the run | assert the breaking entries: `assert b[5].held[1] && b[5].held[2];` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
