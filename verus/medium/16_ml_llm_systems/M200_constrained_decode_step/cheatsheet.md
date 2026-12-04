# M200 · Grammar-constrained greedy step: cheatsheet

Exercise: [`problem.rs`](problem.rs).
Verus companion: [`guide.rs`](guide.rs). Entry **Rn** here is function **rn_…** there, and entry
**W1** is `w1_last_booked`. Toggle its step, save, and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Verus basics: `fn` with `requires`/`ensures`, `for` loops with invariants and loop
isolation, `Vec` and its view `v@`, `Option`, `spec fn`, `if`/`else`, `match`. From M191:
`assert(F) by (nonlinear_arith) requires A;` sees only `A`. **New here:** an `Option` of a pair as
the result so far, described by `o matches Some((a, b)) ==> …` and `o is None ==> …` invariants; the
payload `o->0` and its parts `(o->0).0`, `(o->0).1`; an exec `match` on that pair; bounding the
start of a row of a flat table (an exec product of two variables) by a `Vec` length instead of a
literal.

**Domain words.** *Constrained (structured) decoding* forces a language model's output to follow a
grammar, such as a JSON schema or a regular expression. Outlines (one of the backends of vLLM's
structured outputs) compiles the grammar into a *token automaton*: a DFA (deterministic finite
automaton) whose input letters are the model's token ids. Its transition table `delta` has one row
per DFA state and one column per token id, stored row after row in one flat `Vec<u32>`, so the
transition from state `q` by token `t` is entry `q * nv + t` (`nv` is the vocabulary size). The
entry is the next state, or `DEAD` (`u32::MAX`) when the grammar forbids that token there. The
model's *logits* are one score per token id for the next position; a *greedy step* takes the
token with the largest logit. A constrained greedy step takes the largest logit among the tokens
whose transition is not `DEAD` (the *mask*), and moves the automaton to that token's next state.

## How to read an entry

Verus has no proof-state window. What the verifier knows at a point, and what it still has to prove,
is shown by **experiments**. Each entry says what its construct changes: the **goal** (one thing to
prove), the **context** (what the verifier may assume at that point) or the **goal list** (what
must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk`, save | the errors listed: `✗ kind` and the clause the error points to; `✘` lines from the ✔/✘ tree |
| `probe` `code` | uncomment the guide line `// ? code`, save | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors listed |

Every row is a result Verus really gives on `guide.rs`; `tools/guide_sync.py verus M200` checks that.

## Reading the verifier output

| Verus says | It means | Usual fix |
|---|---|---|
| postcondition not satisfied (`failed this postcondition` under one `ensures` clause) | at the return, what the verifier knows does not imply that clause | the loop invariant that carries the clause, with the loop bound replaced by the loop variable (R1, R2) |
| invariant not satisfied before loop | the invariant is not known at the start | prove its fact before the loop (R3's assert for the row bound) |
| invariant not satisfied at end of loop body | the invariant plus one pass of the body do not give the invariant again | add the invariant it rests on: `base == q * nv`, or the none-yet clause (W1) |
| possible arithmetic underflow/overflow | an exec `+` or `*` on `usize` may leave its range; the tree shows two branches, for 32-bit and 64-bit `usize` | the row-bound assert (R3), restated in the invariant (W1) |
| precondition not satisfied, at `delta[i]` / `logits[i]` | the index is not known to be `< len()` | restate the length in the invariant, or the `b < t` part of the shape (R1, R4) |
| assertion failed | the asserted fact is not known there | the step that would supply it |
| a ✔/✘ tree under `note: diagnostics via expansion` | the failed clause split into its parts; `✘` is the part not proved | look at the `✘` part only. `spec_vec_len(v)` is `v.len()`; `NONE()` (guide) and `DEAD()` (problem) are the constants `NONE` and `DEAD` |

---

## Part 1 · `constrained_step`

Statement: given the flat transition table `delta` of a DFA with `nq` states over `nv` token ids,
a state `q < nq`, and one logit per token id, return `Some((t, s))` where `t` is an allowed token
(`next_state(delta, nv, q, t) != DEAD`) with the largest logit among the allowed ones and `s` is
its next state, or `None` when every token is `DEAD` in state `q`.

### The result so far: its shape

**R1 · `o matches Some((a, b)) ==> P(a, b)` in a loop invariant** changes the **goal list**: the
loop must keep `P` true of the pair inside `o` whenever `o` is `Some`, and the clause says nothing
when `o` is `None`. The pattern names both parts of the pair for the rest of the clause. Outside
`matches`, the pair is `o->0` and its parts are `(o->0).0` and `(o->0).1` (`o->0.0` does not parse:
`0.0` reads as a number). On a `None`, `o->0` is an unknown value, so a payload fact goes under
`o is Some ==>` or `o matches`. Placeholders: `v: &Vec<u32>`, the sentinel value `NONE`, and
`last: Option<(usize, u32)>`, the latest entry that is not `NONE` and its index.

| Experiment | Verifier |
|---|---|
| off R1 `last matches Some((g, x)) ==> g < h && x == v[g as int] && x != NONE,` | ✗ postcondition `r matches Some((h, x)) ==> h < v.len() && x == v[h as int] && x != NONE,` · ✘ `h < spec_vec_len(old(v))` · ✘ `x == old(v).view().index(h)` · ✘ `!(x == NONE())` |
| probe `assert(last is Some ==> (last->0).0 < v.len());` | ✓ known |
| probe `assert((last->0).1 != NONE);` | ✗ unknown |

The second probe fails because `last` may be `None`, where `(last->0).1` is unknown.

### The result so far: nothing found yet

**R2 · `o is None ==> Q` in a loop invariant** changes the **goal list**: it records what it means
that nothing has been found yet (every entry scanned is `NONE`). Without it, a `None` after the
loop tells the verifier nothing about the entries, so an `ensures` about the `None` case cannot be
proved. Placeholders as in R1.

| Experiment | Verifier |
|---|---|
| off R2 `last is None ==> forall\|k: int\| 0 <= k < h ==> v[k] == NONE,` | ✗ postcondition `r is None ==> forall\|k: int\| 0 <= k < v.len() ==> v[k] == NONE,` |

### The start of a row

**R3 · bounding a row start `d * w` by a `Vec` length** changes the **goal list**. The exec product
`d * w` of two variables adds an overflow goal (checked for 32-bit and for 64-bit `usize`), and the
verifier does not multiply bounds. One `nonlinear_arith` assert that the row ends inside the
`Vec`, `d * w + w <= days * w`, closes it, because `days * w` is `cal.len()`, a `usize`: every number
below it fits in a `usize`. So the chain may end in a `Vec` length instead of a literal. The same
fact puts the read `cal[base + h]` in range. As in M191, `nonlinear_arith` sees only its own
`requires` (the second probe), and exec variables (`d`, `w`: `usize`) may appear in `F` and `A`
beside `int` terms, each as a number known to be in its type's range (so `w >= 0` needs no line).
Placeholders: a schedule of `days` days of `w` hours stored day by day in `cal`, a day `d < days`,
an hour `h < w`.

| Experiment | Verifier |
|---|---|
| probe `assert(d * w + w <= days * w);` | ✗ unknown |
| probe `assert(d * w + w <= days * w) by (nonlinear_arith);` | ✗ unknown |
| off R3 `assert(d * w + w <= days * w) by (nonlinear_arith) requires d < days;` | ✗ overflow `let base = d * w;` · ✗ overflow `cal[base + h]` · ✗ precondition `cal[base + h]` · ✘ `base + h < 4294967296` · ✘ `base + h < 18446744073709551616` |

### Comparing with the result so far

**R4 · an exec `match o { None => …, Some((g, x)) => … }`** changes the **context**: in the
`Some` arm, `o == Some((g, x))` is known, so a fact `o matches Some((g, x)) ==> P(g, x)` (here a
`requires`; in the exercise an invariant) becomes `P(g, x)` there, about the arm's own names.
Placeholders: `o: Option<(usize, u32)>`, a fee per hour `fee: &Vec<i32>`, an hour `h`.

| Experiment | Verifier |
|---|---|
| off R4 `o matches Some((g, _)) ==> g < fee.len(),` | ✗ precondition `fee[h] < fee[g]` |
| probe `assert(o == Some((g, (o->0).1)));` | ✓ known |
| probe `assert(g < fee.len());` | ✓ known |

### Worked combination

**W1 · R3 + R1 + R2:** the latest booked hour of day `d` and its room, on the flat schedule. The row
starts at `base = d * w` (R3). Loop isolation hides the `requires` and the R3 assert, so the
invariant restates `base == d * w` and `base + w <= cal.len()`. The result so far is
`last: Option<(usize, u32)>`, with its shape (R1), the selection rule as a second `matches` clause
(every hour after `g` scanned so far is `NONE`), and the none-yet clause (R2). `room(cal, w, d, k)`
names entry `d * w + k`, so the `forall`s use it as their trigger.

| Experiment | Verifier |
|---|---|
| off W1 `assert(d * w + w <= days * w) by (nonlinear_arith) requires d < days;` | ✗ overflow `let base = d * w;` · ✗ invariant on entry `base + w <= cal.len(),` · ✘ `d * w < 4294967296` · ✘ `d * w < 18446744073709551616` |
| off W1 `base == d * w,` | ✗ invariant maintained `last matches Some((g, x)) ==> g < h && x == room(cal@, w, d, g as int) && x != NONE,` · ✗ invariant maintained `last is None ==> forall\|k: int\| 0 <= k < h ==> #[trigger] room(cal@, w, d, k) == NONE,` |
| off W1 `base + w <= cal.len(),` | ✗ overflow `let x = cal[base + h];` · ✗ precondition `let x = cal[base + h];` · ✘ `base + h < 4294967296` |
| off W1 `last matches Some((g, x)) ==> g < h && x == room(cal@, w, d, g as int) && x != NONE,` | ✗ postcondition `r matches Some((h, x)) ==> h < w && x == room(cal@, w, d, h as int) && x != NONE` · ✘ `h < old(w)` · ✘ `!(x == NONE())` |
| off W1 `last matches Some((g, x)) ==> forall\|k: int\| g < k < h ==> #[trigger] room(cal@, w, d, k) == NONE,` | ✗ postcondition `r matches Some((h, x)) ==> h < w && x == room(cal@, w, d, h as int) && x != NONE` · ✘ `room(old(cal).view(), old(w), old(d), k) == NONE()` |
| off W1 `last is None ==> forall\|k: int\| 0 <= k < h ==> #[trigger] room(cal@, w, d, k) == NONE,` | ✗ postcondition `r is None ==> forall\|k: int\| 0 <= k < w ==> #[trigger] room(cal@, w, d, k) == NONE,` · ✘ `room(old(cal).view(), old(w), old(d), k) == NONE()` |

`constrained_step` is W1 with another selection rule. The row is state `q`'s row of `delta`, and
the second `matches` clause becomes "the logit of `b` is `>=` that of every allowed token scanned
so far": the first `ensures`' `forall` with `nv` replaced by the loop variable `t` and the
returned token `t` renamed to `b`, the payload of `best` (you write it). The body reads
`delta[base + t]`, skips it when it is `DEAD`, and otherwise matches on `best` (R4): `None` takes
`(t, s)`, and `Some((b, _))` takes it only when `logits[t] > logits[b]`.

## Traps

- **Loop isolation drops the `requires` and the assert before the loop.** Restate
  `base == q * nv`, `base + nv <= delta.len()` and `logits.len() == nv` in the invariant (W1).
  Without the length, `logits[t]` and `logits[b]` report "precondition not satisfied".
- **The none-yet clause is not optional** (R2). Besides the `None` `ensures`, the maximum clause
  needs it: when the first allowed token arrives in the `None` arm, it is the maximum among the
  allowed tokens scanned only because no earlier one was allowed.
- **`o->0.0` does not parse** ("expected identifier or integer"): write `(o->0).0`.
- **`o->0` of a `None` is an unknown value** (R1). A payload fact needs `o is Some ==>` or a
  `matches` pattern in front.
- **The row-bound chain may end in a `Vec` length** (R3): `q * nv + nv <= nq * nv` with
  `delta.len() == nq * nv` bounds `q * nv` by a `usize`, so no literal is needed. A bound by a
  product that is not a `Vec` length, as in M191, still needs a literal at the end.
- **A failed overflow check is assumed afterwards**, so it can hide later errors on the same
  values: fix the overflow first.
- **Index the table through `next_state`, not `delta[q * nv + u]`, inside a `forall`**: arithmetic
  on the bound variable inside an index is no trigger ("Could not automatically infer triggers").
  The spec fn call is.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| shape of an `Option` pair so far | `invariant o matches Some((a, b)) ==> a < i && b == f(a) && b != NONE,` | R1 |
| read the pair outside a pattern | `o->0`, `(o->0).0`, `(o->0).1`, under `o is Some ==>` | R1 |
| what `None` means | `invariant o is None ==> forall\|k: int\| 0 <= k < i ==> bad(k),` | R2 |
| a row start cannot overflow | `assert(d * w + w <= days * w) by (nonlinear_arith) requires d < days;` with `len() == days * w` | R3 |
| compare with the pair so far | `match o { None => { … } Some((g, _)) => { if s[i] > s[g] { … } } }` | R4 |
| keep facts across the loop | restate `base == d * w`, `base + w <= v.len()`, other lengths in the invariant | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert(F);` | |
