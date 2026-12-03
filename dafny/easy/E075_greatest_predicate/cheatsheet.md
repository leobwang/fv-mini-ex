# E075 · Every element at least m: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../ANNOTATION_EFFECTS.md).

**Assumed:** lemmas with `requires`/`ensures`, a lemma that calls itself (induction), that
`{:induction false}` turns off Dafny's own automatic induction so the recursive call has to be
written, and a `codatatype` with a corecursive function (an infinite stream built one element at a
time, as in E073). **New here:** a predicate that unfolds forever (`greatest predicate`), a proof by
coinduction (`greatest lemma`), and its hidden depth `_k` with the prefix predicate `P#[_k]`.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a probe that is a whole statement lists its errors instead |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny E075` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related locations: the `ensures`, and "this proposition could not be proved" at the predicate's recursive conjunct, such as `AllAtLeast(s.tail, m)`) | the goal unfolded once; its first conjunct is known, the part about the tail is not | call the lemma on the stream the tail starts at (R1) |
| a precondition for this call could not be proved | the recursive call's `requires` is not known for its argument (in the exercise: `n - 1 >= m`) | call on the tail's start, `n + 1`, where the `requires` still holds |
| cannot prove termination; try supplying a decreases clause, together with decreases expression must be bounded below by 0 | an **ordinary** lemma calls itself, and its default measure (its first parameter, here an `int`) does not go down towards 0 | prove it as a greatest lemma (R1) and call that (W1), or recurse on a `nat` depth with `decreases k` (W2) |
| decreases clause might not decrease | the call keeps the depth `k` the same | call at depth `k - 1` (W2) |
| assertion might not hold | the asserted fact is not known there | the step that would supply it |

---

## Part 1 · `FromAtLeast`

Statement: `Stream` is an infinite list of ints: a `codatatype` value `Cons(head, tail)` never ends.
`From(n)` is the stream `n, n + 1, n + 2, …`. `AllAtLeast(s, m)` says that every element of `s` is at
least `m`; it is a `greatest predicate` whose body is `s.head >= m && AllAtLeast(s.tail, m)`. Prove
that `n >= m` gives `AllAtLeast(From(n), m)`. The lemma is a `greatest lemma` with
`{:induction false}`: without that attribute Dafny finds the coinduction on its own, and the stub
would already pass.

### Coinduction

**R1 · `greatest predicate` + `greatest lemma L(x) ensures P(…)`** changes the **goal list**. A
`greatest predicate P(s) { body }` may call itself on a part of `s` forever. It is true unless some
finite number of unfoldings reaches a false conjunct, so on a stream it means "for every element".
A `greatest lemma` whose `ensures` is `P(…)` is a proof by **coinduction**. Dafny gives the lemma a
hidden depth `_k` (of type `ORDINAL`; read it as a natural number) and proves the **prefix
predicate** `P#[_k]` of the same arguments, "the first `_k` unfoldings of `P` hold", for every `_k`
at once. The goal unfolds once: in the guide, `AllEven#[_k]` of `Evens(n)` is "`Evens(n).first % 2
== 0`, and `AllEven#[_k - 1]` of the tail `Evens(n + 1)`". A recursive call `L(y)` is a call at
depth `_k - 1`: it gives `P#[_k - 1]` of its argument, which is exactly the second conjunct when
`y` is where the tail starts. The depth goes down by itself, so no `decreases` clause is needed. It is the mirror image
of a least lemma (E072), where the depth bounds a derivation you are given; here it bounds the
unfoldings you must produce. Placeholders: the guide's stream `Str = Next(first, rest)`,
`Evens(n) = 2n, 2n + 2, …`, and `greatest predicate AllEven(s: Str) { s.first % 2 == 0 &&
AllEven(s.rest) }`.

| Experiment | Verifier |
|---|---|
| probe `assert Evens(n).rest == Evens(n + 1);` | ✓ known |
| probe `assert AllEven(Evens(n + 1));` | ✗ unknown |
| off R1 `R1_evens(n + 1);` | ✗ postcondition `ensures AllEven(Evens(n))` |
| probe `assert AllEven#[_k - 1](Evens(n + 1));` | ✓ known |
| probe `assert AllEven#[_k](Evens(n + 1));` | ✗ unknown |

The first probe: the verifier unfolds the corecursive `Evens` one step by itself, so the tail of
`Evens(n)` is `Evens(n + 1)`. The second: before the call, nothing is known about the tail. Without
the call, the error's related location is the recursive conjunct `AllEven(s.rest)` in the
predicate's body: the head is even, the tail is not shown. The last two probes, after the call,
show what the call gave: the tail's fact at depth `_k - 1`, not at depth `_k`. That is why no
termination measure is needed.

### Worked combinations

**W1 · R1 from an ordinary lemma:** outside a greatest lemma, `AllEven(…)` is the whole infinite
predicate, and the call `R1_evens(n)` gives exactly that. The same recursion as R1's in an ordinary
lemma is rejected: its default measure is its parameter `n: int`, and `n + 1` is neither smaller nor
bounded below. Only the greatest lemma's hidden depth makes the call on `n + 1` legal.

| Experiment | Verifier |
|---|---|
| off W1 `R1_evens(n);` | ✗ postcondition `ensures AllEven(Evens(n))` |
| probe `W1_plain(n + 1);` | ✗ termination `W1_plain(n + 1);` · ✗ termination `W1_plain(n + 1);` |

The probe gives two errors at the call: "cannot prove termination; try supplying a decreases
clause" and "decreases expression must be bounded below by 0".

**W2 · R1 by hand:** an ordinary lemma proves one prefix, `AllEven#[k as ORDINAL]` of `Evens(n)`, by
induction on a `nat` depth `k`. This is what the greatest lemma does with `_k`, written out: the
measure `decreases k` must now be written (the default would be the first parameter, `n`), and the
call goes from depth `k` to `k - 1` on the tail.

| Experiment | Verifier |
|---|---|
| off W2 `decreases k` | ✗ termination `W2_depth(n + 1, k - 1);` · ✗ termination `W2_depth(n + 1, k - 1);` |
| off W2 `W2_depth(n + 1, k - 1);` | ✗ postcondition `ensures AllEven#[k as ORDINAL]` |
| probe `W2_depth(n + 1, k);` | ✗ termination `W2_depth(n + 1, k);` |

Without the clause: the same two termination errors as W1's probe. The probe (same depth `k`):
"decreases clause might not decrease". W2 proves each finite depth only; to get the whole predicate,
use a greatest lemma (R1), which covers every depth `_k` at once.

The exercise is R1 on its own: the requires gives the head, and one recursive call on the tail's
start gives the rest.

## Traps

- **`{:induction false}` is why the stub fails.** Without it, Dafny proves `FromAtLeast` by an
  automatic coinduction and the empty body verifies (measured at the pin). The attribute is in the
  frozen spec so that the call has to be written.
- **Call on the tail's start, not on any stream.** The call gives the fact one level down for its own
  argument. `FromAtLeast(n, m)` and `FromAtLeast(n + 2, m)` leave the same postcondition error as the
  empty body, because the goal needs `From(n + 1)`. `FromAtLeast(n - 1, m)` also fails its
  `requires`.
- **No `decreases` in a greatest lemma.** The hidden depth `_k` goes down at every recursive call. An
  ordinary lemma with the same call fails with "cannot prove termination" (W1).
- **The prefix depth is an `ORDINAL`.** `AllEven#[k]` with `k: nat` is a type error, "incorrect
  argument type at index 0 for prefix predicate parameter (expected ORDINAL, found nat)", which
  breaks the whole file (so it cannot be a probe). Write `AllEven#[k as ORDINAL]` (W2).
- **Inside the greatest lemma, the call's fact is at depth `_k - 1`.** After the call, even
  `assert AllEven(Evens(n + 1));` verifies there, but `assert forall j: ORDINAL ::
  AllEven#[j](Evens(n + 1));` does not (measured): the call does not prove the whole predicate for
  the tail. Seen from outside, through the `ensures` (W1), it does.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| "every element of an infinite stream satisfies Q" | `greatest predicate All(s: Str) { Q(s.first) && All(s.rest) }` | R1 |
| prove a greatest predicate | `greatest lemma {:induction false} L(n: int) ensures All(F(n)) { L(n + 1); }` | R1 |
| the coinduction hypothesis | a recursive call on the stream the tail starts at; no `decreases` | R1 |
| what the call gives | `P#[_k - 1]` of its argument; the goal is `P#[_k]` of the lemma's own stream | R1 |
| use a greatest lemma elsewhere | call it from an ordinary lemma or method: you get the whole predicate | W1 |
| one finite depth by hand | an ordinary lemma over `k: nat` with `decreases k`, whose `ensures` is `P#[k as ORDINAL]` of the stream | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
