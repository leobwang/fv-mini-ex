# M032 · List reverse involution: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: datatypes, `match`, recursive functions, lemmas, `requires`/`ensures`.
**New here:** structural induction by a recursive lemma call under `{:induction false}`, inventing
and calling helper lemmas at the arguments a stuck term needs, automatic induction for your own
helpers, and `calc` chains with lemma hints.

An **involution** is a function that undoes itself: applying it twice gives back the input. The
exercise's `Rev` is the naive reverse: the reverse of `Cons(h, t)` is the reverse of `t` with `h`
appended at the end.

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M032` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of that `match` case, what the verifier knows does not imply the `ensures` | the missing lemma call: the induction hypothesis (R1) or a helper at the stuck term's arguments (R2) |
| assertion might not hold | the asserted fact is not known there | the lemma call that would supply it |
| the calculation step between the previous line and this line could not be proved | one step of a `calc` chain is not known from unfolding alone | a hint `{ L(x); }` before that line (R3); the step's equation is the helper you need |
| cannot prove termination; try supplying a decreases clause | a recursive lemma call is not on a sub-term of the argument | call the lemma on the tail `t` of `Cons(h, t)`, not on `l` |

---

## Part 1 · `RevRev`

Statement: `Rev(Rev(l)) == l` for every list `l`, with automatic induction turned off. In the case
`Cons(h, t)`, the left side unfolds by itself to `Rev(Append(Rev(t), Cons(h, Nil)))`: the reverse of
an `Append`, about which the definitions say nothing directly. That term is where the helper
lemmas come in.

### Induction on a datatype

**R1 · a recursive lemma call on a sub-term, `L(p, b);`** changes the **context**: in the case
`S(p)` of a `match`, the call puts `L`'s `ensures` at `p` into the context, and that is the
induction hypothesis. `p` is a sub-term of the argument, so the call terminates (structural
induction). Unfolding a recursive function one level is free; the fact about the smaller term is
not. `{:induction false}` turns Dafny's automatic induction off: the last two probes show the same
lemma proved with an empty body without the attribute, and failing with it. Placeholders: the
guide's Peano naturals `Nat = Z | S(pred: Nat)` (`S(n)` is `n + 1`), `Add` recursing on its first
argument, `a b: Nat`.

| Experiment | Verifier |
|---|---|
| probe `assert Add(a, S(b)) == S(Add(p, S(b)));` | ✓ known |
| probe `assert Add(p, S(b)) == S(Add(p, b));` | ✗ unknown |
| off R1 `R1_AddS(p, b);` | ✗ postcondition `ensures Add(a, S(b)) == S(Add(a, b))` |
| probe `lemma R1_Auto(a: Nat, b: Nat) ensures Add(a, S(b)) == S(Add(a, b)) { }` | ✓ known |
| probe `lemma {:induction false} R1_NoAuto(a: Nat, b: Nat) ensures Add(a, S(b)) == S(Add(a, b)) { }` | ✗ postcondition `ensures Add(a, S(b)) == S(Add(a, b))` |

The first two probes are the point of R1: unfolding is free, the hypothesis is not. The `R1_Auto`
probe is why a helper without `{:induction false}` *may* have an empty body: automatic induction
supplies its hypothesis. It supplies nothing else, so a helper whose cases need other lemmas (the
exercise's Rev-of-Append helper) still needs those calls. The guide's `AddZ` (`Add(n, Z) == n`,
empty body) is a helper that needs none.

### Helper lemmas

**R2 · a helper lemma called at the arguments the goal needs, `L(x, Z);`** changes the
**context**: `L`'s `ensures`, with those arguments substituted, becomes known. Choose the arguments
by matching the helper's left side against the term you are stuck on: `Add(a, S(Z))` is R1's left
side with `b = Z`, and the `Add(a, Z)` that appears next is `AddZ` at `a`. A lemma is a fact about
every value, so the arguments may be any expressions, such as `Rev(t)`. Placeholders: `a: Nat`, the
helpers `R1_AddS` and `AddZ`.

| Experiment | Verifier |
|---|---|
| off R2 `R1_AddS(a, Z);` | ✗ postcondition `ensures Add(a, S(Z)) == S(a)` |
| probe `assert Add(a, S(Z)) == S(Add(a, Z));` | ✓ known |
| probe `assert Add(a, Z) == a;` | ✗ unknown |
| off R2 `AddZ(a);` | ✗ postcondition `ensures Add(a, S(Z)) == S(a)` |

### Finding the helper: `calc`

**R3 · `calc { e0; { hint } e1; … }`** changes the **goal**: the equation `e0 == en` becomes a
chain of steps, each proved on its own, and a hint (a lemma call in braces) is available only for
the step after it. A step that is mere unfolding needs no hint. When you do not know which helper a
proof needs, write the chain first: the step the verifier rejects is the statement of the helper
you need. `calc` is optional in this exercise; plain lemma calls do the same job. Placeholders:
`a b: Nat`.

| Experiment | Verifier |
|---|---|
| off R3 `{ R1_AddS(a, b); }` | ✗ calc step `S(Add(a, b));` |

### Worked combinations

**W1 · R1 + R2:** `Add` is commutative. Induction on `a` (R1). Each case is stuck on a term about
the *other* argument `b`, and a helper at `b` supplies it (R2). Case `Z`: `Add(Z, b)` is `b`, but
`Add(b, Z)` needs `AddZ(b)`. Case `S(p)`: `Add(S(p), b)` unfolds to `S(Add(p, b))`, the hypothesis
makes that `S(Add(b, p))`, and `R1_AddS(b, p)` says that is `Add(b, S(p))`. The exercise's
Rev-of-Append helper has this shape: one helper call in each case.

| Experiment | Verifier |
|---|---|
| off W1 `AddZ(b);` | ✗ postcondition `ensures Add(a, b) == Add(b, a)` |
| off W1 `W1_AddComm(p, b);` | ✗ postcondition `ensures Add(a, b) == Add(b, a)` |
| probe `assert Add(a, b) == S(Add(b, p));` | ✓ known |
| probe `assert Add(a, b) == Add(b, a);` | ✗ unknown |
| off W1 `R1_AddS(b, p);` | ✗ postcondition `ensures Add(a, b) == Add(b, a)` |

**W2 · R1 + R2 + R3:** `Dbl(n) == Add(n, n)` as a `calc` chain in the case `S(p)`. The unfolding
steps need no hints; the induction hypothesis (R1) and `R1_AddS` at `(p, p)` (R2) are the two hints,
each in front of the step it proves.

| Experiment | Verifier |
|---|---|
| off W2 `{ W2_DblAdd(p); }` | ✗ calc step `S(S(Add(p, p)));` |
| off W2 `{ R1_AddS(p, p); }` | ✗ calc step `S(Add(p, S(p)));` |

The exercise: `RevRev`'s `Cons` case is stuck on `Rev(Append(Rev(t), Cons(h, Nil)))`. State a
helper about `Rev(Append(a, b))` and prove it like W1; then call it at `(Rev(t), Cons(h, Nil))`
(R2) together with the hypothesis on `t` (R1).

## Traps

- **`{:induction false}` on `RevRev`.** Without it, automatic induction would supply `RevRev(t)`
  for you, and the helper call alone would finish the proof. With it, the hypothesis exists only
  if you call `RevRev(t)` yourself (R1). Your own helper lemmas carry no attribute, so automatic
  induction supplies their hypothesis: the two Append-only helpers verify with an empty body (the
  `R1_Auto` probe), but the Rev-of-Append helper does not; it still needs its helper calls.
- **The hypothesis alone is not enough.** `RevRev(t)` says `Rev(Rev(t)) == t`, but the goal is about
  `Rev(Append(Rev(t), Cons(h, Nil)))`. Without a fact about Rev of an Append, the Cons case fails
  with "a postcondition could not be proved on this return path".
- **Call the helper at the arguments that appear.** In `RevRev` those are `Rev(t)` and
  `Cons(h, Nil)`, not `t` and `l`.
- **Helpers need helpers.** The Rev-of-Append lemma is itself stuck on facts about `Append` alone:
  appending `Nil` in its `Nil` case, and regrouping three lists in its `Cons` case. Leave either
  call out and that case fails.
- **Recursive calls go on the tail.** `RevRev(l)` inside `RevRev` gives "cannot prove termination";
  call it on `t`.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| induction on a datatype | `match l case Nil => … case Cons(h, t) => L(t);` in lemma `L` | R1 |
| see that automatic induction is off | `lemma {:induction false} L(…) …` with an empty body fails | R1 |
| a helper proved by automatic induction | `lemma H(x: …) ensures … { }`, no `{:induction false}` | R1 |
| a helper's fact at the stuck term | `H(e1, e2);` with `e1, e2` read off the stuck term | R2 |
| find which helper a step needs | `calc { e0; e1; … }`; the rejected step is the helper's statement | R3 |
| a hint for one `calc` step | `{ H(x); }` on the line before that step's result | R3 |
| induction plus one helper per case | `case Z => H1(b); case S(p) => L(p, b); H2(b, p);` | W1 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
