# M181 · Bell-LaPadula reference monitor: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is method **Rn** there. Toggle its
step and watch the same errors appear. Generic annotations are in
[`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: methods, `requires`/`ensures`, `for` loops with invariants, sets and
sequences, datatypes and `match`, ghost functions (M020), the diamond lattice `Level`/`Flows`
(E122), and the done + remaining invariant for a left fold (M172). **New here:** a bounded
quantifier computed in code, a check that is exact only because the starting state is already
safe (a local check under an invariant), a `ghost` parameter that the code sees only through a
compiled view, finding the wrong branch with an `assert`, a loop invariant that carries a
callee's `requires` from one call to the next, and a set comprehension computed in code.

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies), `✗ unknown` (it fails), or the errors it causes |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny M181` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | at the end of some path the result is not the one the `ensures` names. In a method whose body is an `if` or a `match`, the error sits at the method's `{` whichever branch is wrong | assert the `ensures` at the end of each branch to find the wrong one (R4), then fix that branch's check |
| assertion might not hold | the asserted fact is not known there; with the R4 assert, this is the wrong branch | fix the check in that branch: too lax and too strict both land here |
| a precondition for this call could not be proved (+ related locations: the callee's `requires`, then a clause of the predicate) | the call's `requires` is not known at the current state | a `Secure` requires: in a loop, an invariant that restates it (R5); a view requires: build the view with the same comprehension (R6) |
| this invariant could not be proved to be maintained by the loop | one pass does not turn the invariant for `i` into the one for `i + 1` | for a left fold, the done + remaining form (M172); on that form, a case of the body that does not do what `Apply` says |
| out-parameter 'ok', which is subject to definite-assignment rules, might be uninitialized at this return point | some path (the empty stub) never assigns the result | assign it in every branch |
| ghost variables such as b are allowed only in specification contexts | code reads the ghost parameter `b` | read the view `mine` instead (R3) |
| assignment to non-ghost variable is not allowed in this context, because the statement is in a ghost context | an `if` tests a ghost predicate (`Secure`) and assigns compiled variables | compute the test from compiled pieces (`Flows`, `cl`, `cls`, a bounded `forall`, R1) |
| a call to a ghost predicate is allowed only in specification contexts | an expression in code calls `Secure` | the same |

---

## Part 1 · `Decide`

Statement: **Bell-LaPadula** (BLP) is the classic model of mandatory access control: the system,
not the file's owner, decides who may see what. Named subset: the simple-security property and the
liberal \*-property, with levels that never change (**tranquility**), and no **discretionary access
matrix** (BLP's second, owner-set table of who may open which file, checked on top of the levels).
Subjects (processes) and objects (files) are numbered by `nat`. `cl(s)` is subject `s`'s
**clearance** and `cls(o)` object `o`'s **classification**, both in E122's diamond lattice:
`Flows(a, b)` holds when `a == Low`, `b == High` or `a == b`, so the compartments `Left` and `Right`
are incomparable. The **current-access set** `b` holds `Acc(s, o, m)`: `s` has `o` open in mode
`Read` (observe) or `Write`. `Write` is BLP's **append** mode, a blind write that alters without
observing; BLP's own "write" mode observes too, so it would also be subject to simple security.
`Secure(cl, cls, b)` is the conjunction of

- **simple security (no read up):** `Acc(s, o, Read) in b` gives `Flows(cls(o), cl(s))`;
- **the liberal \*-property (no write down):** `Acc(s, o1, Read) in b` and `Acc(s, o2, Write) in b`
  give `Flows(cls(o1), cls(o2))`: what `s` reads may flow into what `s` writes, so a Trojan horse
  running as `s` cannot copy a High file into a Low one.

`Decide` answers a request to add `t`: `ok` exactly when `b + {t}` is still `Secure`, so a monitor
that refuses a safe request is as wrong as one that grants an unsafe one. It may assume
`Secure(cl, cls, b)`. `b` is a `ghost` parameter: the code sees only `mine`, the accesses of `t`'s
subject (`Of(b, t.subj)`). `Secure`, `Of` and the rest are ghost, so the code decides with `Flows`,
`cl` and `cls`, which are compiled.

### Computing a check

**R1 · a bounded quantifier in code, `ok := forall y | y in S :: P(y);`**, changes the **context**:
afterwards `ok` equals the formula. It compiles because the range `y in S` is a finite set the code
can run through, and `P` may call compiled functions only. When `ok` is false the verifier also
knows that a member failing `P` exists, with no witness from you. Placeholders: `S: set<int>`,
`x: int`, `P(y)` = `y < x`.

| Experiment | Verifier |
|---|---|
| off R1 `ok := forall y \| y in S :: y < x;` | ✗ postcondition `ensures ok <==> forall y :: y in S ==> y < x` |
| probe `assert !ok ==> exists y :: y in S && y >= x;` | ✓ known |
| probe `assert ok ==> x !in S;` | ✓ known |

### Why a local check is enough

**R2 · `requires Inv(S)` for a pairwise `Inv`** changes the **context**: every pair of members of
`S` is already fine, so `Inv(S + {x})` can fail only at a pair that contains `x`. A check of `x`
against each member then decides `Inv(S + {x})` exactly, in both directions: when it passes the
new set is safe, and when it fails the member that broke it is a counterexample the verifier finds
by itself. Removing a member never breaks a pairwise property. Without the `requires` the same
check proves nothing, since a bad pair inside `S` would go unseen. Placeholders: `Spread(S)` = no
two members of `S` are neighbours.

| Experiment | Verifier |
|---|---|
| off R2 `requires Spread(S)` | ✗ postcondition `ensures ok <==> Spread(S + {x})` |
| probe `assert !ok ==> !Spread(S + {x});` | ✓ known |
| probe `assert Spread(S - {x});` | ✓ known |
| probe `assert Spread(S + {x});` | ✗ unknown |

### Seeing only a view

**R3 · a `ghost` parameter with a compiled view, `ghost S` and `requires near == Near(S, x)`,**
changes the **context**: the code may read only `near` (code that reads `S` is rejected before
verification, "ghost variables such as S are allowed only in specification contexts"), while the
specs still speak about `S`. The view's `requires` is all the verifier knows about how `near` and
`S` relate: with it, every member of `S` that can pair badly with `x` is in `near`, and R2's
`requires` covers the rest of `S`. Without it, the check on `near` says nothing about `S`.
Placeholders: `Near(S, x)` = the members of `S` at distance at most 1 from `x`.

| Experiment | Verifier |
|---|---|
| off R3 `requires near == Near(S, x)` | ✗ postcondition `ensures ok <==> Spread(S + {x})` |
| probe `assert x + 1 in S ==> x + 1 in near;` | ✓ known |
| probe `assert near == S;` | ✗ unknown |

In the exercise the pairs are those of `Secure`'s two clauses, and each relates accesses of one
subject: that is why `mine` is enough. List, for each mode of the new access, which instances of
the clauses it can take part in, and with which accesses of `mine`.

### Finding the wrong branch

**R4 · `match q { case Ins(x) => … case Del(x) => … }` (or an `if`/`else`) in a method** changes
the **goal list**: each case is its own path, and every `ensures` is a goal at the end of each. A
wrong case is reported at the method's opening brace, with the `ensures` as related location; the
message does not say which case. An `assert` of the `ensures` at the end of a case turns that
case's failure into "assertion might not hold" on that line, and the postcondition error goes away
(a failed assert is assumed afterwards). Placeholders: `Req = Ins(x) | Del(x)`, `Edit(S, q)` = the
request done with no check.

| Experiment | Verifier |
|---|---|
| probe `T := S;` | ✗ postcondition `ensures T == Edit(S, q)` |
| probe `T := S; assert T == S + {x};` | ✗ assertion `assert T == S + {x};` |

### Worked combination

**W1 · R2 + R3 + R4:** a guard that decides one `Req` from a view of a `Spread` set: a removal
always, an insertion exactly when the set stays `Spread`. One case per request (R4); the insertion
looks up `x`'s two neighbours in the view, which is exact because the `requires` covers every other
pair (R2) and the view holds every member that could pair with `x` (R3). A check that is too lax
(only one neighbour) and one that is too strict (refusing negative numbers) fail alike.

| Experiment | Verifier |
|---|---|
| off W1 `requires Spread(S)` | ✗ postcondition `ensures ok <==> Spread(Edit(S, q))` |
| probe `ok := x + 1 !in near;` | ✗ postcondition `ensures ok <==> Spread(Edit(S, q))` |
| probe `ok := ok && x >= 0;` | ✗ postcondition `ensures ok <==> Spread(Edit(S, q))` |
| probe `assert ok <==> Spread(Edit(S, q));` | ✓ known |

The exercise is W1 with `Spread`'s one pair rule replaced by `Secure`'s two clauses: the split is
on the new access's mode, both modes need a check, and a subject may hold many accesses of the
other mode, so each "against every one of them" is a bounded `forall` over `mine` (R1).

---

## Part 2 · `Serve`

Statement: `Apply(cl, cls, b, r)` is what the monitor must do with one request: `Release(t)` drops
`t`, `Get(t)` adds `t` exactly when `b + {t}` is `Secure`. `Run(cl, cls, b, rs)` serves the
requests `rs` from `b`, oldest first, each as `Apply` says (a left fold, like M172's `Resolve`).
`Serve` computes it, asking `Decide` about every `Get`. Its second `ensures` is BLP's **Basic
Security Theorem**: when every transition keeps the state secure, so does every run. It speaks of
the final state only, but `rs` is any sequence the attacker chooses, and each prefix of it is one
too, so every state reached is `Secure`.

### Carrying the callee's precondition

**R5 · a loop invariant that restates a callee's `requires`** changes the **goal list**: the call
in the body needs its `requires` at the current state, and at the loop head the verifier has
forgotten what earlier passes did unless an invariant says it. The callee's `ensures` need not
repeat the `requires`: with the invariant, `y == x + 2` gives it back for the next pass.
Placeholders: `AddTwo(x)` with `requires x % 2 == 0`, `ensures y == x + 2`.

| Experiment | Verifier |
|---|---|
| off R5 `invariant x % 2 == 0` | ✗ precondition `requires x % 2 == 0` · ✗ precondition `x := AddTwo(x);` |

### Building the view

**R6 · a set comprehension in code, `near := set y | y in S && Q(y);`**, changes the **context**:
afterwards `near` is known to equal that set, so a callee whose `requires` says
`near == Near(S, x)` accepts it when `Near`'s body is the same comprehension. It compiles for the
same reason as R1: the range `y in S` is a finite set. Any other set fails that `requires`, a
superset and a smaller filter alike.

| Experiment | Verifier |
|---|---|
| off R6 `near := set y \| y in S && x - 1 <= y <= x + 1;` | ✗ precondition `requires near == Near(S, x)` · ✗ precondition `ok := R3_view(S, near, x);` |
| probe `near := S;` | ✗ precondition `requires near == Near(S, x)` · ✗ precondition `ok := R3_view(S, near, x);` |
| probe `near := set y \| y in S && x <= y <= x + 1;` | ✗ precondition `requires near == Near(S, x)` · ✗ precondition `ok := R3_view(S, near, x);` |

### Worked combination

**W2 · R5 + R4 + M172's done + remaining invariant:** serve a whole log, deciding each insertion
with `R2_local` on the whole current set. One case per request (R4); one invariant restates
`R2_local`'s `requires` (R5); the other says that finishing from here gives the answer, in M172's
done + remaining form. After the loop the two invariants are the two `ensures`.

| Experiment | Verifier |
|---|---|
| off W2 `invariant Spread(T)` | ✗ postcondition `ensures Spread(T)` · ✗ precondition `var ok := R2_local(T, x);` |
| off W2 `invariant Answers(T, qs[i..]) == Answers(S, qs)` | ✗ postcondition `ensures T == Answers(S, qs)` |
| probe `invariant T == Answers(S, qs[..i])` | ✗ invariant maintained `invariant T == Answers(S, qs[..i])` |

The exercise is W2 with `Decide` in place of `R2_local`: `Decide` does not take the whole state but
the view of the requesting subject, so each `Get` first builds it (R6), and `Decide` has two
`requires` to meet at the call, one from the invariant and one from the view.

## Traps

- **`Secure` is ghost, and so is `b` inside `Decide`.** `if Secure(cl, cls, b + {t}) { … }` is
  rejected before verification ("assignment to non-ghost variable is not allowed in this context,
  because the statement is in a ghost context"), `ok := Secure(…);` with "a call to a ghost
  predicate is allowed only in specification contexts", and a `forall` over `b` with "ghost
  variables such as b are allowed only in specification contexts". The test has to be built from
  `Flows`, `cl`, `cls` and bounded quantifiers over `mine`.
- **Re-checking every pair of `mine` also verifies.** A two-line transcription of `Secure`'s two
  clauses as bounded `forall`s over `mine + {t}` is correct, and Dafny accepts it: `Secure(cl, cls,
  b)` covers the other subjects, and the view holds every access that can pair with `t`. It
  re-checks, on every request, the pairs of `mine` that the `requires` already guarantees; only
  the pairs that contain `t` can fail, so check those.
- **Re-checking the whole state in `Serve` skips `Decide`.** `Serve` has the compiled state, so the
  same transcription over `b' + {t}` written inline in `Serve` verifies too, and needs no view.
  It repeats Part 1 globally and looks at every access of every subject per request; call
  `Decide` on the view, as a reference monitor would.
- **Every wrong check gives the same message at the same place:** "a postcondition could not be
  proved on this return path" at `Decide`'s `{`. Assert the `ensures` at the end of each mode's
  branch to see which one is wrong (R4).
- **Too strict is wrong too.** A Write check that also tests the writer's clearance refuses safe
  requests and fails the `ensures` like a check that is too lax. In this model `Write` is BLP's
  append, a blind write, so a subject may write up; only what it reads is bounded by its clearance.
- **The direction of `Flows` matters.** No write down is `Flows(<level read>, <level written>)`.
  Swapped, a `Left` reader could write `Low`. In the diamond, `Flows(Left, Right)` and
  `Flows(Right, Left)` are both false, so a subject reading `Left` cannot write `Right`.
- **The view must be exactly `Of`'s set.** `mine := b'`, or a filter on the mode instead of the
  subject, gives "a precondition for this call could not be proved" with related location the
  view `requires` (R6).
- **Nothing but an invariant carries `Secure` to the next pass.** Each pass ends in a `Secure`
  state, but at the loop head the verifier has forgotten it, so the next call's
  `requires Secure(…)` comes only from an invariant (R5). Without it: "a precondition for this
  call could not be proved", and the `Secure` postcondition fails too.
- **A front fold needs the done + remaining invariant.** The form "the state is `Run` of the
  requests served so far, from `b`" is "not maintained", as in M172. On the right form, a case of
  the body that does not do what `Apply` says (a `Get` that never adds, a `Release` that keeps)
  shows as that invariant "not maintained".
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time, or a probe
  can pass only because an earlier probe was assumed.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a "for every member" test in code | `ok := forall y \| y in S :: P(y);` (`P` compiled) | R1 |
| a counterexample when that test fails | nothing: the verifier finds the member itself | R1, R2 |
| decide a pairwise safety property after adding `x` | check `x` against the members only, under `requires Inv(S)` | R2 |
| removing an element keeps a pairwise property | nothing: known | R2 |
| decide from part of a ghost state | `ghost S` + compiled `near` + `requires near == View(S, x)`; read only `near` | R3 |
| one path per request or mode | `match r case Get(t) => … case Release(t) => …`; `if t.mode == Read { … } else { … }` | R4 |
| find which branch breaks the `ensures` | `assert <the ensures>;` at the end of the branch | R4 |
| keep a callee's `requires` true across a loop | an invariant that restates it | R5 |
| build the view a callee asks for | `var v := set u \| u in S && Q(u);`, the same comprehension as the view function | R6 |
| a left fold computed in a loop | `invariant F(state, s[i..]) == F(init, s)` (M172) | W2 |
| BLP no read up / no write down | `Flows(cls(o), cl(s))` for a read; `Flows(cls(o1), cls(o2))` from a read of `o1` to a write of `o2` | |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
