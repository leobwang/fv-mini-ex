# H064 · Bisimulation is finer than trace equivalence: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma or function **Rn** there
(R2 is the function `Copy`). Toggle its step and watch the same errors appear. Generic annotations
are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** M112 and M115 (a `greatest predicate`, a `greatest lemma` that calls itself at the
next state, `{:induction false}`), E102 (an abstract module and a module that `refines` it) and
Dafny basics: datatypes, predicates, lemmas, `requires`/`ensures`, induction on a sequence.
**New here:** a greatest predicate whose body says "for every step there EXISTS a matching step",
**witness functions** (a ghost function with a let-such-that) to name those steps, a **forall
statement** inside a greatest lemma, **coinduction up to a relation** (a greatest lemma over every
pair of a relation you choose), **refuting** a greatest predicate on concrete states, generalizing
an induction on traces, and `{:isolate_assertions}`.

**Terms.** A *labelled transition system* (LTS) is a set of states, a set of actions and a step
relation `Step(p, a, q)`: from `p`, action `a` can lead to `q`, possibly to several `q` (the system
is nondeterministic). A *trace* of `p` is a finite sequence of actions that `p` can perform one
after another; `CanDo(p, w)` says `w` is one. Two states are *trace equivalent* when they have the
same traces. They are *bisimilar*, `Bisim(p, q)`, when every `a`-step of either one is answered by
an `a`-step of the other into a pair that is bisimilar again: the answers may depend on what
happened so far, and the game goes on forever. Bisimilar states are trace equivalent (`Sound`);
the vending machines show that the converse fails.

**Co-call, one level down.** Dafny proves a greatest lemma at every finite depth `k`: `Bisim` at
depth `k` means "the matching game survives `k` rounds". The goal `Bisim(p, r)` at depth `k`
unfolds once to its body, in which `Bisim` of the successor pair appears at depth `k - 1`: *one
level down*. A *co-call* is the greatest lemma calling itself inside its own body; it gives its
`ensures` exactly one level down, which is what the unfolded goal asks for (M115 calls it "the
recursive call" at the next state, and explains it as "one level shallower").

## How to read an entry

Dafny has no proof-state window. What the verifier knows at a point, and what it still has to
prove, is shown by **experiments**. Each entry says what its construct changes: the **goal** (one
thing to prove), the **context** (what the verifier may assume at that point) or the **goal list**
(what must be proved at all). Then it lists its experiments:

| Row | Experiment | What you see |
|---|---|---|
| `off Rk` `code` | comment out the guide line ending in `// ◀ Rk` | the errors listed: `✗ kind` and the clause the error points to |
| `probe` `code` | uncomment the guide line `// ? code` | `✓ known` (it verifies) or `✗ unknown` (it fails); a probe that is a whole declaration or a call may list its errors instead |

Error kinds are the messages under *Reading the verifier output*. Every row is a result the verifier
really gives on `guide.dfy`; `tools/guide_sync.py dafny H064` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location "this proposition could not be proved" at one forall line of `Bisim`'s body) | the goal `Bisim(x, y)` was unfolded once; that direction's matching is not proved | a forall statement for that direction (R3), or the co-call at the successor pair (R4, R6) |
| the same, at `exists p' :: …` in `CanDo`'s body (or `Walk`'s, `Inf`'s) | the existential's witness was not found | name it with a witness function (R2), or mention the step term (R7), or the recursive call that supplies the rest (R5) |
| possible violation of postcondition of forall statement | the body of a forall statement does not prove its `ensures` | the co-call inside it (R3) |
| Verification out of resource | in `Trans`, `Sound` or another two-direction greatest lemma: the proof is not finished, and the verifier searched until its limit instead of reporting what is missing | read it as "not proved yet": check that every forall has its witnesses and its co-call (W2) |
| a precondition for this call could not be proved | a co-call or recursive call at a pair whose `requires` is not known: the pair is not in your relation, or its witnesses are missing | add the pair to the relation (R6), or get the pair from the witness functions (R4) |
| function precondition could not be proved | a witness function is called where its `requires` (a `Bisim` or `CanDo` fact) is not known | call the witness function that supplies that fact first |
| cannot establish the existence of LHS values that satisfy the such-that predicate | the `exists` behind a `var x :\| P(x)` is not known | the witness function's `requires` (R2) |
| `./check` prints `FAIL` and a .NET stack trace (lines `at Microsoft.Dafny.…`); `./check -v` or a direct `dafny verify` also shows the first line, "Unhandled exception: System.NullReferenceException" (a crash, before verification) | a `:\|` statement in a lemma of an abstract module that some module refines | move the `:\|` into a witness function (R2) |
| Warning: This ensures clause is part of a bodyless method (or function), with related location "refining module" at `AnyLTS` | a lemma or function of `LTS` has no body in `LTS`, so it is not proved for every LTS (a body given only in `Vending` does not count) | write the body in `LTS` itself |

---

## Part 1 · `MatchR` and `MatchL` (milestones)

Statement: `MatchR(p, q, a, p')` is `q`'s answer to the step `p -a-> p'`: a state `q'` with
`Step(q, a, q')` and `Bisim(p', q')`, given `Bisim(p, q)`. `MatchL` is the answer the other way
round. These are the witness functions every generic lemma uses.

### What a known `Bisim` gives

**R1 · a known greatest predicate with an existential successor** changes the **context**. A
known `Sim(u, v)` unfolds by itself: at any edge `u -> u'` the verifier knows that some `v'`
answers it, with `Sim(u', v')`. It knows the answer exists; it has no name for it, so it cannot call
a lemma at it. `Bisim` unfolds the same way, once per direction. Placeholders: the guide's
abstract `Graph` with vertices `V`, edges `Edge(u, v)` (no labels) and the one-sided simulation
`Sim(u, v)`.

| Experiment | Verifier |
|---|---|
| off R1 `requires Sim(u, v)` | ✗ postcondition `ensures exists v' :: Edge(v, v') && Sim(u', v')` |
| probe `assert exists v' :: Edge(v, v');` | ✓ known |

### Naming the answer

**R2 · a witness function `ghost function W(..): (x: T) requires R ensures P(x) { var x :| P(x); x }`**
changes the **context** of every caller: `W(..)` names a value with `P`, and the caller proves
`R`. The body's let-such-that picks some `x` with `P(x)`; its goal is that one exists, which the
`requires` must give (R1's unfolding). Without the `requires` the body fails (the probe). This is
the only way to name a witness inside an abstract module: a `var x :| P(x);` statement in a
lemma of an abstract module crashes Dafny 4.11 as soon as some module refines it (Traps). The
guide's `Copy` names `v`'s answer, `Succ` names the next vertex of an infinite path. Placeholders:
`Copy(u, v, u')`, `Succ(u)`, `Inf(u)` (there is an infinite path from `u`).

| Experiment | Verifier |
|---|---|
| probe `ghost function R2_bad(u: V, v: V, u': V): (v': V) requires Edge(u, u') ensures Edge(v, v') && Sim(u', v') { var v' :\| Edge(v, v') && Sim(u', v'); v' }` | ✗ unknown |

In the exercise the bodies are one line each, with the `ensures` as the such-that predicate.

## Part 2 · `Trans`

Statement: `Bisim(p, q) && Bisim(q, r) ==> Bisim(p, r)`, for every LTS. The proof is a game:
every step of `p` is answered by `q` (it is bisimilar to `p`), that answer is answered by `r`, and
the pair reached is again a pair to which the lemma applies, one level down.

### Proving a greatest predicate whose body is a forall

**R3 · a forall statement in a greatest lemma** changes the **goal list**. To prove
`Sim(u, u)`, the verifier unfolds it once: for every edge `u -> u'`, an answer. A forall statement
`forall u' | Edge(u, u') ensures exists v' :: … { … }` proves that for one arbitrary `u'`. Its
`ensures` is the forall's body copied from the predicate at the lemma's arguments, and inside it a
co-call supplies the `Sim` one level down. In `Trans` there is one forall statement per conjunct of
`Bisim`'s body: `forall a, p' | Step(p, a, p') ensures …` and the mirror for `r`'s steps.
Placeholders: `R3_refl(u)` (`Sim` is reflexive: answer every move with the same move).

| Experiment | Verifier |
|---|---|
| off R3 `R3_refl(u');` | ✗ forall postcondition `ensures exists v' :: Edge(u, v') && Sim(u', v')` |

### A co-call at named witnesses

**R4 · a co-call at the pair the witness functions name** changes the **goal list**. `R4_inf`
proves `Inf(v)` from `Sim(u, v)` and `Inf(u)`: `Succ` names `u`'s next vertex `u'`, `Copy` names
`v`'s answer `v'`, and the co-call at `(u', v')` gives `Inf(v')` one level down. Its `requires` is
a goal at the call; the witness functions' `ensures` supply it, and at a pair they do not speak
about it fails (the probe). The goal's `exists` is then found with no step: `Copy`'s `ensures`
gives the term `Edge(v, v')`, and the co-call gives `Inf(v')`. Placeholders: `R4_inf(u, v)`.

| Experiment | Verifier |
|---|---|
| off R4 `R4_inf(u', v');` | ✗ postcondition `ensures Inf(v)` |
| probe `R4_inf(u', u');` | ✗ precondition `R4_inf(u', u');` |

In `Trans` the chain has three states: `MatchR(p, q, a, p')` gives `q'`, `MatchR(q, r, a, q')`
gives `r'`, and the co-call `Trans(p', q', r')` needs exactly the two `Bisim` facts those calls
give. The forall's `exists r'` is found from `Step(r, a, r')` (the second call's `ensures`) and
`Bisim(p', r')` (the co-call). W2 shows the two-direction shape and why an unfinished `Trans`
reports "out of resource".

## Part 3 · `After` and `Sound`

Statement: `After(p, w)` is the first state of a run of `p` along a non-empty trace `w`. `Sound`:
if `p` and `q` are bisimilar and `p` can do `w`, so can `q`.

### Induction on a finite trace with witnesses

**R5 · induction on a finite path whose steps come from witness functions** changes the
**context**. `Walk(u, k)` (u can make `k` moves) is an ordinary recursive predicate, so a plain
lemma proves it by induction on `k` (`decreases k`, as `Sound` has `decreases |w|`). Its `exists`
needs a witness at each step: `Succ(u)` names it, and the recursive call at `(Succ(u), k - 1)`
gives the rest of the walk. `Walk(u, k)` then follows with no step: the witness is found from the
terms `Edge(u, u')` and `Walk(u', k - 1)`. Placeholders: `R5_walk(u, k)`.

| Experiment | Verifier |
|---|---|
| off R5 `R5_walk(u', k - 1);` | ✗ postcondition `ensures Walk(u, k)` |

`Sound` is the same with two witnesses per step: `After` names `p`'s first state `p'`, `MatchR`
names `q`'s answer `q'`, and the recursive call is at `(p', q', w[1..])`. `CanDo(q, w)` then holds
with `q'` as its witness, from `Step(q, w[0], q')` (MatchR) and `CanDo(q', w[1..])` (the call).

## Part 4 · `Rel`, `RBisim` and `PR`

Statement: `P0` and `R0` are bisimilar. `R0` is `P0` with two copies (`R1`, `R1x`) of the
after-coin state; a copy changes nothing an observer can see.

### Coinduction up to a relation

**R6 · a greatest lemma over a relation** changes the **goal list**. `Sim(L, A)` (the self-loop
`L` against the 3-cycle) is an infinite claim: an `assert` does not prove it (the second probe),
and a plain lemma (`R6_from`) proves it only by calling a greatest lemma. Choose a relation that contains the pair and is closed under the game (`L` against
each cycle vertex), state it as the `requires` of one greatest lemma, split on the pair, and make
a co-call at every successor pair the unfolded goal needs. That pair must be in the relation
again, or the co-call's `requires` fails (the first probe: a relation with only `(L, A)`). The
theorem about one pair is then a single call. On concrete states no forall statement or witness
function is needed: the verifier enumerates the steps of a concrete state from `Edge`'s (or
`Step`'s) `match` by itself, and finds each `exists` witness among the terms the co-calls put in
the context (`Sim(L, B)` after `R6_up(u, B)`). Placeholders: the refining module `Ring`, with
vertices `A, B, C` (a 3-cycle), `L` (a self-loop), `E -> F` (`F` has no edges); `R6_up(u, v)`.

| Experiment | Verifier |
|---|---|
| off R6 `R6_up(u, B);` | ✗ postcondition `ensures Sim(u, v)` |
| off R6 `R6_up(u, C);` | ✗ postcondition `ensures Sim(u, v)` |
| off R6 `R6_up(u, A);` | ✗ postcondition `ensures Sim(u, v)` |
| probe `greatest lemma {:induction false} R6_small(u: V, v: V) requires u == L && v == A ensures Sim(u, v) { R6_small(L, B); }` | ✗ precondition `R6_small(L, B);` |
| probe `assert Sim(L, A);` | ✗ unknown |
| off R6 `R6_up(L, A);` | ✗ postcondition `ensures Sim(L, A)` |

In the exercise `Rel` holds `(P0, R0)` and the two pairs its coin steps lead to; each pair of `Rel`
needs co-calls at the pairs its steps reach, for both conjuncts of `Bisim`.

## Part 5 · `NotBisim`

Statement: `P0` and `Q0` are not bisimilar. `Q0` commits at the coin: after `Q0 -Coin-> Q1` only
tea is possible, while `P0`'s only coin step leads to `P1`, which still offers coffee.

### Refuting a greatest predicate

**R7 · `if P(x) { … }` with step terms** changes the **context**: `!Sim(A, E)` is proved by
assuming `Sim(A, E)` and reaching a contradiction. A known forall is used only at terms in the
proof (triggers), so each step of the argument needs its term mentioned. `assert Edge(A, B);`
instantiates `Sim(A, E)` at `A -> B`: `E`'s only answer is `F`, so `Sim(B, F)` is known.
`assert Edge(B, C);` instantiates that at `B -> C`, which `F` cannot answer: false. Placeholders:
`R7_not()`.

| Experiment | Verifier |
|---|---|
| off R7 `assert Edge(A, B);` | ✗ postcondition `ensures !Sim(A, E)` |
| off R7 `assert Edge(B, C);` | ✗ postcondition `ensures !Sim(A, E)` |

In the exercise the first term must be a step of `Q0` (the second conjunct of `Bisim`), because
`P0`'s coin step can be answered by `Q1` or by `Q2`, and the verifier cannot pick the bad one. A
`MatchL`/`MatchR` call mentions the same terms as the assert.

## Part 6 · `TraceAux` and `TraceEq`

Statement: `P0` and `Q0` have the same traces. Nothing new to learn here beyond W1, but W1 is
the work: the milestone `TraceAux` states only the claim about `P0` and `Q0`, which is not an
induction hypothesis that works, and you add the second `ensures` it needs. `CanDo(P0, w)`
unfolds by itself to `CanDo(P1, w[1..])` (when `w[0] == Coin`), and `CanDo(Q0, w)` to
`CanDo(Q1, w[1..]) || CanDo(Q2, w[1..])`: the recursive call at `w[1..]` must say something about
exactly those terms, and the witnesses of `CanDo`'s `exists` are then found from them.

### Worked combinations

**W1 · R5 + R7: an induction whose statement covers every state it reaches.** `Walk(A, k)` for
every `k`. The statement about `A` alone fails (first probe): after one move the walk goes on from
`B`, which the hypothesis does not mention. State `A`, `B` and `C` together, recurse at `k - 1`, and
mention each vertex's edge so that `Walk`'s `exists` finds its witness. Without
`{:induction false}`, Dafny inducts on `k` by itself and the recursive call is not needed (second
probe): this is why the milestone `TraceAux` carries the attribute.

| Experiment | Verifier |
|---|---|
| off W1 `W1_all(k - 1);` | ✗ postcondition `ensures Walk(A, k) && Walk(B, k) && Walk(C, k)` |
| off W1 `assert Edge(A, B);` | ✗ postcondition `ensures Walk(A, k) && Walk(B, k) && Walk(C, k)` |
| off W1 `assert Edge(B, C);` | ✗ postcondition `ensures Walk(A, k) && Walk(B, k) && Walk(C, k)` |
| off W1 `assert Edge(C, A);` | ✗ postcondition `ensures Walk(A, k) && Walk(B, k) && Walk(C, k)` |
| probe `lemma {:induction false} W1_alone(k: nat) ensures Walk(A, k) decreases k { if k > 0 { W1_alone(k - 1); assert Edge(A, B); } }` | ✗ unknown |
| probe `lemma W1_auto(k: nat) ensures Walk(A, k) && Walk(B, k) && Walk(C, k) { if k > 0 { assert Edge(A, B); assert Edge(B, C); assert Edge(C, A); } }` | ✓ known |

In `TraceAux` list what `P0` and `Q0` become after a coin, and state how their traces relate:
the `Q` side may be in either of two states.

**W2 · R2 + R3 + R4 in both directions, and `{:isolate_assertions}`.** `Twin(u, v)` is `Sim`
both ways at every pair (an unlabelled bisimulation). `W2_swap` proves `Twin(u, v) ==> Twin(v, u)`
with one forall statement per conjunct, each with a witness function (`Back`, `Fore`) and a
co-call. `{:isolate_assertions}` makes the verifier check each assertion (each forall, each
call's `requires`, each conjunct of the postcondition) as its own problem. Without it the finished
proof runs out of resource at the checker's limit (10M). With it, a missing co-call still shows as
"out of resource" at that forall's `ensures`, not as a postcondition error. `Trans` and `Sound` carry the attribute in their frozen headers for the same
reason, so an unfinished `Trans` or `Sound` reports "Verification out of resource".

| Experiment | Verifier |
|---|---|
| off W2 `{:isolate_assertions}` | ✗ out of resource `W2_swap(u: V, v: V)` |
| off W2 `W2_swap(u', v');` | ✗ out of resource `ensures exists u' :: Edge(u, u') && Twin(v', u')` |

`Trans` is W2 with labels and three states: two witnesses per forall, chained across `q`.

## Traps

- **No `:|` in a lemma of `LTS`.** `var q' :| Step(q, a, q') && Bisim(p', q');` inside `Trans`
  or `Sound` crashes Dafny 4.11 before verification, because `Vending` refines `LTS`. `./check`
  shows only `FAIL` and the end of a .NET stack trace; `./check -v` shows the first line,
  "Unhandled exception: System.NullReferenceException", in the resolver. A ghost
  function with a let-such-that works: that is what the milestones are. In `Vending` itself a `:|`
  is fine.
- **"Verification out of resource" means "not finished" in `Trans` and `Sound`.** It points at
  `ensures Bisim(p, r)` (both foralls missing: two errors), at one forall's `ensures` (its co-call
  missing), or at `ensures CanDo(q, w)`. It is not a sign that the approach is wrong.
- **Witness the right side in `NotBisim`.** Starting from `P0`'s coin step
  (`MatchR(P0, Q0, Coin, P1)`) gives an answer that may be `Q2`, which offers coffee: no
  contradiction. Start from `Q0`'s coin step to `Q1`.
- **`Rel` must be closed under the game.** Leaving out `(P1, R1x)` gives "a precondition for this
  call could not be proved" at the co-call `RBisim(P1, R1x)`; leaving out the co-call instead
  gives a postcondition error on the second conjunct of `Bisim` (R0's step to `R1x` unanswered).
- **The statement about `P0` and `Q0` alone is not inductive** (W1). `TraceAux` without its
  second `ensures` fails at the first one.
- **Prove `LTS`'s lemmas in `LTS`.** `Trans` and `Sound` are claims about every LTS. Leaving
  `Trans` (or a helper it calls) without a body in `LTS` and giving the body in `Vending`, where
  the states are concrete and Dafny's automatic coinduction can close it, is not the exercise: the
  frozen module `AnyLTS` refines `LTS` with nothing filled in and reports the missing body as
  "This ensures clause is part of a bodyless method".
- **`TraceAux` without `{:induction false}` verifies with an empty body** once its statement has
  the right second `ensures` (Dafny inducts on `w` by itself); with the statement about `P0` alone
  it fails either way. `Trans` and `Sound` carry the attribute in their frozen headers so that the
  recursive calls are yours; on them Dafny's own attempt fails anyway. `PR`, `NotBisim` and
  `TraceEq` are plain lemmas without it: none of them is recursive.
- **Bisimilar is more than trace equivalent.** `P0` and `Q0` have the same traces (`TraceEq`) but
  are not bisimilar (`NotBisim`): bisimulation also sees *when* a choice is made.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.
- **"Could not be proved" does not mean false.** It means the verifier did not find a proof with
  what it knows. Look for the missing witness or call.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| name the answer to a step, in an abstract module | `ghost function W(..): (x: T) requires R ensures P(x) { var x :\| P(x); x }` | R2 |
| prove a greatest predicate whose body is a forall | `forall x \| Q(x) ensures <body at x> { …; CoCall(..); }` | R3 |
| the matching part one level down | a co-call at the pair the witness functions named | R4 |
| induction on a finite trace or path | `decreases \|w\|`, witnesses from functions, a recursive call at `w[1..]` | R5 |
| a greatest predicate on concrete states | `greatest lemma {:induction false} L(x, y) requires Rel(x, y) ensures P(x, y)`, split on the pair, co-calls at successor pairs | R6 |
| refute a greatest predicate | `if P(x, y) { assert Step(..); assert Step(..); }`, one term per move | R7 |
| an induction over several states at once | conjoin the statements for every state the run reaches | W1 |
| a two-direction greatest lemma | one forall per direction, `{:isolate_assertions}` | W2 |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
