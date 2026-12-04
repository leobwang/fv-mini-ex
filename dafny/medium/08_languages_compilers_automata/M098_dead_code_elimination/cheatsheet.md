# M098 · Dead-code elimination: cheatsheet

Exercise: [`problem.dfy`](problem.dfy).
Dafny companion: [`guide.dfy`](guide.dfy). Entry **Rn** here is lemma **Rn** there (R2 has two
lemmas, `R2_gen` and `R2_zero`). Toggle its step and watch the same errors appear. Generic
annotations are in [`ANNOTATION_EFFECTS.md`](../../../ANNOTATION_EFFECTS.md).

**Assumed:** Dafny basics: functions, predicates, lemmas, `requires`/`ensures`, datatypes and
`match`, sequences, slices and `[h] + r`. From E100: the straight-line language (`Var`, `AExp`,
`State`, `Get`, `Eval`, `FV`) and `EvalAgree`. From E101: a recursive lemma call from a new start.
From M097, the problem just before (same prelude, `Live`, `Agree`): a two-run induction with the
recursive call at the two new states, and the `forall` statement that proves agreement on a set one
variable at a time (its R3; R3 here is a short recap on the guide's objects).
**New here:** a program transformation proved by a **simulation** between two **different** programs
(M097 ran the same code twice), **inventing** the two-state generalization (M097's statement was
already general) and using it at one instance, and the extensionality step for predicates over the
suffixes of `[h] + r`.

**Words.** A **program** here is a `seq<Instr>`: straight-line code, no branches and no loops.
`Asgn(x, e)` sets `x` to the value of `e`; `Run(code, s)` runs the instructions front first from
state `s`, and `Upd(s, v, n)` is `s` with `v` set to `n`. `out` is the set of variables someone
reads **after** the program. **Liveness**: a variable is **live** at a point if its value there can
still matter for `out`. `Live(code, out)` computes a **superset** of the variables live before
`code` (it is syntactic: `X` is in it before `X := X * 0`, although its value cannot matter there),
backwards: nothing before an empty program but `out`; before `Asgn(x, e)`, what is live after it
minus `x` (the old value of `x` is overwritten) plus `FV(e)` (read by `e`). An assignment is
**dead** when its target is not live just after it: deleting it changes nothing anyone reads.
**Dead-code elimination** (DCE) deletes dead assignments. The spec (`DCECorrect`, `NoDead`,
`IsSubseq`) accepts any subsequence of `code` with no dead assignment that computes the same `out`;
it does not say which assignments to delete, so a DCE that also drops a live `X := X` passes too
(measured). Deleting the dead ones is the intended answer. Deleting one can make another dead
(in `X := 1; Y := X;` with `out = {}`, `Y := X` is dead, and once it is gone so is `X := 1`), so
`NoDead` judges each kept assignment on the **optimized** code after it. `Agree(s1, s2, L)`: the two states
hold the same value in every variable of `L`. `IsSubseq(a, b)`: `a` is `b` with some instructions
deleted, none reordered or changed. A **simulation** is a relation between the states of two
programs that each step keeps; here it is "agree on what the optimized program still reads".
**The modeling rules:** values are unbounded `int` (no overflow), the four variables are a fixed
`datatype Var` read through `Get`, nothing in this language can fail at run time, and programs always
terminate (no loops, so no fuel).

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
really gives on `guide.dfy`; `tools/guide_sync.py dafny M098` checks that.

## Reading the verifier output

| Dafny says | It means | Usual fix |
|---|---|---|
| a postcondition could not be proved on this return path (+ related location: the `ensures`) | on that path (the body's opening brace, an `if` branch, `} else {`) the context does not give the `ensures` | the missing recursive call on that path, or the extensionality assert (R1) |
| Related location: this proposition could not be proved (pointing at `Agree`'s, `NoDead`'s or `IsSubseq`'s body) | the failing `ensures` is that predicate, and this is the part that does not hold | as above; for `Agree`, check that the recursive call gets the right two states |
| a precondition for this call could not be proved (related: `DCESim`'s requires, `Agree`'s forall) | at a recursive call, the two new states are not known to agree on the live set the call needs | the `forall` statement of R3 before the call |
| a precondition for this call could not be proved (related: `EvalAgree`'s requires) | the states are not known to agree on `FV(e)` | the call sits where that agreement holds; check DCE's keep condition |
| possible violation of postcondition of forall statement | the body of a `forall v \| … ensures G(v)` statement does not prove `G(v)` | the case split and the membership assert (R3), or the `EvalAgree` call before it |
| Verification out of resource (DCESim), summary `… 0 errors, 1 out of resource` | the verifier gave up on that lemma within the resource limit; nothing is reported as false. For `DCESim` with a correct body, the cause is the missing `{:induction false}`: Dafny's own induction attempt uses up the budget | add `{:induction false}` to the helper (Traps) |
| Verification of 'DCESim' timed out after 30 seconds, summary `… 1 time out` | the same, cut off by time instead of resources: an empty `DCESim` without the attribute, or the finished one on a busy machine (it needs about 27 s to run out of resource) | add `{:induction false}`, then write the body |
| cannot prove termination; try supplying a decreases clause | a lemma calls itself on an argument that is not smaller, e.g. `DCECorrect(code, …)` on `code` itself | call it on `code[1..]` |

---

## Part 1 · `DCE`

Statement: write the body of `DCE(code, out)`. `DCEShape` and `DCECorrect` (Parts 2 and 3) pin it
down: the result runs like `code` as far as `out` is concerned, keeps no dead assignment (judged
on the result itself) and only deletes instructions. `DCE = code` fails `NoDead`; `DCE = []`
fails `DCECorrect`. The shape is the one of `Strip` in W1, a filter that recurses on `code[1..]`
and decides about `code[0]`, but the decision depends on the **optimized** rest: compute
`rest := DCE(code[1..], out)` first (a `var` inside the function body), then keep `code[0]` exactly
when `code[0].x in Live(rest, out)`. Judging on `Live(code[1..], out)` instead keeps assignments
that only fed deleted ones, and `NoDead` fails (Traps). No guide entry is needed for this part:
it is a recursive function with a `var` and an `if`.

## Part 2 · `DCEShape`

Statement: `NoDead(DCE(code, out), out) && IsSubseq(DCE(code, out), code)`. The lemma carries
`{:induction false}`: Dafny would prove it with an empty body by automatic induction (measured),
so you write the induction: a call on `code[1..]` under `if |code| > 0`.

### Seeing through `[h] + r`

**R1 · `assert ([h] + r)[1..] == r;`** changes the **context**. For a sequence built as `[h] + r`
the first element is known, and a function that recurses on the tail (`CountR`, and in the
exercise `IsSubseq`) unfolds on `[h] + r` by itself. A predicate that quantifies over **suffixes**,
`([h] + r)[i + 1..]` (`RAhead` here, `NoDead` in the exercise), is different: each suffix equation
is provable when you ask, but while proving the predicate the verifier does not connect those
suffixes with the suffixes of `r` that the hypothesis is about, so even position 1 fails. The step
asserts that the tail is `r` (extensionality: the two sequences are compared element by element);
with that equation known, the suffixes are matched and the lemma verifies. Placeholders:
`CountR(w)`, the number of `'R'`s in a word `w`; `RAhead(w)`, every move that is not an `'R'` has
an `'R'` somewhere after it; `R1_cons(h, r)`.

| Experiment | Verifier |
|---|---|
| probe `assert ([h] + r)[0] == h;` | ✓ known |
| probe `assert CountR([h] + r) == (if h == 'R' then 1 else 0) + CountR(r);` | ✓ known |
| probe `assert forall i :: 1 <= i < \|r\| + 1 ==> ([h] + r)[i + 1..] == r[i..];` | ✓ known |
| probe `assert \|r\| > 0 ==> ([h] + r)[1] == 'R' \|\| CountR(([h] + r)[2..]) > 0;` | ✗ unknown |
| off R1 `assert ([h] + r)[1..] == r;` | ✗ postcondition `ensures RAhead([h] + r)` |

In the exercise: without the assert, one error at the `if |code| > 0 {` line, related location
`NoDead`'s forall; `IsSubseq` needs no step (it recurses on the tail). The assert is true whether
`code[0]` was kept or not, so it can sit after the call with no case split.

## Part 3 · `DCECorrect`

Statement: `Agree(Run(DCE(code, out), s), Run(code, s), out)`: from every state, the optimized
program and the original end agreeing on `out`. It has no `{:induction false}`: automatic
induction fails on it (measured), because its hypothesis is about one state `s` used by both
runs, and after an assignment that only one run executes, the two runs are in different states.

### Generalize, then instantiate

**R2 · a more general lemma, used at one instance,** changes the **goal**. When the statement
you want is not one an induction can prove, because the recursive call needs it at arguments the
statement does not cover, prove a statement with more freedom and call it once. In the guide,
`Walk(0, w)` unfolds to a walk from `Step(0, w[0])`, so a hypothesis about walks from `0` is
useless (the probe writes that induction out, and it fails). `R2_gen` frees the start `p`, its
recursive call moves the start, and `R2_zero` is the call at `p = 0`. In the exercise the freedom
is two states instead of one: `s1` for the optimized run, `s2` for the original, related by
`Agree` on what the optimized program reads. Placeholders: `Walk(p, w)`, the end position of a
walker that starts at `p` and reads `w`; `R2_gen(p, w)`; `R2_zero(w)`.

| Experiment | Verifier |
|---|---|
| off R2 `R2_gen(Step(p, w[0]), w[1..]);` | ✗ postcondition `ensures Walk(p, w) == p + 2 * CountR(w) - \|w\|` |
| off R2 `R2_gen(0, w);` | ✗ postcondition `ensures Walk(0, w) == 2 * CountR(w) - \|w\|` |
| probe `lemma {:induction false} R2_direct(w: seq<char>) ensures Walk(0, w) == 2 * CountR(w) - \|w\| { if \|w\| > 0 { R2_direct(w[1..]); } }` | ✗ unknown |

### Agreement one variable at a time

Recap of M097's R3, on the guide's own objects; skip it if M097 is fresh.

**R3 · `forall t | t in T ensures G(t) { … }`** changes the **context**: it proves `G(t)` for an
arbitrary `t` in `T`, and afterwards `forall t :: t in T ==> G(t)` is known, which is what an
agreement predicate on `T` unfolds to. Its body may split cases and assert the fact a hypothesis
needs. In the guide the hypothesis is about the set `T - {u}`, and the verifier uses it at a slot
`t` only once the proof mentions `t in T - {u}` or `Rd(b1, t)`. Reading slot `t` of
`Wr(b1, u, n)` unfolds to a field of `b1`, never to `Rd(b1, t)`, so on its own the goal at `t` is
not known (first probe). The step names the membership for `t != u`; mentioning `Rd(b1, t)` works
too (second probe). In the exercise `Get` and `Upd` behave the same way, and the hypothesis is
about `Live(DCE(code, out), out)` while the goal is about `Live(rest, out)`: the body asserts
`v in Live(DCE(code, out), out)` for `v != c.x`. Placeholders: a two-slot `Box(p, q)` with
`Rd(b, t)`, `Wr(b, t, n)` and `Same(b1, b2, T)`; `R3_write(b1, b2, T, u, n)`.

| Experiment | Verifier |
|---|---|
| probe `assert Rd(Wr(b1, u, n), t) == Rd(Wr(b2, u, n), t);` | ✗ unknown |
| probe `assert t != u ==> Rd(b1, t) == Rd(b2, t);` | ✓ known |
| off R3 `if t != u { assert t in T - {u}; }` | ✗ forall postcondition `ensures Rd(Wr(b1, u, n), t) == Rd(Wr(b2, u, n), t)` |

## Worked combinations

**W1 · R2 on two different programs.** A box program is a sequence of `Put(t, n)` (write the
constant `n` into slot `t`), `Go(ops, b)` runs it, and `Strip(ops, T)` deletes every `Put` to a
slot outside the watched set `T`. `W1_strip` claims that from one box `b`, `Strip(ops, T)` and
`ops` end agreeing on `T`. As in the exercise, the same box on both sides is not an induction
hypothesis that survives a deleted `Put`, so `W1_sim` generalizes to two boxes that agree on `T`,
and its recursive call gets the two **new** boxes: both written when the `Put` is kept, only the
second when it is deleted. `W1_strip` is the call with `b, b`. R3 is not needed here (the probe):
the hypothesis and the goal are about the same set `T`. The exercise differs in three ways: the
watched set is computed (`Live` of the optimized rest), so the two sets differ and R3 links them;
an assignment reads an expression, so the kept case needs `EvalAgree`; and the shape lemma
(Part 2) is separate.

| Experiment | Verifier |
|---|---|
| probe `assert Same(Wr(b1, o.t, o.n), Wr(b2, o.t, o.n), T);` | ✓ known |
| off W1 `W1_sim(ops[1..], T, Wr(b1, o.t, o.n), Wr(b2, o.t, o.n));` | ✗ postcondition `ensures Same(Go(Strip(ops, T), b1), Go(ops, b2), T)` |
| off W1 `W1_sim(ops[1..], T, b1, Wr(b2, o.t, o.n));` | ✗ postcondition `ensures Same(Go(Strip(ops, T), b1), Go(ops, b2), T)` |
| off W1 `W1_sim(ops, T, b, b);` | ✗ postcondition `ensures Same(Go(Strip(ops, T), b), Go(ops, b), T)` |

## Traps

- **Judge `code[0]` on the optimized rest.** `if code[0].x in Live(code[1..], out)` keeps
  assignments that only fed deleted ones (`X := 1; Y := X;` with `out = {}` keeps `X := 1`), so
  `NoDead` is false. With the solution's proofs that wrong keep condition gives three errors: one
  in `DCEShape` on `NoDead`, and two in `DCESim`'s kept case.
- **`{:induction false}` on `DCEShape`, and on your helper.** Without the attribute Dafny proves
  `DCEShape` with an empty body by automatic induction (measured), so the spec turns it off and
  the call on `code[1..]` is yours. `DCECorrect` has no attribute because automatic induction
  fails on it anyway: its hypothesis is for the same state on both sides. Your helper `DCESim`
  **needs** the attribute: without it even the finished `DCESim`, recursive calls and all, is
  rejected with "Verification out of resource (DCESim)" (measured), because Dafny's own
  induction attempt uses up the budget first; on a busy machine the same run ends with "timed
  out after 30 seconds" instead, as does an empty `DCESim` without the attribute. Neither
  message says your proof is wrong: add the attribute.
- **Same state on both sides is not inductive.** A `DCECorrect` that calls itself on `code[1..]`
  with the same `s` fails at the `if |code| > 0 {` line: after an assignment that the optimized
  program deleted, the two runs are in different states. Generalize (R2).
- **Each recursive call gets the two new states.** Kept: both runs executed `c`, so
  `(Upd(s1, …), Upd(s2, …))`. Dropped: only the original did, so `(s1, Upd(s2, …))`. Passing
  `s2` unchanged in the dropped case fails at `} else {`.
- **The membership is not seen by itself.** In the kept case, agreement on `Live(rest, out)`
  needs `v in Live(DCE(code, out), out)` for `v != c.x`; without the `forall` statement the
  recursive call's precondition fails, and without the assert inside it the `forall` statement's
  postcondition fails (R3).
- **`EvalAgree` for the assigned value.** The two runs store `Eval(c.e, s1)` and `Eval(c.e, s2)`
  into `c.x`; they are equal only by `EvalAgree(c.e, s1, s2)`, whose requires holds because
  `FV(c.e)` is part of `Live(DCE(code, out), out)`. Without the call the `forall` statement fails.
- **`NoDead` needs the tail assert, `IsSubseq` does not.** A suffix-quantified predicate on
  `[h] + r` needs `assert ([h] + r)[1..] == r;`; a tail-recursive one unfolds by itself (R1).
- **Write the helper where Dafny can find it.** Any place outside the spec regions works; Dafny
  ignores declaration order. The SKELETON suggests after `DCECorrect`'s body.
- **A passing `assert` is a known fact for the lines after it.** Run probes one at a time.

## Cheatsheet

| Need | Write | Entry |
|---|---|---|
| a filter that decides on the head after the rest | `var rest := F(s[1..]); if P(s[0], rest) then [s[0]] + rest else rest` | Part 1 |
| a predicate over the suffixes of `[h] + r` | `assert ([h] + r)[1..] == r;` | R1 |
| a function that recurses on the tail of `[h] + r` | nothing: it unfolds by itself | R1 |
| a statement induction cannot prove as it stands | a more general helper lemma, then one call at the instance | R2 |
| two runs of different programs | helper over `s1, s2` with `requires Agree(s1, s2, …)`; DCECorrect calls it with `s, s` | R2, W1 |
| recursive call after a step | pass both new states: `(t1, t2)` kept, `(s1, t2)` dropped | W1 |
| agreement on a set, variable by variable | `forall v \| v in L ensures Get(t1, v) == Get(t2, v) { if v != x { assert v in L0; } }` | R3 |
| equal values from agreeing states | `EvalAgree(e, s1, s2);` | E100 |
| turn off automatic induction (required on `DCESim`) | `lemma {:induction false} L(…)` | Traps |
| "out of resource" or "timed out" on a correct-looking lemma | add `{:induction false}` first | Traps |
| see what the verifier knows | uncomment a `// ?` probe, or write `assert F;` | |
