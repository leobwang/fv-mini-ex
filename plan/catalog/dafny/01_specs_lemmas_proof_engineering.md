# Dafny 01 · Specs, lemmas, proof engineering

Catalog section for `dafny/medium|hard/01_specs_lemmas_proof_engineering/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E076, E077, E078 and M006; learner run on M006 solved it in 8 runs with no hints)

- **Model shape:** there is no state machine, channel, crash or leakage model; this topic is about pure functions and lemmas. Reuse these definitions word for word: `function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }` (E076, E077, M002, M003, M008), `datatype Expr = Lit(n: int) | Add(l: Expr, r: Expr)` with `Eval`, `Size` and `LeftSize`, `map<nat, set<nat>>` graphs with `ValidGraph`/`Closed`, and bags as `c: seq<nat>` behind `opaque ghost function Abs(c): multiset<nat>`. Use `int`/`nat` only, never `real`.
- **Files:** each problem is a top-level file with no `module` and no `import`. There is no standard library, so a problem defines its own `Option`/`Result`. Mediums and hards go in `dafny/medium|hard/01_specs_lemmas_proof_engineering/<ID>_<slug>/`; warm-ups go in flat `dafny/easy/`. The guide wraps everything in `module <ID>Guide { … }`. The cheatsheet links `ANNOTATION_EFFECTS.md` with the correct `../` depth (two levels for easy, three for medium).
- **Header:** `// ID | Title | time | tags`, then GOAL, then `BANNED:` if any, then the GUIDE block (cheatsheet/guide), then one `SKELETON · <Name>` block above each learner item, then a `HINTS` block with H1–H3 at the end of the file. problem.dfy and solution.dfy differ only in their bodies. Every `{:induction false}`, BANNED word or loophole is explained in one GOAL clause plus a Traps bullet. No `NOTE:` lines.
- **Frozen code (termination problems):** split the declaration into several `BEGIN SPEC`/`END SPEC` regions. Only the `ensures`/`decreases` lines are editable (in M006 the TODO comment sits between the signature and the frozen body), or the one proof line in the gap (E077). A lemma's own `decreases` goes between `// END SPEC` and `{`. Statements that are part of the spec stay inside the region (`hide *;` in E078).
- **BANNED patterns so far:** `if, match, var` (E077: a guard or a shadowing `var` dodges the lemma) and `requires` (M006: `requires false` makes everything vacuous). BANNED also applies to the guide, so the guide's objects must avoid those keywords (E077 uses an opaque `Den(n) = n + 1` with `DenPos`/`DenAbove`, plus a `Quot` that `requires d > 0`).
- **SKELETON phrasing:** numbered steps. Each step is one plain sentence about what the verifier lacks, then the action, with the guide entry ID (`R1`, `R2, W1`) right-aligned. Alternatives go in parentheses with their entry ID. Close with a `Checkpoints.` paragraph that quotes the exact Dafny message and where it points ("at the inner call", "on the ensures", "at the `/`"). The learner checked every M006 checkpoint against Dafny and all of them matched, so keep checkpoints measured, never guessed.
- **Guide placeholders (never the exercise's objects; Part W says what it avoids, e.g. "no M, no 91"):** E076 uses `Triple(n)`. E077 uses opaque `Den`, `DenPos`, `DenAbove` and `Quot`. E078 uses `Triple(x) = 3 * x`, `Inc` and `Halve` (which has its own `ensures`). M006 uses `R1_Up` (climbs to 50), `R2_Z` (nested, always 0) and `W1_G` (value `max(n, 10)`), with lemmas `R3_UpIs`, `R4_ZIsZero` and `W2_GAtLeast10`. A guide object that one entry defines takes that entry's name (`R1_Up`). A guide lemma whose `◀` step is a recursive call needs `{:induction false}`, or guide_sync reports the step as unnecessary. Probes show both sides of a step: one before it (✗ unknown) and one after it (✓ known).
- **Measured facts:**
  - **Unfolding:** recursive functions on a symbolic argument unfold two levels, and never upward. `{:fuel F, k}` gives k + 1 levels: 4 levels need k = 3, and k = 2 fails.
  - **Bare assert of an inductive fact:** `assert Pow2(n) > 0;` alone inside a function hits out of resource. Call the lemma instead.
  - **`hide *;`:** hides bodies but keeps each function's own `ensures`. Revealing only one of two nested functions leaves the same postcondition error. Put the reveal right after `hide`, because Dafny 4.11 handles reveal scoping inconsistently.
  - **Nonlinear facts:** they run out of resource at 5M unless they are isolated in a helper lemma over variables only (M008, H006).
  - **Termination errors:** an `int` measure that is negative where a call happens gives "bounded below by 0". A nested call `F(F(x))` with a measure but no `ensures` gives "decreases clause might not decrease" at the outer call. A lemma whose induction goes up needs its own `decreases`.
  - **Automatic induction:** it proves M006's `Closed` from `decreases` alone, so spec lemmas carry `{:induction false}` and the stub must fail with an ordinary error.
  - **Triggers:** `set u: nat | u < n` warns "Could not find a trigger", and warnings are errors.
- **Accepted loopholes (record them in Traps, do not ban them):** `reveal *;` and a helper lemma proved outside the `hide` (E078); the exact closed form as `M`'s `ensures` (M006).
- **Things the learner hit that later problems should avoid:**
  - `tools/check-file` only accepts the four files of a problem folder. To verify a scratch copy, use `tools/guide_sync.py --verify <copy>.dfy`. M006's guide header already says so, but E076–E078's do not. Every later guide header should carry those two lines.
  - Every SKELETON checkpoint must be reproducible from a copy of problem.dfy with that one command.


**Scope:** Proof engineering in Dafny: termination measures (lexicographic, nested recursion that needs its own postcondition, learner-designed measures on datatypes, cardinality measures on sets), how much the verifier unfolds and instantiates (unfolding depth, triggers, matching loops, hide/opaque/reveal), lemma design (induction with {:induction false}, generalizing a statement before induction, assert-by, forall statements, calc, lemma calls inside expressions, isolating nonlinear steps), and small reusable lemma libraries over seq, multiset and set, including showing that a spec pins down its answer. Out of scope, left to other Dafny topics: classes and dynamic frames, protocols and state machines, and arrays-and-loops algorithm problems (sorting, DP), except where a loop exists only to exercise a proof technique. M28 and M32 are absorbed as assigned, but they fit loosely (see open questions).

**Libraries and features:** Dafny 4.11.0 core only. No --standard-libraries, so no Std.Arithmetic. Features used: decreases (lexicographic tuples, function-valued measures, set cardinality measures), {:induction false}, {:trigger}, opaque function + reveal F(), hide * / reveal F, G statements, {:fuel F, k} (guide alternative only), {:isolate_assertions}, calc with mixed relations, assert ... by, forall statements, lemma calls and asserts inside function bodies, function ... by method, failure-compatible datatypes with :-, seq, multiset (including m[x := k] multiplicity update), set (cardinality), map<nat, set<nat>>.

**Modeling rules** (every problem in this topic states these):

- Integers and nat only, never real, in every spec. Nonlinear facts (products of variables) stay inside spec functions or small variables-only helper lemmas. Inline nonlinear asserts often run out of resources at 5M (probed twice).
- Every spec lemma that Dafny's automatic induction would prove by itself carries {:induction false} in the frozen region, and the card says why. Each stub must fail on its own, with an ordinary error and not 'out of resource'. A stub that fails only by running out of resources is acceptable only where the card announces it (fast_doubling_fibonacci).
- Termination problems freeze the code (function body or loop body) and leave only the decreases line, ensures lines and named proof lines editable, by splitting the declaration into several spec regions. This way the learner cannot dodge the measure by rewriting the algorithm. Where a cheap guard would dodge the lesson (for example 'if Pow2(n) == 0 then 0 else'), the card bans the keyword with BANNED (textual, outside spec regions and comments), and the guide must then avoid that keyword too.
- Warnings are errors. Every quantifier in a frozen spec that Dafny would flag (a matching loop, or no trigger found) carries an explicit {:trigger}. Integer-range comprehensions such as set u: nat | u < n trigger 'Could not find a trigger', so do not use them in specs. Use map keys or explicit lists instead.
- Graphs are map<nat, set<nat>> with ValidGraph(g) == forall u :: u in g ==> g[u] <= g.Keys. The node set is g.Keys, with no index range.
- Reachability is specified without paths: the least set that contains src and is closed under successors (src in R, Closed(g, R), and R <= S for every closed S that contains src).
- Bags are count sequences c: seq<nat> over the fixed universe 0..|c|-1, abstracted by a frozen opaque Abs(c): multiset<nat>.
- Expressions are datatype Expr = Lit(n: int) | Add(l: Expr, r: Expr) with Eval into int.
- Safety and termination only: termination of total functions and loops via decreases is in scope, liveness is not.
- Solutions must pass at --resource-limit 5000000 (learners get 10000000). Hard problems whose natural proof runs out of resources say so on the card, because diagnosing that is part of the lesson.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E076 | Unfolding depth | easy | 1-3 min |  |
| E077 | Lemma call inside an expression | easy | 1-2 min |  |
| E078 | Hide and reveal statements | easy | 1-3 min |  |
| M001 | Sum of a concatenation | medium | 8-12 min | M14 |
| M002 | Assert by | medium | 10-15 min | M15 |
| M003 | Lemma for every element | medium | 10-15 min | M16 |
| M004 | Mutual recursion | medium | 10-15 min | M20 |
| M005 | Ackermann | medium | 10-15 min | M19 |
| M006 | McCarthy 91: termination needs the postcondition | medium | 10-15 min |  |
| M007 | Right-associating sums: a termination measure | medium | 15-20 min |  |
| M008 | Calc chain with inequalities | medium | 15-20 min |  |
| M009 | Opaque function | medium | 10-15 min | M17 |
| M010 | Triggers | medium | 10-15 min | M18 |
| M011 | Heap check: matching loops | medium | 15-20 min |  |
| M012 | Function by method | medium | 10-12 min | M32 |
| M013 | Result and :- | medium | 10-15 min | M28 |
| H001 | Sum is invariant under permutation | hard | 40-75 min |  |
| H002 | A sort spec pins down its output | hard | 30-60 min |  |
| H003 | Ackermann is monotone in both arguments | hard | 45-90 min |  |
| H004 | Pascal's triangle: generalize before you induct | hard | 40-75 min |  |
| H005 | Worklist reachability: a cardinality measure | hard | 40-75 min |  |
| H006 | Fast-doubling Fibonacci: isolating nonlinear steps | hard | 60-120 min |  |
| H007 | A bag behind an opaque abstraction | hard | 60-120 min |  |

#### E076 · Unfolding depth

`unfolding_depth` · easy · 1-3 min

- **Spec:** Given function Pow2(n: nat): nat { if n == 0 then 1 else 2 * Pow2(n - 1) }, prove lemma {:induction false} Pow2Plus4(n: nat) ensures Pow2(n + 4) == 16 * Pow2(n). The verifier unfolds Pow2 only two levels on a symbolic argument, so the learner supplies the missing unfoldings as intermediate asserts or a calc.
- **Constructs:** limited unfolding of recursive functions on symbolic arguments (fuel), intermediate assert as an unfolding hint
- **Notes:** Probes: the empty body fails, Pow2(n + 2) == 4 * Pow2(n) passes with an empty body (2 levels by default), and three asserts Pow2(n+k+1) == 2 * Pow2(n+k) pass. guide_sync requires every step to be necessary, so measure which of the three asserts are really needed and keep only those as steps. {:fuel Pow2, 5} works on a learner helper lemma (the spec signature is frozen), and the guide can show it as an alternative. Distinct from E16 (witness assert) and E40 (extensionality assert).

#### E077 · Lemma call inside an expression

`lemma_call_in_expression` · easy · 1-2 min

- **Spec:** Given Pow2 and a proved lemma Pow2Pos(n: nat) ensures Pow2(n) > 0, make function Share(total: nat, n: nat): nat verify. Its signature with the opening brace and its result expression 'total / Pow2(n)' with the closing brace are frozen in two spec regions, and the one editable line between them must discharge the division-by-zero obligation by calling the lemma inside the function body (L(x); e).
- **Constructs:** lemma call as a statement prefix in a function expression (L(x); e), assert ... by inside expressions
- **Notes:** Stub error: 'possible division by zero'. Dodge (probed): 'if Pow2(n) == 0 then 0 else' on the editable line also verifies, so the card carries BANNED: if, match. The guide's own objects must then avoid if and match (e.g. an opaque function Den(n) { n + 1 } with a revealing lemma DenPos). Functions cannot contain statement blocks, so this is the only way to bring a lemma's fact into a function. right_associate_measure uses this construct.

#### E078 · Hide and reveal statements

`hide_and_reveal` · easy · 1-3 min

- **Spec:** With function Sq(x: int): int { x * x } and function Dbl(x: int): int { 2 * x }, prove lemma DoubleSquare(x: int) ensures Dbl(Sq(x)) == 2 * x * x. Its signature, opening brace and a first statement 'hide *;' (which hides every function body from that point) are frozen. The learner adds a statement-level 'reveal Sq, Dbl;' (the Dafny >= 4.6 statement form, not the opaque-function form of M17).
- **Constructs:** hide *; reveal F, G; (statement-level visibility control)
- **Notes:** Reshaped from a method to a lemma: in the method version the learner could simply reassign y := 2 * x * x after the frozen code. Probes: hide * makes the lemma fail; 'reveal Sq, Dbl;' fixes it; 'reveal Dbl;' alone still fails, so the guide can show each missing reveal as its own error. Accepted loopholes, named in a NOTE but not banned: 'reveal *;' passes (banning '*' would also ban multiplication), and so does a helper lemma proved outside the hide and called after it (probed). Both still use the visibility idea, or need more knowledge than the intended line.

#### M001 · Sum of a concatenation

`sum_of_concat` · medium · 8-12 min, was M14

- **Spec:** function Sum(s: seq<int>) recurses from the front (s[0] + Sum(s[1..])). Prove lemma SumConcat(a, b) ensures Sum(a + b) == Sum(a) + Sum(b) by induction on a, then lemma SumLast(s) requires |s| > 0 ensures Sum(s) == Sum(s[..|s| - 1]) + s[|s| - 1] using SumConcat.
- **Constructs:** seq induction, extensionality assert (a + b)[1..] == a[1..] + b, splitting s == s[..k] + s[k..]
- **Notes:** Existing problem, moved as is. sum_under_permutation reuses SumConcat as a milestone; its card points back here.

#### M002 · Assert by

`assert_by` · medium · 10-15 min, was M15

- **Spec:** With Pow2 given, prove lemma {:induction false} Pow2Grows(n: nat) ensures Pow2(n) > n, then implement method Log2Above(x: nat) returns (k: nat) ensures Pow2(k) > x ensures k == 0 || Pow2(k - 1) <= x. The loop's termination (decreases x - k) needs Pow2Grows, brought in locally with assert ... by.
- **Constructs:** assert P by { L(); }, {:induction false} lemma, loop decreases that relies on a lemma
- **Notes:** Existing problem, moved as is.

#### M003 · Lemma for every element

`lemma_for_every_element` · medium · 10-15 min, was M16

- **Spec:** Prove lemma {:induction false} Pow2Mono(m, n: nat) requires m <= n ensures Pow2(m) <= Pow2(n), then lift it to lemma SortedMap(s: seq<nat>): if s is sorted (all pairs i < j), MapPow2(s) is sorted (all pairs), using a forall statement over pairs that calls Pow2Mono.
- **Constructs:** forall statement calling a lemma, pair quantifier, induction on the distance by shrinking n
- **Notes:** Existing problem, moved as is.

#### M004 · Mutual recursion

`mutual_recursion` · medium · 10-15 min, was M20

- **Spec:** Define predicate IsEven(n: nat) and predicate IsOdd(n: nat) in terms of each other (no %), then prove lemma {:induction false} EvenMod(n) ensures IsEven(n) <==> n % 2 == 0 and lemma {:induction false} OddMod(n) ensures IsOdd(n) <==> n % 2 == 1, each calling the other on n - 1.
- **Constructs:** mutually recursive predicates, mutually recursive lemmas, termination of a mutual recursion group
- **Notes:** Existing problem, moved as is.

#### M005 · Ackermann

`ackermann` · medium · 10-15 min, was M19

- **Spec:** With Ack(m, n) given (decreases m, n), prove the closed forms lemma {:induction false} Ack1(n) ensures Ack(1, n) == n + 2 and lemma {:induction false} Ack2(n) ensures Ack(2, n) == 2 * n + 3, and add the missing lexicographic termination measure to the frozen loop of method Drain(m0, n0), which decrements n, or decrements m and resets n to 100.
- **Constructs:** lexicographic decreases m, n on functions and loops, induction that uses a previous lemma at a computed argument
- **Notes:** Existing problem, moved as is. ackermann_monotone builds on it.

#### M006 · McCarthy 91: termination needs the postcondition

`mccarthy_91` · medium · 10-15 min

- **Spec:** function M(n: int): int { if n > 100 then n - 10 else M(M(n + 11)) } has a frozen signature and a frozen body, with an editable region between them for ensures and decreases clauses (no requires). A frozen lemma Closed(n: int) ensures M(n) == if n > 100 then n - 10 else 91 must also be proved. The learner finds an integer measure (e.g. 101 - n) and realizes that the outer call M(M(n + 11)) decreases only if M's own postcondition bounds M(n + 11).
- **Constructs:** decreases on int with an expression measure, intrinsic function postcondition used for termination of nested recursion, intrinsic vs extrinsic spec
- **Notes:** Re-probed: the two-case ensures with decreases 101 - n verifies, and Closed then has an empty body. Copying Closed's own statement as the single ensures also works, which is fine since the lesson is that the fact must be intrinsic. With decreases only: 'decreases clause might not decrease' at the outer call. Guide point: a separate lemma cannot help, because termination is checked while M is being defined. Ban requires on the card (BANNED: requires) because a requires would break Closed's call to M. Distinct from E05/E45 (plain distance measure), M19 (lexicographic) and right_associate_measure (designed measure).

#### M007 · Right-associating sums: a termination measure

`right_associate_measure` · medium · 15-20 min

- **Spec:** With datatype Expr = Lit(n: int) | Add(l: Expr, r: Expr), Eval, Size and predicate IsRA(e) (every left child along the right spine is a Lit), function RA(e: Expr): Expr has a frozen body: Lit => e; Add(Lit(n), r) => Add(Lit(n), RA(r)); Add(Add(a, b), c) => RA(Add(a, Add(b, c))). Its decreases line and one proof line before the rotation call are editable. Prove lemma RAok(e) ensures Eval(RA(e)) == Eval(e) && IsRA(RA(e)). The learner designs a measure that the rotation decreases, since Size alone does not.
- **Constructs:** learner-designed measure on a datatype, lexicographic decreases over function calls (Size(e), LeftSize(e)), a proof line inside a function expression to justify the decrease, a lemma with the same custom decreases
- **Notes:** Retiered from hard: the re-probe found a short path. decreases Size(e), LeftSize(e) (LeftSize(Add(l, _)) = Size(l), LeftSize(Lit) = 0) with 'assert Size(Add(a, Add(b, c))) == Size(e);' before the rotation, in RA and in RAok, gives 6 verified at 5M. Without the assert: 'decreases clause might not decrease'. The draft's left-weight measure with a Rot lemma also works. The body is frozen in regions around the editable lines, so a flatten-and-rebuild rewrite is impossible. Distinct from H07 (a compiler, structural recursion).

#### M008 · Calc chain with inequalities

`pow2_beats_squares_calc` · medium · 15-20 min

- **Spec:** Prove lemma {:induction false} Pow2BeatsSquare(n: nat) requires n >= 4 ensures Pow2(n) >= n * n by induction from base 4. The inductive step is a calc that mixes == and >= steps (Pow2(n) == 2 * Pow2(n - 1) >= 2 * ((n-1) * (n-1)) == ... >= n * n), with the one nonlinear fact the chain needs (k * k >= 4 * k for k >= 4) moved into a variables-only helper lemma used as a calc hint.
- **Constructs:** calc with mixed relations (==, >=), induction from a non-zero base, a variables-only nonlinear helper lemma as a calc hint, unfolding the base case
- **Notes:** Re-probe changed the story. The IH-only proof, the IH plus an inline nonlinear assert, and a calc with an inline 'assert k * k >= 4 * k' hint all hit 'Verification out of resource' at 5M. The calc with hint { Mul(k); } (lemma Mul(k: nat) requires k >= 4 ensures k * k >= 4 * k {}) verifies. The base case needs explicit unfolding: Pow2(4) == 16 by { assert Pow2(2) == 4; }. The card must say that 'out of resource' here means 'isolate the nonlinear step'. This is the medium precursor of fast_doubling_fibonacci. Distinct from E18 (== chain) and M43 (nonlinear equality).

#### M009 · Opaque function

`opaque_function` · medium · 10-15 min, was M17

- **Spec:** opaque ghost predicate AllNonNeg(s: seq<int>) hides its body. Prove the interface lemmas AllNonNegSnoc(s, x) (requires AllNonNeg(s) && x >= 0, ensures AllNonNeg(s + [x])) and AllNonNegEmpty() with reveal, then implement method Abses(a: array<int>) returns (r: seq<int>) ensures |r| == a.Length && AllNonNeg(r) and forall i :: 0 <= i < a.Length ==> r[i] == a[i] || r[i] == -a[i], using only the lemmas.
- **Constructs:** opaque, reveal F(), interface lemmas, loop invariant over an opaque predicate
- **Notes:** Existing problem, moved as is. opaque_bag scales this idea up, and hide_and_reveal is the statement-level form.

#### M010 · Triggers

`triggers` · medium · 10-15 min, was M18

- **Spec:** With uninterpreted ghost function f and ghost predicate Marked, prove lemma Chain() (from forall x :: f(x) < f(x + 1), conclude f(0) < f(3)), lemma SkipOne() (from the same hypothesis, conclude forall x :: f(x) < f(x + 2)), and lemma UseMarked(s) (from forall i {:trigger Marked(i)} :: 0 <= i < |s| ==> s[i] > 0 and |s| > 2, conclude s[2] > 0), each by mentioning the terms that make the hypothesis fire.
- **Constructs:** {:trigger}, multi-triggers, quantifier instantiation by mentioning terms
- **Notes:** Existing problem, moved as is. It covers triggers that do not fire. heap_check_matching_loops covers the opposite failure, a trigger that can fire on its own output.

#### M011 · Heap check: matching loops

`heap_check_matching_loops` · medium · 15-20 min

- **Spec:** Frozen ghost predicate IsHeap(s: seq<int>) { forall i {:trigger s[i]} :: 0 < i < |s| ==> s[(i - 1) / 2] >= s[i] }. Implement method CheckHeap(a: array<int>) returns (b: bool) ensures b <==> IsHeap(a[..]), and prove lemma RootMax(s) requires IsHeap(s) && |s| > 0 ensures forall i {:trigger s[i]} :: 0 <= i < |s| ==> s[0] >= s[i] by induction along the parent chain (a helper lemma recursing on (i - 1) / 2 with decreases i, called from a forall statement).
- **Constructs:** matching-loop warning, deciding on an explicit {:trigger}, loop invariant over a parent-index quantifier, lemma recursion on (i - 1) / 2 (non-structural decreases), forall statement calling the helper
- **Notes:** Re-probed: the natural invariant without a trigger gives 'Triggers were added to this quantifier that may introduce matching loops' (an error here); with {:trigger a[k]}, CheckHeap verifies. The empty-body RootMax fails, and the Up helper plus forall verifies. Card honesty: an explicit trigger silences the warning but does not remove the loop (the term a[(k-1)/2] matches a[k] again). The guide says why it is tolerable here, and can show what a looping quantifier costs. Keep the (k - 1) / 2 parent: the k/2 and k-1 shapes do not warn. Overlap: H06 (heap insert) uses the same trigger, but its lesson is sift-up. This is the first problem built around the warning.

#### M012 · Function by method

`function_by_method` · medium · 10-12 min, was M32

- **Spec:** Fib (doubly recursive) and SumSquares (recursive) are the specs. Write by method bodies for both: loops whose results are proved equal to the function value at the loop index and returned.
- **Constructs:** function ... by method, loop invariant tying a local to the spec function
- **Notes:** Existing problem, moved as is. It fits this topic loosely (spec vs implementation split); see open questions.

#### M013 · Result and :-

`result_and_elephant` · medium · 10-15 min, was M28

- **Spec:** Make datatype Result<T> = Success(value: T) | Failure(error: string) failure-compatible (IsFailure, PropagateFailure, Extract members), implement method SafeDiv(a, b) returns Result<int> (failure iff b == 0, value a / b otherwise), then method DivTwice(a, b, c) with two :- calls (failure iff b == 0 || c == 0, value (a / b) / c otherwise).
- **Constructs:** failure-compatible types, :- (elephant operator), datatype member functions with requires
- **Notes:** Existing problem, moved as is. It fits this topic loosely (specifying error behaviour); see open questions.

#### H001 · Sum is invariant under permutation

`sum_under_permutation` · hard · 40-75 min

- **Spec:** function Sum(s: seq<int>) recurses from the front. Prove lemma SumPerm(s: seq<int>, t: seq<int>) requires multiset(s) == multiset(t) ensures Sum(s) == Sum(t), then the corollary lemma SumSwap(s, i, j) requires 0 <= i < |s| && 0 <= j < |s| ensures Sum(s[i := s[j]][j := s[i]]) == Sum(s), by calling SumPerm. On the way the learner builds a small reusable library of seq/multiset lemmas.
- **Constructs:** lemma library for sequences, induction driven by a multiset hypothesis, :| to name the index of s[0] in t, multiset of a seq with one element removed, extensionality splits
- **Milestones:**
  1. SumConcat(a, b): Sum(a + b) == Sum(a) + Sum(b) (as in M14)
  2. SumRemove(t, j): 0 <= j < |t| ==> Sum(t) == t[j] + Sum(t[..j] + t[j+1..])
  3. MultisetRemove(t, j): multiset(t[..j] + t[j+1..]) == multiset(t) - multiset{t[j]}
  4. Head membership: |s| > 0 && multiset(s) == multiset(t) ==> exists j :: 0 <= j < |t| && t[j] == s[0]
- **Notes:** Solution path (draft probe, 5 verified at 5M): induction on |s|. Pick j :| t[j] == s[0], let r := t[..j] + t[j+1..], show multiset(s[1..]) == multiset(r) via the difference form, recurse, close with SumRemove. Traps: SumConcat's base case needs assert a + b == b; the cancellation A + X == A + Y ==> X == Y is not automatic (state the difference form); |t| == 0 follows only through |multiset(t)| == |t|. The SumSwap corollary needs multiset(s[i := s[j]][j := s[i]]) == multiset(s), which the author must probe (E14 has the same fact for arrays).

#### H002 · A sort spec pins down its output

`sorted_permutations_are_equal` · hard · 30-60 min

- **Spec:** With ghost predicate Sorted(s: seq<int>) (all pairs i < j), prove lemma SortedUnique(a: seq<int>, b: seq<int>) requires Sorted(a) && Sorted(b) && multiset(a) == multiset(b) ensures a == b. This shows that 'sorted AND permutation' determines the result uniquely, so any two implementations of the sort spec agree.
- **Constructs:** spec completeness (uniqueness) lemma, minimum-element argument, multiset length and removal, induction on |a| with two sequences
- **Milestones:**
  1. HeadMin(s, x): Sorted(s) && x in multiset(s) ==> s[0] <= x
  2. Lengths agree: multiset(a) == multiset(b) ==> |a| == |b| (via |multiset(s)| == |s|)
  3. TailMultiset(s): |s| > 0 ==> multiset(s[1..]) == multiset(s) - multiset{s[0]}
- **Notes:** Solution path (draft probe, verifies at 5M): a[0] is in multiset(b) and b[0] in multiset(a) after splitting s == [s[0]] + s[1..]; HeadMin both ways gives a[0] == b[0]; the tails have equal multisets by the difference form; recurse. It shares the 'remove one element' milestone with sum_under_permutation, but the lesson is about specs (uniqueness), not a library. Its card points to H01/H02/H09, whose specs it justifies.

#### H003 · Ackermann is monotone in both arguments

`ackermann_monotone` · hard · 45-90 min

- **Spec:** With Ack(m, n) as in M19, prove lemma {:induction false} AckAbove(m, n: nat) ensures n < Ack(m, n) and lemma {:induction false} AckMono(m1, n1, m2, n2: nat) requires m1 <= m2 && n1 <= n2 ensures Ack(m1, n1) <= Ack(m2, n2). This needs a chain of growth lemmas, each with its own termination measure.
- **Constructs:** lemma termination measures (decreases m, n and decreases b - a), interdependent lemma chain, lemma applied at a computed argument (Ack(m, n - 1)), {:induction false}
- **Milestones:**
  1. Step(m, n): Ack(m, n) < Ack(m, n + 1)
  2. MonoN(m, a, b): a <= b ==> Ack(m, a) <= Ack(m, b)
  3. Diag(m, n): Ack(m, n + 1) <= Ack(m + 1, n)
  4. MonoM(a, b, n): a <= b ==> Ack(a, n) <= Ack(b, n)
- **Notes:** Solution path (draft probe, 11 verified at 5M): AckAbove by lexicographic recursion (n = 0: Above(m-1, 1); else Above(m, n-1) then Above(m-1, Ack(m, n-1))); Step from Above(m-1, Ack(m, n)); MonoN by decreases b - a; Diag by induction on n using Above(m, n) and MonoN(m, n+1, Ack(m+1, n-1)); StepM = Step + Diag; MonoM by decreases b - a; AckMono = MonoN + MonoM. Distinct from M19, which proves closed forms.

#### H004 · Pascal's triangle: generalize before you induct

`pascal_row_sums` · hard · 40-75 min

- **Spec:** With function C(n: nat, k: nat): nat { if k == 0 then 1 else if n == 0 then 0 else C(n-1, k-1) + C(n-1, k) }, the partial row sum S(n, m) = C(n, 0) + ... + C(n, m-1) (recursive on m), and Pow2, prove lemma {:induction false} RowSum(n: nat) ensures S(n, n + 1) == Pow2(n) and lemma {:induction false} Sym(n: nat, k: nat) requires k <= n ensures C(n, k) == C(n, n - k). RowSum cannot be proved by induction on n directly: the learner must first generalize Pascal's rule to partial sums (S(n+1, m+1) == S(n, m) + S(n, m+1), for every m) and prove that by a calc.
- **Constructs:** generalizing a lemma so the induction goes through, calc over a recursive sum, lemma library over a two-argument recursive function, {:induction false}, nat-subtraction edge cases (k == 0, k == n)
- **Milestones:**
  1. CZero(n, k): k > n ==> C(n, k) == 0
  2. CDiag(n): C(n, n) == 1
  3. SumPascal(n, m): S(n + 1, m + 1) == S(n, m) + S(n, m + 1) (by induction on m, inductive step as a calc)
  4. RowSum from RowSum(n-1), SumPascal(n-1, n) and CZero(n-1, n)
- **Notes:** New. Re-probed: the empty RowSum and Sym fail. CZero + SumPascal (4-line calc) + RowSum gives 9 verified at 5M, and CDiag + Sym (two IH calls plus one unfolding assert C(n, n-k) == C(n-1, n-k-1) + C(n-1, n-k)) gives 6 verified. It fills a gap: no other entry teaches generalizing a statement before induction, and no hard entry is built on calc. If a later Dafny math topic wants binomials, move it there.

#### H005 · Worklist reachability: a cardinality measure

`worklist_reachability` · hard · 40-75 min

- **Spec:** For a graph g: map<nat, set<nat>> with ValidGraph(g) and src in g, method Reach(g, src) returns (R: set<nat>) with ensures src in R && R <= g.Keys && Closed(g, R) and ensures forall S :: src in S && Closed(g, S) ==> R <= S (R is the least successor-closed set containing src, i.e. the reachable set). The worklist code is frozen: R := {src}; work := {src}; while work != {} decreases |g.Keys - R|, |work| { u :| u in work; nw := g[u] - R; R := R + g[u]; work := work - {u} + nw; }. The learner edits only the invariant lines and ghost/proof lines at the start and end of the loop body, and must prove the set-cardinality facts that the frozen measure needs.
- **Constructs:** frozen cardinality measure, lemma library over finite sets (subset ==> smaller cardinality), :| with an explicit witness, closure invariant on processed nodes, invariant quantified over all sets (leastness), ghost snapshot of the state at the start of an iteration
- **Milestones:**
  1. CardMono(A, B): A <= B ==> |A| <= |B| (decreases |B|)
  2. CardLt(A, B): A < B ==> |A| < |B|
  3. Processed nodes are closed: an invariant forall u :: u in R - work ==> g[u] <= R, kept by a lemma ClosedStep if wanted
  4. Leastness invariant: forall S :: src in S && Closed(g, S) ==> R <= S
- **Notes:** Reshaped. With an editable set-valued measure (decreases g.Keys - R, work) the re-probe verified with four invariant lines and no lemma, which is medium work. Freezing the cardinality measure makes the set-lemma library necessary. Solution path (probed, 5 verified at 5M): invariants work <= R <= g.Keys, src in R, the closure and leastness invariants, ghost var R0 := R at the body start, and if nw != {} { CardLt(g.Keys - R, g.Keys - R0); } at the body end. Without the CardLt line: 'decreases expression might not decrease'. Traps: 'var x :| x in B - A' cannot find its witness, so write x in B && x !in A; 'fresh' is a keyword; never use integer-range comprehensions. The dodge R := g.Keys fails leastness. Distinct from M44 (least predicate/least lemma) and E26/M39 (set basics).

#### H006 · Fast-doubling Fibonacci: isolating nonlinear steps

`fast_doubling_fibonacci` · hard · 60-120 min

- **Spec:** With Fib as the spec, prove lemma {:induction false} FibAdd(m, n: nat) ensures Fib(m + n + 1) == Fib(m + 1) * Fib(n + 1) + Fib(m) * Fib(n), derive the doubling formulas, and verify method FastFib(n: nat) returns (a: nat, b: nat) ensures a == Fib(n) && b == Fib(n + 1). Its frozen body recurses on n / 2 and computes c := x * (2 * y - x) and d := x * x + y * y; the learner adds only proof statements. The natural proof runs out of resources, so the problem teaches how to diagnose that and how to move the nonlinear algebra into variables-only helper lemmas.
- **Constructs:** out-of-resource diagnosis, {:isolate_assertions}, variables-only arithmetic helper lemmas, calc / unfolding asserts, recursive method with decreases n on n / 2
- **Milestones:**
  1. A linear-combination helper over plain ints, e.g. Lin: X == A*p + B*q && Y == A*q + B*r && p == q + r ==> X + Y == A*(p + q) + B*p
  2. FibAdd by induction on n (base cases n = 0 and n = 1 unfolded by hand)
  3. Doubling(k): Fib(2k + 1) == Fib(k+1)^2 + Fib(k)^2 and Fib(2k) + Fib(k)^2 == 2 * Fib(k) * Fib(k + 1)
  4. Combine: from the doubling facts, c == Fib(2k) and d == Fib(2k + 1)
- **Notes:** Re-probed: the natural induction (two IH calls plus three unfolding asserts) gives 'Verification out of resource (FibAdd)' at 5M. The draft's Lin-helper path gives 41 verified, and the full set with Doubling, Combine and FastFib gives 46 at 5M. Freeze FastFib's computation lines in spec regions so the O(log n) recursion is enforced. Bindings stay nat, and 2 * y - x >= 0 follows from Fib(k+1) >= Fib(k). The card says that 'out of resource' is expected on the first attempt. pow2_beats_squares_calc is its medium precursor.

#### H007 · A bag behind an opaque abstraction

`opaque_bag` · hard · 60-120 min

- **Spec:** A bag over the universe 0..N-1 is a count sequence c: seq<nat>, abstracted by the frozen opaque ghost function Abs(c): multiset<nat> (defined recursively with multiplicity update m[x := k]). Implement and verify, with frozen specs stated only through Abs: function Insert(c, x) (x < |c|) with Abs(r) == Abs(c) + multiset{x}; Remove(c, x) (x < |c| && c[x] > 0) with Abs(r) == Abs(c) - multiset{x}; Union(c, d) (|c| == |d|) with Abs(r) == Abs(c) + Abs(d); method Size(c) returns n with n == |Abs(c)|; and method Build(xs: seq<nat>, N: nat) (all xs[i] < N) returns c with |c| == N && Abs(c) == multiset(xs). Every operation also keeps |r| == |c|.
- **Constructs:** opaque at scale (one characterization lemma as the whole interface, reveal confined to one lemma), multiset extensionality via pointwise multiplicities (forall y ensures A[y] == B[y]), multiset multiplicity update, loop invariant over an opaque abstraction
- **Milestones:**
  1. AbsCount(c, x): Abs(c)[x] == if x < |c| then c[x] else 0 (the only lemma that reveals Abs)
  2. Pointwise-to-equal pattern for one operation: forall y: nat ensures Abs(r)[y] == M[y] { AbsCount(r, y); ... } then Abs(r) == M
  3. AbsSize(c): |Abs(c)| == Sum(c), for a learner-defined Sum
  4. Build's loop invariant Abs(c) == multiset(xs[..i])
- **Notes:** Re-probed the core: AbsCount by reveal + induction, and Insert's proof by the pointwise pattern, gives 6 verified at 5M; the empty-body Insert lemma fails. The draft probe of the full set gave 9 verified. AbsSize goes by induction using AbsCount(prefix, |c|-1) == 0; Build loops with c[x := c[x] + 1] and xs[..i+1] == xs[..i] + [x]. The spec states |r| == |c| for each operation so that Union and Build cannot pad. The lesson beyond M17: with an opaque abstraction, a single characterization lemma replaces revealing the definition in every proof.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Nested recursion needs an intrinsic postcondition to terminate (McCarthy 91) | yes | Re-probed (mc91.dfy): ensures n <= 100 ==> M(n) == 91, ensures n > 100 ==> M(n) == n - 10, decreases 101 - n -> 2 verified, and Closed has an empty body. mc91_weak.dfy: the single ensures M(n) == if n > 100 then n - 10 else 91 (Closed's own statement) also works -> 1 verified. mc91_nodec.dfy, decreases without any ensures: 'Error: decreases clause might not decrease' at the outer call M(M(n + 11)). |
| Matching-loop warning for the heap-parent quantifier; explicit {:trigger} silences it | yes | Re-probed (heap.dfy): invariant forall k :: 0 < k < i && k < a.Length ==> a[(k - 1) / 2] >= a[k] -> 'Warning: Triggers were added to this quantifier that may introduce matching loops'. heap2.dfy: with forall k {:trigger a[k]} :: ..., CheckHeap verifies at 10M. Caveat for the card: the explicit trigger does not remove the loop (a[(k-1)/2] matches a[k] again). It only acknowledges it, and Z3 copes here. A false lemma (s[0] >= s[\|s\|-1] from IsHeap) fails with a postcondition error, not out of resource. |
| Heap RootMax: empty body fails; recursion on the parent index (i - 1) / 2 terminates with decreases i | yes | heap.dfy: RootMaxEmpty {} -> 'a postcondition could not be proved'. lemma Up(s, i) decreases i { if i > 0 { Up(s, (i - 1) / 2); } } plus forall i \| 0 <= i < \|s\| ensures s[0] >= s[i] { Up(s, i); } -> verified. |
| Which quantifier shapes produce trigger warnings | yes | From the draft, not re-probed except the (k-1)/2 case: s[(k-1)/2] >= s[k] gives a matching-loop warning. s[k] == s[k/2] + k%2 and s[k] >= s[k-1] give no warning. forall x :: f(x+1) > 0 gives 'Could not find a trigger'. |
| Integer-range set comprehension warns | **no** | Draft probe: set u: nat \| u < n -> 'Warning: Could not find a trigger for this quantifier'. Specs therefore use g.Keys as the node set. |
| Worklist reachability with a set-valued lexicographic measure | yes | Re-probed (reach.dfy): decreases g.Keys - R, work with invariants work <= R <= g.Keys, src in R, forall u :: u in R - work ==> g[u] <= R, forall S :: src in S && Closed(g, S) ==> R <= S -> verified at 5M with no trigger warning on the forall S invariant. The dodge R := g.Keys fails the leastness postcondition. |
| Worklist reachability with a frozen cardinality measure decreases \|g.Keys - R\|, \|work\| | yes | reach2.dfy: lemma CardMono(A, B) requires A <= B ensures \|A\| <= \|B\| decreases \|B\| { if A != B { assert exists x :: x in B && x !in A; var x :\| x in B && x !in A; CardMono(A, B - {x}); } } and lemma CardLt(A, B) requires A < B ensures \|A\| < \|B\| (same pattern), plus ghost var R0 := R; at the body start and if nw != {} { CardLt(g.Keys - R, g.Keys - R0); } at the body end -> 5 verified at 5M. Without the CardLt line (reach3.dfy): 'decreases expression might not decrease'. Trap: 'var x :\| x in B - A' failed with 'cannot establish the existence of LHS values' until it was written x in B && x !in A. |
| Set cardinality of a (strict) subset is not automatic | yes | Draft probe: lemma Card(A, B) requires A < B ensures \|A\| < \|B\| {} -> postcondition error. The learner-proved CardMono/CardLt above fixes it. |
| hide * / reveal F, G statements (Dafny >= 4.6) | yes | Re-probed (hide.dfy): lemma L(x) ensures Dbl(Sq(x)) == 2 * x * x { hide *; } -> postcondition error. Adding 'reveal Sq, Dbl;' -> verifies. 'reveal Dbl;' alone -> postcondition error. Dodge: a helper lemma H(x) proved outside (where nothing is hidden) and called after hide * -> verifies. |
| Limited unfolding of recursive functions on symbolic arguments; {:fuel} | yes | Re-probed (fuel.dfy): Pow2(n + 4) == 16 * Pow2(n) with {:induction false} and an empty body -> postcondition error. Pow2(n + 2) == 4 * Pow2(n) with an empty body -> verifies, so the default unfolds 2 levels. The three-assert version verifies, and {:fuel Pow2, 5} with an empty body verifies with no warning. |
| {:isolate_assertions} attribute and --isolate-assertions | yes | fuel.dfy: lemma {:induction false} {:isolate_assertions} E4(n) ... -> accepted, verified, no warning. The CLI flag --isolate-assertions is also accepted (pbs3.dfy, 24 verified). |
| Lemma call as a statement prefix inside a function expression | yes | Re-probed (share.dfy): function Share(total: nat, n: nat): nat { Pow2Pos(n); total / Pow2(n) } -> verifies. Without the call: 'Error: possible division by zero'. Dodge: 'if Pow2(n) == 0 then 0 else total / Pow2(n)' also verifies, so the card needs BANNED: if, match. |
| BANNED can ban keywords | yes | tools/check.py banned_hits: a textual regex on the last name component with word boundaries, run after blank_spec_regions and strip_comments. So 'if', 'match' or 'lemma' are matchable outside spec regions. The guide is held to the same banned list (DESIGN 13). |
| Right-associate measure: a simple lexicographic measure works with one assert | yes | ra_simple2.dfy: decreases Size(e), LeftSize(e) with LeftSize(Add(l, _)) = Size(l), plus 'assert Size(Add(a, Add(b, c))) == Size(e);' before the rotation call (in RA and in RAok) -> 6 verified at 5M. Without the assert (ra_simple.dfy): 'decreases clause might not decrease' at the rotation in both RA and RAok. The draft's LW + Rot path also works (draft probe, 7 verified). |
| Calc with mixed relations for Pow2(n) >= n * n needs a variables-only nonlinear helper | yes | pbs.dfy / pbs2.dfy: IH-only, IH + 'assert 2*(n-1)*(n-1) >= n*n', and a calc with an inline 'assert k * k >= 4 * k' hint -> all 'Verification out of resource' at 5M. pbs3.dfy: the same calc with hint { Mul(k); }, where lemma Mul(k: nat) requires k >= 4 ensures k * k >= 4 * k {}, and a base lemma Pow2(4) == 16 { assert Pow2(2) == 4; } -> 5 verified at 5M. The inline base 'assert Pow2(4) == 16 by { assert Pow2(2) == 4; }' also works (pbs4.dfy). |
| Pascal's triangle: row sum and symmetry, stubs fail and solutions verify | yes | binom.dfy: C(n, k) recursive, S(n, m) = sum_{k<m} C(n, k). RowSum with an empty body fails. With CZero (k > n ==> C(n,k) == 0), SumPascal(n, m): S(n+1, m+1) == S(n, m) + S(n, m+1) by a calc, and RowSum by RowSum(n-1); SumPascal(n-1, n); CZero(n-1, n); one assert -> 9 verified at 5M. binom2.dfy: Sym(n, k) requires k <= n ensures C(n, k) == C(n, n - k) fails empty, and verifies with CDiag(n) (C(n,n) == 1) plus two IH calls and one unfolding assert -> 6 verified. |
| Nonlinear Fibonacci identity: the natural proof runs out of resources | yes | Re-probed (fib.dfy): FibAdd by induction on n with FibAdd(m, n-1), FibAdd(m, n-2) and three unfolding asserts -> 'Verification out of resource (FibAdd)' at 5M. The draft's Lin-helper path gives 41 verified and the full FastFib gives 46 (draft probe, not re-run). |
| {:disableNonlinearArithmetic} module attribute | **no** | Draft probe: accepted, but then even a * (c + 1) == a * c + a fails. Without the standard library it is unusable, so no problem relies on it. |
| Opaque abstraction function with multiset update and pointwise extensionality | yes | Re-probed (bag.dfy): opaque ghost function Abs(c) using Abs(c[..\|c\|-1])[(\|c\| - 1) as nat := c[\|c\| - 1]], AbsCount by reveal Abs() + induction, and InsertOk via forall y: nat ensures Abs(r)[y] == (Abs(c) + multiset{x})[y] { AbsCount(r, y); AbsCount(c, y); } then assert forall -> 6 verified at 5M. The empty-body InsertOk fails. |
| Multiset cancellation is not automatic; the difference form works | yes | Draft probe: 'assert multiset(a[1..]) == multiset(b[1..])' from equal heads and equal multisets fails, while 'multiset(a[1..]) == multiset(a) - multiset{a[0]}' succeeds. Not re-run. |
| Ackermann growth lemma chain | yes | Draft probe: Above, Step, MonoN (decreases b - a), Diag, StepM, MonoM, Mono -> 11 verified at 5M, and the empty-body Mono fails. Not re-run; the path is the standard one. |
| Sum invariant under permutation (front-recursive Sum) | yes | Draft probe: SumConcat, SumRemove, SumPerm via var j :\| t[j] == s[0] and the difference form -> 5 verified at 5M. Not re-run. |
| fresh is a reserved word | yes | Draft probe: var fresh := ... -> 'Error: invalid Ident'. The reachability frozen body uses nw. |

**Open questions for the topic pilot:**

- IDs and renumbering: the absorbed M14-M20, M28 and M32 move into dafny/medium/01_specs_lemmas_proof_engineering/. Does Dafny switch to Lean-style 3-digit dense IDs per topic, or keep M14 etc.? Do the 3 easy warm-ups go into flat dafny/easy/ as E46-E48?
- M28 (Result and :-) and M32 (function by method) are language features rather than proof engineering. Should they move to a 'language features / modules' topic (next to M29-M31) if one exists?
- heap_check_matching_loops uses the same parent-index trigger as H06. That is fine if H06 lands in an algorithms topic; confirm it is not absorbed here too.
- sum_under_permutation and sorted_permutations_are_equal share the 'multiset of a seq minus one element' milestone. Both are kept (one builds a library, the other proves spec uniqueness). Confirm, or replace one with a trigger-design hard problem if a good one turns up.
- pascal_row_sums (new hard) is combinatorics. If a later Dafny math/number-theory topic is planned, decide whether it lives there instead; its lesson here is 'generalize before you induct' plus calc.
- hide_and_reveal accepts 'reveal *;' and a helper lemma proved outside the hide as loopholes (BANNED cannot ban '*' without banning multiplication). Accept them, or ban 'lemma' and write the guide with methods only?
- BANNED is textual and also applies to the guide (DESIGN 13). lemma_call_in_expression bans if and match, and mccarthy_91 bans requires; confirm guide_sync tolerates guides written without those keywords.

<details><summary>Reviewer's changes to the draft</summary>

- right_associate_measure: hard -> medium (15-20 min), milestones removed. A re-probe found that decreases Size(e), LeftSize(e) plus one 'assert Size(Add(a, Add(b, c))) == Size(e);' line verifies everything in about 10 lines (6 verified at 5M), so it is not 45-90 min of work. The draft's left-weight measure stays as an alternative.
- worklist_reachability: reshaped. With the set-valued measure editable, the whole solution was four invariant lines and no lemma (medium work). The frozen loop now carries decreases |g.Keys - R|, |work|, so the learner must build a set-cardinality lemma library (CardMono, CardLt). Probed: 5 verified at 5M, and 'decreases expression might not decrease' without the CardLt call. Witness trap recorded; time 40-75 min kept.
- Added hard pascal_row_sums (generalize Pascal's rule to partial sums before inducting; symmetry C(n,k) == C(n,n-k)). This restores 7 hard and covers two gaps: generalizing a lemma, and a hard built on calc. Probed: stubs fail, solutions give 9 + 6 verified at 5M.
- pow2_beats_squares_calc: notes corrected and time raised to 15-20 min. The re-probe showed that the IH-only proof, an inline nonlinear assert, and a calc with an inline 'k * k >= 4 * k' hint all run out of resources at 5M. Only a variables-only helper lemma (Mul) as the calc hint verifies. The statement now names that helper, and the card must explain 'out of resource'.
- hide_and_reveal: reshaped from a method to a lemma with a frozen 'hide *;'. In the method version the learner could just reassign y := 2 * x * x. Loopholes found by probe (a helper lemma proved outside the hide; reveal *) are recorded and accepted; reveal Dbl alone fails, which gives the guide its experiments.
- lemma_call_in_expression: the probe found the dodge 'if Pow2(n) == 0 then 0 else ...', which verifies. Added BANNED: if, match, plus the guide constraint that follows from it.
- mccarthy_91: recorded that copying Closed's statement as the ensures also works (probed). Added BANNED: requires, to enforce the 'no requires' rule textually.
- heap_check_matching_loops: corrected the teaching claim. An explicit {:trigger a[k]} silences the warning but does not remove the potential matching loop, and the card/guide must say so. The probes (warning without the trigger, verification with it, RootMax failing empty and passing with the Up helper) were re-verified.
- unfolding_depth: recorded that Pow2(n + 2) is proved automatically (2 levels of unfolding), so the author must keep only the asserts that are necessary (guide_sync rule).
- opaque_bag: added |r| == |c| to every operation's spec and x < |c| to Remove's precondition, so the specs pin down the representation size. The core probe was re-verified.
- features_checked: re-ran 10+ claims (McCarthy, heap trigger, hide/reveal, fuel/unfolding depth, isolate_assertions, lemma call in an expression, worklist with both measures, opaque multiset pattern, FibAdd out of resource) and added new rows (BANNED is textual, the right-associate simple measure, Pow2 calc resource behaviour, Pascal, cardinality lemmas).
- Absorbed problems checked against their files: M14, M15, M16, M17, M18, M19, M20, M28, M32 are all present with correct IDs, titles and statements (M17's statement made explicit about the forall). Final count: 3 easy, 13 medium (9 absorbed + mccarthy_91, right_associate_measure, pow2_beats_squares_calc, heap_check_matching_loops), 7 hard.

</details>
