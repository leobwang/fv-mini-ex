# Verus 01 · Specs and proof engineering

Catalog section for `verus/medium|hard/01_specs_and_proof_engineering/` (warm-ups in `verus/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../verus.md`](../verus.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E078, E079, M008. E080 has no folder yet, see the last bullet.)

- **Shape.** Spec-level only. There is no state machine and no channel, crash or leakage model. Frozen objects are recursive `spec fn`s over `nat`/`int`/`Seq<int>`, written in exactly these forms (later problems reuse these names and bodies verbatim):
  - `pow(b, k)`: `if k == 0 { 1 } else { b * pow(b, (k - 1) as nat) }`
  - `pow2(n)`: `2 * pow2((n - 1) as nat)`
  - `count(s, x) -> nat`: peels `s.drop_last()`/`s.last()`, with `1nat`/`0nat` in the `if`
  - `ndigits(n, b)`
- **Naming.** Lemmas are `lemma_<fn>_<property>`: `lemma_count_push`, `lemma_pow2_add`, `lemma_pow2_mono`, `lemma_ndigits_bound`. A via fn is `<fn>_decreases`. A frozen consumer of a broadcast lemma is `client`. Problem files use private `spec fn`/`proof fn`, never `pub`.
- **File layout.**
  - Header line: `// EID | Title | time | constructs`, then `GOAL`, then `BANNED: rlimit` (always; add `compute compute_only` or `reveal_with_fuel` when evaluation is the shortcut), then the standard `GUIDE` block naming the R and W entries.
  - Imports: `use vstd::prelude::*;` plus `use vstd::calc_macro::calc;` when `calc!` is used. `calc` is not in the prelude. The catalog says `calc_macro::*`; the file uses `::calc`.
  - Everything sits inside `verus! { … } // verus!`. Solutions carry `// WHY:` comments. HINTS H1–H3 come after the `verus!` block, and H3 is a near-solution.
- **Split spec regions.**
  - Learner-written ensures: freeze only the signature line (`broadcast proof fn lemma_count_push(s, y, x)` then `// END SPEC`). The stub's ensures is a trivially true placeholder that keeps the `#[trigger]`, tagged `// TODO: replace with the real statement`, so the stub gives TODO and not FAIL.
  - Via fns: freeze `#[via_fn] proof fn f(params)` with the body as the hole.
  - A recursive lemma's `decreases n,` goes after `// END SPEC`, so the learner writes it.
- **SKELETON.**
  - Format: `/* SKELETON · <fn>` placed directly above the fn's spec region. Numbered steps, each ending with its right-aligned entry tag (`R2`, `W1`).
  - Then a `Checkpoints.` paragraph quoting the exact Verus kind and the clause it points to: "postcondition not satisfied" on X, "could not prove termination" on the call, "requires not satisfied" on the nonlinear_arith `requires`, "trigger does not cover variable y". Measure every checkpoint on the pin.
  - When a step uses `by (nonlinear_arith)`, give the exact assert form and list its `requires`. The M008 learner could not tell whether step 5 should state `pow(b, d+1)` or `b * pow(b, d)`. Both verify, but say which one.
- **Guide placeholders.** The guide uses its own objects, never the exercise's, as `pub open spec fn` / `pub broadcast proof fn`:
  - `count` → `total(s)`, the sum, also peeling from the right
  - `pow2` and its lemmas → `trip(n) = 3n` as a recursion, with `lemma_trip_adds` and `lemma_trip_mono`
  - `ndigits`/`pow` → `rounds(n, k)` (`when k >= 1 via rounds_dec`) and `rise(a, k)`, the rising product
  
  Entries are `r<k>_…`/`w1_…` with `// ◀ Rk` steps and `// ? ` probes. `Assumed:` cites earlier IDs (E031, E068, E052, M006, M007).
- **Measured facts.**
  - **nonlinear_arith:** it sees only its own `requires`. A bare `by (nonlinear_arith)` fails even when the function already requires the fact. Listing a superfluous fact is harmless, but list only what the step uses (M008's last step does not need `b >= 2`).
  - **Via fns:** a via fn takes no requires, ensures or decreases ("cannot have requires clauses"). It knows the `when` condition but not the call's branch condition, so wrap the assert in `if n >= b {…}`; the implication form also works. One via fn serves one function ("same proof function used for two different decreases_by"). A lemma that follows the function needs its own `decreases n` and must assert `m < n` before its recursive call.
  - **Unfolding a product-shaped spec fn at 1:** `assert(pow(b,0)==1); assert(pow(b,1)==b*1);`. The form `pow(b,1)==b` gives "assertion failed". `pow(b, d+1) == b*pow(b,d)` unfolds by itself at fuel 1.
  - **Broadcast lemmas:**
    - The trigger must cover every parameter; in E078 that is `count(s.push(y), x)`.
    - The lemma fires in a chain down the pushes.
    - Both cases (`y == x` and `y != x`) must go in one equation.
    - With no `#[trigger]` Verus only warns.
    - `assert(s.push(y).drop_last() =~= s)` works; `==` also works.
  - **calc!:**
    - The top relation must be the weakest; `(>=)` in a `(<=)` chain is a compile error.
    - Blocks are isolated from each other.
    - A failing step shows as "assertion failed" on the `calc!`, with the step printed using `clip(nat, …)`.
    - The checker cannot force `calc!`: bare lemma calls also pass.
  - **Casts:** `(x - 1) as nat` prints as `clip(nat, …)` in `--expand-errors`.
- **Tooling.** `tools/check-file` rejects scratch copies with "not a problem file". Testing a checkpoint means editing problem.rs in place and restoring it. The M008 learner solved it with no hints in 7 runs (target 15-20 min).
- **Catalog drift to fix before the batches:**
  - **M008 entry:** the built lemma has `requires n >= 1` and two plain bounds. It does not have the catalog's `ndigits >= 1` / implication form, and it does not need `lemma_fundamental_div_mod`.
  - **E079 entry:** the built goal is `pow2(n)*pow2(n) <= pow2(2*n + k)`, not `2n + 1`.
  - **E080:** no folder exists. As specified it overlaps the tour's E070_memoized_evaluation (memoize + compute_only on fib(80)). Either drop it or give it a different lesson.


**Scope:** Proof engineering in Verus: controlling what the SMT solver sees and how it gets there. That covers fuel and evaluation (reveal_with_fuel, compute_only, memoize), opaque and closed specs, broadcast lemmas and groups with chosen triggers, ∀∃ witnesses and spec_fn witnesses, induction shapes (Seq, mutual, lexicographic, structural over mutually recursive types), termination proofs (`decreases .. when .. via`), loop-annotation features (loop/break, loop_isolation), staying under the rlimit, and proof by reflection. Domain algorithms belong to their own topics: Vec/slice sorting and searching is 03, machine arithmetic is 02, View/type invariants are 04, Box data structures with exec code are 06. When this topic uses a sort, a modular identity or a tree, it is only the vehicle for a proof-engineering lesson. It stays spec-level, with no exec algorithm in focus. The one exception is opaque_sorted's check loop, which is there to teach reveal placement.

**Libraries and features:** vstd::prelude (Seq, Seq::filter, Seq::reverse, Seq::to_multiset, Seq::map_values, spec_fn, choose, broadcast groups); vstd::seq_lib (group_to_multiset_ensures, Seq::lemma_filter_push, Seq::lemma_reverse_to_multiset); vstd::calc_macro (calc!); vstd::arithmetic::div_mod (lemma_fundamental_div_mod, lemma_mod_multiples_vanish). Verifier attributes and statements: #[verifier::opaque], reveal, hide, reveal_with_fuel, #[verifier::memoize], by (compute_only), #[via_fn], #[verifier::loop_isolation(false)], #[verifier::spinoff_prover] (cheatsheet mention only), #[verifier::rlimit] (banned), #[verifier::nonlinear] (banned where relevant). CLI diagnostics: --triggers / --triggers-mode verbose, --profile, --expand-errors.

**Modeling rules** (every problem in this topic states these):

- Spec-only domain: every frozen object is a spec fn, proof fn or exec fn over int/nat/Seq<int>/Seq<nat>/u64/i64, or a user datatype. No floats anywhere. Constants are integer literals frozen in the spec (fuel 178, range 1..=1000, base b >= 2).
- Recursive Seq specs peel from the right (`s.drop_last()` / `s.last()`), as in the tour (E34) and the absorbed M31/M32. A new problem that peels from the left says so in its GOAL.
- Fuel is 1 by default. A problem whose lesson is a manual technique names the shortcut it bans on its BANNED line. BANNED matching uses word boundaries, so `compute` does NOT match `compute_only`: a problem that bans evaluation must list both `compute` and `compute_only` (as E09 does).
- Every problem in this topic puts `rlimit` on its BANNED line. `#[verifier::rlimit(N)]` on a function overrides the command-line `--rlimit` (re-probed: rlimit(20) passes under --rlimit 0.01), and check.py's forbidden list does not include it. Budget problems also ban `nonlinear` (the `#[verifier::nonlinear]` attribute). The `nonlinear_arith` prover stays allowed, because the word-boundary match does not hit it.
- Solutions pass at --rlimit 5. Any checkpoint or guide row that says `Resource limit (rlimit) exceeded` is measured on the pin, never guessed.
- Two kinds of compute failure abort Verus with no `verification results` line. The first is concrete evaluation that is too slow or too deep: `assert_by_compute timed out` (fib(40) without memoize, ~3 s) or `exceeded maximum recursion depth`. check.py reports these as FAIL, not TODO. The second is worse: `by (compute_only)` / `by (compute)` on a QUANTIFIED goal over a deep recursion (`forall n in 1..=3, reaches_one(n, 178)`) does not enumerate the range. It unrolls symbolically and ran past 90 s without finishing (killed), against check.py's 1800 s timeout. Stubs, guides, probes and checkpoints must never contain either kind, and cards warn about both.
- Library-design problems (broadcast groups) may freeze a client lemma together with its body (`{ broadcast use group_x; }`). The learner's freedom then lies in the lemma library. Lemma parameter lists and group membership may be frozen by splitting spec regions, so that only `ensures` (with its triggers) and the bodies are learner-written.
- When the lesson is adding an attribute to a frozen spec fn (memoize), split the spec region around the attribute line (DESIGN §5 split-region rule).
- If a learner must prove a quantified spec from an `exists`, the spec wraps the `exists` in a named predicate (e.g. `has_ge(x, b)`) and puts the outer trigger on it. A raw `forall i. exists j. a[i] <= b[j]` leaves the trigger term under a binder, and even correct proofs fail (probed).

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E077 | Fuel | easy | 2-3 min | M19 |
| E078 | Your first broadcast lemma | easy | 2-3 min |  |
| E079 | A calc chain | easy | 2-3 min |  |
| E080 | Memoize to compute | easy | 2-3 min |  |
| M001 | Opaque sortedness | medium | 10-15 min | M17 |
| M002 | Closed spec behind a module | medium | 5-10 min | M18 |
| M003 | Pointwise lemma over a Seq | medium | 10-15 min | M23 |
| M004 | Sum distributes over concat | medium | 10 min | M31 |
| M005 | Reverse is an involution | medium | 15-20 min | M32 |
| M006 | Even/odd mutual recursion | medium | 10-15 min | M37 |
| M007 | Ackermann grows | medium | 10-15 min | M25 |
| M008 | Digits: termination by a lemma | medium | 15-20 min |  |
| M009 | First zero with loop/break | medium | 5-10 min | M20 |
| M010 | Loop isolation | medium | 5-10 min | M21 |
| M011 | Cover relations: witnesses for ∀∃ | medium | 10-15 min |  |
| M012 | Counting three ways | medium | 10-15 min |  |
| M013 | Modular product under the rlimit | medium | 10-15 min |  |
| M285 | Quorum intersection | medium | 10-15 min |  |
| H001 | Ackermann monotonicity | hard | 1-2 h |  |
| H002 | Mirror a rose tree | hard | 45-90 min |  |
| H003 | Subsequence is a partial order | hard | 45-90 min |  |
| H004 | Sum is permutation-invariant | hard | 45-75 min |  |
| H005 | A broadcast lemma library behind a closed count | hard | 45-90 min |  |
| H006 | Bubble sort as a terminating spec | hard | 1-2 h |  |
| H007 | Collatz below 1000 by reflection | hard | 30-60 min |  |

#### E077 · Fuel

`fuel` · easy · 2-3 min, was M19

- **Spec:** Spec fns pow2 and fib (fuel 1) are frozen. Prove pow2(n + 3) == 8 * pow2(n), fib(n + 4) == 3 * fib(n + 1) + 2 * fib(n), and pow2(12) == 4096, using reveal_with_fuel.
- **Constructs:** reveal_with_fuel
- **Notes:** Demoted from medium: one construct, and every solution body is a single statement (BUILD_SPEC §12 item 6, solution size). The content is unchanged. It differs from E09 (asserts by hand, reveal_with_fuel banned). BANNED: compute, compute_only, rlimit. The existing card's `BANNED: compute` does not catch `by (compute_only)` (word-boundary match), so compute_only must be added. The guide can show the fuel-cost probe (reveal_with_fuel(fib, 41) for fib(40) exceeds rlimit 10, measured), which motivates the memoize warm-up. As an easy it moves to the flat easy/ folder with a new tour ID.

#### E078 · Your first broadcast lemma

`first_broadcast_lemma` · easy · 2-3 min

- **Spec:** Spec fn count(s: Seq<int>, x: int) -> nat (drop_last recursion) is frozen. So is a client, body included: `proof fn client(s: Seq<int>) ensures count(s.push(1).push(2).push(1), 1) == count(s, 1) + 2 { broadcast use lemma_count_push; }`. A split region freezes the signature line `broadcast proof fn lemma_count_push(s: Seq<int>, y: int, x: int)`. The learner writes its ensures (with a #[trigger]) and its body so that the client verifies.
- **Constructs:** broadcast proof fn, #[trigger] in ensures, broadcast use of a single own lemma
- **Notes:** Re-probed (r6): `broadcast use` of a single lemma (no group) works. With the stub placeholder ensures `#[trigger] count(s.push(y), x) == count(s.push(y), x)` (trivially true), the client fails and the lemma verifies, so the stub gives TODO. The body needs `assert(s.push(y).drop_last() =~= s);`. Without a trigger Verus only warns (probed), so the card says to write it explicitly. Trap: triggering on `count(s, x)` instead of `count(s.push(y), x)` never fires on the client's terms. BANNED: rlimit. It differs from E31 (broadcast use of a vstd group) and E27 (triggers on a forall): here the learner writes the broadcast lemma.

#### E079 · A calc chain

`calc_chain` · easy · 2-3 min

- **Spec:** pow2 and two proved lemmas are frozen with their bodies: lemma_pow2_add (pow2(a + b) == pow2(a) * pow2(b)) and lemma_pow2_mono (a <= b ==> pow2(a) <= pow2(b)). Prove pow2(n) * pow2(n) <= pow2(2 * n + 1) as a calc! chain that mixes (==) and (<=) steps, with each step justified by a lemma call in its block.
- **Constructs:** calc! (vstd::calc_macro), mixed relations, step justification blocks
- **Notes:** Needs `use vstd::calc_macro::*;`: calc is not in the prelude (probed: `cannot find macro calc`). An empty body fails (probed). Two bare lemma calls would also pass, and that cannot be banned. calc is taught as the readable, step-checked form, and the guide's experiments show which calc step fails when its lemma call is removed (kind `calc step`). BANNED: rlimit. The frozen lemma_pow2_add body needs a nonlinear_arith step, so measure it at rlimit 5.

#### E080 · Memoize to compute

`memoize_to_compute` · easy · 2-3 min

- **Spec:** The naive recursive spec fn fib is frozen. The spec region is split so the learner may add one attribute line directly above `spec fn fib`. Prove fib(40) == 102334155.
- **Constructs:** #[verifier::memoize], by (compute_only)
- **Notes:** Measured: reveal_with_fuel(fib, 41) exceeds rlimit 10. compute_only without memoize gives `assert_by_compute timed out` after ~3 s (re-probed), a hard abort with no results line: FAIL, not TODO. So that probe must not appear uncommented in the guide; the card describes it in words. memoize + compute_only verifies in ~0.3 s. It differs from E35 (by (compute) on a cheap expression): the new idea is memoization. BANNED: reveal_with_fuel, rlimit. A manual chain of 40 asserts is possible but pointless; the card says so.

#### M001 · Opaque sortedness

`opaque_sorted` · medium · 10-15 min, was M17

- **Spec:** `#[verifier::opaque] spec fn sorted(s: Seq<i64>)` (pairwise) is frozen. Keep the three existing contracts (min_of_sorted, lemma_sorted_subrange, push_sorted). Add `fn check_sorted(v: &Vec<i64>) -> (b: bool) ensures b == sorted(v@)`. Its loop invariant uses `sorted(v@.subrange(0, i as int))`, and its steps reveal sorted only inside scoped `assert(..) by { reveal(sorted); }` blocks.
- **Constructs:** #[verifier::opaque], reveal in proof blocks, assert(..) by { reveal(..) }, loop invariant over an opaque predicate
- **Notes:** Reshaped: each of the original bodies is at most 2 statements, so it fails the solution-size check. check_sorted is the medium part. Maintenance: after reveal, sorted(sub(0,i)) && v[i-1] <= v[i] ==> sorted(sub(0,i+1)). On a false return, reveal shows that the adjacent violation contradicts sorted. Reviewer probe r7: a sorted-concat lemma is NOT a valid alternative, because `reveal(sorted);` alone proves it. Overlap with M06 (moves to 03: pairwise sortedness from adjacent checks): the SKELETON gives the invariant's shape, so the learner's work is where to put reveal and why the invariant over an opaque predicate needs no reveal to be carried. BANNED: rlimit.

#### M002 · Closed spec behind a module

`closed_module` · medium · 5-10 min, was M18

- **Spec:** Module parity exports a closed predicate even(n: int) and the lemmas lemma_even_zero, lemma_even_add2 and lemma_even_add (all frozen). Outside the module, prove lemma_even_double(k: nat): even(2 * k) by induction, and lemma_even_combo(a, b): even(2a + 4b), using only the exported lemmas.
- **Constructs:** mod, pub closed spec fn, exported lemmas, induction with own decreases, as int
- **Notes:** Unchanged. reveal(even) outside the module is rejected (probed message: 'marked closed'), and the cheatsheet should quote it. The empty-body test passes (both stubs fail). The solution is small (~6 lines), but the abstraction barrier is the lesson, so it stays medium at 5-10 min. BANNED: rlimit.

#### M003 · Pointwise lemma over a Seq

`pointwise_lemma` · medium · 10-15 min, was M23

- **Spec:** pow2 and lemma_pow2_mono are frozen. Keep lemma_pow2_sorted (sorted(s) ==> pow2 is monotone over all index pairs). Add two learner-proved lemmas. `lemma_pow2_strict(a: nat, b: nat) requires a < b ensures pow2(a) < pow2(b)`. `lemma_map_strict(s: Seq<nat>) requires strictly_sorted(s) ensures strictly_sorted(s.map_values(|x: nat| pow2(x)))`, where strictly_sorted is pairwise (`forall i < j ==> s[i] < s[j]`).
- **Constructs:** assert forall .. implies .. by, per-element lemma call, induction for the strict lemma, map_values indexing
- **Notes:** Reshaped: the original solution is one assert-forall statement, which fails the solution-size check. Probed (draft p30): the empty-bodied lemma_map_strict fails. assert forall over t = s.map_values(..), with lemma_pow2_strict(s[i], s[j]) inside, verifies. lemma_pow2_strict needs pow2 > 0, a small helper. BANNED: rlimit.

#### M004 · Sum distributes over concat

`sum_concat` · medium · 10 min, was M31

- **Spec:** Spec fn sum(s: Seq<int>) peels from the right. Prove sum(a + b) == sum(a) + sum(b).
- **Constructs:** induction on Seq (decreases b.len()), =~= inside function arguments
- **Notes:** Unchanged. It is reused as a milestone in sum_permutation_invariant. Its lesson is choosing the right operand to induct on (b, because sum peels from the right). BANNED: rlimit.

#### M005 · Reverse is an involution

`reverse_involution` · medium · 15-20 min, was M32

- **Spec:** Spec fn rev(s: Seq<int>) puts the last element first. Prove rev(rev(s)) == s.
- **Constructs:** recursive Seq spec, learner-invented helper lemma (rev(seq![x] + t) == rev(t).push(x)), induction, =~=
- **Notes:** Unchanged. The lesson is inventing the generalising helper lemma. BANNED: rlimit.

#### M006 · Even/odd mutual recursion

`even_odd_mutual` · medium · 10-15 min, was M37

- **Spec:** Mutually recursive is_even/is_odd (nat, n-1 recursion) are frozen. Prove lemma_even_xor_odd(n): is_even(n) != is_odd(n). Prove lemma_parity_add(a, b), which ensures both is_even(a + b) == (is_even(a) == is_even(b)) and is_odd(a + b) == (is_even(a) != is_even(b)). Implement fn check_even(n: u64) -> (b: bool) ensures b == is_even(n as nat) without `%`. The reference uses a toggling loop with invariant `flag == is_even(i as nat)`.
- **Constructs:** mutually recursive spec fns, simultaneous induction (both facts in one lemma), loop invariant over a recursive predicate, BANNED operator
- **Notes:** Reshaped: the original's lemma body is one `if` and check_even is two statements. The old % link (lemma_parity) is removed from the spec, so the learner cannot route through % reasoning. BANNED: %, rlimit (`%` is a non-word name, so banned_hits matches it anywhere outside spec regions and comments; confirmed by reading check.py). A learner may instead go through `/` (n == 2 * (n / 2) linked to is_even by their own induction). That is equally valid and not banned. Probed (draft p29): an empty lemma_parity_add fails. lemma_even_xor_odd (one-line induction), then induction on b using lemma_even_xor_odd(b - 1), verifies at rlimit 5.

#### M007 · Ackermann grows

`ackermann_grows` · medium · 10-15 min, was M25

- **Spec:** Ackermann ack(m, n) on nat is frozen with `decreases m, n`. Prove ack(m, n) > n, and the closed form ack(1, n) == n + 2.
- **Constructs:** lexicographic decreases in proof fns, nested induction, unfolding with asserts
- **Notes:** Unchanged. The hard problem ackermann_monotone builds on it. BANNED: rlimit.

#### M008 · Digits: termination by a lemma

`termination_via_lemma` · medium · 15-20 min

- **Spec:** Frozen: `spec fn ndigits(n: nat, b: nat) -> nat decreases n when b >= 2 via ndigits_decreases { if n < b { 1 } else { 1 + ndigits(n / b, b) } }`, the signature of `#[via_fn] proof fn ndigits_decreases(n: nat, b: nat)` (its body is the hole), and a recursive spec fn pow(b, k). Prove the via lemma. Then prove lemma_ndigits_bound(n, b), which for b >= 2 ensures ndigits(n, b) >= 1, n < pow(b, ndigits(n, b)), and (ndigits(n, b) >= 2 ==> pow(b, ndigits(n, b) - 1) <= n).
- **Constructs:** decreases .. when .. via, #[via_fn], nonlinear_arith or vstd div_mod lemmas, induction following a via-terminated function
- **Notes:** Re-probed (p13): with the via fn, `n / b < n` by nonlinear_arith (requires n >= b, b >= 2) verifies. Without via the result is `could not prove termination`, a verification error, so the stub is TODO. The card explains `when`: for b < 2 the value of ndigits is unspecified. The bound lemma needs lemma_fundamental_div_mod(n, b) plus one nonlinear step (n < b * (n / b + 1) <= b * pow(b, d - 1)). It differs from M34 (digit sum, moves to 02), which terminates by plain `decreases n` with literal 10. BANNED: rlimit.

#### M009 · First zero with loop/break

`loop_break` · medium · 5-10 min, was M20

- **Spec:** v is known to contain a 0. Return the index of its first zero, using `loop` + `break` (while and for are banned). Ensures: r < v.len(), v[r] == 0, and no zero before r.
- **Constructs:** loop, break, invariant_except_break, invariant, loop ensures, decreases
- **Notes:** Unchanged. BANNED: while, for, rlimit.

#### M010 · Loop isolation

`loop_isolation` · medium · 5-10 min, was M21

- **Spec:** axpy: r[i] == a * x[i] + y[i] with bounds a <= 1000, x[i] <= 1000, y[i] <= 1_000_000. Turn off loop isolation so the invariant talks only about r.
- **Constructs:** #[verifier::loop_isolation(false)], nonlinear overflow bound with by (nonlinear_arith) requires
- **Notes:** Unchanged. Borderline on solution size: the loop body is short, but the loop, the invariant and the nonlinear bound together are more than two statements. BANNED: rlimit.

#### M011 · Cover relations: witnesses for ∀∃

`cover_witnesses` · medium · 10-15 min

- **Spec:** Frozen: `spec fn has_ge(x: int, b: Seq<int>) -> bool { exists|j: int| 0 <= j < b.len() && x <= #[trigger] b[j] }` and `spec fn covers(a: Seq<int>, b: Seq<int>) -> bool { forall|i: int| 0 <= i < a.len() ==> #[trigger] has_ge(a[i], b) }`. Prove transitivity (covers(a, b) && covers(b, c) ==> covers(a, c)) and that covers(a, b) ==> covers(a + c, b + c).
- **Constructs:** choose for witnesses, assert forall with a trigger on the wrapped predicate, explicit witness index (i - a.len() + b.len()), getting ground trigger terms
- **Notes:** Re-probed (p38): both solutions verify, and both empty bodies fail. Modeling choice: the exists is wrapped in has_ge on purpose. With the raw nested form `forall i. exists j. a[i] <= b[j]`, a correct-looking proof still fails (p37), because the outer trigger term sits under the inner binder. Put that in the cheatsheet Traps as a spec-design lesson. Each choose needs `assert(has_ge(a[i], b));` first, to fire the hypothesis. It differs from E28 (one choose) and M03/M44 (exec witnesses): this is nested ∀∃ proof plumbing. BANNED: rlimit.

#### M012 · Counting three ways

`counting_three_ways` · medium · 10-15 min

- **Spec:** A recursive count(s: Seq<int>, x: int) -> nat (drop_last recursion) is frozen. Prove count(s, x) == s.filter(|y: int| y == x).len() and count(s, x) == s.to_multiset().count(x). Then prove the corollary count(s.reverse(), x) == count(s, x) by transporting through the multiset view.
- **Constructs:** vstd::seq_lib (group_to_multiset_ensures, Seq::lemma_filter_push, Seq::lemma_reverse_to_multiset), reveal(Seq::filter), induction with =~=, transport of a fact across equivalent definitions
- **Notes:** Probed (draft p31, p44): the solution is ~12 lines and verifies at rlimit 5, while the empty body fails. Traps: vstd lemmas are methods (`s.lemma_filter_push(x, p)`, `s.lemma_reverse_to_multiset()`); the free-function form does not resolve. The base case needs reveal(Seq::filter). The spec and the lemma call must write the same closure `|y: int| y == x`. The builder should run the empty-body test against vstd's filter lemmas (lemma_filter_len, lemma_filter_eq_filter_alt) and ban any that closes a part. BANNED: rlimit. Boundary with M04 (exec count loop) and M38 (exec filter), both moving to 03: this one is a spec-level lemma library.

#### M013 · Modular product under the rlimit

`nonlinear_under_budget` · medium · 10-15 min

- **Spec:** Prove lemma_mod_mul(a, b, m: int): with m > 0 and a, b >= 0, (a * b) % m == ((a % m) * (b % m)) % m. Then prove lemma_mod_mul3(a, b, c, m): with m > 0 and a, b, c >= 0, (a * b * c) % m == (((a * b) % m) * c) % m, by reusing the first lemma.
- **Constructs:** lemma_fundamental_div_mod, lemma_mod_multiples_vanish, small `by (nonlinear_arith) requires ..` steps, reading `Resource limit (rlimit) exceeded`
- **Notes:** The topic's proof-performance problem. Re-measured: one `by (nonlinear_arith)` on the whole goal exceeds rlimit 10, and draft p41 shows #[verifier::nonlinear] on the fn also exceeds it. The decomposition (two fundamental_div_mod calls, one nonlinear step `a*b == m*k + ra*rb`, then mod_multiples_vanish) verifies at rlimit 5. Reviewer probe r5: vstd broadcast groups (group_mod_properties, group_mul_properties, group_div_basics, group_mod_basics) do not close the goal, but lemma_mul_mod_noop_general alone does. lemma_mod_mul3 needs lemma_mod_mul twice plus mod idempotence (x % m) % m == x % m. BANNED: lemma_mul_mod_noop, lemma_mul_mod_noop_general, lemma_mul_mod_noop_left, lemma_mul_mod_noop_right, lemma_mod_mul_equivalent, nonlinear, rlimit. Boundary with topic 02: there the identity may be taken from vstd; here the lesson is splitting a goal that blows the budget.

#### M285 · Quorum intersection

`quorum_intersection` · medium · 10-15 min

- **Spec:** [R42] Frozen: `spec fn nodes(n: nat) -> Set<nat> { Set::range(0, n) }` (the ids 0 .. n - 1) and `spec fn is_majority(n: nat, q: Set<nat>) -> bool { q.subset_of(nodes(n)) && 2 * q.len() > n }`. Three proof fns, each in its own spec region with a hole as body. (1) `lemma_len_union_intersect(a: Set<nat>, b: Set<nat>) ensures a.union(b).len() + a.intersect(b).len() == a.len() + b.len()` (the `decreases` goes after `// END SPEC`, so the learner writes it). (2) `quorums_intersect(n: nat, q1: Set<nat>, q2: Set<nat>) requires q1.subset_of(nodes(n)), q2.subset_of(nodes(n)), q1.len() + q2.len() > n ensures exists|x: nat| q1.contains(x) && q2.contains(x)`. (3) `majorities_intersect(n, q1, q2) requires is_majority(n, q1), is_majority(n, q2)`, with the same ensures. n is arbitrary. The learner writes no definition, so there is nothing to trivialize.
- **Constructs:** induction on a Set (`decreases b.len()`, `b.choose()`, `b.remove(x)`), =~= on sets, set cardinality, vstd::set_lib::lemma_len_subset, naming the witness of an exists
- **Notes:** Probed: the solution verifies at rlimit 5 (3 verified). With the other two bodies filled in, each empty body fails on its own. Solution path: (1) case b.len() == 0, else recurse on (a, b.remove(x)), then three =~= facts, with a split on a.contains(x) (without the split it fails, probed); (2) lemma (1), lemma_len_subset on q1.union(q2) and nodes(n), then the witness; (3) one call of (2). Measured trap: with `let x = q1.intersect(q2).choose();`, `assert(q1.contains(x) && q2.contains(x))` gives "assertion failed"; first assert that the intersection contains its choose(). The size of nodes(n) needs no lemma: `nodes(n).len() == n` verifies with an empty body. BANNED: rlimit, lemma_set_intersect_union_lens, lemma_set_difference_len, lemma_set_disjoint_lens, group_set_properties, lemma_iset_intersect_union_lens, lemma_iset_difference_len, lemma_iset_disjoint_lens, group_iset_properties. Without the ban, (1) needs no induction. Probed routes that verify: a call of lemma_set_intersect_union_lens; `broadcast use` of group_set_properties; two calls of lemma_set_disjoint_lens plus two =~= facts; and the vstd::iset_lib twins of the first and the third on `a.to_iset()`, `b.to_iset()`, so the lemma_iset_ names must be banned too. group_set_lib_default does not close it. lemma_len_subset stays allowed: E059 taught it. New against E059 (one call of that lemma): the first induction over a Set by removing a chosen element, and a pigeonhole argument that ends in a witness. The GOAL says that n = 3 with majorities is what the Paxos model in topic 08 uses. Lean's sibling also proves tightness and Dafny's defines the node set recursively; neither is part of the shared spec.

#### H001 · Ackermann monotonicity

`ackermann_monotone` · hard · 1-2 h

- **Spec:** ack (as in ackermann_grows) and pow2 are frozen. Prove five facts. (1) n1 < n2 ==> ack(m, n1) < ack(m, n2). (2) ack(m, n + 1) <= ack(m + 1, n). (3) ack(m, n) < ack(m + 1, n). (4) ack(2, n) == 2 * n + 3. (5) ack(3, n) + 3 == pow2(n + 3).
- **Constructs:** lexicographic decreases, nested induction using earlier lemmas inside later ones, lemma dependency ordering, unfolding nested calls with asserts
- **Milestones:**
  1. lemma_ack_gt(m, n): ack(m, n) > n
  2. lemma_ack_succ(m, n): ack(m, n) < ack(m, n + 1)
  3. lemma_ack_one(n): ack(1, n) == n + 2 and lemma_ack_two(n): ack(2, n) == 2 * n + 3
  4. lemma_ack_diag(m, n): ack(m, n + 1) <= ack(m + 1, n)
- **Notes:** Solution path: gt (as M25), then succ (m == 0 directly; for m > 0, gt at (m-1, ack(m, n))), then mono_n by induction on n2 - n1. Next diag by induction on n: n = 0 is equality by definition; the step is ack(m+1, n+1) = ack(m, ack(m+1, n)) >= ack(m, n+2), from the IH, gt and mono_n. Then mono_m from diag + succ, then the closed forms by induction on n, each from the previous level. Milestones repeat M25's facts on purpose so the hard problem stands alone. The new lessons over M25 are ordering a 6-lemma dependency chain and using one lemma at a nested argument. BANNED: compute, compute_only, rlimit.

#### H002 · Mirror a rose tree

`rose_tree_mirror` · hard · 45-90 min

- **Spec:** Mutually recursive datatypes `enum Tree { Node(int, Box<Forest>) }` and `enum Forest { Nil, Cons(Box<Tree>, Box<Forest>) }` are frozen. So are size_t/size_f, the forest append app(a, b) (recursing on a), and mirror_t/mirror_f, where mirror_f(Cons(t, rest)) == app(mirror_f(rest), Cons(mirror_t(t), Nil)). Prove four facts: size_t(mirror_t(t)) == size_t(t), size_f(mirror_f(f)) == size_f(f), mirror_t(mirror_t(t)) == t, and mirror_f(mirror_f(f)) == f.
- **Constructs:** mutually recursive enums with Box, mutually recursive spec fns with structural decreases, mutually recursive proof fns, generalising lemmas about app, explicit unfolding asserts on constructor terms
- **Milestones:**
  1. lemma_app_nil(a): app(a, Forest::Nil) == a
  2. lemma_app_assoc(a, b, c): app(app(a, b), c) == app(a, app(b, c))
  3. lemma_size_app(a, b): size_f(app(a, b)) == size_f(a) + size_f(b)
  4. lemma_mirror_app(a, b): mirror_f(app(a, b)) == app(mirror_f(b), mirror_f(a))
- **Notes:** Reviewer probe r8: the full solution (app_nil, app_assoc, size_app, mirror_app, mutual size lemmas, and the mutual involution pair) verifies at --rlimit 5 in ~60 lines. The empty-body involution fails. Traps: each size_f/app/mirror_f term unfolds once. The singleton forest needs `assert(size_f(Forest::Nil) == 0);`. The involution's Cons case needs app(Nil, one) == one, app(Nil, rest) == rest and app(one, rest) == Cons(.., app(Nil, rest)) stated explicitly. Solution path: the four app lemmas by structural induction on the first forest, then the size pair, then the involution pair, whose Cons case uses mirror_app, the IH on both children and the unfolding asserts. Distinct from M37 (mutual recursion over nat) and from topic 06 (exec Box structures): this is mutual structural induction over datatypes. BANNED: rlimit.

#### H003 · Subsequence is a partial order

`subsequence_order` · hard · 45-90 min

- **Spec:** Frozen: `embeds(a, b, f: spec_fn(int) -> int)` says that on [0, a.len()) f is strictly increasing, has values in [0, b.len()), and satisfies a[i] == b[f(i)] (triggers on f(i)). `is_subseq(a, b) = exists|f| embeds(a, b, f)`. Prove five facts: reflexivity; transitivity; is_subseq(s.remove(k), s) for 0 <= k < s.len(); is_subseq(a, b) ==> a.len() <= b.len(); and antisymmetry, is_subseq(a, b) && is_subseq(b, a) ==> a == b.
- **Constructs:** exists over spec_fn witnesses, choose of a function, closure witnesses (composition, `if i < k { i } else { i + 1 }`), triggers on f(i), induction over a witness function
- **Milestones:**
  1. lemma_incr_ge(f, n, m): f strictly increasing [0,n) -> [0,m) ==> forall i < n, f(i) >= i
  2. lemma_incr_le(f, n, m): same hypotheses ==> forall i < n, f(i) <= i + (m - n)
  3. lemma_incr_len(f, n, m): same hypotheses ==> n <= m
  4. lemma_incr_id(f, n): strictly increasing [0,n) -> [0,n) ==> forall i < n, f(i) == i
- **Notes:** Re-probed (p15): reflexivity with `|i: int| i` and transitivity with `|i: int| g(f(i))` verify at rlimit 5 (about 15 lines together). The hard part is the two counting lemmas (upward induction for f(i) >= i, downward induction for the upper bound) and antisymmetry: equal lengths force f = id, then a =~= b. Solution path: refl, trans, remove (closure witness), then incr_ge, incr_le, len, id, antisymmetry. BANNED: rlimit.

#### H004 · Sum is permutation-invariant

`sum_permutation_invariant` · hard · 45-75 min

- **Spec:** A frozen sum(s: Seq<int>) (drop_last recursion). Prove lemma_sum_perm(s, t): s.to_multiset() == t.to_multiset() ==> sum(s) == sum(t). Prove the corollary sum(s.reverse()) == sum(s).
- **Constructs:** vstd::seq_lib group_to_multiset_ensures, Seq::remove, choose of an index from contains, induction with a decreasing measure on one sequence, subrange decomposition with =~=, a small lemma library
- **Milestones:**
  1. lemma_sum_concat(a, b): sum(a + b) == sum(a) + sum(b)
  2. lemma_sum_remove(t, j): 0 <= j < t.len() ==> sum(t) == sum(t.remove(j)) + t[j]
  3. lemma_remove_multiset(s, t, j): s.to_multiset() == t.to_multiset() and t[j] == s.last() ==> s.drop_last().to_multiset() == t.remove(j).to_multiset()
- **Notes:** Re-probed (p32): the full solution (~45 lines) verifies at rlimit 5. Path: induction on s.len(). Let x = s.last(); a multiset count > 0 gives t.contains(x); choose j and recurse on (s.drop_last(), t.remove(j)). Finish with lemma_sum_remove, which uses t =~= l + seq![t[j]] + r, three concat calls, and an explicit sum(seq![v]) == v. Reverse corollary: s.lemma_reverse_to_multiset(). The first milestone is M31's statement, given as a helper. BANNED: lemma_fold_left_permutation, lemma_fold_right_permutation, rlimit.

#### H005 · A broadcast lemma library behind a closed count

`bag_broadcast_library` · hard · 45-90 min

- **Spec:** Module bag exports `pub closed spec fn count(s: Seq<int>, x: int) -> nat` (frozen). It also has frozen lemma signatures (parameter lists only) for lemma_count_empty(x), lemma_count_push(s, y, x), lemma_count_concat(a, b, x) and lemma_count_update(s, i, v, x), the last with `requires 0 <= i < s.len()`. A frozen `pub broadcast group group_bag` lists the four. The learner writes each lemma's ensures (with triggers) and body inside the module. Outside the module, frozen clients whose bodies are only `broadcast use bag::group_bag;` must verify. They cover a push chain, count(a + b + c, x) == count(c + b + a, x), the effect of one update, and swap (two updates) preserving count. One learner-proved client, count(s, x) <= s.len() by induction, may use only the group.
- **Constructs:** pub broadcast proof fn, pub broadcast group, trigger selection for library lemmas, closed spec abstraction barrier, split spec regions (ensures editable, parameters frozen)
- **Milestones:**
  1. lemma_count_push with trigger count(s.push(y), x)
  2. lemma_count_concat with trigger count(a + b, x), by induction on b inside the module
  3. lemma_count_update: count(s.update(i, v), x) == count(s, x) - [s[i] == x] + [v == x] (as int), trigger count(s.update(i, v), x)
- **Notes:** Re-probed (p33): the closed count with broadcast empty/push/concat lemmas and frozen-body clients verifies at rlimit 5 (7 verified). Avoid seq![..] literals in frozen client bodies: they need an =~= assert (probed). Modeling choice: parameters and group membership are frozen so learners cannot add client-specific lemmas to the group; the only design freedom is ensures plus triggers. Trap: an 'unfolding' lemma triggered on count(s, x) itself fires on every count term. At this pin that did not produce rlimit errors (matching loops gave up fast), so the card frames it as noise and possible slowness, not a guaranteed failure. Path: the push lemma (one =~= assert), concat (induction on b), update (induction on s.len() with case i == len - 1), then the induction client outside using only the push/empty facts. BANNED: rlimit.

#### H006 · Bubble sort as a terminating spec

`bubble_sort_termination` · hard · 1-2 h

- **Spec:** Frozen definitions: gt_count(s, x) and the inversion count inv(s) (both drop_last recursions); swap(s, k) of adjacent positions k, k+1; and first_inv(s, from), the first k >= from with s[k] > s[k + 1], or -1, with `decreases s.len() - from`. Also frozen are `spec fn bsort(s: Seq<int>) -> Seq<int> decreases inv(s) via bsort_dec { let k = first_inv(s, 0); if k < 0 { s } else { bsort(swap(s, k)) } }` and the signature of `#[via_fn] proof fn bsort_dec(s)`. Prove bsort_dec, then three facts: sorted(bsort(s)) (pairwise), bsort(s).len() == s.len(), and bsort(s).to_multiset() == s.to_multiset().
- **Constructs:** decreases with a spec-fn measure + via, termination proof by a counting lemma, induction that follows a via-terminated recursion (lemma `decreases inv(s)`), multiset of update
- **Milestones:**
  1. lemma_first_inv(s, from): result >= 0 ==> it is an inversion in range; result < 0 ==> adjacent-sorted from `from`
  2. lemma_gt_count_swap(p, k, y): 0 <= k, k + 1 < p.len() ==> gt_count(swap(p, k), y) == gt_count(p, y)
  3. lemma_swap_dec(s, k): s[k] > s[k + 1] ==> inv(swap(s, k)) + 1 == inv(s)
  4. lemma_adjacent_sorted(s): adjacent-sorted ==> sorted
- **Notes:** Probed (draft p25): `decreases inv(s) via bsort_dec` with a spec-fn measure compiles and checks (lemma_swap_dec admitted in the probe only; the builder must prove it on the pin first). Path for lemma_swap_dec: induction on s.len(). If k + 1 < len - 1, the last element is untouched: swap(s, k).drop_last() =~= swap(s.drop_last(), k); use the IH plus lemma_gt_count_swap. If k + 1 == len - 1, write s = p.push(a).push(b); both inversion counts expand to inv(p) + gt(p,a) + gt(p,b) + [a > b] or [b > a], and they differ by exactly 1. The sortedness and multiset proofs recurse like bsort, with `decreases inv(s)` and lemma_swap_dec. Boundary with 03: no exec code; the lesson is the termination measure. BANNED: rlimit.

#### H007 · Collatz below 1000 by reflection

`collatz_by_reflection` · hard · 30-60 min

- **Spec:** Frozen: next(n) (n/2 if even, else 3n + 1) and reaches_one(n: nat, fuel: nat) (true if 1 is reached within fuel steps, `decreases fuel`). Prove `forall|n: nat| 1 <= n <= 1000 ==> #[trigger] reaches_one(n, 178)` and `!reaches_one(871, 177)` (the bound is tight).
- **Constructs:** proof by reflection (a learner-designed checker spec fn + a soundness lemma + one by (compute_only)), compute recursion-depth limits, a divide-and-conquer spec recursion, assert forall bridging
- **Milestones:**
  1. a checker check(lo, hi) over [lo, hi) and its soundness lemma: check(lo, hi) && lo <= n < hi ==> reaches_one(n, 178)
  2. assert(check(1, 1001)) by (compute_only) within the compute recursion depth
  3. the bridge: assert forall .. implies reaches_one(n, 178) by { soundness(..) }
- **Notes:** Re-probed (p40): a binary-split checker, soundness lemma, bridge and the 871 fact give 6 verified at rlimit 5 (~20 lines), hence 30-60 min rather than 75. Reviewer probe (r1/r3/r4): compute does NOT enumerate a range. `assert(forall ..) by (compute_only)` gives `failed to simplify down to true` at small fuel, and at fuel 178 it ran past 90 s without finishing (also with `by (compute)`). This is the trap that motivates reflection. It must never appear in the stub, guide or checkpoints, and the card warns that it hangs. A linear checker over 1000 values gives `assert_by_compute exceeded maximum recursion depth`, also a hard abort, so describe it in words only. 871 needs exactly 178 steps (measured). The domain here is the proof technique, so the numbers are frozen constants, not a number-theory claim. BANNED: rlimit.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| broadcast proof fn + #[trigger] in ensures + broadcast group + broadcast use (own group, fn level) | yes | draft p1_broadcast.rs: `broadcast proof fn lemma_count_push(..) ensures #[trigger] count(s.push(y), x) == ..` + `broadcast group group_count { lemma_count_push, }` + `broadcast use group_count;` -> 5 verified, 0 errors |
| broadcast use of a single lemma (no group) with a frozen client body; trivially-true placeholder ensures as a stub (REVIEWER RE-PROBE) | yes | r6_bcast_single.rs: client `{ broadcast use lemma_count_push; }` verified with the real ensures. A client using the stub lemma `ensures #[trigger] count(s.push(y), x) == count(s.push(y), x)` -> postcondition not satisfied (the stub lemma itself verifies). The client with an empty body also fails. 4 verified, 2 errors, as intended |
| pub closed spec fn + pub broadcast proof fn + pub broadcast group inside a mod, used outside | yes | reviewer re-run of p33_bag.rs at --rlimit 5: `verification results:: 7 verified, 0 errors` (closed count, broadcast empty/push/concat lemmas, frozen-body clients) |
| empty broadcast group (stub placeholder) | yes | draft p2_empty_group.rs: `broadcast group group_empty { }` + `broadcast use group_empty;` -> 1 verified |
| broadcast lemma without trigger | yes | draft p3_notrigger.rs: only `warning: broadcast functions should have explicit #[trigger] or #![trigger ...]`, still verifies |
| reveal of a closed fn outside its module is rejected | yes | draft p42_modbu.rs: `error: reveal/fuel statement is not allowed here because the function ... is marked 'closed'` |
| #[verifier::opaque] + reveal; reveal alone suffices for a sorted-concat lemma (REVIEWER PROBE) | yes | r7_opaque_concat.rs: the empty body fails. `{ reveal(sorted); }` alone proves sorted(a) && sorted(b) && a.last() <= b[0] ==> sorted(a + b): SMT finds the instantiations. A concat lemma is therefore a one-liner and NOT a valid medium addition to M17 |
| reveal_with_fuel | yes | verus/solutions/medium/M19_fuel.rs: 5 verified at --rlimit 5; draft p24_fibfuel.rs reveal_with_fuel(fib, 31) proves fib(30)==832040; draft p27 reveal_with_fuel(fib, 41) for fib(40): `Resource limit (rlimit) exceeded` at --rlimit 10 |
| by (compute_only) and #[verifier::memoize]; no-memoize timeout cost (REVIEWER RE-PROBE) | yes | draft p27_memo.rs: `#[verifier::memoize] spec fn fib` + `assert(fib(40) == 102334155) by (compute_only)` verified. Reviewer re-ran p28_nomemo.rs: `error: assert_by_compute timed out` after 3.3 s wall, no results line |
| compute on a quantified goal (REVIEWER PROBE: does compute trivialize collatz_by_reflection?) | **no** | r4_forall_small.rs: `assert(forall\|n: nat\| 1 <= n <= 3 ==> #[trigger] reaches_one(n, 8)) by (compute_only)` fails at once with `assert_by_compute_only failed to simplify down to true. Instead got: (forall \|n\| ... if n % 2 == 0 ...)`, a symbolic unrolling. With fuel 178 (r1/r3, range 1..=20 and 1..=3), `by (compute_only)` and `by (compute)` both ran past 90 s (killed by alarm). Compute never enumerates a range, so reflection is necessary, and the naive attempt hangs |
| compute recursion depth limit; divide-and-conquer checker | yes | draft p19_reflect1000.rs: a linear checker fails with `assert_by_compute exceeded maximum recursion depth`. Reviewer re-ran p40_reflect178.rs at --rlimit 5: `6 verified, 0 errors` (forall n in 1..=1000 reaches_one(n,178) via a binary-split check + soundness lemma, and !reaches_one(871,177)) |
| calc! macro | yes | draft p39_calc.rs: needs `use vstd::calc_macro::*;` (without it: `cannot find macro calc`); a mixed (<=)/(==) chain with lemma calls in step blocks verified |
| multi-pattern trigger and #![trigger a[i]] on assert forall | yes | draft p11_misc.rs multi(): `forall\|i: int, j: int\| #![trigger s[i], t[j]] ..` verified; p34: an assert forall with an exists body errors `Could not automatically infer triggers` until `#![trigger a[i]]` is added |
| --triggers / --triggers-mode verbose / --profile flags | yes | `verus --help` lists --triggers, --triggers-mode silent\|selective\|all-modules\|verbose\|verbose-all-modules, --profile, --profile-all |
| matching loop -> rlimit exceeded | **no** | draft p5_loop.rs / p6_loop2.rs: broadcast `ensures #[trigger] g(x) < g(x + 1)` never exhausted rlimit; unprovable goals fail in ~0.3 s. No problem promises a 'matching loop -> rlimit' checkpoint |
| #[verifier::spinoff_prover] | yes | draft p11_misc.rs `#[verifier::spinoff_prover] proof fn spin` verified. It has no observable effect in a small file, so no problem depends on it |
| #[verifier::rlimit(N)] overrides --rlimit (REVIEWER RE-PROBE) | yes | reviewer re-ran p12_rlimit.rs at --rlimit 0.01: plain `cube` -> `assert_nonlinear_by: Resource limit (rlimit) exceeded`; `#[verifier::rlimit(20)] proof fn cube2` (same body) verified; `3 verified, 1 errors` |
| nonlinear_arith blow-up on the whole modular-product goal (REVIEWER RE-PROBE) | yes | reviewer re-ran p9_nl3.rs at --rlimit 10: `assert((a * b) % m == ((a % m) * (b % m)) % m) by (nonlinear_arith) requires m > 0, a >= 0, b >= 0;` -> `assert_nonlinear_by: Resource limit (rlimit) exceeded` (5 verified, 1 error). Draft p10_modmul_sol.rs (stepwise decomposition) verified at --rlimit 5 |
| vstd broadcast groups vs. vstd lemmas on mod-mul (REVIEWER PROBE: what must nonlinear_under_budget ban?) | yes | r5_groups.rs at --rlimit 10: `broadcast use group_mod_properties;` alone, and `broadcast use group_mod_properties, group_mul_properties, group_div_basics, group_mod_basics;`, both -> postcondition not satisfied. `lemma_mul_mod_noop_general(a, b, m);` alone -> verified (must be banned). `lemma_mod_auto` does not resolve (`cannot find function`). `lemma_mod_mul_equivalent` exists but takes 4 arguments (not tested further) |
| by (integer_ring) | **no** | draft: assert-by `unknown prover name for assert-by (supported provers: 'compute_only', 'compute', 'bit_vector', and 'nonlinear_arith')`; #[verifier::integer_ring] -> `Please cargo build with --features singular` |
| decreases .. when .. via + #[via_fn] (REVIEWER RE-PROBE) | yes | reviewer re-ran p13_via.rs: ndigits with `decreases n, when b >= 2 via ndigits_decreases` and `#[via_fn] proof fn ndigits_decreases` (nonlinear_arith n / b < n) verified. The control nd2 without via gives `error: could not prove termination` (3 verified, 1 error: a verification error, so a stub gives TODO). Draft p25_bsort.rs: `decreases inv(s) via bsort_dec` with a spec-fn measure checks |
| via_fn referring to the function being defined (McCarthy 91) | **no** | draft p17_m91.rs: `error: found cyclic dependency in decreases_by function`. McCarthy 91 dropped |
| mutually recursive enums with Box + mutual structural induction, including the mirror involution (REVIEWER PROBE) | yes | reviewer re-ran p14_rose.rs: 9 verified. r8_rose_inv.rs adds lemma_app_assoc, lemma_mirror_app and mutual lemma_inv_t/lemma_inv_f (mirror_t(mirror_t(t)) == t, mirror_f(mirror_f(f)) == f): 13 verified at --rlimit 5. inv_f's Cons case needs explicit unfolding asserts: mirror_f(single) == app(Nil, one), app(Nil, one) == one, app(Nil, rest) == rest, app(one, rest) == Cons(..). The empty-body control fails |
| exists over spec_fn witnesses + choose + closure composition | yes | reviewer re-ran p15_subseq.rs at --rlimit 5: 2 verified, 0 errors (reflexivity with \|i: int\| i, transitivity with \|i: int\| g(f(i))) |
| ∀∃ with choose inside assert forall .. implies .. by (REVIEWER RE-PROBE) | yes | reviewer re-ran p38_covers5.rs: trans and concat verified, trans_empty and concat_empty -> postcondition not satisfied (2 verified, 2 errors). Draft p37_covers4.rs: the raw nested exists fails even with correct proofs |
| vstd seq_lib multiset/filter/reverse lemmas | yes | draft p16_ms.rs: `use vstd::seq_lib::*; broadcast use group_to_multiset_ensures;`; `s.lemma_filter_push(x, p)` and `s.lemma_reverse_to_multiset()` are methods (free-fn form: `cannot find function`); `reveal(Seq::filter)` ok |
| vstd lemmas that would trivialize problems (to BAN) | yes | present in vstd.vir: lemma_mul_mod_noop, lemma_mul_mod_noop_general (re-probed: closes mod-mul alone), lemma_mul_mod_noop_left, lemma_mul_mod_noop_right, lemma_mod_mul_equivalent, lemma_fold_left_permutation, lemma_fold_right_permutation |
| sum permutation invariance solution sketch (REVIEWER RE-PROBE) | yes | reviewer re-ran p32_sumperm.rs at --rlimit 5: 4 verified, 0 errors |
| other solution sketches for new mediums | yes | draft p31_count3.rs + p44_count_rev.rs (count == filter len == multiset count, reverse corollary), p29_m37r.rs (parity addition law by mutual induction, no %), p30_m23r.rs (strict map_values lift): verified at --rlimit 5 |
| BANNED matching for `%`, `rlimit`, `nonlinear`, `compute` (REVIEWER READ of tools/check.py banned_hits) | yes | banned_hits blanks spec regions and comments. It adds `(?<![\w'])` / `(?![\w'])` only on word-character ends. So `%` matches anywhere in learner code; `rlimit` matches `#[verifier::rlimit(20)]`; `nonlinear` does not match `nonlinear_arith`; and `compute` does NOT match `compute_only` (`_` is \w). The existing M19 card `BANNED: compute` therefore lets `by (compute_only)` through |
| existing absorbed solutions at the pin | yes | draft: verus/solutions/medium/M17,M18,M19,M20,M21,M23,M25,M31,M32,M37 each `verification results:: N verified, 0 errors` at --rlimit 5 --no-cheating |
| loop/break/invariant_except_break/loop ensures; #[verifier::loop_isolation(false)] | yes | verus/solutions/medium/M20_loop_break.rs and M21_loop_isolation.rs: 2 verified each at --rlimit 5 |

**Open questions for the topic pilot:**

- check.py's Verus forbidden list does not contain `verifier::rlimit` (or `verifier(rlimit`). A learner can raise the per-function limit in any problem (re-measured: #[verifier::rlimit(20)] beats --rlimit 0.01). This catalog bans `rlimit` per problem, but adding it to the global forbidden list (a coordinator change to tools/check.py) would be safer for every Verus topic.
- BANNED matching uses word boundaries, so `BANNED: compute` does not catch `compute_only`. The existing M19 card has exactly this hole. Every card in every Verus topic that bans evaluation should list both names. Alternatively, the coordinator could make check.py treat `compute` as covering `compute_only`.
- Compute on a quantified goal over a deep recursion hangs for longer than 90 s, against check.py's 1800 s timeout. Should check.py/guide_sync use a much shorter per-file timeout for Verus, or detect `by (compute` inside a forall in stubs/guides?
- Tier changes to absorbed problems need sign-off. M19 is demoted to easy (it moves to the flat easy/ folder with a new tour ID). M17, M23 and M37 are reshaped to pass the solution-size check: M17 gains check_sorted; M23 gains a strict lemma and a map_values lift; M37 drops the % link lemma, adds the addition law and a %-free check_even, and gets BANNED %. M18, M20, M21 and M31 are borderline: the builder should run BUILD_SPEC §12 item 6 on each.
- Compute timeouts and recursion-depth failures abort Verus without a `verification results` line. check.py then reports FAIL, and guide_sync experiments that trigger them cannot be recorded as ✗ rows. Decide whether guide_sync should understand these aborts, or keep them out of guides (this catalog assumes the latter).
- Matching loops did not produce rlimit errors at this pin (Z3 gave up in ~0.3 s), so no problem promises such a checkpoint. If the bag hard's trap needs a reliable matching-loop rlimit reproducer, the topic pilot must find one.
- `integer_ring` is unavailable (Verus built without singular). Topic 02 (Montgomery/Barrett) must not plan on it.
- Is the split-region design acceptable to the freeze checker? It freezes lemma signature lines and group membership, with learner-written ensures between two regions (bag hard and first_broadcast_lemma). Confirm with ./check --freeze on the topic pilot.
- Loop-annotation problems M20/M21 sit here by plan, though they are closer to 03's loop work. opaque_sorted's check_sorted overlaps M06 (moving to 03). Keep both here unless the coordinator moves them.

<details><summary>Reviewer's changes to the draft</summary>

- collatz_by_reflection: probed whether compute trivializes it. It does not: compute never enumerates a quantified range. But `assert(forall ..) by (compute_only)` at fuel 178 hangs past 90 s, so the notes and a new modeling rule now forbid it in stubs, guides and probes and require a card warning. Retimed 45-75 min -> 30-60 min, since the probed solution is ~20 lines.
- fuel (M19): added compute_only to BANNED. check.py's word-boundary match means `BANNED: compute` does not catch `by (compute_only)`, which is a hole in the existing M19 card. The rule went into modeling_rules and an open question. ackermann_monotone also bans compute_only now.
- nonlinear_under_budget: probed which vstd names close the goal. The groups group_mod_properties, group_mul_properties, group_div_basics and group_mod_basics do not. lemma_mul_mod_noop_general alone does. Added lemma_mod_mul_equivalent to BANNED as a precaution, and stated the c >= 0 precondition for lemma_mod_mul3.
- rose_tree_mirror: the draft had probed only the size lemmas. I proved the full mirror involution (app_assoc, mirror_app, mutual involution) at rlimit 5 (r8), and recorded the unfolding asserts the Cons case needs as a trap. Made mirror_f's definition explicit in the statement.
- opaque_sorted (M17): probed the obvious exec-free alternative, a sorted-concat lemma. reveal alone proves it, so it cannot carry the medium. I kept check_sorted, recorded the overlap with M06/03 and the probe result, and required scoped reveal blocks.
- first_broadcast_lemma: re-probed that `broadcast use` of a single lemma (not a group) works with a frozen client body, and that the placeholder-ensures stub fails the client while the lemma verifies.
- Re-verified the draft's riskiest claims on the pin: the rlimit attribute override (p12 at 0.01), the nonlinear blow-up (p9), the cover witnesses with failing empty bodies (p38), via termination (p13), and the bag library, subsequence, sum-permutation and reflection sketches (p33, p15, p32, p40). Also timed the no-memoize compute timeout (~3 s). Updated the features_checked evidence.
- even_odd_mutual (M37): changed 'with a toggling loop' (unenforceable) to 'without %, reference uses a toggling loop'. Noted that the `/` route is valid and not banned.
- Clarified preconditions so the frozen specs can be written: bag lemma_count_update requires 0 <= i < s.len(), with all four lemma names listed; subsequence remove needs 0 <= k < s.len(); bubble milestone lemma_gt_count_swap needs index bounds; strictly_sorted is pairwise; termination_via_lemma is compared with M34.
- Checked duplicates against verus/INDEX.md (E09, E27, E28, E31, E35, M03, M04, M06, M34, M38, M44) and recorded each boundary in the notes. All 10 absorbed problems are present with the correct existing_id and current title. Counts: 4 easy (3 new + M19 demoted), 13 medium, 7 hard.

</details>
