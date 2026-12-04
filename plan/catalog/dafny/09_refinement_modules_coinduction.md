# Dafny 09 · Refinement, modules, coinduction

Catalog section for `dafny/medium|hard/09_refinement_modules_coinduction/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E102, E103, E104 and M105; learner on M105: solved on the first `./check` run, 0 hints, about 10-15 min, every checkpoint reproduced exactly)

- **Model.** No channel, crash or leakage model: no messages, no crashes, safety only (catalog Modeling rules). Concurrency appears only as an instance of a generic module, written `exists i: nat :: Step(s, s', i)`. Time is a cycle index, and a stream's index n is cycle n.
- **Interface/refinement shape (E102). Copy the names verbatim.**
  - The interface is `abstract module <Thing>Spec { type C … }`. It has an abstraction function to a math value, bodiless functions with `ensures`, and lemmas proved `{}` from the contracts alone.
  - The implementation is `module <Impl> refines <Thing>Spec { type C = …`, and `// END SPEC` comes right after the concrete type line. The stub redeclares each function with the parent's exact signature and a `0 // TODO`-style body.
  - State-machine problems use `Init(s)`, `Next(s, s')`, `ghost predicate Inv`, `ghost function Abs`, and `HNext(Abs(s), Abs(s')) || Abs(s') == Abs(s)` (catalog).
- **Export-set shape (M105).**
  - One library module has two named sets. `Public` provides everything, the `<Op>Spec` lemmas included, so the type is opaque. `Debug` reveals the datatype and the bodies, and exports no lemmas.
  - The client `Shell` does `import F = Lib`Public` and proves a run by lemma calls. The checker `Fsck` does `import D = Lib`Debug`. Its frozen `{}` lemmas read the fields and pin the representation, which is what makes the spec sound (it rules out degenerate or POSIX-reuse bodies).
  - Per-op lemmas are named `InitSpec`, `OpenSpec(t)` and so on. A function that returns a pair has type `(T, nat)`, and the run names its results with `requires (t1, a) == F.Open(F.Init())`.
- **Streams (E104). Copy verbatim:** `codatatype Stream<T> = Cons(head: T, tail: Stream<T>)`, `function Nth<T>(s: Stream<T>, n: nat): T` (head at 0), and `function Map<T, U>(f: T -> U, s: Stream<T>): Stream<U>`. A stream driven by state is written `F(state) = Cons(out, F(next state))`. Every spec `greatest lemma` is written `{:induction false}` and has a frozen header. The proof is a plain recursive call at the arguments the two tails start at. Colist text is fixed by the first problem that uses it (M114), and later problems copy it.
- **iset/imap (E103).** These are `ghost function X(): iset<int>` (the catalog's `ghost const` was replaced). The lemmas are frozen with `{}` and named for what they check (`EvensMembers`, `SquareTotal`, …). State totality as `forall x :: x in m`.
- **The pilot files win over the catalog text.** E103's lemma names and E104's `Map`/`MapAlternate` replace the catalog drafts.
- **Layout.**
  - Order: the header `// ID | Title | time | tags`, then GOAL, then GUIDE ("Entries R1–Rk …").
  - Each hole gets a `/* SKELETON · Name */` right before its `// BEGIN SPEC`, even inside a module: M105 interleaves SKELETONs between FdTable's declarations, and each `// END SPEC` sits after a signature.
  - The frozen test lemmas and client modules form their own `BEGIN/END SPEC` region.
  - Stubs: functions return a placeholder marked `// TODO`, and lemmas have `{ }`. A corecursive stub must be productive but wrong (`Cons(a, Alternate(a, b))`).
  - `/* HINTS */` H1–H3 comes last, and H3 is nearly the solution.
  - E103 and E104 are top-level with no module. Module problems put everything in spec modules.
- **SKELETON phrasing.**
  - Numbered steps with the entry tags in the right margin.
  - Then "Checkpoint(s)." For each one: the measured error count, the message verbatim, the lemma, and the clause (`at !IsOpen(t, Open(t).1)`), plus the related location when it points into a body.
  - Say when one `&&` gives separate errors per side (M105 Open stub: four errors).
  - Measure every count. The learner checked them all against the verifier.
- **Guide.**
  - `module <ID>Guide`, with nested modules inside it. Abstract modules and export sets work there.
  - Placeholders, use these from now on:
    - interface/refinement: `SwitchSpec`/`BoolSwitch` (`On`, `Off`, `Flip`) and `ParitySpec`/`NatParity` (`Even`, `Start`, `Tick`)
    - streams: `codatatype IStream<T> = SCons(hd, tl)` with `Up`, `Shift`, `Rot`
    - export sets: `Gauge` with sets `Api`/`Inspect`, clients `ApiClient`/`InspectClient`, `G(val, cap)`, `Ok`, `Zero`, `Tick`, `Val`, `ZeroOk`, `TickOk`
    - iset/imap: multiples of 3
  - The guide never uses Stream/Cons/Nth/Map, a `*Spec` name of the exercise, Table/FdTable or Public/Debug.
  - Add the scratch-copy line `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 1 <file>` to the guide header. The pilot guides lack it, and the learner worked on scratch copies.
- **Cheatsheet sections, in order (M105):** Assumed / New here, How to read an entry, Reading the verifier output, then Parts in hole order (a part with no new construct says "Nothing new to learn here"), Worked combination(s), Traps, Cheatsheet table.
- **Measured: refinement.**
  - A wrong body is reported at the body in the refining module, with the related location at the abstract `ensures`. A bad abstraction function with no `ensures` of its own shows up at Zero/Inc, not at Val.
  - Renaming a parameter gives "there is a difference in name of parameter 0 …" plus "unresolved identifier".
  - An added `requires` gives "a refining function is not allowed to add preconditions".
  - `ghost function` for a compiled one gives "a compiled function cannot be changed into a ghost function".
  - Leaving a function out gives the warning "part of a bodyless function", which fails the check.
- **Measured: export sets.**
  - Inside the module every body is visible, so the frozen `{}` lemmas verify.
  - Through a provides-only set only function congruence is known (`A.Zero(cap) == A.Zero(cap + 0)` ✓, `A.Zero(3) != A.Zero(4)` ✗).
  - A pair equation in `requires` gives the equations between its parts.
  - A missing token is reported as "a precondition for this call could not be proved" at the NEXT call, plus postconditions.
  - `import F = Lib` with no set name gives "no default export set declared".
  - A revealed body that calls an unexported helper gives "This export set is not consistent: Debug". Revealed bodies must be self-contained.
  - `reveal F.Open();` is accepted but has no effect on a non-opaque function.
- **Measured: coinduction.**
  - The verifier unfolds a corecursive call about 2 levels, not 3.
  - An empty greatest lemma without `{:induction false}` can verify (`R2_auto`).
  - A self-call at the SAME arguments verifies when the period is 2 or less (`MapAlternate(f, a, b)`). Use period ≥ 3 or non-repeating streams when only the next-state call should work.
  - A tail that is the same stream written differently (`Cons(a, Cons(b, Alternate(a, b)))`) fails the tail equation. The tail must be one call at the next state.
  - An unguarded self-call gives "cannot prove termination … not sufficiently guarded".
- **Measured: triggers.**
  - These give "Could not find a trigger" (warnings fail the check): `iset x: int | true`, and `imap x: int | true :: x` (also `:: x + 1` and `:: -x`).
  - These are fine: `%`, `*`, `/` or a call in the range or value.
  - `set` for `iset` gives "Function body type mismatch".
- **Recurring traps for the cards:** same parameter names; no new `requires`; one probe at a time; the frozen `{}` lemmas are the tests, so fix the body the related location points into; importing both sets or adding your own export set is "not the exercise".
- **Learner gap to avoid.**
  - When the cheatsheet says "no assert is needed", give the trigger chain in one sentence. TwoFiles' `2 < b` comes from OpenSpec(Init())'s frame forall and InitSpec's forall, matched through the term `IsOpen(t1, b)`, which OpenSpec(t1)'s `!IsOpen(t1, b)` supplies.
  - M105 was solved on the first run. A medium of that shape may take one more step (for example a third operation) without breaking 10-15 min.


**Scope:** Dafny's tools for building software in layers and for reasoning about infinite objects. Modules: export sets, opaque types, abstract modules with `refines`, abstract imports (`import S : Spec`) used both by clients and by functor-style implementations, and `replaceable` modules. Refinement here means Dafny's own `refines` mechanism: an implementation module is proved against an abstract spec module through a ghost abstraction function and an invariant, and generic theorems are proved once in an abstract module and inherited by every refinement. Coinduction: codatatype streams and colists, greatest predicates and greatest lemmas, nat-indexed prefix equality, bisimulation, safety as a greatest fixpoint, and divergence as a greatest fixpoint. Boundaries: least predicates and inductive derivations stay in M44 (topic 01). Classes with Repr and dynamic frames stay in topic 04 (M24, M25, H04 circular buffer). Plain Init/Next/Inv state-machine refinement with stuttering, without module machinery, belongs to topic 11 (M082 lock server). Direct-mapped and write-back cache refinement belongs to topics 10 and 17 (M154). Shared-memory mutual exclusion algorithms such as Peterson belong to the OS/concurrency topic (20). This topic proves safety properties only: no fairness and no liveness.

**Libraries and features:** Dafny 4.11.0 core language only, no standard library: abstract module / refines, import X : Spec (in abstract modules only) and import X = Impl, export sets (provides / reveals, import A`E), replaceable module / replaces, const refinement, codatatype (Stream and Colist), corecursive functions, greatest predicate, greatest lemma with {:induction false}, ==#[k] prefix equality with k: nat, iset / imap, bv3 / bv8 bit-vectors (hardware-flavoured instances), seq/map/set comprehensions, let-such-that in ghost functions, {:isolate_assertions}.

**Modeling rules** (every problem in this topic states these):

- Interfaces are abstract modules. Each declares an abstract type, a ghost abstraction function to a mathematical value (map, seq, set or imap), a ghost Inv, and operations whose contracts mention only Inv and the abstraction. Freeze the whole abstract module, plus the refining module's header and its concrete type declarations. The learner fills in bodies. Contracts are inherited and cannot be weakened.
- Refinement mechanics are frozen facts to state on the card. (a) A refining declaration repeats the signature with the SAME parameter names as the abstract one (renaming m to t gives 'unresolved identifier'). (b) A refining function cannot add requires, so an abstraction function must be total: guard it with `if Inv(q) then ... else default`. (c) A refining function cannot have a decreases clause, and when it recurses on a parameter whose type is abstract in the parent module (type M = seq<...>), the default decreases fails, so put that recursion in a helper function over the concrete type. Recursion on a parameter that already has a concrete type in the abstract signature is fine. (d) A refining method cannot extend modifies. (e) A datatype declared inside an abstract module is copied, giving a different type in each refinement. Shared result types such as Option go in a separate module that the abstract module imports. (f) Inherited bodies are re-verified in every refining module, so one error is reported once per refinement.
- Dafny 4.11.0 bug, frozen as a rule: a `:|` statement (in `var x :| P` or `x :| P`) inside a lemma body in an abstract module that is refined crashes the resolver with a NullReferenceException. Inherited generic code takes witnesses through a ghost function with a let-such-that (`ghost function W(..): (x: T) requires .. ensures P(x) { var x :| P(x); x }`), which works. Lemmas written in the concrete refining module itself may use `:|`.
- Spec soundness for learner-designed Inv/Abs: an obligation that a degenerate abstraction could satisfy (a constant Abs together with stuttering, Inv := false) must be blocked. Freeze the abstraction function, or make an operation return real data tied to the abstraction (Front == Abs[0], Get returns the stored value), or require Inv(Init).
- Fixed small instances first: 4 shards, a 4-slot ring, an 8-block allocator (bv8), a 3-bit Gray counter, 3 threads for the test-and-set spinlock and 3 CPUs for the per-CPU counter (both only as instances of a generic framework), and 3 small vending machines for bisimulation. Use integers or bit-vectors, never real.
- State machines are Init(s) and Next(s, s'). Concurrency appears only as an instance of a generic module (the gfp-safety and trace-lifting hards): the interleaving of atomic steps from a fixed set of threads, with nondeterminism written as `exists i: nat :: Step(s, s', i)`. There is no fairness and no liveness. Refinement means Inv(Init), Inv preserved, and every low step maps to a high step or a stutter: `HNext(Abs(s), Abs(s')) || Abs(s') == Abs(s)`. No problem in this topic has crashes, message loss or channels.
- Time is an integer cycle counter. A stream's index n is cycle n (`Nth(s, n)`). Hardware is a deterministic Step function on a small datatype or bit-vector state. Memory has nat addresses and int values, and unwritten memory reads 0. A claim that something appears in an output stream is stated with an explicit index bound (bounded response), never as 'eventually'.
- Coinduction is ORDINAL-free. Streams are `codatatype Stream<T> = Cons(head: T, tail: Stream<T>)`, which is always infinite. Colists add a `Nil` case. Every corecursive definition is guarded by a constructor. Every spec greatest lemma is marked `{:induction false}`, because otherwise Dafny coinducts automatically and empty stubs pass. Its body uses plain recursive calls, never `_k` or ORDINAL. `==#[k]` is used only with k: nat. Prefix predicates `P#[k]` need ORDINAL and are not used.
- Inside a greatest lemma, a fact `Bisim(p', q')` obtained by a `:|` in the lemma's own body does not discharge the precondition of the corecursive call. Extract witnesses with a helper lemma or a ghost function outside the greatest lemma. Two-sided bisimulation co-lemmas run out of resource unless marked `{:isolate_assertions}`, which is allowed and should go on the card.
- A greatest predicate's body must not mention a least predicate, because then the predicate does not unfold. Big-step termination inside a greatest predicate is written as a fuel-bounded evaluator or an ordinary recursive predicate.
- Comprehension triggers: warnings are errors. `set i: nat | i < 8` and `iset x: int | true` inside a function, predicate or ensures give a no-trigger warning. Use a literal set `{0, 1, ..., 7}`, a comprehension with a function-call conjunct (`set i: nat | i < 8 && !Used(b, i)`), or state totality as `forall x :: x in S`. `imap a: nat | true :: e` is accepted. A finite map comprehension needs a domain that is visibly finite, such as a union of key sets.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E102 | Refine an abstract counter | easy | 2-3 min |  |
| E103 | Infinite sets and total maps | easy | 1-3 min |  |
| E104 | A first infinite stream | easy | 2-3 min |  |
| M104 | Modules | medium | 10-12 min | M31 |
| M105 | Opaque handles with named export sets | medium | 10-15 min |  |
| M106 | A timer over a replaceable clock | medium | 8-12 min |  |
| M107 | Functional queue | medium | 12-18 min | M41 |
| M108 | Association list refines a map spec | medium | 15-20 min |  |
| M109 | Descriptor ring with free-running indices | medium | 12-18 min |  |
| M110 | A sharding functor over any map implementation | medium | 12-18 min |  |
| M111 | Sparse memory refines total memory | medium | 10-15 min |  |
| M112 | Watermarks are monotone | medium | 10-15 min |  |
| M113 | Stream equality from finite observations | medium | 12-18 min |  |
| M114 | Byte streams that may or may not close | medium | 12-18 min |  |
| M115 | Railroad crossing: safe forever | medium | 10-15 min |  |
| M116 | Gray-code counter matches a binary counter | medium | 10-15 min |  |
| H061 | Block allocator: one spec, two implementations | hard | 45-90 min |  |
| H062 | Merging timestamped event streams | hard | 45-90 min |  |
| H063 | Safety is a greatest fixpoint | hard | 60-100 min |  |
| H064 | Bisimulation is finer than trace equivalence | hard | 60-120 min |  |
| H065 | Diverging loops by coinduction | hard | 60-120 min |  |
| H066 | Lifting step refinement to infinite traces | hard | 45-90 min |  |

#### E102 · Refine an abstract counter

`abstract_counter_refinement` · easy · 2-3 min

- **Spec:** Frozen: `abstract module CounterSpec { type C; function Val(c: C): nat; function Zero(): C ensures Val(Zero()) == 0; function Inc(c: C): C ensures Val(Inc(c)) == Val(c) + 1; lemma TwoIncs() ensures Val(Inc(Inc(Zero()))) == 2 {} }`, plus the header `module NatCounter refines CounterSpec { type C = nat`. The learner gives NatCounter's Val, Zero and Inc their bodies, and the inherited ensures are re-checked against those bodies.
- **Constructs:** abstract module, refines, bodiless declarations, re-declaring a function with a body (same parameter names)
- **Notes:** Probed (e1_counter / e1b): the placeholder `Zero(): C { 1 }` fails at the abstract ensures, and `{ 0 }` passes. Card: a refining declaration repeats only the signature, with the same parameter names, because the contracts are inherited. TwoIncs is proved in the abstract module from the contracts alone, which shows that clients rely only on the spec.

#### E103 · Infinite sets and total maps

`iset_imap_basics` · easy · 1-3 min

- **Spec:** Frozen: `ghost const Odds: iset<int> := iset x: int | x % 2 == 1`. The learner defines `ghost const Evens: iset<int>` and `ghost const Square: imap<int, int>` with comprehensions. Four frozen lemmas pin them down. L1: `forall x :: x in Evens <==> x % 2 == 0`. L2: `Evens * Odds == iset{} && forall x :: x in Evens + Odds`. L3: `forall x :: x in Square && Square[x] == x * x`. L4: `Square[3 := 0][3] == 0 && Square[3 := 0][4] == 16`.
- **Constructs:** iset comprehension, imap comprehension, imap update, iset union/intersection
- **Notes:** Probed (e3_iset, e3c_iset): all lemmas pass with empty bodies once the definitions are right. Each one fails with the placeholders `iset{}` and `imap[]` (L4 then reports 'element might not be in domain'). The draft's L2 (`Evens * odd-set == iset{}`) PASSED with the stub, so it was replaced by the version with the union. TRAP for the card: `iset x: int | true` inside a function, predicate or ensures gives a no-trigger warning, which the checker treats as an error. State totality as `forall x :: x in m` instead.

#### E104 · A first infinite stream

`stream_corecursion_first` · easy · 2-3 min

- **Spec:** Given `codatatype Stream<T> = Cons(head: T, tail: Stream<T>)` and `Nth(s, n: nat)`, the learner writes the corecursive `function Alternate(a: int, b: int): Stream<int>`, which yields a, b, a, b, and so on. Frozen lemmas: `Alternate(a, b).head == a && Alternate(a, b).tail == Alternate(b, a)` and `Nth(Alternate(a, b), 3) == b`.
- **Constructs:** codatatype, corecursive (guarded) function, destructors on codatatypes
- **Notes:** Probed (e2_stream / e2b): the correct body makes both lemmas automatic. The placeholder `Cons(a, Alternate(a, b))` is productive and type-checks, but fails both. Card: a corecursive call must sit directly under a constructor, and an unguarded definition is rejected.

#### M104 · Modules

`modules` · medium · 10-12 min, was M31

- **Spec:** MathLib exports Abs through `export provides Abs, AbsNonNeg, AbsNeg, AbsTriangle`, so clients see its lemmas but not its body. The learner implements Abs and its three lemmas inside MathLib. Client1 (`import opened MathLib`) implements `Dist(a, b)` with `ensures d >= 0 && d == Abs(a - b)`. Client2 (`import M = MathLib`) proves `M.Abs(a - c) <= M.Abs(a - b) + M.Abs(b - c)`. Both clients use exported lemmas only.
- **Constructs:** module, export provides, import opened, import alias, qualified names
- **Notes:** Existing problem: moved unchanged (spec frozen) into the topic folder and converted to the §13 folder format. It is the entry point for the topic: `export provides` hides a body. The next problem extends it to named export sets and opaque types.

#### M105 · Opaque handles with named export sets

`export_sets_fd_table` · medium · 10-15 min

- **Spec:** Module FdTable defines `datatype Table = Table(open: set<nat>, next: nat)`. It has two frozen export sets: `export Public provides Table, Valid, Empty, Open, Close, IsOpen, EmptyValid, OpenSpec, CloseSpec` and `export Debug reveals Table, Valid, IsOpen provides Empty, Open, Close`. The learner implements Valid (every open fd < next), Empty, `Open(t): (Table, nat)`, Close and IsOpen, and proves the exported lemmas. EmptyValid: Valid(Empty()). OpenSpec: under Valid(t), the result is Valid, the returned fd was not open before, it is open afterwards, and every other fd keeps its open status. CloseSpec: `IsOpen(Close(t, fd), x) <==> IsOpen(t, x) && x != fd`, and Close preserves Valid. Client Shell (`import F = FdTable`Public`) proves `TwoFiles()`: two opens from Empty return distinct fds, and after closing the first the second is still open. Client Fsck (`import D = FdTable`Debug`) proves `D.Valid(t) ==> forall fd :: D.IsOpen(t, fd) ==> fd < t.next` by reading the fields.
- **Constructs:** named export sets, provides vs reveals on a datatype (opaque type), import A`E, lemma calls through an opaque interface
- **Notes:** Differs from M31 in two ways: named export sets, and a type exported opaquely, so Shell cannot pattern-match or read fields. Probe p2b: field access through Public fails with 'member next has not been imported'. Valid is `provides` in Public, so Shell can use it only through EmptyValid and OpenSpec. Fsck pins Valid's meaning, and EmptyValid rules out Valid := false. The export lines are frozen.

#### M106 · A timer over a replaceable clock

`replaceable_clock_timer` · medium · 8-12 min

- **Spec:** Frozen placeholder: `replaceable module Clock { type Dev; ghost predicate Ok(d: Dev); function Boot(): Dev ensures Ok(Boot()) && Read(Boot()) == 0; function Read(d: Dev): nat requires Ok(d); function Tick(d: Dev): Dev requires Ok(d) ensures Ok(Tick(d)) && Read(Tick(d)) == Read(d) + 1 }`. Frozen module Timer imports Clock and declares `method WaitUntil(d: Clock.Dev, deadline: nat) returns (d': Clock.Dev) requires Clock.Ok(d) ensures Clock.Ok(d') && Clock.Read(d') == if Clock.Read(d) >= deadline then Clock.Read(d) else deadline`. The learner writes that method's loop. The learner also writes `module Tsc8 replaces Clock` with the frozen `datatype Dev = Dev(lo: bv8, wraps: nat)`, an 8-bit hardware counter extended by a software overflow count, and writes Ok, Boot, Read (`wraps * 256 + lo as nat`) and Tick (lo wraps from 255 to 0 and increments wraps).
- **Constructs:** replaceable module, replaces, contracts inherited by the replacement, loop decreases through an abstract contract, bv8 to nat conversion
- **Notes:** Probes p34/p35: the replacement may turn `type Dev` into a datatype; a wrong body fails at the placeholder's ensures; a second replacement is rejected ('may only be replaced once'). Teaching contrast with the sharding functor: one program-wide replacement imported by name, versus a module parameter that can be instantiated many times. The loop needs `decreases deadline - Clock.Read(d')` and an invariant built only from the placeholder's contracts.

#### M107 · Functional queue

`functional_queue` · medium · 12-18 min, was M41

- **Spec:** A FIFO queue is stored as two seqs: front, and back stored newest-first. Frozen: Rev, `Model(q) = q.front + Rev(q.back)` and `Valid(q) = (q.front == [] ==> q.back == [])`. The learner implements Push, Peek and Pop so that they preserve Valid, with `Model(Push(q, x)) == Model(q) + [x]`, `Peek(q) == Model(q)[0]` and `Model(Pop(q)) == Model(q)[1..]`.
- **Constructs:** abstraction function, data invariant, datatype update, lemma call inside a function body
- **Notes:** Existing problem: moved unchanged (spec frozen) into the topic folder and converted to the folder format. It introduces refinement without module machinery: an abstraction function (Model) plus an invariant. The next problem puts the same idea behind an abstract module.

#### M108 · Association list refines a map spec

`assoc_list_refines_map` · medium · 15-20 min

- **Spec:** Frozen `module Opt { datatype Option = None | Some(v: int) }` and `abstract module MapSpec { import opened Opt; type M; ghost function Interp(m: M): map<int, int>; ghost predicate Inv(m: M); ... }` with these operations, each of which requires Inv and preserves it. Empty: Interp == map[]. `Get(m, k): Option`: Some iff k in Interp(m), carrying Interp(m)[k]. Put: Interp(m)[k := v]. Remove: Interp(m) - {k}. `Size(m): nat`: `Size(m) == |Interp(m).Keys|`. Frozen `module AssocList refines MapSpec { type M = seq<(int, int)>; ghost function Interp(m: M) ... }` with first-match semantics (`Interp(m[1..])[m[0].0 := m[0].1]`). The learner writes Inv and the operation bodies, plus any helper lemmas.
- **Constructs:** abstract module with an abstraction function, refines, recursive helper functions over the concrete type, map cardinality lemma
- **Notes:** TRAPs for the card, all probed. (1) A refined function that recurses on its M parameter fails the default decreases, because M is abstract in MapSpec (r3c), and `decreases` on a refining function is 'not supported' (r3), so recursion goes in a helper over seq<(int, int)>. (2) Parameter names must match MapSpec's. (3) Get, Put and Remove verify automatically once written, but Size does not (p12). Size needs Inv = distinct keys, a lemma `k in Interp(m) <==> exists i :: m[i].0 == k`, and `Interp(m).Keys == Interp(m[1..]).Keys + {m[0].0}`. With distinct keys, Put must replace in place rather than prepend.

#### M109 · Descriptor ring with free-running indices

`ring_buffer_free_running_indices` · medium · 12-18 min

- **Spec:** Frozen `abstract module BoundedQueue { const Cap: nat; type Q; ghost function Abs(q: Q): seq<int>; ghost predicate Inv(q: Q); ... }` with these operations. `Init(): Q` ensures Inv and Abs == []. `Size(q)` == |Abs(q)|. `Enq(q, x)` requires Inv and |Abs(q)| < Cap, and ensures Inv and Abs + [x]. `Front(q)` requires a non-empty Abs and returns Abs(q)[0]. `Deq(q)` ensures Inv and Abs(q)[1..]. Frozen `module Ring4 refines BoundedQueue { const Cap: nat := 4; datatype Ring = Ring(slots: seq<int>, prod: nat, cons: nat); type Q = Ring`. prod and cons are free-running counters that are never wrapped, and the slot index is `counter % 4`, as in NIC and virtio descriptor rings. The learner designs Inv and Abs and writes the five bodies.
- **Constructs:** const refinement, total abstraction function (no added requires), seq comprehension with a requires lambda, modular slot indexing
- **Notes:** Distinct from H04, which is a class with head/count, Repr and dynamic frames. This problem is functional module refinement with producer/consumer counters. Probe r2: `requires Inv(q)` on Abs is rejected ('not allowed to add preconditions'), so use `if Inv(q) then seq(...) else []`. Probe p37: once Inv (`|slots| == 4 && cons <= prod <= cons + 4`) and Abs are right, every body verifies automatically (12 verified at 5M), so the work is the design. The spec is sound for any learner Abs, because Front returns real slot data that must equal Abs[0].

#### M110 · A sharding functor over any map implementation

`sharded_map_functor` · medium · 12-18 min

- **Spec:** Frozen are three modules. `module Opt` (Option). `abstract module MapSpec` (import opened Opt; type M; Inv; `Interp(m): map<int, int>`; Empty; Put; Remove; `Get(m, k): Option` with `r.Some? == (k in Interp(m)) && (r.Some? ==> r.v == Interp(m)[k])`; every operation requires and preserves Inv). A given verified `module MapBox refines MapSpec { type M = map<int, int> ... }`. Frozen header: `abstract module Sharded4 refines MapSpec { import B : MapSpec; function H(k: int): nat { k % 4 } type M = seq<B.M>`, which builds a map from 4 shards of ANY MapSpec implementation. The learner writes Inv, Interp (plus helpers such as a Keys union), and the bodies of Empty, Put, Get and Remove, each of which touches only shard H(k). Frozen instantiations: `module ShardedBox refines Sharded4 { import B = MapBox }` and the nested `module Sharded16 refines Sharded4 { import B = ShardedBox }`.
- **Constructs:** abstract import inside a refining module (module parameter), refines, finite map comprehension over a union of key sets, shared types via an imported module, functor instantiation and nesting
- **Notes:** Replaces the draft's 'Hash buckets refine a map spec' hard. That hard duplicated topic 13 M108 (4 buckets, k % 4, map abstraction) and topic 04 H029 (hash table with chaining refines a map), and probe r6b showed the functor version verifies with NO proof once Interp is right, so it is a medium. The work: Interp(m) := `map k | k in Keys(m) && k in B.Interp(m[H(k)]) :: B.Interp(m[H(k)])[k]` with Keys the union of the 4 shards' key sets (the domain must be visibly finite), and Inv = |m| == 4 && each B.Inv. TRAPs, probed: refining declarations keep MapSpec's parameter names (r6: renaming gives 'unresolved identifier'); Option must live in a separate module, because a datatype declared inside MapSpec is a different type per refinement (r6g: 'expected Sharded4.Option, got Sharded4.B.Abs.Option'). Sound for any learner Interp: Get returns B's stored data. This entry also introduces abstract imports, which the draft's dropped packet-filter medium did.

#### M111 · Sparse memory refines total memory

`sparse_memory_refines_imap` · medium · 10-15 min

- **Spec:** Spec memory is a total `imap<nat, int>`, and unwritten addresses read 0. Frozen: `ghost function Abs(m: map<nat, int>): imap<nat, int> { imap a: nat | true :: if a in m then m[a] else 0 }`. The learner writes the canonical-form invariant Inv and three functions. `Read(m, a)` returns `Abs(m)[a]`. `Write(m, a, v)` requires Inv, preserves it, and gives `Abs(m)[a := v]`. `ZeroRange(m, lo, hi)`, a memset to 0, requires Inv, preserves it, and gives `imap a: nat | true :: if lo <= a < hi then 0 else Abs(m)[a]`. Two frozen lemmas complete the spec: `Inv(map[])`, and `Canon(m1, m2): Inv(m1) && Inv(m2) && Abs(m1) == Abs(m2) ==> m1 == m2`.
- **Constructs:** imap comprehension and update, map minus / filtered map comprehension, canonical representation, pointwise extensionality
- **Notes:** Inv is constrained from both sides: Inv := true fails Canon, and Inv := false fails Inv(map[]). So the intended Inv is 'no stored zeros', and Write(a, 0) must delete the key. Probe p27: Write, Read and ZeroRange verify automatically, but the empty-body Canon fails and needs `forall a: nat ensures ... { assert Abs(m1)[a] == Abs(m2)[a]; }`. Card trap: the forall variable must be typed nat, or the imap index gives 'element might not be in domain'. Distinct from topic 17, whose memory is a finite total map: this problem is about imap and canonical forms.

#### M112 · Watermarks are monotone

`stream_watermark_greatest` · medium · 10-15 min

- **Spec:** Frozen: `codatatype Stream = Cons(head: int, tail: Stream)` and the event-time watermark from stream processing, the running max of timestamps: `Watermark(w, s) = Cons(Max(w, s.head), Watermark(Max(w, s.head), s.tail))`. Also frozen are three greatest predicates: Monotone(s) (head <= tail.head forever), Dominates(a, b) (pointwise >=) and AllGe(x, s) (every element >= x). The learner proves four `{:induction false}` greatest lemmas: `Monotone(Watermark(w, s))`, `Dominates(Watermark(w, s), s)`, `AllGe(w, Watermark(w, s))`, and the idempotence `Watermark(w, Watermark(w, s)) == Watermark(w, s)`.
- **Constructs:** greatest predicate, greatest lemma, corecursive lemma call, generalizing the coinduction hypothesis, codatatype equality by co-lemma
- **Notes:** Probe p28 (re-run at 5M): without {:induction false}, Monotone is proved by auto-coinduction with an empty body. With the attribute, the three easy co-lemmas each need one corecursive call. AllGe is the lesson: the naive call fails, and a generalized helper `requires x <= w ensures AllGe(x, Watermark(w, s))` passes. Bodies stay ORDINAL-free (no _k).

#### M113 · Stream equality from finite observations

`stream_equality_from_observations` · medium · 12-18 min

- **Spec:** Given `Stream<T>`, `Nth(s, n: nat)` and `Map(f, s)`, the learner proves four `{:induction false}` lemmas. `NthMap`: `Nth(Map(f, s), n) == f(Nth(s, n))`. `PrefixEq<T>(s, t, k: nat)`: `requires forall n: nat :: Nth(s, n) == Nth(t, n) ensures s ==#[k] t`. `EqFromNth`: the same requires, with `ensures s == t`. `MapFusion`, a plain lemma rather than a greatest one: `Map(f, Map(g, s)) == Map(x => f(g(x)), s)`, proved through EqFromNth and NthMap.
- **Constructs:** prefix equality ==#[k] with nat k, (forall k: nat :: s ==#[k] t) implies s == t, induction on k with decreases k, codatatype equality without ORDINAL
- **Notes:** This is the ORDINAL-free view of coinduction: equality is the limit of nat-indexed approximations. Probe p4 (re-run at 5M): PrefixEq needs `assert Nth(s, 0) == Nth(t, 0)`, a forall shifting n to n+1, and `decreases k`, because the default lexicographic decreases fails. EqFromNth = `forall k: nat ensures s ==#[k] t { PrefixEq(s, t, k); }`. Empty bodies fail. Prefix predicates `P#[k]` need ORDINAL, so they are deliberately left out.

#### M114 · Byte streams that may or may not close

`colist_packet_stream_append` · medium · 12-18 min

- **Spec:** Frozen: `codatatype Colist<T> = Nil | Cons(head: T, tail: Colist<T>)`, which models a connection's byte stream that may close (finite) or stay open forever (infinite). Also frozen: `greatest predicate Infinite(l) { l.Cons? && Infinite(l.tail) }`, the corecursive `Append(a, b)` (a, then b once a closes), `FromSeq(xs)` and `Repeat(x)`. The learner proves five lemmas, each marked `{:induction false}`. AppFin, by induction: `Append(FromSeq(xs), FromSeq(ys)) == FromSeq(xs + ys)`. FinNotInf: `!Infinite(FromSeq(xs))`. RepInf, a greatest lemma: `Infinite(Repeat(x))`. AppInf, a greatest lemma: `Infinite(a) ==> Append(a, b) == a`, so data queued after a stream that never closes is never delivered. AppInfR, a greatest lemma: `Infinite(b) ==> Infinite(Append(a, b))`.
- **Constructs:** codatatype with a base constructor, greatest predicate as 'infinite', induction for the finite part vs coinduction for the infinite part, codatatype equality from a co-lemma
- **Notes:** New. Probed in r5_colist / r5b at 5M. AppInf needs `{ AppInf(a.tail, b); }`, and its empty body fails. AppFin fails under auto-induction and needs the recursive call plus `assert xs + ys == ys` (case []) and `assert (xs + ys)[1..] == xs[1..] + ys`. AppInfR needs `if a.Cons? { AppInfR(a.tail, b); }`. This teaches what streams do not: a codatatype that may end, where the learner must choose between induction (on a seq) and coinduction (on Infinite).

#### M115 · Railroad crossing: safe forever

`railroad_crossing_always_safe` · medium · 10-15 min

- **Spec:** Frozen deterministic controller: `datatype S = S(d: nat, gate: Gate)` with `const Far: nat := 10`. d is the number of cycles until the train reaches the crossing (0 = in the crossing), and Gate is Open|Lowering|Closed. Frozen `Next(s)`: d counts down, and after the crossing it resets to Far with the gate Open. While 1 <= d <= 3 the gate moves from Open to Lowering to Closed. Also frozen: `Safe(s) = s.d == 0 ==> s.gate == Closed` and `greatest predicate Always(s) { Safe(s) && Always(Next(s)) }`. The learner writes an inductive `ghost predicate Inv(s)` and proves `InvInit: Inv(S(Far, Open))`, `InvStep: Inv(s) ==> Inv(Next(s))`, `InvSafe: Inv(s) ==> Safe(s)` and the theorem `Always(S(Far, Open))`, the last as a `{:induction false}` greatest lemma over Inv.
- **Constructs:** greatest predicate over a non-coinductive state, coinduction principle (invariant implies gfp), inductive strengthening
- **Notes:** Probe p17 at 5M: a greatest lemma `requires Inv(s) ensures Always(s) { InvAlways(Next(s)); }` plus a strengthened Inv (d == 1 ==> gate != Open, and so on) verifies. Inv := Safe fails InvStep, because S(1, Open) is safe but its successor is not. That is the checkpoint. The draft's SafeNotInductive lemma was removed, because topic 11 E065 already teaches counterexamples to induction. There is no liveness: we never claim the train arrives. This is the deterministic introduction to the gfp-safety hard.

#### M116 · Gray-code counter matches a binary counter

`gray_counter_bisimulation` · medium · 10-15 min

- **Spec:** Frozen hardware: `datatype HW = HW(g: bv3, p: bool)`, a Gray register plus a parity flip-flop. `Step` flips bit 0 when p is false, and otherwise flips the bit left of the lowest set bit; p toggles every cycle. Also frozen: `GrayOut(h) = Cons(h.g, GrayOut(Step(h)))`, `BinCount(b: bv3) = Cons(b, BinCount(b + 1))` (wraps mod 8), the decoder `FromGray(g) = g ^ g >> 1 ^ g >> 2`, `Decode` (the stream map of FromGray), Pop (bv3 popcount), and `greatest predicate OneBitSteps(s)`: consecutive outputs differ in exactly one bit, the property that async-FIFO clock-domain crossing relies on. The learner proves `Equiv(): Decode(GrayOut(HW(0, false))) == BinCount(0)` and `Hamming1(): OneBitSteps(GrayOut(HW(0, false)))`.
- **Constructs:** equivalence of two machines as stream equality, simulation relation as a co-lemma precondition, greatest predicate on output traces, bv3 bit operations
- **Notes:** Probe p38 at 5M: the naive co-lemma over all HW fails, because Step is only correct when p matches the parity of the count. The generalized `greatest lemma {:induction false} EquivGen(h) requires h.p == Parity(h.g)` with one corecursive call passes, and bit-level facts are bit-blasted automatically. The learner must find the relation h.p == Parity(h.g). It differs from the watermark problem: the generalization is a relation between two machines, not an inequality. Coordinate with topic 10 (computer architecture) in case it plans a Gray counter.

#### H061 · Block allocator: one spec, two implementations

`block_allocator_two_impls` · hard · 45-90 min

- **Spec:** Frozen `abstract module Allocator { type A; ghost function Free(a: A): set<nat>; ghost predicate Inv(a: A); ... }` with three operations. `function Init(): A ensures Inv(Init()) && Free(Init()) == {0, 1, 2, 3, 4, 5, 6, 7}`. `method Alloc(a: A) returns (a': A, r: int)` requires Inv(a) and ensures Inv(a') && -1 <= r < 8 && (r == -1 ==> Free(a) == {} && a' == a) && (r >= 0 ==> r in Free(a) && Free(a') == Free(a) - {r}). `function Release(a: A, i: nat): A` requires Inv(a) && i < 8 && i !in Free(a), and ensures Inv && Free == Free(a) + {i}. The abstract module also declares the generic client `method AllocPair(a: A) returns (a': A, x: nat, y: nat)`: it requires Inv(a) && |Free(a)| >= 2, and ensures Inv(a') && x != y && x in Free(a) && y in Free(a) && Free(a') == Free(a) - {x, y}. The learner writes AllocPair's body once, inside the abstract module, using only Alloc's contract. The learner implements `module Bitmap refines Allocator { type A = bv8 }`, where bit i set means block i is allocated and Alloc scans the bits, and `module FreeList refines Allocator { type A = seq<nat> }`, a stack of free block numbers.
- **Constructs:** two refinements of one abstract module, method refinement (give a body only), generic method verified in the abstract module and re-verified per refinement, bv8 bitmap reasoning, set cardinality
- **Milestones:**
  1. BitmapFree(b, i): i < 8 ==> Free(SetBit(b, i)) == Free(b) - {i} && Free(ClearBit(b, i)) == Free(b) + {i}, where Free(b) = set i: nat | i < 8 && !Used(b, i)
  2. AllUsed(b): (forall j :: 0 <= j < 8 ==> Used(b, j)) ==> Free(b) == {}
  3. FreeList Inv: elements distinct and < 8, Free(s) == set x | x in s, and Free(s) == Free(s[1..]) + {s[0]} with s[0] !in Free(s[1..])
  4. PairCard(F, x): x in F && |F| >= 2 ==> |F - {x}| >= 1
- **Notes:** Solution path (probed: p9_bv for the bitmap, r15b for FreeList + AllocPair). The bitmap Alloc is a for-loop with the invariant `forall j :: j < i ==> Used(b, j)` that returns at the first clear bit and calls BitmapFree. FreeList Alloc pops s[0], and Release prepends. AllocPair calls Alloc twice and uses cardinality to rule out r == -1. FIX from the draft: `Free(Init()) == set i: nat | i < 8` gives a no-trigger warning (= error, r15), so the spec uses a literal set. The draft's abstract-import Driver was folded into the abstract module, because the sharding functor now teaches abstract imports. The draft milestone SetBitUsed was dropped, because it is bit-blasted with an empty body. Domain: an OS/file-system block allocator. Coordinate with topic 21 (file systems).

#### H062 · Merging timestamped event streams

`merging_sorted_event_streams` · hard · 45-90 min

- **Spec:** Frozen: `codatatype Stream = Cons(head: int, tail: Stream)` (event timestamps), `Nth`, and the k-way-merge step for two partitions: `Merge(a, b) = if a.head <= b.head then Cons(a.head, Merge(a.tail, b)) else Cons(b.head, Merge(a, b.tail))`, where ties go to a. Also frozen: greatest predicates `Sorted(s)` (head <= tail.head forever) and `Incr(s)` (head < tail.head forever, distinct timestamps per partition), and `Bound(a, b, i) = i + (if Nth(a, i) >= b.head then Nth(a, i) - b.head + 1 else 0)`. The learner proves four lemmas. `MergeSorted`, a `{:induction false}` greatest lemma: Sorted(a) && Sorted(b) ==> Sorted(Merge(a, b)). `NoInvent(a, b, n)`: every output Nth(Merge(a, b), n) equals Nth(a, i) or Nth(b, i) for some i. `CompleteA(a, b, i)`: Sorted(a) && Incr(b) ==> `exists n: nat :: n <= Bound(a, b, i) && Nth(Merge(a, b), n) == Nth(a, i)`, so no event of a is starved beyond a stated position. `CompleteB`: the symmetric statement for b under Incr(a) && Sorted(b), with its frozen bound.
- **Constructs:** greatest lemma with case split, mixing coinductive predicates with inductive proofs about Nth, existential witnesses through :|, lexicographic decreases with a stream-dependent int measure, bounded-response statement instead of 'eventually'
- **Milestones:**
  1. HeadLe(a, i): Sorted(a) ==> a.head <= Nth(a, i) (induction on i)
  2. NthMergeA(a, b, n): a.head <= b.head ==> Nth(Merge(a, b), n + 1) == Nth(Merge(a.tail, b), n), and the matching unfolding when b.head < a.head
  3. CompleteA with `decreases i, Nth(a, i) - b.head`: the a-branch decreases i, and the b-branch keeps i and raises b.head (strictly, by Incr(b))
  4. CompleteB(a, b, j) symmetric, noting that ties put a first
- **Notes:** New. Probed: p13 (MergeSorted, two co-calls after a case split), r9_merge (CompleteA with HeadLe and the lexicographic decreases verifies at 5M, and the empty body fails), r17_noinv (NoInvent by induction on n with `var i: nat :| ...`, verifies; empty fails). Completeness is stated with an explicit index bound, so it is a safety (bounded-response) property, not liveness. Distinct from the watermark medium: there each co-lemma needs one corecursive call, while here the core is an inductive existence proof about an infinite object, with a measure that depends on stream contents. Domain: merging per-partition event streams by timestamp (Kafka/Flink style).

#### H063 · Safety is a greatest fixpoint

`safety_as_greatest_fixpoint` · hard · 60-100 min

- **Spec:** Frozen `abstract module SafetyGfp { type S(!new); ghost predicate Next(s: S, s': S); ghost predicate Safe(s: S); greatest predicate SafeFrom(s: S) { Safe(s) && forall s' :: Next(s, s') ==> SafeFrom(s') }; ghost predicate IsRun(r: seq<S>) }`, where IsRun means |r| >= 1 with Next between consecutive states, plus `ghost predicate AllRunsSafe(s)`: every finite run r with r[0] == s has Safe at every index. In the abstract module the learner proves three generic lemmas. `InvSafeFrom(s, Inv: S -> bool)`, a `{:induction false}` greatest lemma: Inv(s), Inv implies Safe, and Inv closed under Next together imply SafeFrom(s). `SafeFromRuns(r)`: IsRun(r) && SafeFrom(r[0]) ==> forall i :: 0 <= i < |r| ==> Safe(r[i]). `RunsSafeFrom(s)`, a `{:induction false}` greatest lemma: AllRunsSafe(s) ==> SafeFrom(s). Frozen `module Spin3 refines SafetyGfp` instantiates the framework with a 3-thread test-and-set spinlock: `datatype L = L(lock: bool, pc: seq<PC>)`, PC Idle|Spin|Crit, `Next = exists i: nat :: Step(s, s', i)`, and Safe = no two threads in Crit. There the learner writes Inv and proves `SpinSafe(s): Init(s) ==> SafeFrom(s)` and `SpinRuns(r): IsRun(r) && Init(r[0]) ==> forall i :: 0 <= i < |r| ==> Safe(r[i])`.
- **Constructs:** greatest predicate with forall over nondeterministic successors, coinduction principle with a function-valued invariant, gfp vs 'all finite runs' (both directions), generic theorem in an abstract module instantiated by refinement, lambda argument x => Inv(x), existential thread witness
- **Milestones:**
  1. RunTail(r): IsRun(r) && |r| > 1 ==> IsRun(r[1..])
  2. Prepend(s, r): IsRun(r) && Next(s, r[0]) ==> IsRun([s] + r) && forall i :: 0 <= i < |r| ==> ([s] + r)[i + 1] == r[i]
  3. SpinInit(s): Init(s) ==> Inv(s)
  4. SpinStep(s, s'): Inv(s) && Next(s, s') ==> Inv(s') (take the thread with `var i: nat :| Step(s, s', i)`, then split per action)
- **Notes:** New. It replaces the draft's write-back cache (a duplicate of topic 17 M154, and topic 17 assigns direct-mapped refinement to topic 10) and absorbs the draft's spinlock medium, whose plain Init/Next/Abs refinement duplicated topic 11 M082. Solution path (probed r7b/r7c at 5M). InvSafeFrom = `forall s' | Next(s, s') ensures SafeFrom(s') { InvSafeFrom(s', Inv); }`. SafeFromRuns is induction on |r| via r[1..]. RunsSafeFrom = `assert IsRun([s])`, then, for each successor, prepend s to every run from it, followed by a co-call. Spin3: Inv = |pc| == 3, at most one thread in Crit, and lock <==> some thread in Crit. SpinSafe then calls `InvSafeFrom(s, x => Inv(x))`, which works from the refining module. TRAP: no `:|` in the generic part, because it crashes Dafny 4.11 in an inherited lemma; Spin3's own lemmas may use it. Closure of SafeFrom under Next verifies with an empty body, so it is not a spec lemma. Generalizes the railroad medium: nondeterminism plus the converse direction.

#### H064 · Bisimulation is finer than trace equivalence

`process_equivalence_bisimulation` · hard · 60-120 min

- **Spec:** Frozen `abstract module LTS { import opened ...; type St(!new); type Act(!new); ghost predicate Step(p: St, a: Act, q: St); greatest predicate Bisim(p, q) }`: every a-step of either side is matched by an a-step of the other side into a Bisim pair. Also frozen: `ghost predicate CanDo(p, w: seq<Act>)`, which says p can perform the finite trace w (decreases |w|). In the abstract module the learner proves `Trans(p, q, r)`, a `{:induction false}` greatest lemma (Bisim(p, q) && Bisim(q, r) ==> Bisim(p, r)), and `Sound(p, q, w)`: Bisim(p, q) && CanDo(p, w) ==> CanDo(q, w). Frozen `module Vending refines LTS` has actions Coin|Tea|Coffee and one state datatype holding three vending machines: P0 = coin.(tea + coffee); Q0 = coin.tea + coin.coffee (the choice is made at the coin); and R0 = coin.(tea + coffee) built with a redundant duplicate state (coin leads to R1 or R1x, both offering tea and coffee). The learner proves `PR(): Bisim(P0, R0)`, `TraceEq(w): CanDo(P0, w) <==> CanDo(Q0, w)` and `NotBisim(): !Bisim(P0, Q0)`.
- **Constructs:** bisimulation as a greatest predicate with existential successors, witness extraction outside the co-lemma (let-such-that ghost functions), coinduction up to a learner-chosen relation, induction on finite traces, distinguishing a concrete pair by unfolding a greatest predicate, {:isolate_assertions}
- **Milestones:**
  1. MatchR(p, q, a, p'): (q': St) requires Bisim(p, q) && Step(p, a, p') ensures Step(q, a, q') && Bisim(p', q') as a ghost function with let-such-that, and the symmetric MatchL
  2. Rel(p, r): a relation with Rel(P0, R0), and RBisim(p, r): Rel(p, r) ==> Bisim(p, r) as a {:induction false} greatest lemma with explicit successor witnesses
  3. Dead(p, w): p has no steps ==> (CanDo(p, w) <==> w == [])
  4. NotBisim: assume Bisim(P0, Q0), match Q0 -coin-> Q1 by P1, then P1 -coffee-> P3 has no match from Q1
- **Notes:** New. It merges and replaces the draft's DFA-equivalence hard, which had only deterministic bisimulation plus a counterexample, overlapping the Gray medium. Solution path (probed r14e at 5M, 102 verified). TRAPs, all probed: (1) inside the greatest lemma, `var q' :| ... && Bisim(p', q')` does not discharge the co-call's precondition (r11b), so take witnesses from MatchR/MatchL; (2) `:|` statements in an abstract-module lemma crash Dafny 4.11 once Vending refines it (r10b/r13), so the witnesses are ghost functions; (3) Trans and Sound run out of resource unless marked `{:isolate_assertions}` (r14 vs r14b). Classic CCS fact: trace equivalence does not imply bisimilarity. Domain: protocol and process equivalence. Coordinate with topic 08 (automata), which may plan DFA equivalence.

#### H065 · Diverging loops by coinduction

`coinductive_divergence` · hard · 60-120 min

- **Spec:** Frozen tiny language with one int register: `datatype Cmd = Inc | Dec | Seq(c1: Cmd, c2: Cmd) | While(nonneg: bool, body: Cmd)`, where the guard is x >= 0 if nonneg and x < 0 otherwise. Also frozen: a fuel-bounded big-step evaluator `Eval(c, x, f: nat): Option` (None = out of fuel; decreases f, c); `ghost predicate Halts(c, x, y) = exists f: nat :: Eval(c, x, f) == Some(y)`; and `greatest predicate Diverges(c, x)`. Inc and Dec never diverge. Seq diverges if c1 diverges, or if c1 halts at some z and c2 diverges from z. While diverges if the guard holds and either the body diverges, or the body halts at some z and the loop diverges from z. The learner proves three lemmas. CountUp, a `{:induction false}` greatest lemma: `x >= 0 ==> Diverges(While(true, Inc), x)`. Nested, also a `{:induction false}` greatest lemma: `x >= 0 ==> Diverges(While(true, Seq(Dec, While(false, Inc))), x)`. Exclusive: `Eval(c, x, f).Some? ==> !Diverges(c, x)`.
- **Constructs:** greatest predicate as divergence (gfp semantics), greatest lemma with explicit existential witnesses, fuel monotonicity by induction, mixing induction (fuel) with a greatest predicate
- **Milestones:**
  1. Mono(c, x, f, f'): f <= f' && Eval(c, x, f).Some? ==> Eval(c, x, f') == Eval(c, x, f) (decreases f, c)
  2. BodyHalts(x): x >= 0 ==> Halts(Seq(Dec, While(false, Inc)), x, if x == 0 then 0 else x - 1)
  3. Nested as a co-lemma: requires x >= 0, witness from BodyHalts, corecursive call at the new register value
  4. Exclusive by induction on (f, c), using Mono to align the fuel of any other halting witness
- **Notes:** Solution path (probed: p25_div at 5M for CountUp, Mono and Exclusive; r16_nested for BodyHalts with explicit fuel 2 or 0 plus Nested `{ BodyHalts(x); Nested(if x == 0 then 0 else x - 1); }`, where the empty body fails). TRAP, and the reason for the fuel evaluator: a greatest predicate whose body mentions a least predicate does not unfold (p24). Divergence (never halts) is the gfp and a safety-style property. No termination or fairness claims are made about any program. Coordinate with topic 08 (languages and compilers), which owns big-step semantics but not coinductive divergence.

#### H066 · Lifting step refinement to infinite traces

`trace_refinement_lifting` · hard · 45-90 min

- **Spec:** Frozen `module StreamM { codatatype Stream<T> = Cons(head: T, tail: Stream<T>) }` and a generic `abstract module Refinement` (import opened StreamM). It declares types L and H; LInit, LNext, HInit and HNext; Abs and Inv; the bodiless obligations `InitRefines(s): LInit(s) ==> Inv(s) && HInit(Abs(s))` and `StepRefines(s, s'): Inv(s) && LNext(s, s') ==> Inv(s') && (HNext(Abs(s), Abs(s')) || Abs(s) == Abs(s'))`; greatest predicates `LTrace(t: Stream<L>)` and `HTrace(t: Stream<H>)` (HTrace allows stutters); and the corecursive `MapAbs(t)`. Inside the abstract module the learner proves the generic theorem `Behaviour(t): LInit(t.head) && LTrace(t) ==> HInit(MapAbs(t).head) && HTrace(MapAbs(t))`. Frozen `module PerCpuCounter refines Refinement { type L = seq<nat>; type H = nat }` instantiates it with 3 per-CPU counters: one CPU increments its slot, or a reader stutters; Abs = the sum; HNext = +1. Here the learner writes Inv and the bodies of InitRefines and StepRefines, and proves the corollary `forall n: nat :: Nth(MapAbs(t), n) <= Nth(MapAbs(t), n + 1)` for every t with LInit(t.head) && LTrace(t).
- **Constructs:** generic theorem over an abstract module, discharging bodiless lemma obligations in a refinement, greatest lemma with a strengthened precondition (Inv instead of LInit), corecursive MapAbs, from a coinductive trace to a per-cycle fact by induction
- **Milestones:**
  1. Lift(t): Inv(t.head) && LTrace(t) ==> HTrace(MapAbs(t)) as a {:induction false} greatest lemma (the generalization of LInit to Inv)
  2. MapAbsUnfold(t): MapAbs(t).head == Abs(t.head) && MapAbs(t).tail == MapAbs(t.tail)
  3. SumUpdate(s, i): |s| == 3 && i < 3 ==> Sum(s[i := s[i] + 1]) == Sum(s) + 1
  4. HTraceMono(t, n): HTrace(t) ==> Nth(t, n) <= Nth(t, n + 1) (induction on n, with HNext = +1 or stutter)
- **Notes:** Solution path (probed: p8_traces at 5M). `Lift = StepRefines(t.head, t.tail.head); Lift(t.tail);` verifies. With an empty body it fails twice, once in the abstract module and once in the refined copy, because inherited bodies are re-verified per refinement. `type L` needs no (!new). No `:|` is needed in the abstract part; it would crash Dafny 4.11. PerCpuCounter's own lemmas may use it. This is the capstone that joins modules, refinement and coinduction, and it is placed last.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| abstract module with bodiless functions/predicates/types; module refines it with bodies; inherited ensures re-checked | yes | e1_counter.dfy: CounterSpec + NatCounter with `Zero(): C { 1 }` -> 'postcondition could not be proved' at the abstract ensures (4 verified, 1 error); e1b with `{ 0 }` -> 5 verified, 0 errors. Drafter p1_refine.dfy MapSpec/AssocList also verifies. |
| refining function adding requires | **no** | r2_ref.dfy (re-verified): `ghost function Abs(q: Q): seq<int> requires Inv(q) { q }` in a refining module -> `Error: a refining function is not allowed to add preconditions`. Workaround: `if Inv(q) then ... else []`. |
| decreases on a refining function / recursion in a refined function (CORRECTED) | **no** | r3_dec.dfy: `function Len(q: seq<int>): nat decreases \|q\|` refining -> `Error: decreases clause on refining function not supported`. BUT r3b_dec.dfy: the same recursion without decreases verifies (1 verified) when the parameter is seq<int> in the abstract signature too. r3c_dec.dfy: `function Get(m: M, k)` with `type M` abstract, refined to seq<(int,int)>, recursing on m[1..] -> `decreases clause might not decrease`. So the failure is specific to recursion on a parameter of abstract type; the helper-function workaround (drafter p1_refine.dfy `Look`) verifies. |
| refining declarations must keep the abstract parameter names | **no** | r6_shard.dfy: abstract `function Remove(m: M, k: int)` refined as `function Remove(t: M, k: int): M { t[H(k) := ...] }` -> `Error: unresolved identifier: t` (57 resolution errors); renamed to m in r6b_shard.dfy -> 19 verified, 0 errors. |
| abstract module that refines MapSpec AND has an abstract import of MapSpec (functor), instantiated twice including nested | yes | r6f_shard.dfy: `abstract module Sharded4 refines MapSpec { import B : MapSpec  type M = seq<B.M> ... Interp(m) := map k \| k in Keys(m) && k in B.Interp(m[H(k)]) :: B.Interp(m[H(k)])[k] }`, `module ShardedBox refines Sharded4 { import B = MapBox }`, `module Sharded16 refines Sharded4 { import B = ShardedBox }` -> 16 verified, 0 errors at 5M; all op bodies verify with no proof once Interp is right. Mutation r6c (Put into shard 0) fails. |
| datatype declared inside an abstract module is a distinct type per refinement | **no** | r6g_shard.dfy: Option declared inside MapSpec, `Get(m,k): Option { B.Get(m[H(k)], k) }` -> `Function body type mismatch (expected Sharded4.Option, got Sharded4.B.Abs.Option)`. Fix r6f: `module Opt { datatype Option = None \| Some(v: int) }` + `import opened Opt` in MapSpec -> verifies. |
| `:\|` statement in an inherited lemma body (abstract module that is refined) | **no** | r13a/r13b/r13d.dfy: `abstract module A { type St(!new) ghost predicate P(q: St) lemma Pick() requires exists q :: P(q) ensures exists q :: P(q) { var q :\| P(q); } } module B refines A {...}` -> `Encountered internal compilation exception: Object reference not set to an instance of an object` (NullReferenceException in FunctionCallExpr.get_SubExpressions). r13e: let-such-that in a ghost function in the same setting -> 1 verified. r13f/r13g: `:\|` in a method, or over set<int>, verify. r7c: `var i: nat :\| Step(s, s', i)` in the refining module's own lemma works. |
| greatest predicate + greatest lemma; {:induction false} needed for stubs to fail | yes | r1_co.dfy: `greatest lemma {:induction false} FromInc(n) ensures Inc(From(n)) {}` -> postcondition error; r1b: the same without the attribute and empty body verifies (auto-coinduction), and `{ FromInc2(n+1); }` with the attribute verifies (2 verified). |
| nondeterministic simulation/bisimulation co-lemmas with existential successors (Trans), ORDINAL-free | yes | r11b.dfy: `var q' :\| Step(q, a, q') && Sim(p', q'); assert Sim(p', q'); Trans(p', q', r');` inside the greatest lemma -> 'a precondition for this call could not be proved' although the assert passes. r11c.dfy: witness via ordinary `lemma Match(...) returns (q')` -> Trans verifies, empty TransE fails. r14_lts.dfy (two-sided Bisim in abstract LTS, witnesses via let-such-that ghost functions MatchR/MatchL) -> Trans and Sound 'out of resource'; r14b with `{:isolate_assertions}` -> 51 verified, only the intended empty NotBisimE fails. |
| concrete bisimulation instance in a refining module: relation co-lemma, trace equivalence, non-bisimilarity | yes | r14e.dfy: `module Vending refines LTS` with 12-state datatype; `greatest lemma {:induction false} {:isolate_assertions} RBisim(p, r) requires Rel(p, r) ensures Bisim(p, r)` with explicit successor witnesses, `PR(): Bisim(P0, R0)`, `TraceEq(w): CanDo(P0, w) <==> CanDo(Q0, w)` (case split on \|w\| with a Dead lemma), `NotBisim(): !Bisim(P0, Q0)` via MatchL/MatchR -> 102 verified at 5M; only the intended empty NotBisimE fails. |
| generic safety-as-gfp theorems in an abstract module (both directions) and instantiation with a lambda invariant | yes | r7b_gfp.dfy: `greatest predicate SafeFrom(s) { Safe(s) && forall s' :: Next(s, s') ==> SafeFrom(s') }`; `InvSafeFrom(s, Inv: S -> bool)` (forall s' \| Next(s, s') + co-call), `SafeFromRuns(r)` (induction, decreases \|r\|), `RunsSafeFrom(s)` (prepend s to each run, co-call) -> 7 verified at 5M; empty InvSafeFromEmpty fails; closure under Next verifies with an EMPTY body (so not used as a spec lemma). r7c: `module Spin3 refines Safety` (3-thread test-and-set) calls `InvSafeFrom(s0, x => Inv(x))` and SafeFromRuns -> verify; only the learner's InvStep (needs witness + case split, cf. drafter p31_spin.dfy) is left. |
| nat-indexed prefix equality ==#[k] and (forall k: nat :: s ==#[k] t) ==> s == t (ORDINAL-free) | yes | drafter p4_prefix.dfy re-run at 5M -> 10 verified, 0 errors. |
| prefix predicate P#[k] with nat k | **no** | drafter p3_co.dfy: `Increasing#[k]` -> `expected ORDINAL, found nat`; excluded by the modeling rules. |
| greatest predicate whose body mentions a least predicate | **no** | drafter p24_unf.dfy re-run: the unfolding lemmas fail (3 postcondition errors). Fuel evaluator workaround p25_div.dfy re-run at 5M -> 5 verified (CountUp, Mono, NotBoth/Exclusive). |
| divergence co-lemma with an existential halting witness (nested loop) | yes | r16_nested.dfy: `BodyHalts(x)` (explicit fuel 2 or 0) + `greatest lemma {:induction false} Nested(x) requires x >= 0 ensures Diverges(While(true, Seq(Dec, While(false, Inc))), x) { BodyHalts(x); Nested(if x == 0 then 0 else x - 1); }` -> 3 verified at 5M, empty NestedE fails. |
| codatatype Colist with Nil: finite append by induction, infinite append by coinduction | yes | r5_colist.dfy / r5b.dfy: `codatatype Colist<T> = Nil \| Cons(head: T, tail: Colist<T>)`, `greatest predicate Infinite`, `AppInf: Infinite(a) ==> Append(a, b) == a` with `{ AppInf(a.tail, b); }` verifies, empty fails; `AppFin: Append(FromSeq(xs), FromSeq(ys)) == FromSeq(xs + ys)` needs induction plus `assert xs + ys == ys` / `(xs + ys)[1..] == xs[1..] + ys` (auto-induction version fails); `FinNotInf`, `AppInfR` verify. |
| stream merge: sortedness co-lemma, bounded completeness with a stream-dependent lexicographic decreases, no-invent by induction | yes | drafter p13_merge.dfy: MergeSorted verifies (case split, two co-calls). r9_merge.dfy: `lemma {:induction false} Complete(a, b, i) requires Sorted(a) && Incr(b) ensures exists n: nat :: n <= Bound(a, b, i) && Nth(Merge(a, b), n) == Nth(a, i) decreases i, Nth(a, i) - b.head` with HeadLe -> verifies at 5M, empty fails. r17_noinv.dfy: NoInvent by induction on n -> verifies, empty fails. |
| named export sets, provides makes a datatype opaque, reveals exposes it, import A`E | yes | drafter p2_export.dfy re-run at 5M -> 7 verified, 0 errors (p2b field access through Public fails as recorded). |
| replaceable module / replaces, contract inherited, one replacement only | yes | drafter p34_repl.dfy re-run -> 8 verified; p35_repl2.dfy -> `Error: a replaceable module may only be replaced once`. |
| const refinement (const Cap: nat refined to := 4), free-running ring indices | yes | drafter p37_ring_fr.dfy re-run at 5M -> 12 verified, 0 errors. |
| generic method in an abstract module calling an abstract method, inherited by a refinement | yes | r15b.dfy: `method AllocPair` with body in `abstract module Allocator` calling bodiless `Alloc`, `module FreeList refines Allocator { type A = seq<nat> ... }` -> 5 verified, exit 0. |
| `set i: nat \| i < 8` in a frozen ensures | **no** | r15_alloc.dfy: `ensures Inv(Init()) && Free(Init()) == set i: nat \| i < 8` -> `Warning: Could not find a trigger for this quantifier` and `Compilation failed because warnings were found` (exit 2). r15b with `{0, 1, 2, 3, 4, 5, 6, 7}` -> exit 0. |
| iset / imap comprehensions; `iset x: int \| true` warning | yes | e3_iset.dfy / e3c_iset.dfy: Evens, Odds, `imap x: int \| true :: x * x`, `Evens * Odds == iset{} && forall x :: x in Evens + Odds`, imap update lemmas -> verify, exit 0; stub `iset{}`/`imap[]` fails. r4c.dfy: `S == iset x: int \| true` inside a predicate -> no-trigger warning, exit 2 (the same text as a ghost const initializer gives no warning, r4_iset.dfy). |
| first corecursive stream easy (Alternate) | yes | e2_stream.dfy: `Alternate(a, b) = Cons(a, Alternate(b, a))`, unfold lemma and `Nth(Alternate(a, b), 3) == b` verify with empty bodies; placeholder `Cons(a, Alternate(a, b))` fails both (e2b). |
| drafter probes for bv8 bitmap, Gray code, watermark, railroad, sparse memory, assoc-list Size, trace lifting | yes | re-run at --resource-limit 5000000: p9_bv 12 verified; p38_gray2 5 verified + intended naive failure; p28_wm 6 verified + intended naive failure; p17_rail 5 verified; p27_sparse 10 verified + intended empty Canon failure; p12_size 5 verified + intended SizeAuto failure; p8_traces 5 verified. No warnings in any drafter probe (grep -c Warning = 0). |

**Open questions for the topic pilot:**

- Hard count is 6, not 7. Three draft hards were removed: write-back cache (duplicate of topic 17 M154; topic 17 also assigns direct-mapped cache refinement to topic 10), hash buckets (duplicate of topic 13 M108 and topic 04 H029; its functor version proved automatic, so it became a medium), and Peterson (shared-memory mutual exclusion belongs to topic 20, and its Init/Next/Abs refinement technique is already taught in topic 11 M081/M082). Two new hards were added: merging event streams and safety as a gfp. If topic 20 does not take Peterson, it could return here as a 7th hard: `module Peterson refines Refinement` from trace_refinement_lifting, where the learner writes Inv and StepRefines (draft probe p16 verifies Inv at 5M).
- Overlap with H04 (circular buffer class): the ring-buffer medium is functional module refinement with free-running producer/consumer indices, and has no class, Repr or head/count. Is that distinct enough, or should H04 also move into this topic?
- Should absorbed M41 (Functional queue) stay verbatim, or be restated as `module TwoListQueue refines QueueSpec` so that it shares the abstract-module pattern? Restating it changes a frozen spec and needs a refreeze.
- Dafny 4.11.0 crashes (NullReferenceException) on a `:|` statement in an inherited lemma body of a refined abstract module (probes r13a/b/d). Every problem here avoids it, and guides/cheatsheets must too. Should it be reported upstream and listed in dafny/ANNOTATION_EFFECTS.md as a known trap? A learner who writes `:|` in the abstract part gets a crash, not an error message.
- `{:isolate_assertions}` is needed by the bisimulation hard (otherwise out of resource at 10M). It is not on DESIGN §5's forbidden list. Confirm the checker accepts it in solutions and that guide_sync handles per-assertion splitting.
- Checker interaction: a refining module inherits contracts that do not appear in its text. Freezing the abstract module region protects them, but a learner can still add stronger ensures in the refinement, which is harmless. An error in an inherited body is reported once per refining module (sometimes 2-3 times with nested instantiations such as Sharded16), so guide_sync checkpoints and experiment rows must count the duplicates.
- Easy warm-ups: the catalog's tour puts topic warm-ups in dafny/easy/ with new E IDs. Confirm the three warm-ups here get E IDs in that sequence.
- replaceable modules: guide.dfy lives in `module <ID>Guide`. A guide that demonstrates `replaces` must declare its own placeholder, because a second replacement of the problem's module would be an error if both files were ever verified together. Each file is checked separately today.
- Coordinate with the empty topic catalogs: topic 08 (automata) may plan DFA/NFA equivalence (the bisimulation hard is the coinductive version), and topic 10 (computer architecture) may plan Gray counters or hardware equivalence (gray_counter_bisimulation).

<details><summary>Reviewer's changes to the draft</summary>

- Re-verified feature claims and corrected one. 'The default decreases fails on a recursive body in a refined function' is only true when the recursion is on a parameter whose type is abstract in the parent module (r3b passes, r3c fails). The modeling rule and the assoc-list notes now say this precisely.
- New verified traps added to features_checked and to the modeling rules: refining declarations must keep the parameter names (r6); a datatype declared inside an abstract module is a different type per refinement, so shared Option goes in a separate module (r6g); `:|` in an inherited lemma body crashes Dafny 4.11 (r13); `:|` inside a greatest lemma does not discharge the co-call's precondition (r11b); two-sided bisimulation needs {:isolate_assertions} (r14b); `set i: nat | i < 8` in an ensures gives a no-trigger warning (r15). The iset warning appears in function, predicate and ensures bodies, but not in ghost const initializers (r4 vs r4c).
- iset_imap_basics: the draft lemma `Evens * odd-set == iset{}` passed with the stub `Evens := iset{}`, which violates 'each spec region fails on its own'. It was replaced by `Evens * Odds == iset{} && forall x :: x in Evens + Odds`, with Odds frozen (probed).
- Dropped write_back_cache_refines_memory (hard): it duplicates topic 17 M154 'Write-back cache refines memory', and topic 17's scope assigns direct-mapped cache refinement to topic 10.
- Reshaped hash_buckets_refine_map (hard) into sharded_map_functor (medium): the bucket version duplicates topic 13 M108 (4 buckets, k % 4, map abstraction) and topic 04 H029. A functor `abstract module Sharded4 refines MapSpec { import B : MapSpec }` is topic-specific. Probe r6b/r6f showed that every operation verifies with no proof once Interp is right, so the honest tier is medium.
- Dropped spinlock_refines_mutex (medium) and peterson_refines_mutex (hard) as standalone problems. Plain Init/Next/Abs stuttering refinement and invariant discovery is topic 11's (M081, M082), and shared-memory mutual exclusion belongs to topic 20. The 3-thread test-and-set spinlock survives as the instance in the new safety_as_greatest_fixpoint hard, where it exercises the topic's mechanism (a generic theorem instantiated by refinement).
- Dropped abstract_import_packet_filter (medium): its 'two bitmap/seq set implementations plus a client via abstract import' duplicated the allocator hard's 'two implementations plus a client'. sharded_map_functor now introduces abstract imports, with two frozen instantiations including a nested one.
- Merged dfa_equivalence_bisimulation (hard) into the new process_equivalence_bisimulation (hard). It now covers nondeterministic bisimulation with existential successors, transitivity, soundness for finite traces, a positive relation-based proof, and the classic trace-equivalent but not bisimilar vending machines (probed r14e at 5M).
- Added merging_sorted_event_streams (hard): MergeSorted co-lemma, NoInvent by induction, and bounded completeness with a stream-dependent lexicographic decreases (probed p13, r9, r17). Completeness is stated with an explicit index bound to stay within safety.
- Added safety_as_greatest_fixpoint (hard): the generic gfp characterization of safety in both directions (an invariant implies the gfp, and the gfp is equivalent to 'all finite runs safe') over nondeterministic Next, instantiated with the 3-thread spinlock (probed r7b/r7c). The trivial closure lemma verifies with an empty body, so it was left out of the spec.
- Added colist_packet_stream_append (medium): a codatatype with Nil, where the learner must choose between induction (AppFin) and coinduction (AppInf, AppInfR, RepInf) (probed r5/r5b).
- block_allocator_two_impls: fixed the frozen Init ensures to use a literal set (the draft's `set i: nat | i < 8` is a warning, hence an error); moved AllocPair into the abstract module as a generic method verified per refinement (probed r15b) instead of an abstract-import Driver; replaced the automatic SetBitUsed milestone; retimed to 45-90 min.
- railroad_crossing_always_safe: removed SafeNotInductive, which duplicates topic 11 E065; added explicit InvInit, InvStep and InvSafe obligations.
- Absorbed problems: M31 (Modules) and M41 (Functional queue) are present with existing_id and their current titles, with frozen specs unchanged.
- Teaching order: 3 easy, then medium (modules, exports, replaceable, M41, assoc list, ring, functor, sparse memory, then the coinduction mediums), then hard (allocator, merge, gfp safety, bisimulation, divergence, trace lifting as the capstone). Totals: 3 easy, 13 medium, 6 hard.

</details>
