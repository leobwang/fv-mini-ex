# Dafny 15 · Security and sandboxing

Catalog section for `dafny/medium|hard/15_security_and_sandboxing/` (warm-ups in `dafny/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../dafny.md`](../dafny.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (written by the topic pilot, BUILD_SPEC §8.1)

- **Files and layout:** easy files go in `dafny/easy/E1NN_slug/`; medium and hard in `dafny/{medium,hard}/15_security_and_sandboxing/XNNN_slug/`. Each folder holds exactly `problem.dfy`, `solution.dfy`, `guide.dfy` and `cheatsheet.md`. There are no imports, no stdlib and no `module` around the problem: declarations are top-level between `// BEGIN SPEC` and `// END SPEC`. The guide is wrapped in `module <ID>Guide { … }`. A medium cheatsheet links `../../../ANNOTATION_EFFECTS.md`; an easy one links `../../ANNOTATION_EFFECTS.md`.
- **problem.dfy order:** header `// ID | Title | time | tags` (append `[Rnn]` when the problem is shared) → `GOAL` → `GUIDE` (entries R1–Rk) → `/* SKELETON · <Name>` → spec → stub → `HINTS` H1–H3 after the spoiler banner. A function stub returns a wrong value that type-checks, followed by `// TODO` (`cur // TODO`, `a // TODO`). A lemma or method stub is an empty body. In solution.dfy the key line carries a `// WHY: …` comment.
- **Shared declarations (copy them byte for byte, never re-word):**
  - Path model, from M172's spec block: `datatype Seg = Dot | Up | Name(n: string)`, `ghost function Step` (the match body, with the root clamp `if |cur| == 0 then [] else cur[..|cur| - 1]`), `ghost function Resolve(cur, p) decreases |p|` (a front-to-back fold: `Resolve(Step(cur, p[0]), p[1..])`), `ghost function Classify(c: string): Seg`, and `ghost function Parse(raw)` as `seq(|raw|, i requires 0 <= i < |raw| => Classify(raw[i]))`. Include `ghost predicate Clean` too when the problem needs it.
  - Only E120 has the non-ghost, ensures-specified `Step`. Every later problem copies the ghost version from M172.
  - `Jail`/`JailStep` (M173) and the front-recursive `Depth`/`Beneath` (M174) are defined by their first problem. H103 copies those lines verbatim.
  - Landlock, from E121 including its comment line: `datatype Right = Execute | WriteFile | ReadFile | ReadDir`, `datatype Rule = Rule(parent: seq<string>, access: set<Right>)` and `Granted` = `set x, i | 0 <= i < |rules| && rules[i].parent <= path && x in rules[i].access :: x`. Always write the prefix test as `parent <= path`.
  - Lattice, from E122: `datatype Level = Low | Left | Right | High` and `predicate Flows(a, b) { a == Low || b == High || a == b }`. M181 reuses it. H108 declares its own two-point `Low | High` lattice.
- **Ghost spec, compiled code:** spec functions that methods are checked against are `ghost`, so code tests the raw data (string literals, fields) itself. `if Clean(c) { r := … }` is rejected before verification with "assignment to non-ghost variable is not allowed in this context". The GOAL says so.
- **Loop shape for a fold spec:**
  - Use the done + remaining invariant `F(state, M(input)[i..]) == F(init, M(input))`. It needs no assert.
  - The prefix form `state == F(init, M(input)[..i])` is "not maintained" for a front fold.
  - The form `M(input[i..])` needs `assert M(input[i..])[1..] == M(input[i + 1..]);`.
  - Sequence stack: push `r + [c]`, pop `if |r| > 0 { r := r[..|r| - 1]; }`. Without the guard: "upper bound below lower bound or above length of sequence".
- **Measured automation facts:**
  - A predicate over a finite enum is decided by an empty lemma body (JoinIsLub `{}`). A wrong function then shows as a postcondition error on the lemma, and the related location inside `Flows` (at `a == b`) is misleading.
  - Comprehension membership never gets a witness invented. You must write the term, e.g. `assert (rules + [r])[i] == rules[i];`.
  - A `:|` predicate must copy the comprehension's range with the bound check first. Otherwise you get "index out of range" or "cannot establish the existence of LHS values".
  - `s[i..][1..] == s[i+1..]` and `s[|s|..] == []` are known automatically.
  - Two different string literals are known to differ, and `w != ""` gives `|w| > 0`.
  - Put `{:induction false}` only on lemmas that are inductive.
- **Models not yet exercised by the pilot (follow the catalog Modeling rules exactly):**
  - Crash, for M177/H106: durable steps are atomic and a crash may fall between any two, including during recovery. Recovery is stated with the frozen `Run`/`Rollback` over `ops[..k]`, not with a §13 `Crash(s)` function.
  - Leakage, for M182: a ghost `trace` is appended only by the frozen `Read`, and contents are visible to specs only through the ghost `Cells()`. The storage and trace fields go on the BANNED line. The GOAL says the leakage model is the address trace only.
  - Information flow: 2-safety `LowEq` over two runs with equal fuel, termination-insensitive.
  - Attackers are universally quantified inputs or schedules `seq<bool>`, and the GOAL lists their moves.
- **Guide placeholders:** never use the problem's objects (no `Seg`, path, `Rule`, `Right`, `Level` or string path in a guide). The pilots used:
  - E120: a ticket queue `Cmd = Wait | Serve | Join(id)`.
  - E121: `Pos(s)` and `Box(open, items)`/`Visible`.
  - E122: `Grant = NoGrant | Net | Disk | Gpu | AllGrant` with `Sub`.
  - M172: `Walk` (an int fold clamped at 0), `Sign`, `Neg`, and `Op = Skip | Undo | Push(v)` with `Do`/`Replay`.
  - Reuse these families for the same construct (Grant/Sub for lattices and rights, Op/Replay for logs and folds). The W entry is the exercise with one change, named in the cheatsheet ("the exercise is W1 with …").
- **SKELETON phrasing:**
  - Numbered steps, with the R/W entries flush right.
  - Then `Checkpoints.`, quoting Dafny's exact message ("a postcondition could not be proved on this return path", "this invariant could not be proved to be maintained by the loop", "possible violation of postcondition of forall statement") and the clause or related location it points to.
  - Cover the stub plus each typical wrong variant. Every checkpoint must be reproduced on a scratch copy.
- **Learner feedback, to apply from M173 on:**
  - M172 took about 10 minutes with 1 check run and no hints. The learner rated it closer to an easy: the SKELETON plus the cheatsheet Traps spelled out every invariant.
  - For later mediums, the SKELETON names each invariant's role ("finishing from here gives the answer", "every stacked item is clean") and the entry that teaches it, never the problem-specific formula.
  - Traps describe the failing form and its error, not the fixed line for the exercise. The exact formulas stay in H3 only.
  - When the order of branches or tests matters, or one order is clearly simplest (e.g. test `".."` first), the SKELETON says so.


**Scope:** Topic 15 teaches security properties a sandbox relies on, stated as Dafny safety specs: path containment (canonicalization, chroot, openat2 RESOLVE_BENEATH / RESOLVE_IN_ROOT with symlinks), Landlock-style allow-list layers, a rollback log for an agent's patches and its crash recovery, a type-checking bytecode verifier, capabilities (CHERI provenance, seL4-style revocation), mandatory access control (Bell-LaPadula over a compartment lattice), information flow (dynamic taint, Volpano-Smith noninterference), address-trace obliviousness, and a TOCTOU race. It stays at the model level: no cryptography, no probabilistic security, no liveness or termination claims, and no real kernel code. General interpreter and compiler correctness belongs to topic 08. Database logging, ARIES and CLR-based recovery belong to topic 14, so the rollback problems here are about undoing an untrusted agent's file patches, not about transactions. Every problem here proves a security property of the machine: it never gets stuck, refs cannot be forged, paths cannot escape, data cannot leak, rights cannot be amplified.

**Libraries and features:** Dafny 4.11.0 core only (no standard library import): datatypes (including a recursive datatype nested inside a map), seq/set/map/multiset, the seq prefix operator `<=`, set and map comprehensions, function-typed values (`string -> int` stores, `nat -> Level` labellings), classes with a ghost trace field and ghost accessor functions (oblivious problem), `{:induction false}`, `for`/`while` loops, `:|`, lexicographic `decreases`.

**Modeling rules** (every problem in this topic states these):

- Paths are seq<string> component lists. Raw input is already split on '/', so '//' gives the component "". "" and "." mean Dot, ".." means Up, and anything else is Name(n). Up at the filesystem root stays at the root (POSIX: /.. = /). 'p is under root' is the Dafny seq prefix `root <= p`. Shared datatype: `datatype Seg = Dot | Up | Name(n: string)`. There is no cross-file import, so every path problem declares Seg/Step/Resolve/Depth again inside its own spec region, byte-identical to the warm-up's.
- File trees are `map<seq<string>, seq<int>>` (path to contents). Directories are implicit. Only the TOCTOU problem has inodes: an explicit name-to-inode map and an inode-to-owner map. Only the symlink problem has node kinds: `Dir | File | Link`.
- Access rights are finite enumerations (`datatype Right = Execute | WriteFile | ReadFile | ReadDir`, the Landlock ABI v1 filesystem subset) and access sets are set<Right>. Each real mechanism is reduced to a NAMED subset that the GOAL states: Landlock ABI v1 LANDLOCK_RULE_PATH_BENEATH rules plus layering by landlock_restrict_self; openat2 RESOLVE_BENEATH / RESOLVE_IN_ROOT; the JVM type-checking verifier with StackMapTable frames (JVMS 4.10.1) reduced to 11 instructions; CHERI ISAv9 CSetBounds/CAndPerm/CIncOffset/CClearTag/CLC/CSC without compressed bounds, sealing or otypes; the seL4 capability derivation tree reduced to Mint and Revoke; Bell-LaPadula simple-security and liberal *-property with fixed levels (tranquility).
- Fixed small machine constants are named consts frozen in the spec: MaxStack = 8, NumLocals = 4, NumFields = 2, NRegs = 4 (used by both the CHERI and the taint machine), MAXSYMLINKS = 40 (the Linux value). General sizes appear only as parameters of hard problems.
- Attackers are universally quantified inputs: arbitrary op sequences, arbitrary input values, and arbitrary schedules `seq<bool>` (true = victim step, false = next attacker move). Each problem lists what the attacker can do. Example: rebind a name to an existing inode, but not chown (_POSIX_CHOWN_RESTRICTED).
- Concurrency is interleaving of atomic steps. The atomic steps are the cases of a frozen step function. Per BUILD_SPEC §5.7, a medium state-machine problem freezes its Inv. A hard one freezes only Init/Next/Safety and declares Inv outside the spec as a hole (`true // TODO`). Its SKELETON names the roles of Inv's conjuncts, never their formulas.
- Crash model (rollback problems): every durable step is atomic and there are no torn writes. The durable steps are 'append undo record', 'apply op', 'apply one undo during recovery' and 'truncate log'. The log is truncated only after recovery finishes. A crash may happen between any two durable steps, including during recovery, and any number of times. After a crash, the disk state is exactly what the durable steps so far produced.
- Execution is a total small-step function with explicit Stuck and Halted states, iterated n times (fuel). Safety is stated for all n. 'Never gets stuck' means: for all n, Run(n) is not Stuck. There are no liveness or termination claims. Big-step semantics with loops take fuel and return Option, and theorems assume the runs return Some.
- Information flow is stated as 2-safety: two runs from low-equivalent starts that both finish (same fuel) end low-equivalent. It is termination-insensitive. Levels are finite datatypes with a frozen Flows and Join. The diamond lattice `Low | Left | Right | High` (from the Join warm-up) is used by the lattice warm-up and by Bell-LaPadula. The noninterference hard problem uses the two-point Low/High lattice.
- Leakage (side-channel problem): the observation is a ghost trace of events appended only by the frozen primitive `Read`. Memory contents are visible to specs only through a ghost accessor `Cells()`, so compiled learner code can get values only through `Read`. The storage field and the trace field are on the BANNED line. The leakage model, 'address trace only' (branches and timing not observed), is stated in the GOAL.
- Only int/nat, never floats or bit-vectors. Every spec has a non-triviality clause. That is one of: exact equality with a spec function; ok <==> property (both directions); a completeness clause for monitors ('grants exactly the requests that keep the state secure'); or an explicit counterexample lemma for the insecure variant.
- A recursive spec function whose parameters include a function-typed value or a level that can change in recursive calls (pc := Join(pc, ...)) needs an explicit `decreases` on the structural argument (`decreases c`), written inside the frozen spec. Without it Dafny rejects termination.
- Spec lemmas that Dafny might prove by automatic induction get `{:induction false}` (DESIGN §5), so that the stub fails quickly with a postcondition error instead of running out of resource.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E120 | One path resolution step | easy | 1-3 min |  |
| E121 | Adding a rule never removes access | easy | 2-3 min |  |
| E122 | Join in a diamond security lattice | easy | 2-3 min |  |
| M172 | Canonicalize a raw path | medium | 10-15 min |  |
| M173 | A chroot jail is a virtual root | medium | 12-18 min |  |
| M174 | RESOLVE_BENEATH checker | medium | 10-15 min |  |
| M175 | Landlock layer check | medium | 8-12 min |  |
| M176 | Stacked Landlock layers only restrict | medium | 10-15 min |  |
| M177 | Undo log restores the file tree | medium | 12-18 min |  |
| M178 | Stack-map bytecode checker | medium | 8-12 min |  |
| M179 | Dynamic taint tracking is sound | medium | 12-18 min |  |
| M180 | CHERI capabilities cannot be forged | medium | 8-12 min |  |
| M181 | Bell-LaPadula reference monitor | medium | 15-20 min |  |
| M182 | Oblivious table lookup | medium | 12-18 min |  |
| M183 | TOCTOU: check the fd, not the path | medium | 12-18 min |  |
| H103 | RESOLVE_BENEATH paths cannot escape | hard | 30-60 min |  |
| H104 | RESOLVE_IN_ROOT with symlinks | hard | 40-75 min |  |
| H105 | Compile a Landlock ruleset to a trie | hard | 45-90 min |  |
| H106 | Crash-safe patch rollback | hard | 60-120 min |  |
| H107 | Verified bytecode never gets stuck | hard | 30-60 min |  |
| H108 | Noninterference for a security type system | hard | 60-120 min |  |

#### E120 · One path resolution step

`path_step` · easy · 1-3 min

- **Spec:** Given `datatype Seg = Dot | Up | Name(n: string)`, write the body of `function Step(cur: seq<string>, s: Seg): seq<string>`. The frozen ensures: Dot leaves cur unchanged. Up drops the last component, and at the root (|cur| == 0) gives []. Name(n) appends n. The stub returns cur.
- **Constructs:** match on the sandbox's Seg datatype, seq slice `cur[..|cur|-1]`, the POSIX '/..' = '/' clamp
- **Notes:** Domain warm-up: it introduces Seg and Step, which every path problem declares again byte-identically. Trap: forgetting the |cur| == 0 case gives an index error, not a postcondition error.

#### E121 · Adding a rule never removes access

`landlock_rule_widens` · easy · 2-3 min

- **Spec:** Rights are `Execute | WriteFile | ReadFile | ReadDir` (Landlock ABI v1 fs subset). A path-beneath rule is `Rule(parent: seq<string>, access: set<Right>)`. `Granted(rules, path)` is the frozen set comprehension of the rights of every rule whose parent is a prefix (`<=`) of path. Prove `lemma AddRuleWidens(rules, r, path) ensures Granted(rules, path) <= Granted(rules + [r], path)`.
- **Constructs:** forall statement over set members, `:|` to extract the witness rule index, `(rules + [r])[i] == rules[i]`
- **Notes:** Probed: the empty body fails and the 4-line solution verifies. It introduces Granted and seq prefix, which the layer check, layer stacking and trie problems reuse. GOAL lesson: inside one ruleset the rules are an allow-list, so more rules means more access. Restriction comes only from stacking layers (landlock_layer_stacking).

#### E122 · Join in a diamond security lattice

`security_lattice_join` · easy · 2-3 min

- **Spec:** Levels are `Low | Left | Right | High`, with frozen `Flows(a, b) := a == Low || b == High || a == b` (a diamond: Left and Right are incomparable compartments). Write `function Join(a, b): Level`. The frozen lemma `JoinIsLub(a, b, c)` (empty body, proved automatically once Join is right) says that Join(a, b) is an upper bound of a and b and flows to every common upper bound c.
- **Constructs:** function with case analysis over a finite datatype; a frozen lemma as the specification
- **Notes:** Re-probed: the stub `a` fails the frozen lemma. `if Flows(a,b) then b else if Flows(b,a) then a else High` verifies. The constant `High` fails the 'least' clause. The Level/Flows defined here are reused by bell_lapadula_monitor. The learner must see that Join(Left, Right) is High.

#### M172 · Canonicalize a raw path

`canonicalize_raw_path` · medium · 10-15 min

- **Spec:** Given raw components `raw: seq<string>` (already split on '/'), write `method Canonicalize(raw) returns (r: seq<string>)` with frozen ensures `r == Resolve([], Parse(raw))`, `forall k :: 0 <= k < |r| ==> Clean(r[k])` and `|r| <= |raw|`. Here Parse maps "" and "." to Dot, ".." to Up and anything else to Name, Resolve is the left fold of Step, and Clean rules out "", "." and ".." in the output. It is computed in one pass with a stack.
- **Constructs:** 'done + remaining' invariant `Resolve(r, Parse(raw)[i..]) == Resolve([], Parse(raw))`, seq extensionality `Parse(raw)[i..][1..] == Parse(raw)[i+1..]`, string equality tests
- **Notes:** Probed: the solution verifies with 4 invariants and one extensionality assert. The Clean clause is the domain point: a canonical path can never contain a component the resolver would treat as special. The exact equality rules out trivial outputs.

#### M173 · A chroot jail is a virtual root

`chroot_virtual_root` · medium · 12-18 min

- **Spec:** JailStep clamps Up at the jail root (`if s.Up? && cur == root then cur else Step(cur, s)`), and Jail(root, cur, p) folds it over p. Prove `lemma ChrootIsVirtualRoot(root, p) ensures Jail(root, root, p) == root + Resolve([], p) && root <= Jail(root, root, p)`. In words: resolving inside a chroot gives the same result as resolving in an empty namespace and mounting the result under root.
- **Constructs:** generalized induction lemma (root + c for an arbitrary c), seq slice algebra `(root + c)[..|root + c|-1] == root + c[..|c|-1]`, `decreases |p|`
- **Notes:** Probed: the empty body fails. The generalized helper `Jail(root, root + c, p) == root + Resolve(c, p)` verifies with one assert-by on the Up case. The frozen statement has cur == root, so the learner must find the generalization.

#### M174 · RESOLVE_BENEATH checker

`resolve_beneath_check` · medium · 10-15 min

- **Spec:** Depth(p) counts Name as +1, Up as -1 and Dot as 0, and is defined recursively from the FRONT. `Beneath(p) := forall k :: 0 <= k <= |p| ==> Depth(p[..k]) >= 0` (openat2 RESOLVE_BENEATH: no prefix of the path ever climbs above the start directory). Implement `method CheckBeneath(p: seq<Seg>) returns (ok: bool) ensures ok <==> Beneath(p)` in one pass with a running depth.
- **Constructs:** running-depth loop with a prefix-quantified invariant, snoc lemma `Depth(q + [s]) == Depth(q) + D(s)` (needed because Depth recurses from the front), `p[..i+1] == p[..i] + [p[i]]`
- **Notes:** Probed: the stub `ok := true` fails and the solution with DepthSnoc verifies. Depth recurses from the front on purpose: that forces the snoc lemma, and resolve_beneath_containment uses the same definition. Both directions of <==> rule out a checker that rejects everything.

#### M175 · Landlock layer check

`landlock_layer_check` · medium · 8-12 min

- **Spec:** A layer is `Layer(handled: set<Right>, rules: seq<Rule>)`. Frozen `LayerAllows(l, path, req) := req * l.handled <= Granted(l.rules, path)`: a right the layer does not handle is always allowed, and every handled right requested must be granted by some path-beneath rule on an ancestor. Implement `method CheckLayer(l, path, req) returns (ok: bool, denied: set<Right>)` with one loop that accumulates the granted union. It ensures `ok <==> LayerAllows(l, path, req)` and `denied == req * l.handled - Granted(l.rules, path)` (the rights to report as EACCES).
- **Constructs:** set accumulation invariant `g == Granted(l.rules[..i], path)` over a set comprehension, `for` loop, seq prefix test, final slice `l.rules[..|l.rules|] == l.rules`
- **Notes:** Probed: the comprehension's snoc step is automatic inside the loop. The work is finding the invariant and applying 'unhandled means allowed'. Named subset: Landlock ABI v1 fs rights and LANDLOCK_RULE_PATH_BENEATH only (no refer/truncate rights, no net rules). Tier check while authoring: the loop with its invariant removed must fail.

#### M176 · Stacked Landlock layers only restrict

`landlock_layer_stacking` · medium · 10-15 min

- **Spec:** Frozen `Allows(ls: seq<Layer>, path, req)` holds iff every layer allows (recursion on ls[0], ls[1..]). It models repeated landlock_restrict_self. Prove two `{:induction false}` lemmas: `Allows(ls + [l], path, req) ==> Allows(ls, path, req)` (adding a layer never grants anything), and `multiset(a) == multiset(b) ==> Allows(a, path, req) == Allows(b, path, req)` (the order in which layers were added does not matter).
- **Constructs:** characterization lemma `Allows(ls) <==> forall l :: l in ls ==> LayerAllows(l)` by induction, multiset membership `l in a <==> l in multiset(a)`, reuse of one lemma for two theorems
- **Notes:** Re-probed: both empty bodies fail even without `{:induction false}`. Add the attribute anyway as insurance. The Char-lemma solution verifies (draft). This corrects the brief: adding a RULE widens a layer (easy warm-up), and adding a LAYER narrows the domain (this problem).

#### M177 · Undo log restores the file tree

`undo_log_rollback` · medium · 12-18 min

- **Spec:** The file tree is `FS = map<Path, seq<int>>`. Ops are `Write(p, data) | Delete(p)`, the patches an untrusted agent applies. Undo records are `Restore(p, data) | Remove(p)` and hold the before-image. Frozen `Run(fs, ops)` applies the ops front to back and returns (final fs, log) with log[i] = UndoFor(state before op i, ops[i]), and `Rollback(s, log)` applies undos newest first (recursion on the last element). Prove `{:induction false} lemma RollbackRestores(fs, ops) ensures Rollback(Run(fs, ops).0, Run(fs, ops).1) == fs`.
- **Constructs:** map update/removal and map extensionality, a 'rollback of a cons' lemma `Rollback(s, [u] + rest) == ApplyUndo(Rollback(s, rest), u)` that bridges front-recursive Run and back-recursive Rollback, induction on ops
- **Notes:** Probed: single-op undo is automatic (so it is only a step), the whole-log empty body fails, and the RollbackCons + induction solution verifies. This is the rollback leg of a generate-check-rollback agent loop. There is no crash model here (crash_safe_undo_recovery adds one). Boundary with topic 14: no transactions, no commit records, no redo.

#### M178 · Stack-map bytecode checker

`stack_map_checker` · medium · 8-12 min

- **Spec:** The bytecode is a frozen 11-instruction typed set (PushInt, Pop, Add, Load x, Store x, Jmp t, Jz t, New, GetF f, PutF f, Halt) with a claimed StackMapTable `m: seq<Frame>` giving stack and local types at each pc. Frozen `LocalOk(prog, m, pc)` says instruction pc is type-correct and its successors' frames match. Implement `method CheckStackMap(prog, m) returns (ok: bool, bad: int)` ensuring `ok <==> WellTyped(prog, m)` (sizes, initial frame, LocalOk at every pc). It also ensures that when `!ok && |m| == |prog| && |prog| > 0 && m[0] == InitFrame`, `0 <= bad < |prog| && !LocalOk(prog, m, bad) && forall j :: 0 <= j < bad ==> LocalOk(prog, m, j)` (bad is the FIRST failing pc).
- **Constructs:** loop with early exit and a forall invariant over the checked pcs, a diagnostic witness output with a minimality clause, a match-heavy predicate used as the spec
- **Notes:** Named subset: the JVM type-checking verifier (JVMS 4.10.1). The compiler supplies the StackMapTable frames, so checking is local and linear. No inference, no subtyping, no exceptions or calls. It shares definitions with bytecode_verifier_soundness but only checks; the hard problem proves soundness. The <==> rules out `ok := false`, and the minimality clause makes 'first failing pc' true rather than just claimed.

#### M179 · Dynamic taint tracking is sound

`taint_straight_line` · medium · 12-18 min

- **Spec:** Straight-line register code over NRegs = 4 registers (values seq<int>, taints seq<bool>) with instructions `Src d` (read the next untrusted input and set the taint), `Const d k`, `Add d a b` (taint is the OR of the operands), `Mov d a`, and `Out a`. Out is a sink: a tainted operand sets ok := false, otherwise the value is appended to out. Prove the `{:induction false}` lemma: from the same start state, for any two input sequences i1, i2 of length |p|, if both runs end with ok then their outputs are equal (attacker input never reaches an accepted sink).
- **Constructs:** two-run (relational) induction, a generalized agreement invariant (equal taints, equal out and ok, equal values on untainted registers), datatype update `s.(val := ..., taint := ...)`
- **Notes:** Probed (draft): without `{:induction false}` the empty body runs out of resource, which check.py counts as failing. With the attribute it fails fast. The generalized Agree lemma verifies with one recursive call. The GOAL says that only explicit flows are modelled. There are no branches, so implicit flows are out of scope; noninterference_type_system covers them with a pc label.

#### M180 · CHERI capabilities cannot be forged

`cheri_capability_provenance` · medium · 8-12 min

- **Spec:** Capabilities are `Cap(tag, base, top, addr, perms)`. The ops are CSetBounds (the tag survives only if the new bounds lie within the old, otherwise it is cleared), CAndPerm (intersects perms), CIncOffset (moves addr, bounds unchanged) and CClearTag. A machine with NRegs = 4 and memory `map<int, Cell>` (Data(v) | CapCell(c)) also has StoreData, StoreCap and LoadCap. Stores and loads need a tagged cap with the right permission and addr in [base, top), and loading a Data cell yields an untagged cap. Prove: if every register starts as the same tagged root cap and memory starts empty, then after any instruction sequence every tagged cap in registers or memory has bounds within the root and perms a subset of the root's perms.
- **Constructs:** machine-state invariant over registers AND memory (generalizing from the initial state), induction over the program, record update on nested datatypes
- **Notes:** Re-probed: the empty body fails (2 postcondition errors). The per-instruction step lemma is AUTOMATIC with an empty body once Inv is stated, so the whole solution is Inv + a 2-line induction (9 verified at the 5M strict limit). Retimed from 15-20 to 8-12 min. The lesson is provenance: a data overwrite of a cap cell destroys the tag, and no op can enlarge bounds or perms. Named subset: CHERI ISAv9 without compressed-bounds representability, sealing/otypes or the Global/Local perms.

#### M181 · Bell-LaPadula reference monitor

`bell_lapadula_monitor` · medium · 15-20 min

- **Spec:** The current-access set is `b: set<(nat, nat, Mode)>` (subject, object, R/W). Clearances `cl: nat -> Level` and classifications `cls: nat -> Level` are fixed and range over the diamond lattice from the Join warm-up. Frozen ghost `Secure(b)` means no read up (Flows(cls(o), cl(s)) for every read) plus the *-property (a subject that reads o1 and writes o2 has Flows(cls(o1), cls(o2))). Implement `method Monitor(cl, cls, b, r) returns (b')` with `requires Secure(b)`: Release removes the triple, and Get grants exactly when granting keeps the state secure (`b' == if Secure(b + {t}) then b + {t} else b`). Then prove the Basic Security Theorem: from a secure state, any request sequence processed by Monitor keeps Secure.
- **Constructs:** local checks with bounded quantifiers `forall t | t in b && t.0 == s && t.2 == W :: ...`, a `:|` witness to show that a refused request really was insecure, induction over request sequences
- **Notes:** Probed with int levels and `<=` (draft): the Monitor solution verifies and the stub `b' := b` fails. Moving to the diamond Level changes only `<=` to `Flows`. The local checks need no transitivity, so the proof shape is the same, but the author must re-probe. The completeness-style ensures rules out a deny-all monitor. Compartments make the lesson sharper: a Left-cleared subject can never read Right. The insight is that a global property is enforced by checks that look only at triples with the same subject. Levels are fixed (tranquility), there is no discretionary matrix, and the property is liberal * (Flows, not equality).

#### M182 · Oblivious table lookup

`oblivious_table_lookup` · medium · 12-18 min

- **Spec:** A frozen class Memory has a compiled `const contents: seq<int>`, `ghost var trace: seq<Event>` (Event = Rd(addr: int)), `ghost function Cells(): seq<int> { contents }`, `function Len(): nat { |contents| }`, `ghost function Trace()`, and `method Read(i)`, which returns Cells()[i] and appends Rd(i). Implement `method Lookup(m, secret) returns (v)` with `v == m.Cells()[secret]` and `m.Trace() == old(m.Trace()) + Scan(m.Len())`, where Scan(n) = [Rd(0), ..., Rd(n-1)], so the address trace does not depend on the secret index. Also implement `method CtEqual(m, n) returns (eq)` with `requires 2*n <= m.Len()`, `ensures eq <==> m.Cells()[..n] == m.Cells()[n..2*n]` and `m.Trace() == old(m.Trace()) + Pairs(n, n)` (frozen: Rd(i), Rd(n+i) for i = 0..n-1), so an early exit is impossible.
- **Constructs:** ghost trace invariant `m.Trace() == t0 + Scan(i)`, value-capture invariant `i > secret ==> v == m.Cells()[secret]`, `modifies m`, `old(...)` on a ghost function, seq comprehension snoc step, a no-early-exit accumulator for constant-time compare
- **Notes:** BANNED: contents, trace. Re-probed: in the draft's design (a non-ghost `const cells` readable by specs and code), `v := m.cells[secret]` followed by a dummy scan VERIFIED, so that spec did not capture obliviousness. With the ghost `Cells()` accessor, `v := m.Cells()[secret]` is a resolution error, and the scan solution verifies (r1c_fixed.dfy). Leakage model in the GOAL: address trace only. Branches are not observed, so `if i == secret { v := x; }` is allowed; an arithmetic mask is not required. CtEqual teaches the memcmp lesson: under this model, early exit leaks through the trace length.

#### M183 · TOCTOU: check the fd, not the path

`toctou_fd_vs_path` · medium · 12-18 min

- **Spec:** The system state holds a name->inode map, an inode->owner map (immutable: the attacker cannot chown), a written-inode set, and the victim's pc and fd. The attacker move is `Rebind(name, ino)` to any existing inode. A schedule `seq<bool>` interleaves victim steps and attacker moves. Both victims are frozen step functions. The fd victim does open (fd := names[f]), then an fstat owner check (abort unless owner[fd] == uid), then write fd. The path victim does an access() check on names[f], then writes names[f]. The fd victim's Inv is frozen (written inodes are owned by uid, and the pc-indexed facts about fd). Prove (a) Init ==> Inv, Inv && Next ==> Inv' and Inv ==> Safe, and conclude that for every schedule and attacker sequence the fd victim writes only inodes owned by uid; (b) a lemma exhibiting a start state, schedule and attacker move for which the path victim writes an inode not owned by uid.
- **Constructs:** the three obligations over a frozen Inv, induction on the schedule, a concrete counterexample existential with step-by-step asserts
- **Notes:** Inv is frozen per BUILD_SPEC §5.7 (medium state-machine problem). The preservation step is likely near-automatic, so most of the work is the schedule induction and the counterexample. Tier check while authoring: if the three obligations and the run induction all pass empty, cut the time to 8-12 min. Probed (draft): the generalized lemma verifies, and the counterexample verifies once each intermediate state is asserted (it timed out without them). This is the classic access()/open() race, with the attacker model frozen and stated in the GOAL.

#### H103 · RESOLVE_BENEATH paths cannot escape

`resolve_beneath_containment` · hard · 30-60 min

- **Spec:** Using the medium-tier definitions (Step, Resolve, Jail, front-recursive Depth, Beneath), prove three lemmas. (1) `Beneath(p) ==> Resolve(root, p) == Jail(root, root, p)`: for paths accepted by RESOLVE_BENEATH, ordinary resolution and chroot clamping agree. (2) `Beneath(p) ==> root <= Resolve(root, p) && |Resolve(root, p)| == |root| + Depth(p)`. (3) The converse fails: exhibit root and p with `root <= Resolve(root, p)` but `!Beneath(p)`, for example [Up, Name("a")] from ["a"].
- **Constructs:** induction generalized over cur with a depth slack (|cur| - |root|), prefix-of-prefix extensionality `p[..k+1][1..] == p[1..][..k]`, forall statement to transfer the prefix hypothesis to p[1..], an existential counterexample
- **Milestones:**
  1. lemma Gen(root, cur, p) requires root <= cur && forall k :: 0 <= k <= |p| ==> |cur| - |root| + Depth(p[..k]) >= 0 ensures Resolve(cur, p) == Jail(root, cur, p) && root <= Resolve(cur, p) && |Resolve(cur, p)| == |cur| + Depth(p)
  2. lemma TailPrefixes(p, slack) requires |p| > 0 && forall k :: 0 <= k <= |p| ==> slack + Depth(p[..k]) >= 0 ensures forall k :: 0 <= k <= |p| - 1 ==> slack + D(p[0]) + Depth(p[1..][..k]) >= 0
  3. lemma ContainedNotBeneath() ensures exists root, p :: root <= Resolve(root, p) && !Beneath(p)
- **Notes:** Solution path (probed, about 25 lines): TailPrefixes, then Gen by induction on |p| with a forall statement for the tail's prefix depths, then instantiate cur := root. The witness needs explicit intermediate asserts. The draft's trivial DepthFirst milestone was dropped (its fact is a one-line assert inside TailPrefixes). This sits at the low end of the hard band, which is honest for a learner's first generalization with a slack term.

#### H104 · RESOLVE_IN_ROOT with symlinks

`resolve_in_root_symlinks` · hard · 40-75 min

- **Spec:** Nodes are `Dir | File | Link(target: seq<Seg>, absolute: bool)` in `fs: map<seq<string>, Node>`. Frozen recursive `InRoot(fs, root, cur, pending, fuel): Ok(path) | ELOOP` models openat2 RESOLVE_IN_ROOT: Up clamps at root; a Name whose cur + [n] is a Link costs one fuel and continues with target + rest, restarting at root if absolute and at cur if relative; any other Name (Dir, File or absent: no ENOENT/ENOTDIR) is appended; MAXSYMLINKS = 40; `decreases fuel, |pending|`. Implement `method Resolve(fs, root, p) returns (r)` iteratively with a pending work list and ensure `r == InRoot(fs, root, root, p, MAXSYMLINKS)`. Prove (a) `r.Ok? ==> root <= r.path`; (b) fuel monotonicity: `InRoot(..., f) == Ok(q) && f <= f' ==> InRoot(..., f') == Ok(q)`; (c) an escape witness: the same resolver WITHOUT root clamping (frozen `Plain`: Up clamps only at [] and absolute links restart at []) resolves an absolute link to a path outside root.
- **Constructs:** while loop with lexicographic `decreases fuel, |pending|`, 'done + remaining' invariant against a recursive spec, generalized containment induction, fuel-monotonicity induction, concrete map counterexample
- **Milestones:**
  1. lemma Contained(fs, root, cur, p, fuel) requires root <= cur ensures InRoot(fs, root, cur, p, fuel).Ok? ==> root <= InRoot(fs, root, cur, p, fuel).path
  2. lemma FuelMono(fs, root, cur, p, f, f') requires f <= f' && InRoot(fs, root, cur, p, f).Ok? ensures InRoot(fs, root, cur, p, f') == InRoot(fs, root, cur, p, f)
  3. lemma PlainEscapes() ensures exists fs, root, p :: Plain(fs, root, p).Ok? && !(root <= Plain(fs, root, p).path)
- **Notes:** Probed (draft): the recursive spec's termination is accepted, and Contained verifies by mirroring the spec's case split. Most of the time goes into the loop (pending := target + pending[1..] on a link) and fuel monotonicity. Solution path: the loop mirrors InRoot one case per iteration with invariant `InRoot(fs, root, cur, pending, fuel) == InRoot(fs, root, root, p, MAXSYMLINKS) && root <= cur`, and (b) is an induction with the same case split. The loop invariant was removed from the milestones, because milestones must be lemma statements and giving the invariant spoils the SKELETON. Named subset: no mount points, no magic links, no '..' race, no ENOENT/ENOTDIR.

#### H105 · Compile a Landlock ruleset to a trie

`landlock_rule_trie` · hard · 45-90 min

- **Spec:** `datatype Trie = Node(acc: set<Right>, kids: map<string, Trie>)` comes with a frozen `Lookup(t, path)` that unions acc along the path as it walks down. Write `Insert(t, parent, access)` and `Build(rules)` (a fold of Insert from the empty trie), and prove `Lookup(Build(rules), path) == Granted(rules, path)` for all rules and paths. Then implement `method FastCheck(t, handled, path, req) returns (ok)`, which walks the trie iteratively, with `requires t == Build(rules)` and `ensures ok <==> LayerAllows(Layer(handled, rules), path, req)`.
- **Constructs:** recursive datatype nested in a map (termination via `t.kids[k]`), a lemma about Insert for every query, prefix case analysis on p[0] == q[0], Granted snoc, iterative tree walk invariant `acc + Lookup(node, path[i..]) == Lookup(t, path)`
- **Milestones:**
  1. lemma InsertLookup(t, p, a, q) ensures Lookup(Insert(t, p, a), q) == Lookup(t, q) + (if p <= q then a else {})
  2. lemma GrantedSnoc(rules, r, q) ensures Granted(rules + [r], q) == Granted(rules, q) + (if r.parent <= q then r.access else {})
  3. lemma BuildCorrect(rules, q) ensures Lookup(Build(rules), q) == Granted(rules, q)
- **Notes:** Re-probed: the Trie datatype, compiled Lookup and Insert with `decreases |path|`, and a ghost Size recursing on `t.kids[k]` are accepted, and the empty-body InsertLookup fails. The draft reports that its 10-line InsertLookup proof verifies. Solution path: InsertLookup, then induction on rules for BuildCorrect, then the loop walk. The trivial EmptyLookup milestone was dropped. This mirrors how Landlock attaches rules to inodes and unions them along the path walk. It differs from landlock_layer_check (a linear scan) and from topic 03's trie_contents / routing-trie problems: the lesson here is the union-along-path semantics and its equivalence to the flat ruleset.

#### H106 · Crash-safe patch rollback

`crash_safe_undo_recovery` · hard · 60-120 min

- **Spec:** Reuse the medium-tier FS, Op, Undo, Run and Rollback. The write-ahead protocol for each op is: durably append UndoFor(current fs, op), then apply op. Recovery applies the whole durable log newest first, and the log is truncated only after recovery finishes. Prove that recovery restores the original fs0 from every crash state: (a) after k ops are fully done, `Rollback(Run(fs0, ops[..k]).0, Run(fs0, ops[..k]).1) == fs0`; (b) when op k's record is logged but op k is not applied, `Rollback(Run(fs0, ops[..k]).0, Run(fs0, ops[..k+1]).1) == fs0`; (c) for every crash state (S, L) of form (a) or (b) and every sequence `js: seq<nat>` of crash points (each j <= |L|), `Rollback(Partial(S, L, js), L) == fs0`, where the frozen `Partial` folds `s := Rollback(s, L[|L| - j..])` over js (recovery crashed after undoing the newest j records, any number of times).
- **Constructs:** general lemma 'Rollback(s, log) equals s outside Touched(log) and fs0 on Touched(log)', bounded map comprehension `map p | p in (s.Keys - T) + (fs0.Keys * T) :: ...`, reasoning over the set of touched paths, prefix decomposition of Run, three corollaries
- **Milestones:**
  1. lemma RollbackCons(s, u, rest) ensures Rollback(s, [u] + rest) == ApplyUndo(Rollback(s, rest), u)
  2. lemma Key(fs0, ops, s) ensures Rollback(s, Run(fs0, ops).1) == Overlay(s, fs0, Touched(Run(fs0, ops).1))
  3. lemma RunAgrees(fs0, ops) ensures AgreeOutside(Run(fs0, ops).0, fs0, Touched(Run(fs0, ops).1))
  4. lemma RunSnoc(fs0, ops, k) requires k < |ops| ensures Run(fs0, ops[..k+1]).1 == Run(fs0, ops[..k]).1 + [UndoFor(Run(fs0, ops[..k]).0, ops[k])]
- **Notes:** Probed (draft): RollbackCons and the Key lemma (about 20 lines, with explicit Touched decomposition) verify. Solution path: Key, then 'every crash state, including every Partial state, agrees with fs0 outside Touched(L)' by induction on js, then the three cases. Case (c) was made precise: the draft left its formula open. It now covers repeated crashes during recovery, which rules out a proof that only handles one restart. The lesson is that physical before-image undo is idempotent, so a crash during recovery is harmless without CLRs. That contrasts deliberately with topic 14's recovery_idempotent_with_clrs (logical undo needs CLRs), and the GOAL should point to it. No torn writes; every durable step is atomic.

#### H107 · Verified bytecode never gets stuck

`bytecode_verifier_soundness` · hard · 30-60 min

- **Spec:** For the typed VM from stack_map_checker (values I(int) | R(addr), a heap of objects with NumFields = 2 int fields, MaxStack 8, NumLocals 4), Step returns Stuck on any type error, underflow, overflow, bad local, bad field, dangling ref or pc out of range. Prove `lemma VerifiedSafe(prog, m, n) requires WellTyped(prog, m) ensures !Run(prog, Init, n).Stuck?`. Also prove that if Run(prog, Init, n) is Running, every R(a) in its stack or locals satisfies a < |heap| (no forged or dangling references). Init = Running(0, [], seq(NumLocals, _ => I(0)), []).
- **Constructs:** learner-designed inductive invariant (pointwise value typing against the frame at pc, ref validity, heap object shape), preservation lemma by case split on the instruction, induction on fuel n, invariant implies not Stuck
- **Milestones:**
  1. ghost predicate Inv(prog, m, s) { true // TODO } (hole; the SKELETON names only the roles: state shape, stack typing, locals typing, ref validity, heap shape)
  2. lemma InitInv(prog, m) requires WellTyped(prog, m) ensures Inv(prog, m, Init)
  3. lemma Preserve(prog, m, s) requires WellTyped(prog, m) && Inv(prog, m, s) ensures Inv(prog, m, Step(prog, s))
  4. lemma NeverStuck(prog, m, s, n) requires WellTyped(prog, m) && Inv(prog, m, s) ensures !Run(prog, s, n).Stuck? && (Run(prog, s, n).Running? ==> RefsValid(Run(prog, s, n)))
- **Notes:** Probed (draft): with the right Inv, Preserve verifies with a single `assert LocalOk(prog, m, s.pc);` (Z3 does the 11-way case split). The draft milestone spelled out Inv's formula, which BUILD_SPEC §5.7 forbids for hard problems because it reduces the problem to about 15 min. Inv is now a hole, and the formula (Halted, or Running with pc < |prog|, |stack| == |m[pc].stack|, pointwise TyOf and ValOk for stack and locals, every heap object of size NumFields) goes only into HINTS H3. The difficulty is designing that invariant, so the time was cut to an honest 30-60 min. Solution path: Inv, InitInv, Preserve (one assert), and induction on n. Named subset: JVM type-checking verifier, no subtyping, calls, exceptions or uninitialized-object types.

#### H108 · Noninterference for a security type system

`noninterference_type_system` · hard · 60-120 min

- **Spec:** The language is WHILE (Skip, Assign, Seq, If, While) over `Store = string -> int`, with a fuel-indexed big-step `Exec(c, s, fuel): Option<Store>`, levels Low/High, a variable labelling `G: string -> Level`, and the frozen Volpano-Smith-Irvine typing `Typed(G, pc, c)` (`decreases c`). An assignment needs Join(pc, Lv(e)) to flow to G(x), and branches and loop bodies are typed at Join(pc, Lv(guard)). Prove `Typed(G, Low, c) && LowEq(G, s1, s2) && Exec(c, s1, f) == Some(t1) && Exec(c, s2, f) == Some(t2) ==> LowEq(G, t1, t2)` (termination-insensitive noninterference).
- **Constructs:** expression lemma by induction, confinement lemma (a High-context command leaves low variables unchanged), relational induction with lexicographic `decreases fuel, c` and a generalized pc, Option destructuring of intermediate states
- **Milestones:**
  1. lemma EvalLow(G, e, s, t) requires LowEq(G, s, t) && Lv(G, e) == Low ensures Eval(e, s) == Eval(e, t)
  2. lemma Confine(G, c, s, fuel, t) requires Typed(G, High, c) && Exec(c, s, fuel) == Some(t) ensures LowEq(G, s, t)
  3. lemma NIgen(G, pc, c, s1, s2, fuel, t1, t2) requires Typed(G, pc, c) && LowEq(G, s1, s2) && Exec(c, s1, fuel) == Some(t1) && Exec(c, s2, fuel) == Some(t2) ensures LowEq(G, t1, t2)
- **Notes:** Probed (draft): the full proof (EvalLow, Confine, NI with a case for high guards) verifies in about 45 lines. The frozen Typed and Lv need `decreases c` / `decreases e`. Solution path: Confine first, then NIgen by induction on (fuel, c) with a case split on the guard's level (a high guard means both runs are confined). Implicit flows are what taint_straight_line cannot handle. This problem uses the two-point lattice. The diamond lattice is left to the warm-up and Bell-LaPadula, so the probed proof stays valid.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| seq prefix operator `<=` on seq<string>, positive case | yes | Draft p01_features.dfy: `assert ["a"] <= ["a", "b"];` and `lemma PrefixOp(a, b) ensures a <= a + b {}` verify with an empty body. |
| seq prefix, negative case (trap) | yes | Re-verified (r5_layers.dfy): `lemma PrefixNeg() { assert !(["b"] <= ["a", "b"]); }` gives 'assertion might not hold'. The draft reports that it passes after `assert ["b"][0] != ["a","b"][0];`. Guides must teach 'point at the differing index'. |
| bounded set comprehension over a datatype (Landlock Granted) | yes | Re-verified (r5_layers.dfy): `function Granted(rules: seq<Rule>, path: seq<string>): set<Right> { set r, i \| 0 <= i < \|rules\| && rules[i].parent <= path && r in rules[i].access :: r }` resolves and is accepted as a compiled function. |
| Granted monotonicity is NOT automatic (easy warm-up stub fails) | yes | Draft p22_easy_landlock.dfy: `ensures Granted(rules, path) <= Granted(rules + [r], path) {}` fails. It verifies with `forall x \| ... { var i :\| ...; assert (rules + [r])[i] == rules[i]; }`. |
| Landlock layer lemmas fail with empty bodies (stacking medium is not automatic) | yes | Re-verified (r5_layers.dfy): `lemma AddLayer ... ensures Allows(ls + [l], path, req) ==> Allows(ls, path, req) {}` and `lemma Order ... requires multiset(a) == multiset(b) ensures Allows(a, path, req) == Allows(b, path, req) {}` each give 'a postcondition could not be proved on this return path'. The draft reports that the Char-lemma solution verifies. |
| recursive datatype with map-valued children, termination via `t.kids[k]` | yes | Re-verified (r2_trie.dfy): `datatype Trie = Node(acc: set<Right>, kids: map<string, Trie>)`, a compiled `Lookup` and `Insert` with `decreases \|path\|`, and `ghost function Size(t: Trie): nat decreases t` recursing on `t.kids[k]` (k from `:\|`) all verify (3 verified). The empty-body `InsertLookup` fails, as wanted for the hard problem. The draft reports that its 10-line proof verifies. |
| lattice Join warm-up: stub fails, intended Join passes, constant-High Join ruled out | yes | Re-verified (r3_join.dfy / r3b_join.dfy): with `Join(a, b) := a` the frozen `JoinIsLub` (upper bound + least) fails. `if Flows(a,b) then b else if Flows(b,a) then a else High` verifies with an empty lemma body. By the 'least' clause, the constant `High` fails at a = b = c = Low. |
| oblivious memory: a NON-ghost `const cells` lets learner code bypass the trace (DRAFT BUG) | **no** | r1_oblivious.dfy: `v := m.cells[secret];` followed by a loop of `m.Read(i)` verifies both ensures (7 verified, 0 errors). The secret-indexed value is read without appearing in the trace, so the draft's spec does not capture obliviousness. |
| oblivious memory fix: compiled `const contents` (BANNED) + `ghost function Cells()` + compiled `function Len()` | yes | r1c_fixed.dfy: `v := m.Cells()[secret]` in a method is rejected at resolution. Dafny forbids a ghost function in a compiled context. The scan solution with `if i == secret { v := x; }` and invariants `m.Trace() == old(m.Trace()) + Scan(i)`, `i > secret ==> v == m.Cells()[secret]` verifies (7 verified). A plain `ghost const` cannot be used, because `Read` itself must return the value in compiled code ('a ghost const field is allowed only in specification contexts'). |
| class with a ghost trace field; module export cannot hide it | yes | Draft: module `export provides Tracer, Tracer.Trace` is rejected with 'Cannot export mutable field 'trace' without revealing its enclosing class'. Forging is therefore stopped by `BANNED: contents, trace` (check.py banned_hits: word match outside spec regions, comments stripped). |
| CHERI provenance: empty body fails, but the per-instruction step lemma is AUTOMATIC | yes | Re-verified (r4_cheri.dfy): a 7-instruction CHERI machine (SetBounds/AndPerm/IncOffset/ClearTag/StoreData/StoreCap/LoadCap, NRegs = 4, map<int, Cell> memory) with an empty `Provenance` body gives 2 postcondition errors. In r4b_cheri_sol.dfy, `lemma StepOK(m, i, root) requires Inv(m, root) ensures Inv(Step(m, i), root) {}` verifies with an EMPTY body. With Inv the full solution is 9 verified at the strict 5M limit. The medium is just 'generalize to Inv + induction', so it was retimed to 8-12 min. |
| map update / removal / extensionality (rollback) | yes | Draft p07_rollback.dfy: `fs[p := d]`, `fs - {p}`. The single-op undo `ApplyUndo(Apply(fs, op), UndoFor(fs, op)) == fs` is AUTOMATIC with an empty body, so it is only a step. The whole-log version fails empty and verifies with a RollbackCons lemma. |
| map comprehension must be finite (trap) | yes | Draft: `map p \| (p in s && p !in T) \|\| (p in fs0 && p in T) :: ...` is rejected ('heuristics can't figure out how to produce a bounded set'). `map p \| p in (s.Keys - T) + (fs0.Keys * T) :: ...` works, and the crash-recovery Key lemma verifies with it (p20_crash.dfy). |
| quantifiers over unbounded types must be ghost (trap) | yes | Draft: a non-ghost predicate with `forall p :: p !in T ==> ...` is rejected ('quantifiers in non-ghost contexts must be compilable'). `ghost predicate` works. BLP monitor checks use bounded `forall t \| t in b && t.0 == s && t.2 == W :: ...` (p18_blp.dfy verifies, with int levels). |
| function-typed stores `type Store = string -> int` and labellings `string -> Level` | yes | Draft p10_ni.dfy: `function Upd(s: Store, x, v): Store { y => if y == x then v else s(y) }`. The full Volpano-Smith noninterference proof (EvalLow, Confine, NI with `decreases fuel, c`) verifies in about 45 lines. |
| default decreases with a function-typed or changing level parameter (trap) | yes | Draft: `predicate Typed(G: string -> Level, pc: Level, c: Cmd)` without a decreases clause gives 'cannot prove termination; try supplying a decreases clause'. `decreases c` fixes it. |
| fuel-indexed big-step While with lexicographic `decreases fuel, c` | yes | Draft p10_ni.dfy: `function Exec(c: Cmd, s: Store, fuel: nat): Option<Store> decreases fuel, c` is accepted. |
| lexicographic `decreases fuel, \|pending\|` for symlink expansion | yes | Draft p11_symlink.dfy: `function InRoot(fs, root, cur, pending, fuel) decreases fuel, \|pending\|` is accepted, where a link prepends its target to pending and decrements fuel. The generalized containment lemma (root <= cur) verifies. |
| typed bytecode VM: preservation by SMT case split | yes | Draft p09_typedvm.dfy: an 11-instruction typed VM with Frame(stack: seq<Ty>, locals: seq<Ty>). `lemma Preserve(...) { if s.Running? { assert LocalOk(prog, m, s.pc); } }` verifies in about 1 s once Inv is right. The untyped height-only version was almost fully automatic and was rejected. |
| seq comprehension with an index precondition | yes | Draft p19_canon.dfy: `seq(\|raw\|, i requires 0 <= i < \|raw\| => Classify(raw[i]))`. `seq(n, i => Rd(i))` with `Rd(addr: nat)` fails a subset constraint, so the event field is int. Re-used in r1c_fixed.dfy: `function Scan(n: nat): seq<Event> { seq(n, i => Rd(i)) }` with `Rd(addr: int)` verifies. |
| nested constructor patterns in match and tuple types `(nat, nat, Mode)` in sets | yes | Draft p18_blp.dfy verifies. The completeness-style monitor spec holds for the real checks, and the stub `b' := b` fails. |
| `:\|` witness extraction in methods and lemmas | yes | Draft p18_blp.dfy `var t :\| t in b && ...`; p22 `var i :\| 0 <= i < \|rules\| && ...`. Re-used in r2_trie.dfy `var k :\| k in t.kids;` inside a ghost function. |
| exec map built in a loop with a map-comprehension invariant (one-pass revoke) | yes | Draft p12_cdt.dfy: `invariant keep == map k \| k in t.caps && k < i && !Desc(t, c, k) :: t.caps[k]` plus a descendant-set invariant. The one-pass Revoke, RevokeValid, NotSelf and Attenuated verify. |
| `{:induction false}` attribute | yes | Draft p01_features.dfy: `lemma {:induction false} NoInd(n: nat) ensures n + 0 == n {}` is accepted. |
| out-of-resource counts as a failing stub | yes | Checked in tools/check.py `check_stub`: the stub fails the check only when `VERIFY[...]` returns exactly "PASS", so an out-of-resource result counts as 'not already passing'. DESIGN §13 also lists 'out of resource' as a guide row kind. The taint lemma still gets `{:induction false}`, so the stub fails fast and the failure is readable. |
| concrete counterexample lemmas over maps (TOCTOU, containment-without-beneath) | yes | Draft p21_toctou.dfy Unsafe() and p05_beneath.dfy ContainedNotBeneath() verify once each intermediate state is asserted. Without those asserts the existential timed out after 30 s, so guides teach 'assert each step'. |

**Open questions for the topic pilot:**

- The brief says 'adding a rule only shrinks the allowed set'. In real Landlock it is the opposite inside a ruleset: rules are allow-lists and widen it, and only adding a layer shrinks access. The catalog follows the real semantics (warm-up: adding a rule; stacking medium: adding a layer). Confirm this framing.
- Dropped candidates that could return as a 13th medium: a seccomp-BPF filter-precedence problem (first match within a filter, KILL > ERRNO > ALLOW across filters), which partly duplicates the layer-stacking lesson; and a Wasm linear-memory bounds check, dropped as overflow arithmetic in disguise.
- bell_lapadula_monitor now uses the diamond Level and Flows from the warm-up instead of int levels with `<=`. The int version was probed. The diamond version has the same proof shape but must be re-probed during authoring.
- toctou_fd_vs_path now freezes Inv (BUILD_SPEC §5.7, medium state-machine problems). If Init/Next/Safe and the run induction all pass with empty bodies, cut it to 8-12 min, or drop the frozen Inv and argue for an exception, since the counterexample alone is about 5-10 min.
- crash_safe_undo_recovery overlaps in theme with topic 14 (recovery_idempotent_with_clrs, crash_safe_rename_sequence). It is kept because its lesson, that physical before-image undo needs no CLRs, contrasts with topic 14's. Confirm that the user wants agent-patch rollback here rather than in topic 14 or 21. Topic 21 (file systems) has no catalog yet, so its author must avoid re-doing path resolution and undo logs.
- oblivious_table_lookup bans `contents` and `trace`. Banned-name matching also forbids learner locals with those names, which is acceptable but should appear in the GOAL.

<details><summary>Reviewer's changes to the draft</summary>

- oblivious_table_lookup: fixed a real spec hole. Probe r1_oblivious.dfy shows that with the draft's non-ghost `const cells`, `v := m.cells[secret]` plus a dummy scan verifies, so the spec did not capture obliviousness. Reshaped the class: a compiled `const contents` (BANNED), a `ghost function Cells()` for specs and a compiled `Len()`. Probed: the cheat is now a resolution error and the scan solution verifies. Made CtEqual precise (requires 2*n <= Len, eq <==> halves equal, frozen trace Pairs(n, n)). Removed the misleading 'arithmetic mask' construct, since branches are not observed. Time 10-15 to 12-18 min.
- cheri_capability_provenance: retimed from 15-20 to 8-12 min. Re-probe: the per-instruction step lemma verifies with an EMPTY body once Inv is stated, so the solution is Inv + a 2-line induction.
- security_lattice_join / bell_lapadula_monitor: the draft claimed the warm-up's Flows/Join are reused by the taint, BLP and NI problems, but none of them used the diamond lattice. BLP now uses the diamond Level (compartments), which makes the warm-up load-bearing. The note now says that taint uses bools and NI uses Low/High.
- stack_map_checker: added the minimality clause `forall j :: 0 <= j < bad ==> LocalOk(prog, m, j)`, so 'reports the first failing pc' is specified rather than just claimed.
- bytecode_verifier_soundness: the draft's Inv milestone spelled out the invariant's formula. That violates BUILD_SPEC §5.7 (hard: Inv is a hole and the SKELETON names roles, never formulas) and turned the problem into about 15 min of work. Inv is now a `true // TODO` hole and the formula moved to HINTS. Time 40-75 to 30-60 min. NeverStuck now also carries the ref-validity clause.
- capability_revocation_tree: replaced the 'loop invariants' milestone, which was not a lemma and spoiled the hint, with the RemoveDescValid lemma.
- resolve_in_root_symlinks: removed the loop-invariant milestone for the same reason. Froze the non-link cases (Dir, File and absent names are appended; no ENOENT/ENOTDIR) and Plain's behaviour.
- crash_safe_undo_recovery: froze case (c), which the draft left open, as repeated crashes during recovery via a frozen `Partial(S, L, js)` fold. This rules out a proof that handles only one restart. Stated the contrast with topic 14's CLR problem in the notes and scope.
- resolve_beneath_containment and landlock_rule_trie: dropped the trivial milestones (DepthFirst, EmptyLookup), which are one-line asserts inside other milestones.
- taint_straight_line: registers changed from 8 to NRegs = 4 to match the modeling-rule constant list. Added `{:induction false}` so the stub fails fast. Confirmed in tools/check.py check_stub that out-of-resource already counts as 'not already passing', which resolves the draft's open question.
- landlock_layer_stacking and undo_log_rollback: lemmas marked `{:induction false}` per DESIGN §5. Re-probe: the stacking lemmas fail empty even without it.
- toctou_fd_vs_path: froze Inv per BUILD_SPEC §5.7 (medium state-machine problem) and stated the victim steps precisely. Time 15-20 to 12-18 min, with a tier-check caveat.
- Scope and modeling rules: drew the boundary with topic 14 (DB recovery) and topic 08 (general semantics), and added the BUILD_SPEC Inv rule. Path definitions are re-declared byte-identically in each problem (no cross-file import), which resolves that open question. The oblivious memory rule now uses the ghost-accessor design.
- features_checked: re-verified 8 claims (prefix negative trap, Granted comprehension, layer lemmas fail empty, trie datatype/termination and failing InsertLookup, lattice Join stub/solution, CHERI empty-body failure plus automatic StepOK, the oblivious memory hole and its fix, OOR stub handling in check.py). Added the oblivious-cells bug as ok:false.
- Duplicates: checked against dafny/INDEX.md (no security problems exist) and the neighbouring topic catalogs (03 trie_contents / routing trie, 13, 14 ARIES/CLR/rename, 17). None of the entries was dropped. The overlap notes were added to landlock_rule_trie, undo_log_rollback and crash_safe_undo_recovery.

</details>
