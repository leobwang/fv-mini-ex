# Lean 16 · Security

Catalog section for `lean/medium|hard/16_security/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions** (from the pilot: E148–E150 and M250, with a learner run on M250: solved, 1 verifier run)

- **Layout.** Easy problems live in `lean/easy/E…_<slug>/`. Medium and hard problems live in `lean/<tier>/16_security/<ID>_<slug>/`. Each folder holds `problem.lean`, `solution.lean`, `guide.lean` and `cheatsheet.md`.
  - Header line: `/- <ID> | <Title> | <time> | <tags>`. Add the tag `information flow` for IFC problems and `mathlib` for crypto problems.
  - Core problems (IFC, bytecode, sandbox, BitVec) have no import. Crypto problems put `import Mathlib` directly after the header comment, before `namespace <ID>`.
  - The guide imports exactly what the problem imports and lives in `namespace <ID>Guide`.
- **The IFC prelude.** Copy it verbatim and in this order inside the first `BEGIN SPEC` (it is M250's block):
  - `inductive Lbl | low | high deriving DecidableEq`
  - `def Lbl.join` (`| .low, b => b | .high, _ => .high`, so it matches on the first argument only)
  - `theorem join_eq_low (a b : Lbl) : a.join b = .low ↔ a = .low ∧ b = .low := by cases a <;> simp [Lbl.join]`. It is given and proved inside the spec, so it has no skeleton.
  - `abbrev Mem := String → Int`
  - `def lowEq (Γ : String → Lbl) (s₁ s₂ : Mem) : Prop := ∀ x, Γ x = .low → s₁ x = s₂ x`
  - `def upd (s : Mem) (x : String) (v : Int) : Mem := fun y => if y = x then v else s y`
- **Expressions.** Problems that need expressions reuse M250's `Expr` verbatim:
  - Constructors: `lit n | var x | add a b | mul a b | lt a b`.
  - `Expr.eval : Expr → Mem → Int`, where `lt` gives `if … < … then 1 else 0`.
  - `Expr.label : Expr → (String → Lbl) → Lbl`: `lit` is `.low`, `var x` is `Γ x`, and binary nodes take the join.
  - M251 and H149 may add their own `Com` on top. If the theorem is needed, restate `expr_ni` as a proved spec lemma; never import it.
- **Binder order and names in theorems.** `(Γ : String → Lbl) (s₁ s₂ : Mem)`, then the syntax (`e`, `x`), then the flow premise (`he`, `hflow`), then `(hs : lowEq Γ s₁ s₂)`.
  - Conclusions are `e.eval s₁ = e.eval s₂`, or `lowEq Γ (…s₁…) (…s₂…)` for commands.
  - Proof-local names: `y hy` for the opened `lowEq`, `h` for the `by_cases`, `iha ihb` for IHs, `ha hb` for the halves of a join.
- **Attacker and leakage model.** IFC problems observe only the low variables at start and end. Commands are a total `run` until a while-loop forces big-step. Constant-time problems add an explicit `List Obs` trace. Crypto problems state PMF equalities.
  - E149 and E150 fixed these definitions: `enc k m := m ^^^ k` and `dec k c := c ^^^ k` on `BitVec n` with `{n : Nat}`; `pub g x := g ^ x` and `shared mine theirs := theirs ^ mine` on `ZMod p` with implicit `{p : ℕ}`.
  - Theorems carry `[Fact p.Prime]` even when the proof never uses it. The cheatsheet explains it as `inst✝`.
  - Later crypto problems keep these names when they reuse the OTP or DH.
- **SKELETONs.** Numbered steps in plain words, with entry refs right-aligned (`R1 → R2`, `R5, R6`).
  - Name generic tactics directly (`rfl`, `simp only [Expr.eval]`).
  - Say "give them one shared alternative" when constructors share a proof: `| add a b iha ihb | mul a b iha ihb | lt a b iha ihb =>`.
  - Warn about argument-order pitfalls in the step itself, for example "`join` matches on its FIRST argument, so split `a`".
- **Guide placeholder objects.** Never use the exercise's own names. Reuse these in later guides:
  - Labels: `Lvl` (`pub | priv`) with `Lvl.meet` (E148), or `Tag` (`pub | sec`) with `Tag.both` and `Tag.both_eq_pub` (M250).
  - Memories: `Store := Nat → Nat`, `agree vis σ τ`, `set σ j v`.
  - Terms: `Tm` (`num | rd | max | sub`) with `Tm.val` and `Tm.tag`.
  - A later guide that needs commands adds a toy `Cmd` over `Store`.
  - Crypto guides use unrelated functions on the same types (`twice`, `enc2`/`dec2`, `mask` on `BitVec w`; `sq`, `cube`, `cube_pow` on `ZMod p`).
  - Every cheatsheet says which guide object plays which role. It also notes that `Γ` in a `⊢` cell means the hypotheses, not the labelling.
- **Measured facts.**
  - `cases a <;> simp [Lbl.join]` closes `join_eq_low`. After `cases b`, `simp` gets stuck on a `match`. `decide` fails on free variables; `cases a <;> cases b <;> decide` works.
  - `intro` sees through `lowEq`. `rfl` on `lowEq Γ s s` fails ("No `[refl]` lemma"). `h.symm` on a `lowEq` hypothesis fails: apply `h x hx` first. `simp [lowEq]` cannot split `Equivalence`: use `constructor`.
  - `simp only [Expr.label, join_eq_low] at he`, then `obtain ⟨ha, hb⟩ := he`, splits a binary label. `simp only [iha, ihb]` makes no progress; `iha ha` is needed.
  - `simp only [upd, if_pos h]` and `simp only [upd, if_neg h]` evaluate `upd`.
  - `simp [enc, dec]` stops at `m ^^^ k ^^^ k = m` because it never reassociates. Use `rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]`.
  - `simp` does not apply `pow_mul`; use `rw [← pow_mul, mul_comm]`. `ring` closes the DH goal after `unfold`.
  - One `rw [thm]` fixes the theorem's variables at its first match, so it rewrites one side only.
- **Automation to ban.**
  - `grind [Expr.eval, Expr.label, join_eq_low, lowEq]` and `simp_all […]` after `induction e` both close `expr_ni`. `grind [expr_ni, upd, lowEq]` closes `assign_ni`.
  - So IFC mediums and hards ban `grind, try?, simp_all`. BitVec easy problems ban `grind, try?`.
  - E150 bans nothing, because `ring` is acceptable there.
- **What the learner flagged. Avoid these in later problems.**
  1. **The final Cheatsheet table spells out the whole proof.** M250's table gives every proof line in order, so the learner solved the problem by copying the table. Keep the Write column at the shape level: guide-object names or `…` arguments, not a row-by-row transcript.
  2. **No `simp only [d]` row in TACTIC_STATES.md.** TACTIC_STATES.md only has `simp [d₁, l₁]`. Give goal-side `simp only [Expr.eval]` its own R-entry, or point to R1 (`simp only [f] at h`), instead of citing TACTIC_STATES.
  3. **Traps are unverified.** Trap claims such as "Dependent elimination failed" for `obtain` on the raw `he` were not re-run by the learner. Writers must reproduce each trap's error text before writing it down.
- **Learner-run setup (coordinator process).**
  - Cut the `HINTS (spoilers below)` block with a script (split the file at the marker). Do not have the learner `cat` problem.lean, because that printed M250's H1–H3.
  - Use literal paths, not `rm -rf $W/$P`: the safety check blocks the variable form.
- **Open mismatch.** M250's header says 10–15 min but the catalog row says 5–10 min. Reconcile them when closing the topic.
- **Strands the pilot did not cover** (bytecode, sandbox, constant-time, PMF crypto). They follow the catalog's Modeling rules. The first problem in each strand fixes its names, and later problems in that strand copy that spec block verbatim.


**Scope:** Topic 16 states security properties as machine-checked theorems, in four strands. (1) Information flow: security labels, two-run noninterference, a pc-labelled type system (loop-free, then Volpano-Smith-Irvine for while), Bell-LaPadula, and constant-time leakage. (2) Bytecode-verifier soundness: a static check implies the program never gets stuck. (3) Sandbox policies reduced to named subsets of Landlock, seccomp-BPF and openat2 RESOLVE_IN_ROOT: monotonicity, when order matters, staying inside the jail. (4) Information-theoretic and algebraic cryptography with Mathlib PMF/ZMod: the one-time pad, the two-time pad, the IND game, Shannon's bound, a one-time MAC, Merkle binding, DH/DDH and Schnorr extraction. Out of scope: process-isolation noninterference and seL4-style capabilities (topic 25), generic type safety of term languages (topic 03: H020/H026), IMP semantics per se (topic 03: H021/H023), and computational or asymptotic cryptography.

**Libraries and features:** Core Lean 4.32 (no Mathlib, so no aesop) for the information-flow, bytecode and sandbox problems: List, List.Perm, List.IsPrefix (<+:) / isPrefixOf, List.foldl, BitVec (^^^, |||), String, deriving DecidableEq, inductive relations, termination_by with a lexicographic pair, fun_induction. Mathlib.Order.Basic (PartialOrder) only for Bell-LaPadula. `import Mathlib` for crypto (PMF.uniformOfFintype lives in Mathlib.Probability.Distributions.Uniform, and the narrow PMF imports lack it): PMF (map, bind, pure, uniformOfFintype, support, ext, bind_comm, bind_const, map_const, map_comp, mem_support_map_iff, support_nonempty), tsum_eq_single, ZMod p with Fact p.Prime, ZMod.val, ZMod.natCast_self, ZMod.euler_criterion, orderOf_dvd_iff_pow_eq_one, orderOf_eq_zero_iff', pow_mod_card, Finset.card_bij, Fintype.card_le_of_injective, linear_combination, field_simp. No physlib.

**Modeling rules** (every problem in this topic states these):

- Labels are a two-point lattice `inductive Lbl | low | high deriving DecidableEq` (own type, core), with `Lbl.join` (= low iff both arguments are low). Every variable has a fixed label `Γ : String → Lbl` given in the spec. Only Bell-LaPadula uses a general `[PartialOrder L]`.
- Memories are total functions `Mem := String → Int`. Updates go through a spec-level `upd s x v := fun y => if y = x then v else s y` (core has no Function.update). Low-equivalence is `lowEq Γ s₁ s₂ := ∀ x, Γ x = .low → s₁ x = s₂ x`. The IFC problems repeat these definitions verbatim: problems cannot import each other.
- Frozen attacker model for information flow: a passive observer sees the initial and final values of Low variables, and nothing else unless the problem adds an explicit leakage trace. Noninterference is termination-insensitive and two-run: both runs are assumed to terminate (big-step premises). `NI Γ c` has the same shape in every IFC problem.
- Named leakage model for the constant-time problems: the baseline constant-time model, where branch outcomes and table-lookup addresses leak as a `List Obs` trace. Time is a Nat cycle counter with a per-instruction cost table frozen in the spec. The cache is a fixed predicate `cached : Int → Bool` (hit = 1 cycle, miss = 10 cycles). No speculative execution.
- Semantics: loop-free commands use a total `run : Com → Mem → Mem`. While-languages use an inductive big-step relation. Bytecode uses `step : List Instr → State → Option State`, where `none` means stuck (underflow, type mismatch, pc out of range). Reachability is an own inductive `Reach` (refl + tail), so core problems need no Mathlib.
- Sandbox mechanisms are reduced to NAMED frozen subsets. Landlock ABI v1 filesystem: path-beneath rules, a per-layer handled-access set, stacked layers intersect; rename/refer/truncate rights are excluded. seccomp-BPF: first match within one filter, two actions allow | kill, kill wins across stacked filters; BPF bytecode is not modelled. openat2 RESOLVE_IN_ROOT: `..` clamps at the root, absolute symlink targets restart at the root, and fuel models the ELOOP hop budget (Linux's 40 is one instance). Paths are `List String`; components are `Comp := name s | dot | dotdot`. No string parsing, no TOCTOU, no concurrency.
- Path resolvers use one representation throughout the topic: a reversed stack `st : List String` that starts at `root.reverse`, with result `st.reverse`. The medium and the hard share it, so their agreement lemma is structural.
- Cryptography is information-theoretic or algebraic only: no negligible functions, no PPT adversaries, no asymptotics. Randomness is a Mathlib `PMF` over a finite type (`PMF.uniformOfFintype`). Security statements are PMF equalities or exact ℝ≥0∞ values, never floats. Adversaries are arbitrary functions (e.g. `A : C → Bool`).
- Hash functions are uninterpreted functions (`H : α → α → α`, leaf hash `Lf : β → α`). Binding is stated as extraction: an attack yields an explicit collision. No probability is attached.
- Groups: `ZMod p` with `[Fact p.Prime]` (generator: `orderOf g = p - 1`), or an abstract `[CommGroup G] [Fintype G]` with `Fintype.card G = q`, q prime. Exponents are ℕ, or `ZMod q` read through `.val`.
- Every spec declaration is named, and each problem lives in `namespace <ID>`. Core problems must not import Mathlib. Crypto problems use `import Mathlib` (as M083 does) and are tagged mathlib. A structure field must not be named `matches`, which is a keyword.

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E148 | Security labels and low-equivalence | easy | 2-3 min |  |
| E149 | One-time pad decrypts | easy | 1-2 min |  |
| E150 | Diffie-Hellman key agreement | easy | 1-2 min |  |
| M250 | Noninterference for expressions and assignment | medium | 5-10 min |  |
| M251 | Implicit flows and the pc label | medium | 15-20 min |  |
| M252 | Bell-LaPadula: no read up, no write down | medium | 10-15 min |  |
| M253 | Constant-time byte comparison | medium | 15-20 min |  |
| M254 | A stack-height verifier for straight-line bytecode | medium | 10-15 min |  |
| M255 | Landlock layers only restrict | medium | 15-20 min |  |
| M256 | Seccomp filters: when rule order matters | medium | 15-20 min |  |
| M257 | Jailed path resolution cannot escape | medium | 15-20 min |  |
| M258 | One-time pad perfect secrecy | medium | 15-20 min |  |
| M259 | Reusing a pad leaks the message difference | medium | 10-15 min |  |
| M260 | Perfect secrecy means every adversary guesses at chance | medium | 15-20 min |  |
| M261 | A one-time MAC from a pairwise-independent hash | medium | 15-20 min |  |
| M262 | Merkle proofs bind the leaf | medium | 10-15 min |  |
| H149 | Noninterference for a while-language with a security type system | hard | 1-1.5 h |  |
| H150 | Constant-time programs have secret-independent timing | hard | 45-75 min |  |
| H151 | A typed bytecode verifier: verified programs never get stuck | hard | 1.5-2 h |  |
| H152 | Jailed resolution with symlinks stays in the root | hard | 1-1.5 h |  |
| H153 | Shannon: perfect secrecy needs as many keys as messages | hard | 45-75 min |  |
| H154 | DDH fails in (ZMod p)ˣ: the Legendre symbol leaks | hard | 1-1.25 h |  |
| H155 | Schnorr identification: special soundness extracts the key | hard | 45-75 min |  |

#### E148 · Security labels and low-equivalence

`security_labels_low_equivalence` · easy · 2-3 min

- **Spec:** Given `inductive Lbl | low | high`, `Lbl.join` (low iff both arguments are low), `Mem := String → Int` and `lowEq Γ s₁ s₂ := ∀ x, Γ x = .low → s₁ x = s₂ x`, prove `join_eq_low (a b : Lbl) : a.join b = .low ↔ a = .low ∧ b = .low` and `lowEq_equiv (Γ) : Equivalence (lowEq Γ)`.
- **Constructs:** security lattice as an inductive, case analysis on labels, Equivalence structure (refl/symm/trans)
- **Notes:** Core only. Every IFC problem repeats these definitions verbatim. The cheatsheet explains low-equivalence as 'what the attacker can see'.

#### E149 · One-time pad decrypts

`one_time_pad_decrypts` · easy · 1-2 min

- **Spec:** For `BitVec n`, define `enc k m := m ^^^ k` and `dec k c := c ^^^ k`. Prove `otp_correct (k m : BitVec n) : dec k (enc k m) = m`.
- **Constructs:** BitVec xor, rw with BitVec.xor_assoc / xor_self / xor_zero
- **Notes:** Re-probed: `simp [enc, dec]` leaves `m ^^^ k ^^^ k = m`, so the 3-lemma rw chain is the lesson. Not a duplicate of E083 (bitwise basics): here associativity is chained into xor_self inside a cipher definition. Core only.

#### E150 · Diffie-Hellman key agreement

`diffie_hellman_agreement` · easy · 1-2 min

- **Spec:** Over `ZMod p`, define `pub g x := g ^ x` and `shared mine theirs := theirs ^ mine`. Prove `dh_agree (g : ZMod p) (a b : ℕ) : shared a (pub g b) = shared b (pub g a)`: Alice and Bob compute the same key.
- **Constructs:** ZMod p, pow_mul, mul_comm, unfolding defs
- **Notes:** `ring` closes it after unfolding, which is acceptable for an easy. It introduces the ZMod power notation used by the DDH and Schnorr hards. import Mathlib.

#### M250 · Noninterference for expressions and assignment

`expression_noninterference` · medium · 5-10 min

- **Spec:** A syntactic `Expr` (lit, var, add, mul, lt) has `eval : Mem → Expr → Int` and `label Γ e` (the join of its variables' labels; lit is low). Prove `expr_ni : e.label Γ = .low → lowEq Γ s₁ s₂ → e.eval s₁ = e.eval s₂`. Then prove `assign_ni : (Γ x = .low → e.label Γ = .low) → lowEq Γ s₁ s₂ → lowEq Γ (upd s₁ x (e.eval s₁)) (upd s₂ x (e.eval s₂))`.
- **Constructs:** structural induction on Expr, join_eq_low inversion, memory update by if-then-else, pointwise reasoning
- **Notes:** BANNED: grind, try? (probe: `induction e <;> grind [...]` closes expr_ni). join_eq_low is restated in the spec as a given, proved lemma, or re-proved; the author picks one and says so on the card. The Volpano and constant-time hards reuse this Expr and list expr_ni as their first milestone.

#### M251 · Implicit flows and the pc label

`implicit_flows_pc_label` · medium · 15-20 min

- **Spec:** Loop-free `Com` (skip, assign x a, seq, ite a c d) over atoms `Atom := lit n | var x` (guard true iff ≠ 0), with total `run` and `NI Γ c := ∀ s₁ s₂, lowEq Γ s₁ s₂ → lowEq Γ (run c s₁) (run c s₂)`. `naiveOk Γ` only checks that low targets get low right-hand sides; `pcOk Γ pc c` also requires `pc ⊔ label a ⊑ Γ x` and checks ite branches at `pc ⊔ label guard`. With Γ "h" = high and every other variable low, and `leak := ite (var "h") (l := 1) (l := 0)`, prove `naive_accepts : naiveOk Γ leak = true`, `leak_not_NI : ¬ NI Γ leak` and `pc_rejects : pcOk Γ .low leak = false`. Then prove `pc_sound : pcOk Γ .low c = true → NI Γ c` for every Γ and c.
- **Constructs:** noninterference as a 2-run property, explicit counterexample memories, confinement lemma for high-pc code, induction on commands generalizing pc
- **Notes:** Atoms keep expression NI to a one-line case split, so this problem does not repeat the expression medium and is about pc. Key lemma: pcOk Γ .high c → lowEq Γ s (run c s). Probes: decide proves naive_accepts; leak_not_NI takes 3 lines with explicit s₁ s₂ (decide cannot refute NI over Mem); grind and simp_all fail on pc_sound. BANNED: grind, try? as a precaution. The Volpano hard extends this to while loops and big-step.

#### M252 · Bell-LaPadula: no read up, no write down

`bell_lapadula_basic_security` · medium · 10-15 min

- **Spec:** Levels form a `[PartialOrder L]`. Subjects have clearance `clr : S → L`, objects have class `cls : O → L`, and a state is the current access list `b : List (S × O × Mode)` with `Mode := read | write`. Op `get s o m` adds the triple only if granted (read: cls o ≤ clr s; write: clr s ≤ cls o), else leaves b unchanged; `release s o m` filters it out. Prove `reach_secure`: every b reachable from [] satisfies simple-security and the strict *-property for all its triples. Then prove `no_downward_flow`: in a reachable state, (s,o₁,read) ∈ b and (s,o₂,write) ∈ b imply cls o₁ ≤ cls o₂.
- **Constructs:** state-machine invariant over an inductive Reach, cases on operations, split on if, List.mem_filter / mem_cons, le_trans
- **Notes:** import Mathlib.Order.Basic only (PartialOrder is not in core). Probe: `induction h <;> grind [Secure, apply, granted]` fails. no_downward_flow is the actual point of BLP (it blocks Trojan-horse copying): a short corollary, but it is what the invariant buys. Trusted subjects and the discretionary matrix are out of scope.

#### M253 · Constant-time byte comparison

`constant_time_compare` · medium · 15-20 min

- **Spec:** Over `List (BitVec 8)`, `earlyEq a b : Bool × Nat` returns (result, cycles) and exits at the first mismatch, at a frozen cost per compared byte. `ctEq` folds `acc ||| (a_i ^^^ b_i)` with 3 cycles per byte plus 2 for the final test. Prove `early_leaks` (∃ a b b' of equal length where earlyEq a b and earlyEq a b' have different cycle counts), `ct_cycles` (if lengths are equal, `(ctEq a b).2 = 3 * a.length + 2`) and `ct_correct` (if lengths are equal, `(ctEq a b).1 = decide (a = b)`).
- **Constructs:** cycle counters as Nat, induction generalizing an accumulator, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, decide on a concrete witness
- **Notes:** Re-probed: plain induction with simp_all/omega fails on both ct lemmas; the lemma for ctLoop with arbitrary acc and cyc is the key step. The exact cycle formula pins the behaviour, and ct_correct rules out a constant answer. Time is a Nat counter, not wall clock. Core only.

#### M254 · A stack-height verifier for straight-line bytecode

`stack_height_verifier` · medium · 10-15 min

- **Spec:** `Instr := push n | pop | add | dup | swap`, with `need` and `delta`. `verify : List Instr → Nat → Option Nat` statically computes the final height and fails if some instruction lacks operands. `exec : List Instr → List Int → Option (List Int)` returns none on underflow. Prove `verify_sound : verify p s.length = some h → ∃ s', exec p s = some s' ∧ s'.length = h` and `verify_complete : exec p s = some s' → verify p s.length = some s'.length`.
- **Constructs:** induction generalizing the stack, split at on if/match, Option.bind reasoning, per-instruction case analysis
- **Notes:** Probe (draft): `induction p generalizing s <;> grind [...]` fails. Distinct from H019 (compiler correctness): here a static check implies no runtime failure. It is the warm-up for the typed verifier with jumps. Core only.

#### M255 · Landlock layers only restrict

`landlock_layer_semantics` · medium · 15-20 min

- **Spec:** Named subset of Landlock ABI v1 filesystem. `Rule := (beneath : Path, rights : List Access)`, `Layer := (handled : List Access, rules : List Rule)`, `Path := List String`. A layer allows (p, a) iff a ∉ handled, or some rule with `beneath <+: p` has a ∈ rights. A stack of layers allows iff every layer allows. Prove `restrict_only` (pushing a layer never grants anything new), `layer_perm` (permuting the layers gives the same decision), `descend` (allowed on p implies allowed on p ++ q) and `add_rule`: for a ∈ L.handled, the stack L' :: ls with r added to L allows (p, a) iff L :: ls allows it, or (r.beneath <+: p ∧ a ∈ r.rights ∧ ls allows it).
- **Constructs:** List.any/all with Bool reflection, List.isPrefixOf_iff_prefix, IsPrefix.trans, List.Perm.all_eq
- **Notes:** BANNED: grind, try? (re-probed: plain `grind [allowed, Layer.allows]` closes descend with no hints). restrict_only and layer_perm alone are one-liners; the add_rule iff is the core. Access is an own inductive with a few rights (read_file, write_file, read_dir, make_reg). Core only.

#### M256 · Seccomp filters: when rule order matters

`seccomp_first_match_filters` · medium · 15-20 min

- **Spec:** `structure Rule (α) where hit : α → Bool; act : Action`, with `Action := allow | kill`. `firstMatch dflt rules x` is the action of the first rule whose hit is true, else dflt. Stacked filters combine by most-restrictive: kill wins. Prove `order_matters` (concrete Nat syscall numbers: two orders of the same two rules give different decisions), `perm_of_conflict_free` (if `ConflictFree rules := ∀ r₁ ∈ rules, ∀ r₂ ∈ rules, ∀ x, r₁.hit x → r₂.hit x → r₁.act = r₂.act`, then `rules.Perm rules'` gives the same firstMatch at every x) and `stack_comm` (the combined decision is invariant under permuting the filters).
- **Constructs:** induction on List.Perm (nil/cons/swap/trans), a membership-based conflict-freedom predicate transported along Perm, decide on concrete rules
- **Notes:** Trap (probed): `matches` is a keyword and cannot be a field name, so use `hit`. Probes: decide proves order_matters on concrete function-valued rules; grind fails on perm_of_conflict_free. The swap case is where conflict-freedom is used; the trans case needs ConflictFree transported by Perm.mem_iff. Named subset: seccomp-BPF return precedence reduced to two actions; BPF bytecode not modelled. Core only.

#### M257 · Jailed path resolution cannot escape

`chroot_path_resolution` · medium · 15-20 min

- **Spec:** `Comp := name s | dot | dotdot`. `jailResolve root p := (p.foldl (stepJ root.length) root.reverse).reverse`, where stepJ pushes names, ignores dot, and pops on dotdot only when the stack is longer than root (openat2 RESOLVE_IN_ROOT without symlinks). `normalize p := (p.foldl stepN []).reverse`, where stepN pops on dotdot whenever the stack is nonempty. Prove `in_jail : root <+: jailResolve root p`, `jail_eq : jailResolve root p = root ++ normalize p` and `naive_escapes : ∃ root p, ¬ root <+: normalize (root.map .name ++ p)`.
- **Constructs:** List.foldl with a generalized stack invariant, reverse/append lemmas, IsPrefix, decide counterexample
- **Notes:** Invariant: foldl (stepJ root.length) (st ++ root.reverse) p = foldl stepN st p ++ root.reverse. Probes: naive_escapes closes by decide with root = ["jail"], p = [dotdot, name "etc"]; grind fails on in_jail and jail_eq. CWE-22 path traversal is the motivating bug. Core only.

#### M258 · One-time pad perfect secrecy

`one_time_pad_perfect_secrecy` · medium · 15-20 min

- **Spec:** For a finite additive group G (`[AddGroup G] [Fintype G]`) with uniform key `PMF.uniformOfFintype G`, prove `otp_uniform (m : G) : PMF.map (fun k => m + k) (uniformOfFintype G) = uniformOfFintype G` and `otp_perfect : ∀ m₀ m₁, PMF.map (m₀ + ·) (uniformOfFintype G) = PMF.map (m₁ + ·) (uniformOfFintype G)`. Instantiate both for bit strings `Fin n → ZMod 2`, where + is XOR.
- **Constructs:** PMF.ext, PMF.map_apply, tsum_eq_single, uniformOfFintype_apply, group cancellation
- **Notes:** Re-probed: simp makes no progress and grind fails. Solution path: ext c → map_apply → tsum_eq_single (-m + c). Trap: `abel` fails on a noncommutative AddGroup; use simp / neg_add_cancel_left. Distinct from H085 (quantum qudit pad). import Mathlib.

#### M259 · Reusing a pad leaks the message difference

`two_time_pad_leaks` · medium · 10-15 min

- **Spec:** `twoTime (m : G × G) := (uniformOfFintype G).map fun k => (m.1 + k, m.2 + k)` over `[AddCommGroup G] [Fintype G]`. Prove `twoTime_diff : (twoTime m).map (fun c => c.1 - c.2) = PMF.pure (m.1 - m.2)`: the attacker learns m.1 − m.2 with certainty. Then prove `twoTime_insecure [Nontrivial G] : ¬ ∀ m m', twoTime m = twoTime m'`.
- **Constructs:** PMF.map_comp, PMF.map_const, funext to a constant function, congrArg on PMF.map, PMF.pure separation by evaluation, exists_ne
- **Notes:** Re-probed: simp and grind fail on twoTime_diff, and the 4-line manual proof compiles. PMF.pure_injective is absent at the pin, so evaluate both sides at a point. The lesson is that perfect secrecy holds for one use of the key (Venona). import Mathlib.

#### M260 · Perfect secrecy means every adversary guesses at chance

`ind_game_perfect_secrecy` · medium · 15-20 min

- **Spec:** Given `encD : M → PMF C` with `hps : ∀ a b, encD a = encD b`, let `coin := uniformOfFintype Bool` and `indGame encD m₀ m₁ A := coin.bind fun b => (encD (if b then m₁ else m₀)).bind fun c => PMF.pure (A c == b)`. Prove `ind_uniform : indGame encD m₀ m₁ A = coin` for all m₀ m₁ and every adversary `A : C → Bool`, and the corollary `ind_win : indGame encD m₀ m₁ A true = 1/2`.
- **Constructs:** PMF.bind_comm, PMF.bind_const, rewriting under binders, Bool case analysis on a coin, ℝ≥0∞ value of a uniform Bool
- **Notes:** Game-based security, distinct from the distribution-equality form. Re-probed: both statements elaborate and grind fails. Draft path: rewrite encD to encD m₀, bind_comm, guess-of-coin lemma, bind_const. The adversary is an arbitrary function with no computational bound. import Mathlib.

#### M261 · A one-time MAC from a pairwise-independent hash

`carter_wegman_one_time_mac` · medium · 15-20 min

- **Spec:** Over `ZMod p` with p prime and key `k = (a, b) : ZMod p × ZMod p`, `tag k m := a * m + b`. Prove `pair_unique : m ≠ m' → ∃! k, tag k m = t ∧ tag k m' = t'` and `consistent_keys : (Finset.univ.filter fun k => tag k m = t).card = p`. Together: after seeing one valid (m, t), a forger who picks m' ≠ m and any t' succeeds for exactly 1 of the p keys consistent with what it saw.
- **Constructs:** ExistsUnique with an explicit witness, field division in ZMod p, linear_combination, Finset.card_bij
- **Notes:** Re-probed: grind fails on pair_unique and simp fails on consistent_keys. Trap (draft): `rw [← ZMod.card p]` fails with 'motive is not type correct'; use Eq.trans with a `Finset.univ.card = p` fact. import Mathlib.

#### M262 · Merkle proofs bind the leaf

`merkle_proof_binding` · medium · 10-15 min

- **Spec:** With uninterpreted leaf hash `Lf : β → α` and node hash `H : α → α → α`, `root H a path` folds a path of `(isRight : Bool, sibling : α)` steps over the starting digest a. Prove `merkle_binding : x ≠ y → root H (Lf x) path = root H (Lf y) path → Collision H ∨ ∃ u v, u ≠ v ∧ Lf u = Lf v`, where `Collision H := ∃ x₁ y₁ x₂ y₂, (x₁, y₁) ≠ (x₂, y₂) ∧ H x₁ y₁ = H x₂ y₂`.
- **Constructs:** induction on the path generalizing both digests, by_cases at each level, explicit collision witnesses
- **Notes:** Security as extraction: a forged proof yields a collision. No probability. Probe (draft): grind fails and the manual proof compiles. The separate leaf hash models domain separation. Core only (no Mathlib needed).

#### H149 · Noninterference for a while-language with a security type system

`volpano_noninterference` · hard · 1-1.5 h

- **Spec:** `Com := skip | assign x e | seq | ite b c d | while b c` over the Expr of the expression-noninterference problem, with an inductive big-step `BigStep c s t`. Typing `WT Γ pc c` (Volpano-Smith-Irvine): assignment needs `pc ⊔ label e ⊑ Γ x`; ite and while type their bodies at `pc ⊔ label b`. Prove termination-insensitive NI: `WT Γ .low c → BigStep c s₁ t₁ → BigStep c s₂ t₂ → lowEq Γ s₁ s₂ → lowEq Γ t₁ t₂`.
- **Constructs:** rule induction on big-step generalizing the second run, cases inversion, pc-label typing, confinement by rule induction, reuse of expression NI
- **Milestones:**
  1. expr_ni: a low-labelled expression evaluates equally in low-equivalent memories
  2. confinement: WT Γ .high c → BigStep c s t → lowEq Γ s t (high-context code, loops included, never writes low variables)
  3. ni_pc: the main statement for arbitrary pc, by induction on the first derivation generalizing s₂ t₂
- **Notes:** Solution path: induct on the first BigStep generalizing s₂ t₂. With a low guard, both runs take the same branch or loop decision (expr_ni) and the IH applies. With a high guard, confinement on both runs plus lowEq symmetry and transitivity. The while-true case inverts the second run with cases and uses the IH twice. Builds on the implicit-flow medium (loop-free); what is new is loops and big-step. Core only. The NI shape is the same as in the mediums.

#### H150 · Constant-time programs have secret-independent timing

`constant_time_type_system` · hard · 45-75 min

- **Spec:** Commands with table lookups `x := T[e]` (T : Int → Int a fixed public table), assignment, seq, ite and while, under the baseline constant-time leakage model. Big-step `Exec c s t tr cyc` records a trace `tr : List Obs` (branch outcomes and lookup addresses) and a Nat cycle count: 1 per assignment and branch, 1 or 10 per lookup by the frozen `cached : Int → Bool`. Typing `CT Γ c` requires low guards, low lookup indices, and low right-hand sides for low targets. Prove `ct_secure : CT Γ c → lowEq Γ s₁ s₂ → Exec c s₁ t₁ tr₁ cyc₁ → Exec c s₂ t₂ tr₂ cyc₂ → tr₁ = tr₂ ∧ cyc₁ = cyc₂ ∧ lowEq Γ t₁ t₂`. Also prove `ttable_leaks`: for `x := T[h]` with h high and a fixed `cached` that hits on 0 only, there are two low-equivalent runs with different cycle counts.
- **Constructs:** big-step with leakage outputs, rule induction generalizing the second run, cost as a function of the trace, concrete counterexample
- **Milestones:**
  1. expr_ni restated for this language's expressions
  2. cycles_of_trace: Exec c s t tr cyc → cyc = cost tr for a frozen cost function
  3. trace_eq: CT Γ c → two runs from low-equivalent memories have equal traces and low-equivalent results
  4. ttable_leaks with explicit memories and both derivations built by constructors
- **Notes:** Solution path: induct on the first Exec generalizing the second run. Low guards force the same branch, so traces agree, and cycles then agree via cycles_of_trace. Unlike Volpano, high branches are forbidden outright (no confinement is needed) and the observer sees addresses and time, which is why it is 45-75 min rather than 1.5 h. No speculation. Core only.

#### H151 · A typed bytecode verifier: verified programs never get stuck

`bytecode_verifier_never_stuck` · hard · 1.5-2 h

- **Spec:** Named subset of the JVM type-checking verifier (StackMapTable style): an operand stack of `Val := int n | bool b`, and `Instr := pushI n | pushB b | add | lt | pop | jmp t | jz t | halt`; no locals, exceptions or subroutines. `step : List Instr → State → Option State` (none = stuck). A stack map `ann : Nat → List Ty` is checked by `check p ann`: ann 0 = [], and for each pc the instruction's transfer on ann pc succeeds and every successor q has q < p.length and ann q = the transfer's output. Prove `never_stuck : check p ann = true → Reach p ⟨0, []⟩ s → halted p s ∨ ∃ s', step p s = some s'`. As sanity checks, include `check_accepts` (by decide: a concrete program with a backward jmp and a jz passes check for a given ann) and `unchecked_sticks` (a concrete program such as [pushB true, pushI 1, add] reaches a stuck state).
- **Constructs:** well-typedness invariant w.r.t. annotations, progress plus preservation for a small-step machine, induction on Reach, Bool-to-Prop extraction from List.all over List.range, getElem? reasoning
- **Milestones:**
  1. wf p ann s := s.pc < p.length ∧ s.stack.map Val.ty = ann s.pc; wf_init from check
  2. check_at: check p ann = true → pc < p.length → checkAt p ann pc = true
  3. preservation: check p ann = true → wf s → step p s = some s' → wf s'
  4. progress: check p ann = true → wf s → halted p s ∨ ∃ s', step p s = some s'
- **Notes:** Solution path: extract per-pc facts from check, prove preservation and progress by cases on the instruction and the typed stack shape, then induct on Reach. The sanity checks stop a vacuous check from satisfying never_stuck; the author must confirm check_accepts closes by decide (ann written as a match on Nat). Distinct from H020 (term typing) and from the straight-line height verifier (control flow plus annotations). Core only.

#### H152 · Jailed resolution with symlinks stays in the root

`symlink_jail_resolution` · hard · 1-1.5 h

- **Spec:** Extend the jailed resolver with a symlink table `links : List String → Option (Bool × List Comp)` (absolute?, target), keyed by full path. The frozen `resolve links root : Nat → List String → List Comp → Option (List String)` works on the reversed stack of the chroot medium, starting at root.reverse and returning st.reverse. When `(s :: st).reverse` is a link, the target is spliced in front of the remaining components: an absolute target restarts at root.reverse (openat2 RESOLVE_IN_ROOT), a relative one continues at st. Each hop costs 1 fuel, and fuel 0 at a link returns none (ELOOP). Defined with `termination_by (fuel, comps.length)`. Prove `in_root : resolve links root fuel root.reverse comps = some r → root <+: r`, `no_links_agrees : resolve (fun _ => none) root fuel root.reverse p = some (jailResolve root p)` and `self_loop_eloop : links (root ++ [s]) = some (false, [.name s]) → resolve links root fuel root.reverse [.name s] = none`.
- **Constructs:** well-founded recursion on a lexicographic measure, fun_induction on the resolver, a suffix/prefix invariant on the stack, Option reasoning, induction on fuel
- **Milestones:**
  1. step_inv: one name/dot/dotdot step keeps root.reverse <:+ st (the dotdot floor)
  2. in_root_gen: root.reverse <:+ st → resolve links root fuel st comps = some r → root <+: r, by fun_induction
  3. no_links_gen: root.reverse <:+ st → resolve (fun _ => none) root fuel st p = some (p.foldl (stepJ root.length) st).reverse
  4. self_loop_eloop by induction on fuel, unfolding resolve with rw
- **Notes:** Feasibility probed: the 4-way match resolver (fuel drops only at link hops) is accepted with `termination_by fuel _ comps => (fuel, comps.length)` and the default decreasing_by, and fun_induction yields its cases. The shared reversed-stack representation keeps no_links_agrees structural. self_loop_eloop stops a resolver that ignores fuel and shows ELOOP. WF definitions do not reduce under decide, so concrete facts go through rw [resolve]. Core only.

#### H153 · Shannon: perfect secrecy needs as many keys as messages

`shannon_key_space_bound` · hard · 45-75 min

- **Spec:** `structure Scheme K M C` has `keygen : PMF K`, deterministic `enc : K → M → C`, `dec : K → C → M` and `correct : ∀ k m, dec k (enc k m) = m`. `PerfectlySecret S := ∀ m₀ m₁, S.keygen.map (S.enc · m₀) = S.keygen.map (S.enc · m₁)`. Prove `shannon [Fintype K] [Fintype M] [Nonempty M] (S) : PerfectlySecret S → Fintype.card M ≤ Fintype.card K`.
- **Constructs:** PMF.support, mem_support_map_iff, support_nonempty, choose, Fintype.card_le_of_injective, injectivity from correctness
- **Milestones:**
  1. common_ct: some c lies in the support of every message's ciphertext distribution (fix k₀ ∈ support and m₀, set c := enc k₀ m₀, transport through PerfectlySecret)
  2. key_for: ∀ m, ∃ k ∈ keygen.support, enc k m = c
  3. the chosen-key map M → K is injective because dec k c = m
- **Notes:** Re-probed: the statement elaborates and grind fails. The draft reports a ~20-line full proof (aesop fails). Solution path: the three milestones in order, then card_le_of_injective. import Mathlib.

#### H154 · DDH fails in (ZMod p)ˣ: the Legendre symbol leaks

`ddh_fails_mod_p` · hard · 1-1.25 h

- **Spec:** For p prime with p ≠ 2 and g : ZMod p with `orderOf g = p - 1`, prove `sq_iff_even : IsSquare (g ^ n) ↔ Even n` and `dh_square : IsSquare (g ^ (a * b)) ↔ IsSquare (g ^ a) ∨ IsSquare (g ^ b)`. Then, for the distinguisher `D A B C := (IsSquare C ↔ IsSquare A ∨ IsSquare B)`, prove `D_accepts_dh : ∀ a b, D (g^a) (g^b) (g^(a*b))` and `D_rejects : ∃ a b c, ¬ D (g^a) (g^b) (g^c)`.
- **Constructs:** ZMod.euler_criterion, orderOf_dvd_iff_pow_eq_one, pow_mul, parity (Nat.even_mul, p = 2k+1), cancellation in ℕ
- **Milestones:**
  1. g_ne_zero from orderOf g = p - 1 (orderOf_eq_zero_iff')
  2. euler_step: IsSquare (g ^ n) ↔ (p - 1) ∣ n * (p / 2)
  3. parity: with p = 2k+1, 2k ∣ n * k ↔ Even n
  4. dh_square from sq_iff_even and Nat.even_mul
- **Notes:** Re-probed: sq_iff_even elaborates and grind fails; the draft reports ~20-line proofs. A rejected triple is a = b = 0, c = 1. The security lesson: DDH is false in the full group (ZMod p)ˣ, which is why DH runs in a prime-order subgroup. The probabilistic advantage (D accepts a random triple with probability 1/2) is out of scope. import Mathlib.

#### H155 · Schnorr identification: special soundness extracts the key

`schnorr_special_soundness` · hard · 45-75 min

- **Spec:** In a finite CommGroup G with `Fintype.card G = q`, q prime, a transcript (R, c, s) for public key X verifies iff `g ^ s.val = R * X ^ c.val` (c s : ZMod q). Prove `completeness` (an honest prover with secret x and nonce r, so X = g^x.val, R = g^r.val and s = r + c*x, verifies) and `extract` (two verifying transcripts with the same R and c₁ ≠ c₂ give `X = g ^ ((s₁ - s₂) * (c₁ - c₂)⁻¹).val`).
- **Constructs:** exponents mod the group order (pow_mod_card), ZMod.val casts, pow_add/pow_mul through val, mul_right_cancel, field inverse in ZMod q
- **Milestones:**
  1. exp_mod: (a : ZMod q) = b → y ^ a = y ^ b for a b : ℕ
  2. val_hom: y ^ (a + b).val = y ^ a.val * y ^ b.val and y ^ (a * b).val = (y ^ a.val) ^ b.val
  3. difference: g ^ (s₁ - s₂).val = X ^ (c₁ - c₂).val
  4. extract via mul_inv_cancel₀ and exp_mod at exponent 1
- **Notes:** Re-probed: the extract statement elaborates and grind fails; the draft reports a ~25-line extractor proof. Solution path: milestones 1 → 2 → 3, then raise to (c₁ - c₂)⁻¹. The formula holds for every g and X, since X ^ q = 1. This is the proof-of-knowledge core of Schnorr signatures. import Mathlib.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| PMF core API (map, bind, pure, uniformOfFintype, ext) | yes | Re-checked: #check PMF.uniformOfFintype : (α) → [Fintype α] → [Nonempty α] → PMF α; PMF.map_apply : (map f p) b = ∑' a, if b = f a then p a else 0; PMF.ext : (∀ x, p x = q x) → p = q; PMF.uniformOfFintype G elaborates for [AddGroup G] [Fintype G], so Nonempty comes from Zero (import Mathlib). |
| PMF monad laws for the IND game | yes | Re-checked: PMF.bind_comm, PMF.bind_const : (p.bind fun x => q) = q, PMF.map_comp : map g (map f p) = map (g ∘ f) p, PMF.map_const : map (Function.const α b) p = PMF.pure b. indGame and `indGame … true = 1/2` (in ℝ≥0∞) elaborate. `grind [indGame, coin]` fails. |
| PMF support API for Shannon's theorem | yes | Re-checked: PMF.mem_support_map_iff : b ∈ (map f p).support ↔ ∃ a ∈ p.support, f a = b; PMF.support_nonempty; Fintype.card_le_of_injective (f) : Injective f → card α ≤ card β. The Scheme structure and the shannon statement elaborate; `grind [PerfectlySecret]` fails. The draft author reports a ~20-line full proof. |
| OTP uniformity tier honesty | yes | Re-checked: `simp` makes no progress and `grind` fails on map (fun k => m + k) (uniformOfFintype G) = uniformOfFintype G. tsum_eq_single signature at the pin carries a SummationFilter argument (∑'[L]), which elaborates transparently for plain ∑'. |
| Two-time pad leak | yes | Re-checked: `simp [twoTime, PMF.map_comp]` leaves a goal and `grind [twoTime, PMF.map_comp, PMF.map_const]` fails. The manual proof `unfold twoTime; rw [PMF.map_comp]; have : (…) ∘ (…) = Function.const G (m.1 - m.2) := by funext k; simp; rw [this, PMF.map_const]` compiles. PMF.pure_injective is absent (draft); evaluate at a point instead. |
| PMF.bernoulli | **no** | Draft: deprecated at the pin. Use PMF.uniformOfFintype Bool for coins. |
| Narrow PMF import | **no** | Draft: Mathlib.Probability.ProbabilityMassFunction.{Constructions,Monad} lack uniformOfFintype. Use import Mathlib. |
| Euler criterion and orderOf for DDH | yes | Re-checked: ZMod.euler_criterion (p) [Fact p.Prime] {a} (ha : a ≠ 0) : IsSquare a ↔ a ^ (p / 2) = 1; orderOf_dvd_iff_pow_eq_one : orderOf x ∣ n ↔ x ^ n = 1; orderOf_eq_zero_iff'. sq_iff_even (p ≠ 2, orderOf g = p - 1) elaborates; plain `grind` fails. |
| Finite group exponent arithmetic for Schnorr | yes | Re-checked: pow_mod_card (a : G) (n) : a ^ (n % Fintype.card G) = a ^ n; ZMod.natCast_self (n) : (n : ZMod n) = 0. The extract statement over [CommGroup G] [Fintype G] [Fact q.Prime] with (c s : ZMod q) elaborates; `grind [verifies]` fails. |
| Carter-Wegman MAC | yes | Re-checked: pair_unique statement elaborates and `grind [tag]` fails; `simp [tag]` leaves (univ.filter fun k => tag k m = t).card = p unsolved. ZMod.card n : Fintype.card (ZMod n) = n. Draft trap kept: rw [← ZMod.card p] fails with 'motive is not type correct'. |
| ElGamal correctness as a medium | **no** | Draft: `field_simp; ring` closes it. Dropped. |
| DH agreement (easy) | yes | Draft: closes by ring after unfolding, which is fine for an easy. |
| BitVec XOR/OR lemmas (core) | yes | Re-checked: BitVec.or_eq_zero_iff : x \|\|\| y = 0#w ↔ x = 0#w ∧ y = 0#w; BitVec.xor_eq_zero_iff : x ^^^ y = 0#w ↔ x = y. `simp [enc, dec]` leaves m ^^^ k ^^^ k = m (stays easy, rw chain needed). |
| Constant-time compare tier honesty | yes | Probed: with ctLoop accumulating acc \|\|\| (a ^^^ b) and cyc + 3, `induction a generalizing b <;> cases b <;> simp_all [ctEq, ctLoop] <;> omega` fails on ct_cycles, and the same without omega fails on ct_correct (accumulator stuck at a ^^^ b, 3). The generalized-accumulator lemma is required. |
| Core List lemmas for sandbox policies | yes | Draft: List.Perm.all_eq, List.Perm.any_eq, List.isPrefixOf_iff_prefix, List.IsPrefix.trans, List.prefix_append (core). List.Perm.forall_iff does not exist. |
| Landlock tier honesty | yes | Re-checked and corrected: plain `grind [allowed, Layer.allows]` (no hand-picked hints) already closes descend. So grind must be banned; aesop is unavailable in core. The draft reports that simp_all alone fails on add_rule and descend. |
| seccomp model with function-valued rules | yes | Probed: a structure field named `matches` fails to parse (keyword), so it is renamed to `hit`. With `structure Rule (α) where hit : α → Bool; act : Action`, `decide` proves firstMatch .kill [r1, r2] 59 ≠ firstMatch .kill [r2, r1] 59 on concrete Nat rules. `grind [firstMatch, ConflictFree, List.Perm]` fails on perm_of_conflict_free. |
| Jailed path resolution (medium) | yes | Probed: stepJ/stepN over a reversed stack with foldl; `⟨["jail"], [.dotdot, .name "etc"], by decide⟩ : ∃ root p, ¬ root <+: normalize (root.map .name ++ p)` compiles. `grind [jailResolve, stepJ]` fails on in_jail and `induction p <;> grind [...]` fails on jail_eq. |
| Symlink resolver recursion shape (hard) | yes | Probed: a 4-way pattern-match resolver (fuel decreases only at a link hop, otherwise comps shrinks), with `termination_by fuel _ comps => (fuel, comps.length)`, is accepted with the default decreasing_by. `fun_induction resolve links root fuel cur comps` produces cases (sorry only). The main risk from the draft is resolved. |
| Expression noninterference tier honesty | yes | Draft: `induction e <;> grind [Expr.eval, Expr.label, Lbl.join, lowEq]` closes expr_ni, so ban grind/try?; simp_all fails. |
| Loop-free pc checker: counterexample and soundness | yes | Probed: `naiveOk Γ0 leak = true` by decide. `¬ NI Γ0 leak` by intro h; specialise at s₁ := fun x => if x = "h" then 1 else 0, s₂ := fun _ => 0, x := "l"; simp [run, leak, upd, Expr.eval] (3 lines, compiles). `grind` fails on ¬NI. On pcOk soundness, `induction c <;> grind [...]` fails and `induction c generalizing pc <;> simp_all [...]` fails. |
| Bell-LaPadula with narrow import | yes | Probed with import Mathlib.Order.Basic: Mode/Op/apply (Classical if on granted)/inductive Reach/Secure elaborate. `induction h <;> grind [Secure, apply, granted]` fails on reach_secure. |
| Stack-height verifier, Merkle not closed by grind | yes | Draft: `induction p generalizing s <;> grind [...]` failed on the verifier; `induction path generalizing a b <;> grind [root, Collision]` failed, and a manual merkle_binding proof compiled. |
| Bytecode verifier spec shape (core) | yes | Draft: Ty/Val/Instr inductives, step via `match p[s.pc]?, s.stack with`, inductive Reach, transfer/succs/checkAt/check with (List.range p.length).all, and never_stuck all elaborate (sorry only). The added sanity examples need `check` to be computable with decide; the author must confirm by decide on the concrete program (ann given as a match on Nat). |
| While-language big-step relation (core) | yes | Draft: inductive BigStep : Com → Mem → Mem → Prop with skip/assign/seq/ifT/ifF/whileF/whileT elaborates without Mathlib. |

**Open questions for the topic pilot:**

- Counts are 3 easy, 13 medium and 7 hard, against targets of about 10 and 6. None of them is padding, since each teaches a distinct lesson. If trimming is wanted, two_time_pad_leaks (medium) and constant_time_type_system (hard, which shares Volpano's proof technique) are the weakest. Alternatively, BLP could become an easy-plus medium paired with the IFC easy.
- Bell-LaPadula needs `import Mathlib.Order.Basic` for PartialOrder, so the non-crypto strand is not entirely Mathlib-free. The alternative is a core-only `Fin 3` / Nat level order, which loses the lattice framing. The current recommendation is to keep the narrow import.
- bytecode_verifier_never_stuck: check_accepts must close by `decide` on a concrete program. If `check` uses List.all over List.range with a match-defined ann, confirm that it reduces. Otherwise use `rfl` or `by native-free simp [check]`.
- Should the expression medium give join_eq_low as a proved lemma in the file, or make the learner re-prove it (1 line)? Either is fine, but the card must say which.
- Capabilities (seL4-style) and declassification/robustness are left out. Capabilities go to topic 25. Declassification could be a later medium (delimited release), but it is not added now.
- A Bayes-form perfect-secrecy problem (Pr[M=m | C=c] = Pr[M=m]) and a PMF warm-up easy are not added: E098/M083 already introduce uniformOfFintype and the PMF monad, and the Bayes form overlaps topic 06.

<details><summary>Reviewer's changes to the draft</summary>

- Reshaped implicit_flow_naive_checker into implicit_flows_pc_label. The draft version (decide on naiveOk/pcOk plus a 3-line counterexample, as probed) was about 5 min, too easy for a medium. It now also proves pcOk soundness for loop-free commands. Its expressions are atoms, so it does not duplicate the expression medium. Probed that grind and simp_all fail on soundness.
- Corrected the seccomp spec: a structure field named `matches` does not parse (keyword), so it is renamed to `hit` and recorded as a modeling rule. Probed that decide works on concrete function-valued rules. Made ConflictFree membership-based so it transports along Perm.
- Corrected the Landlock feature claim: plain `grind [allowed, Layer.allows]` closes descend with no hand-picked hints (re-probed). The ban on grind/try? stays; aesop is unavailable in core.
- Symlink hard: probed that the lexicographic `termination_by (fuel, comps.length)` resolver compiles and fun_induction works, which removes the main risk. Switched it to the medium's reversed-stack representation so no_links_agrees is structural. Added self_loop_eloop so the fuel/ELOOP behaviour is actually specified. Milestones rewritten to generalized-invariant form.
- Bytecode hard: added the sanity theorems check_accepts (a concrete program with jumps passes) and unchecked_sticks (an unchecked program gets stuck), so a vacuously strict check cannot satisfy never_stuck. preservation and progress milestones now carry the check hypothesis.
- Volpano hard: dropped the wt_mono milestone (not needed with the induction generalizing pc). Time adjusted to 1-1.5 h, since loop-free pc soundness is now a medium.
- Constant-time type system hard: retiered from 1-1.25 h to 45-75 min (no confinement is needed because high guards are forbidden). Fixed `cached` in ttable_leaks so the counterexample is concrete.
- Bell-LaPadula: probed with import Mathlib.Order.Basic, and grind fails on the invariant. Time lowered to 10-15 min, since no_downward_flow is a two-line corollary.
- Constant-time compare: re-probed that naive induction fails on both ct lemmas (an accumulator lemma is needed). earlyEq's per-byte cost is made explicit as frozen.
- Two-time pad: re-probed that simp/grind fail and the manual 4-line proof compiles; kept as a medium.
- OTP perfect secrecy: wrote otp_perfect out as an explicit PMF equality and confirmed that Nonempty G comes from AddGroup (probed). Noted the distinction from H085.
- Expression NI: the statement now spells out assign_ni through `upd`. Noted the choice of providing join_eq_low.
- Merkle: reclassified as core-only (no Mathlib needed).
- DDH: stated as p ≠ 2 instead of 'odd prime' to match the probed form. Named D_accepts_dh and D_rejects.
- Re-verified the feature claims for PMF names and signatures, euler_criterion, orderOf lemmas, pow_mod_card, ZMod.natCast_self, BitVec or/xor_eq_zero_iff, and statement elaboration plus grind failure for Shannon, IND, Carter-Wegman, Schnorr and DDH. Added new features_checked entries for seccomp, the jail medium, the resolver recursion, the pc checker, BLP and the CT compare.
- Reordered entries in teaching order: the IFC strand (expression, pc, BLP, CT compare), then bytecode, sandbox and crypto. No duplicates against lean/INDEX.md were found (E083 bit basics, E098/M083 PMF, H019/H020/H021 semantics and H085 quantum pad are all distinct).

</details>
