# Lean 15 · Databases (query languages and theory)

Catalog section for `lean/medium|hard/15_databases/` (warm-ups in `lean/easy/`). Part of `plan/BUILD_SPEC.md`; index and change log in [`../lean.md`](../lean.md). Source: catalog run, reviewed.

## Topic conventions

**Topic conventions (lean 15_databases)**, from the pilot E143–E147 and M239. Learner run on M239: solved, no hints, first `./check` passed (weak evidence of difficulty). Items marked † were re-probed at the pin while writing this block; facts marked (cat) come from the probe table below and were not re-run.

- **Files.** Four per folder: `problem.lean`, `solution.lean`, `guide.lean`, `cheatsheet.md`. Easies go in `lean/easy/<ID>_<slug>/`, the rest in `lean/<tier>/15_databases/<ID>_<slug>/`. `import Mathlib` comes right after the header comment, then `namespace <ID>` (guide: `<ID>Guide`). Header tags end with `mathlib`. Folders are standalone: copy spec blocks, never import another problem. The cheatsheet links `../../TACTIC_STATES.md` from easy and `../../../TACTIC_STATES.md` from medium/hard.
- **Relational algebra (M240, M241; H143 adapts it).** Copy from M239's SPEC, comments included: `abbrev Tuple (n : ℕ) : Type := Fin n → ℕ`; `inductive RA : ℕ → Type` with `rel (name n)`, `sel p q`, `proj f q`, `prod q₁ q₂`, `union q₁ q₂`, `diff q₁ q₂`; `abbrev SetDB : Type := (n : ℕ) → ℕ → Set (Tuple n)`; `def evalSet (D : SetDB) : {n : ℕ} → RA n → Set (Tuple n)`. The `sel` arm is `{t | t ∈ evalSet D q ∧ p t = true}`: membership first, explicit `= true`. The `rel` arm is `| _, .rel r n => D n r` (name before arity in `rel`, arity before name in `D`).
- **Bags.** E144 fixes only `Multiset (Tuple n)`, `+` = UNION ALL, `-` = EXCEPT ALL. No pilot file defines `BagDB`, `evalBag` or `supp`. This form compiles†, so use it: `abbrev BagDB : Type := (n : ℕ) → ℕ → Multiset (Tuple n)`; `def evalBag (D : BagDB) : {n : ℕ} → RA n → Multiset (Tuple n)` with arms `D n r`, `(evalBag D q).filter (fun t => p t = true)`, `(evalBag D q).map (fun t => t ∘ f)`, `(evalBag D q₁).bind (fun u => (evalBag D q₂).map (fun v => Fin.append u v))`, `+`, `-`; `def supp (D : BagDB) : SetDB := fun n r => {t | t ∈ D n r}`.
- **SQL NULL (M242, M243).** Copy E145's SPEC: `inductive TV | tt | ff | unk deriving DecidableEq`, `ofBool`, `abbrev Val := Option ℤ`, `eq3 : Val → Val → TV` (three arms). Add `TV.and`, `TV.or`, `TV.not` as `def`s in the spec. A table is a `List`; WHERE is `R.filter (fun x => cond x = .tt)`.
- **Dependencies (M246, M247, H145, H146).** Copy E146's `Agree {A V : Type} (X : Finset A) (t u : A → V)` and `SatFD {A V : Type} (R : Set (A → V)) (X Y : Finset A)`. They need no `DecidableEq`; put `[DecidableEq A]` (and `[Fintype A]`) only where `∪`, `∩`, `\` or `univ` appears. Tell the reader that X → Y is a dependency, not Lean's `→`.
- **Schedules (M248, M249, H147, H148).** Copy E147's `structure Op (T X : Type)`, `Conflict`, `Edge`, `SerializableBy (rank : T → ℕ) (s : List (Op T X))`. `rank` comes first, and `Ti Tj` are explicit. The head of the list runs first. `ConflictSerializable s := ∃ rank : T → ℕ, Function.Injective rank ∧ SerializableBy rank s` is in no pilot spec yet: add it. The GOAL repeats E147's sentence that, for finitely many transactions, this is the order form of the textbook definition.
- **No channel, crash or leakage model.** Nothing here is a protocol. H148's `Ev`, `Holds` and `Strict2PL` are the only event model, and its GOAL says: exclusive locks only, no aborts, no crashes.
- **Not covered by the pilot:** Datalog (M244, H144), conjunctive queries (M245), `Decomp` (H146), `Pred`/`RAp` (H143). The first problem in each strand takes its names from the Modeling rules; later ones copy them verbatim.
- **Spec text.** The GOAL defines every domain word and symbol in place. Each spec definition gets a one- or two-line comment, including `''`, `∘` and `Fin.append` where used. Theorem statements end in `:=` inside the SPEC; the hole follows `-- END SPEC`. Database `D` and rank arguments come before `{n}` and the query. Theorem names are short snake_case facts (`opt_sound`, `no_two_cycle`).
- **SKELETONs.** One per theorem, `/- SKELETON · <name>`, with numbered steps in plain words and right-aligned refs (`R4 → R6 → R2`). Write a checkpoint as `checkpoint   ⊢ …`, or as the bare state or new hypotheses under the step, quoted as Lean prints them (`val✝`, `TV.unk`, `RA.sel`).
- **Helper lemmas.** Step 0 of the SKELETON names each helper (`mkSel_sound`), gives its full statement **and its binders**, says it goes above the theorem outside the spec, and says why it must hold for an arbitrary argument. The learner found M239's first version unclear on binders; it is now fixed. In hards, write helpers as `MILESTONE` holes instead.
- **HINTS.** After `end <ID>`: H1 the idea, H2 the order of lemmas with R-refs, H3 near-code.
- **Guide toys (never the exercise's objects).** Reuse per strand. Plain syntax tree: `Src` (`base`, `drop`, `both`) with `den : Src → Set ℤ`. Indexed syntax tree: `Sig n` (`inp`, `gain`, `join`) with `val`, `mkGain`, `fuse`. NULL: `Lamp` (`on`, `off`, `broken`) and `relay` on `Option ℕ`. A `∀` behind a name: `Below S f c`, `Shrinks size R`. An `∧` behind a name: `InOrder a b c d`. Bags: `Multiset ℕ` literals and `x < 5`. The cheatsheet says which toy plays which exercise object.
- **Guide style.** Entries are `example`s with a "rest of the goal" predicate `P (…)` and a finishing hypothesis (`h`, `k` or `g`). One new step per entry. Part W combines them on toys. Do not make W a line-by-line template: the learner reported that M239's W3 and W4 carry over almost unchanged, which makes a medium too easy.
- **Induction on `RA n`.** `induction q with | rel r n | sel p q ih | proj f q ih | prod q₁ q₂ ih₁ ih₂ | …` works directly; Lean handles the index. `cases q with | sel p' q => … | _ => rfl` handles constructors that a function only rebuilds. Never `cases opt q` inside the induction: it leaves `ih` unchanged. Rewrite with the helper before unfolding `evalSet`.
- **Set goals.** `ext t`, then `simp only [evalSet, Set.mem_setOf_eq, Bool.and_eq_true]`, then `tauto`. Without `ext`, `simp [evalSet]` gets stuck on an intersection. For projections, unfold first, then `rw [Set.image_image]`, then `rfl`. The merged index map is `g ∘ f`, because the inner projection acts first.
- **Bag goals.** `Multiset.count_filter` (not a default simp lemma) gives an `if`; then `count_add`, `count_sub`, `split_ifs`. `rw [Multiset.count_add]` fails while a `filter` sits between `count` and `+`. `simp only [evalBag, Multiset.mem_filter]` proves the `sel` membership equation, and `simp only [evalBag, Multiset.filter_add]` proves pushdown through `union`†. `decide` compares literal bags.
- **NULL goals.** Case-split the `Option` before computing. `rfl`, `simp [eq3]` and `grind [eq3]` all fail on `eq3 x none` with `x` a variable†; `cases x <;> simp [eq3]` works†. Facts about `TV` tables close with `cases a <;> cases b <;> rfl`†. For filters use `List.filter_eq_nil_iff`, then `intro` before `rw`, which does not rewrite under binders.
- **FD goals.** `intro` sees through `SatFD` and `Agree`; `simp` and `aesop` do not unless given the names. The element is implicit in `hYX haY` and explicit in `h a haX`. `grind [Agree]` proves `Agree` transitivity and `Agree X t u → Agree Y t u → Agree (X ∪ Y) t u`†, so these are not worth a milestone. `h.symm` on an `Agree` fails†.
- **Schedule goals.** `rcases h with ⟨h1, b, hb, hc, h2⟩ | h` opens `h : Edge (a :: s) Ti Tj` with no `unfold`†. `Relation.TransGen (Edge s)` typechecks, and `induction hab with | single h1 | tail _ h1 ih` plus `lt_trans` proves H147's milestone 1 in two lines†. `omega` needs the rank inequalities in the context first. Use `conflict_symm` by re-proving it, not by importing it.
- **What automation closes†.** M239: `induction q <;> grind [opt, evalSet, mkSel.eq_def, mkProj.eq_def]` closes all cases, hence `BANNED: grind, try?`. With plain `mkSel, mkProj`, `grind` fails on `sel` and `proj`; so do `simp_all` and `aesop`. Easies: `grind [evalSet]` closes E143, and `grind` with the definitions closes E146 and both E147 theorems. Every tier-honesty probe on a function defined by `match` must therefore try `f.eq_def` as well as `f`.
- **Traps must be reproducible.** The learner's one complaint was a true claim about `grind` that failed when tried the obvious way. Quote the exact call for every automation claim, run it, and quote real error text ("Did not find an occurrence of the pattern", "Expected type must not contain free variables").
- **Known bans and overlaps (cat).** M240(a) falls to `aesop`; M246(a) to `induction h <;> grind [SatFD, SatAll, Agree]`; M248's swap lemma to `grind [Edge, Conflict]` (banned there). M242(b) falls to `simp_all` plus `grind`, so (a) carries that problem.


**Scope:** Topic 15 teaches the theory behind query languages and database correctness. It covers relational algebra under set and bag semantics, rewrite soundness, SQL NULL three-valued logic, Datalog fixed points, conjunctive-query containment, functional dependencies and lossless decomposition, and conflict serializability with strict two-phase locking. Everything is stated over spec-level models in Mathlib only, with no physlib. Boundary with topic 03 (semantics): 03 covers program semantics (IMP, STLC), while here the objects are relations, queries, dependencies and schedules. Fixed points and induction on indexed families are used only as tools; this topic never re-teaches Knaster–Tarski (H039) or Kleene iteration for abstract interpreters (H025). Storage engines, WAL recovery, MVCC and snapshot isolation are out of scope.

**Libraries and features:** Mathlib only (import Mathlib or narrower; no physlib). Multiset: filter, map, bind, count, +, truncated −; count_filter, count_add, count_sub, count_bind, mem_sub, filter_add, filter_sub, filter_bind, filter_map, bind_bind, bind_singleton, map_bind, mem_bind, induction_on. Multiset.filter_or, Multiset.map_filter and Multiset.card_filter_le do NOT exist. Set: ext, image, setOf, iUnion, ⋂ notation with Set.mem_iInter₂ (Set.biInter does NOT exist). Finset: biUnion, filter, card, card_lt_card, card_le_univ, eq_of_subset_of_card_le, union_comm, union_self. Fin tuples: Fin.append, Fin.castAdd, Fin.natAdd, Fin.addCases, Fin.append_left/right, Fin.append_assoc, finAddFlip, finAddFlip_apply_castAdd/natAdd. Fixed points: OrderHom.lfp (lfp_le, le_lfp, map_lfp, lfp_induction), Function.iterate, Function.iterate_succ_apply', Monotone.iterate. Relations: Relation.TransGen / ReflTransGen (single, head, tail, head_induction_on). Ranking: Finite.wellFounded_of_trans_of_irrefl, Std.Irrefl, Fintype.equivFin. Option.pure_def. List: filter, filter_eq_nil_iff, flatMap, mem_flatMap, idxOf (needs BEq, which comes from DecidableEq), Nodup, getElem?.

**Modeling rules** (every problem in this topic states these):

- Library and layout: Mathlib only, no physlib. Header tag `mathlib`. One `namespace <ID>` per file, because names such as `closure`, `step`, `Edge`, `TP` and `J` clash with Mathlib. Folders are lean/medium/15_databases/ and lean/hard/15_databases/. Easy warm-ups sit flat in lean/easy/.
- Positional relational algebra, used by every RA problem. A tuple of arity n is `Tuple n := Fin n → ℕ`. The core AST is `inductive RA : ℕ → Type` with exactly six constructors: `rel (name n : ℕ) : RA n`; `sel (p : Tuple n → Bool) (q : RA n) : RA n`; `proj (f : Fin m → Fin n) (q : RA n) : RA m`, which maps tuple t to t ∘ f and so covers column reordering, dropping and duplication; `prod (q₁ : RA n) (q₂ : RA m) : RA (n+m)`, whose tuples are `Fin.append u v`; `union`; and `diff`. Join is `sel` over `prod`. There is no rename, because positions make it unnecessary. Predicates are shallow Bool functions everywhere except H1, which replaces them with a deep `Pred n` language.
- Databases map (arity, name) to a relation: `SetDB := (n : ℕ) → ℕ → Set (Tuple n)` and `BagDB := (n : ℕ) → ℕ → Multiset (Tuple n)`. `evalSet` is frozen: sel = setOf filter, proj = image, prod = {t | ∃ u ∈ ·, ∃ v ∈ ·, t = Fin.append u v}, union = ∪, diff = \. `evalBag` is frozen: sel = Multiset.filter, proj = Multiset.map, prod = bind (fun u => map (Fin.append u)), union = + (UNION ALL), diff = truncated − (EXCEPT ALL). `supp D n r := {t | t ∈ D n r}` turns a bag database into a set database, and `Positive q` means q has no `diff` node.
- Dependency theory uses the named perspective; positional RA and named dependency theory are both standard and are deliberately kept separate. Attributes are a type `A` with `[DecidableEq A]`, plus `[Fintype A]` whenever `Finset.univ` or a closure bound is needed. Attribute sets are `Finset A`, tuples are total functions `A → V`, and a relation is `R : Set (A → V)`; finiteness of R is never assumed. `Agree X t u := ∀ a ∈ X, t a = u a`. `SatFD R X Y := ∀ t ∈ R, ∀ u ∈ R, Agree X t u → Agree Y t u`. `SatAll R F := ∀ fd ∈ F, SatFD R fd.1 fd.2`, with `F : List (Finset A × Finset A)`. The projection of R onto S is modelled as the cylinder `cyl S R := {t | ∃ u ∈ R, Agree S t u}`, so a natural join of projections is an intersection of cylinders. The two-way join in the Heath medium is written out explicitly as natJoin.
- SQL NULL: a value is `Option ℤ`, and `none` is NULL. Truth values are `inductive TV | tt | ff | unk` (deriving DecidableEq). Kleene AND, OR and NOT are frozen tables in the spec, and `ofBool : Bool → TV`. A comparison that involves NULL yields `unk`; `IS NULL` never yields `unk`. WHERE keeps a row iff its condition evaluates to `tt`. Tables in the SQL problems are `List`s, and row order is irrelevant to every statement.
- Datalog: the only program is transitive closure, `T(x,y) :- E(x,y).  T(x,z) :- E(x,y), T(y,z).` The EDB is `E : Set (V × V)`. The rule body is `J E T := {p | ∃ y, (p.1, y) ∈ E ∧ (y, p.2) ∈ T}`. The immediate-consequence operator `TP E : Set (V×V) →o Set (V×V)`, `T ↦ E ∪ J E T`, is frozen as an OrderHom, and the semantics is `OrderHom.lfp (TP E)`. Naive iterates are `(TP E)^[k] ∅`. There is no negation and no stratification.
- Conjunctive queries are over a single binary relation E. A query `CQ k` has variables `Fin k`, a body `List (Fin k × Fin k)` and a binary head `Fin 2 → Fin k`. Answers `ans Q D : Set (Fin 2 → V)` are defined over any `V : Type` and any `D : Set (V × V)`, and containment quantifies over all such V and D. A homomorphism `IsHom Q₂ Q₁ θ` is a variable map `θ : Fin k₂ → Fin k₁` that sends atoms to atoms and the head to the head. The spec supplies a `Decidable (IsHom Q₂ Q₁ θ)` instance so that concrete instances can be checked by `decide`.
- Transactions: `structure Op (T X) where txn : T; item : X; isWrite : Bool`. `Conflict a b := a.txn ≠ b.txn ∧ a.item = b.item ∧ (a.isWrite ∨ b.isWrite)`. A schedule is `List (Op T X)`, and list position is time. The precedence graph is defined recursively: `Edge [] = False`, and `Edge (a :: s) Ti Tj := (a.txn = Ti ∧ ∃ b ∈ s, Conflict a b ∧ b.txn = Tj) ∨ Edge s Ti Tj`. `SerializableBy rank s := ∀ Ti Tj, Edge s Ti Tj → rank Ti < rank Tj`, and `ConflictSerializable s := ∃ rank : T → ℕ, Injective rank ∧ SerializableBy rank s`. This is the standard order characterisation (conflict-equivalent to the serial schedule in rank order), and every card says so.
- Locking (H6 only) uses exclusive locks only. Events are `inductive Ev | lock (t : T) (x : X) | op (o : Op T X) | commit (t : T)`, and a schedule is `List (Ev T X)`. Time is the ℕ position, read with `s[i]?`. Strict 2PL means a lock is held from its lock event until its transaction's commit. There are no aborts, no crashes and no shared locks, and each transaction commits at most once. Serializability is restated positionally over op events, which is the same notion as Edge applied to the op subsequence. Binders in the Strict2PL structure must be typed explicitly, as in `∀ (i : ℕ) (o : Op T X), …`.
- Counterexamples ('holds for sets, fails for bags', 'fails with EXCEPT', 'not contained') are stated as `¬ ∀ …` or `¬ ∃ θ, …`. Use fixed small instances first: arity 1 bags with one or two tuples, `Fin 3` attributes for the lossy decomposition, and 2–4-variable CQs. Equality or inequality of concrete Multisets, and the existence of concrete CQ homomorphisms, are closed by `decide` (native_decide is forbidden).

| ID | Title | Tier | Time | Was |
|---|---|---|---|---|
| E143 | Cascaded selections merge into one | easy | 2-3 min |  |
| E144 | Selection over UNION ALL keeps multiplicities | easy | 2-3 min |  |
| E145 | WHERE x = NULL returns nothing | easy | 2-3 min |  |
| E146 | Trivial functional dependencies hold | easy | 1-2 min |  |
| E147 | A serialization order rules out 2-cycles | easy | 2-3 min |  |
| M239 | A peephole optimizer for relational algebra is sound | medium | 15-20 min |  |
| M240 | What transfers from set semantics to bag semantics | medium | 15-20 min |  |
| M241 | Bag join is commutative up to column order | medium | 15-20 min |  |
| M242 | NOT IN with a NULL in the subquery returns no rows | medium | 10-15 min |  |
| M243 | Three-valued logic collapses to Boolean logic without NULLs | medium | 15-20 min |  |
| M244 | Datalog transitive closure is the least fixed point | medium | 10-15 min |  |
| M245 | Conjunctive-query containment via homomorphisms (Chandra–Merlin) | medium | 10-15 min |  |
| M246 | Armstrong's axioms: soundness and derived rules | medium | 15-20 min |  |
| M247 | Heath's theorem: lossless two-way decomposition | medium | 15-20 min |  |
| M248 | Conflict-equivalent schedules have the same precedence graph | medium | 15-20 min |  |
| M249 | A serial schedule is serializable in its own order | medium | 15-20 min |  |
| M412 | B+-tree search agrees with the flattened leaves | medium | 15-20 min |  |
| H143 | A selection-pushdown pass is sound under bag semantics | hard | 1-1.5 h |  |
| H144 | Semi-naive Datalog evaluation equals naive evaluation | hard | 1-1.5 h |  |
| H145 | The attribute-closure algorithm is sound and complete | hard | 1.5-2 h |  |
| H146 | BCNF-style decomposition trees are lossless | hard | 45-75 min |  |
| H147 | Conflict-serializable iff the precedence graph is acyclic | hard | 1-1.5 h |  |
| H148 | Strict two-phase locking: serializable and cascadeless | hard | 1-1.5 h |  |

#### E143 · Cascaded selections merge into one

`selection_cascade` · easy · 2-3 min

- **Spec:** With RA, SetDB and evalSet frozen as in the topic rules, prove that for every SetDB D, every query `q : RA n` and every `p p' : Tuple n → Bool`, `evalSet D (.sel p (.sel p' q)) = evalSet D (.sel (fun t => p t && p' t) q)`. In words: σ_p(σ_p'(q)) = σ_{p ∧ p'}(q) under set semantics.
- **Constructs:** inductive RA : ℕ → Type, evalSet, Set.ext, simp with Bool.and_eq_true, tauto
- **Notes:** Replaces the draft's product-tuple-columns warm-up, which was Fin plumbing rather than database content. It introduces the RA AST and evalSet used by every RA problem, and the card also shows the product-tuple API (Fin.append_left/right). Probed: `ext t; simp [evalSet]; tauto` closes it.

#### E144 · Selection over UNION ALL keeps multiplicities

`bag_selection_union_all` · easy · 2-3 min

- **Spec:** For bags `A B : Multiset (Tuple n)`, a predicate `p : Tuple n → Bool` and a tuple `t`, prove `Multiset.count t ((A + B).filter (fun s => p s = true)) = if p t = true then Multiset.count t A + Multiset.count t B else 0`.
- **Constructs:** Multiset, Multiset.count, Multiset.filter, + as UNION ALL, Multiset.filter_add, Multiset.count_add, Multiset.count_filter
- **Notes:** Introduces bag semantics as Multiset, with multiplicity read off by count. The card explains that + is UNION ALL and truncated − is EXCEPT ALL. simp with count_filter closes it, which is fine for an easy.

#### E145 · WHERE x = NULL returns nothing

`where_equals_null` · easy · 2-3 min

- **Spec:** The spec gives `TV := tt | ff | unk`, `Val := Option ℤ` (none = NULL) and `eq3 : Val → Val → TV`, which returns `unk` if either side is NULL and `ofBool (a == b)` otherwise. Prove `eq3 none none = .unk`, and prove `R.filter (fun x => eq3 x none = .tt) = []` for every table `R : List Val`.
- **Constructs:** inductive TV, Option as NULL, List.filter, List.filter_eq_nil_iff, cases on Option
- **Notes:** Introduces the 3VL types and the rule that WHERE keeps only rows whose condition is tt, both used by the two SQL mediums. `simp [eq3]` closes the filter statement, which is fine for an easy.

#### E146 · Trivial functional dependencies hold

`trivial_fd_holds` · easy · 1-2 min

- **Spec:** With `Agree` and `SatFD` as frozen in the topic rules (attributes `A`, tuples `A → V`, attribute sets `Finset A`), prove `Y ⊆ X → SatFD R X Y` for every relation `R : Set (A → V)`. This is Armstrong's reflexivity rule.
- **Constructs:** Agree, SatFD, Finset subset, intro
- **Notes:** Introduces the named-perspective FD definitions used by the Armstrong and Heath mediums and by H3 and H4.

#### E147 · A serialization order rules out 2-cycles

`ranking_excludes_two_cycle` · easy · 2-3 min

- **Spec:** With Op, Conflict, the recursive `Edge` and `SerializableBy` as frozen, prove `Conflict a b → Conflict b a`. Then prove that if `SerializableBy rank s`, there are no transactions `Ti Tj` with both `Edge s Ti Tj` and `Edge s Tj Ti`.
- **Constructs:** structure Op, Conflict, Edge (recursive precedence graph), SerializableBy, omega
- **Notes:** Introduces the schedule model used by the swap and serial mediums and by H5 and H6. The card states that ConflictSerializable (an injective rank consistent with every edge) is the order characterisation of conflict-equivalence to a serial schedule. The draft probe closes it with rintro + omega.

#### M239 · A peephole optimizer for relational algebra is sound

`peephole_optimizer_sound` · medium · 15-20 min

- **Spec:** The spec freezes RA, evalSet and three rewrites. `mkSel p q` builds `sel (fun t => p t && p' t) q'` when q is `sel p' q'`, and `sel p q` otherwise. `mkProj f q` builds `proj (g ∘ f) q'` when q is `proj g q'`, and `proj f q` otherwise. `opt` rebuilds the tree bottom-up, using mkSel and mkProj at the sel and proj nodes. Prove `∀ {n} (q : RA n), evalSet D (opt q) = evalSet D q` for every SetDB D.
- **Constructs:** induction on an indexed inductive family, helper lemmas mkSel_sound/mkProj_sound by cases on the subquery, Set.ext, Set.image_image, Bool.and_eq_true
- **Notes:** A standalone 'selection pushdown through prod' theorem was dropped earlier because `ext; simp [evalSet]; aesop` closes it. This pass needs real AST induction. Trap: the sel case must reason about `mkSel p (opt q)` without knowing the shape of `opt q`, so first prove `evalSet D (mkSel p q) = evalSet D (.sel p q)` for all q. The selection_cascade easy is the key step of that lemma.

#### M240 · What transfers from set semantics to bag semantics

`set_vs_bag_semantics` · medium · 15-20 min

- **Spec:** Positive (no diff node) and supp are frozen. (a) For every positive `q : RA n` and every tuple t, prove `t ∈ evalBag D q ↔ t ∈ evalSet (supp D) q`. (b) EXCEPT ALL breaks this: `¬ ∀ (D : BagDB) (q : RA 1) (t : Tuple 1), (t ∈ evalBag D q ↔ t ∈ evalSet (supp D) q)`. (c) The set identity σ_{p∨q}(r) = σ_p(r) ∪ σ_q(r) fails for bags: `¬ ∀ (D : BagDB) (p q : Tuple 1 → Bool) (r : RA 1), evalBag D (sel (fun t => p t || q t) r) = evalBag D (union (sel p r) (sel q r))`. (d) It does hold for bags when p and q are exclusive (`∀ t, ¬ (p t = true ∧ q t = true)`).
- **Constructs:** induction on RA under a shape hypothesis, Multiset.mem_filter/mem_map/mem_bind/mem_add, Multiset.mem_sub, Multiset.ext with count_filter, concrete counterexamples closed by decide
- **Notes:** Merges the draft's or-split and positive-agreement mediums, which were each too thin. BANNED: aesop, filter_add_filter, filter_add_not. Probed: `induction q <;> aesop (add norm […])` closes (a), and simp_all does not. `decide` closes (c) at a one-tuple bag with p = q = true. (d) is `ext t; simp [evalBag, Multiset.count_filter]` and then a case split. For (b), take D 1 0 = {t, t}, D 1 1 = {t} and q = diff: t is in the bag result {t} but not in the set result ∅. Trap in (a): the IH must quantify over t, and Positive splits into conjunctions at prod and union.

#### M241 · Bag join is commutative up to column order

`bag_join_commutative` · medium · 15-20 min

- **Spec:** Under bag semantics, prove `evalBag D (prod q₂ q₁) = evalBag D (proj (finAddFlip : Fin (m + n) ≃ Fin (n + m)) (prod q₁ q₂))` for all `q₁ : RA n` and `q₂ : RA m`. In words: swapping the operands of a product changes only the column order, and every tuple keeps its multiplicity.
- **Constructs:** Multiset.bind_bind, Multiset.bind_singleton, Multiset.map_bind, finAddFlip, Fin.addCases, finAddFlip_apply_castAdd/natAdd, funext
- **Notes:** Solution path (probed by the drafter): first prove `Fin.append u v ∘ finAddFlip = Fin.append v u` with funext, Fin.addCases and simp [finAddFlip]. Then rewrite the maps as binds of singletons, swap the binds with bind_bind, and finish with congr. Reviewer probe: the statement elaborates, and `simp [evalBag]; grind` fails. The bag statement is strictly stronger than the set one.

#### M242 · NOT IN with a NULL in the subquery returns no rows

`sql_not_in_with_null` · medium · 10-15 min

- **Spec:** The spec freezes Kleene `TV.or` and `TV.not`, `eq3`, `in3 x : List Val → TV` (ff on [], otherwise `TV.or (eq3 x s) (in3 x S)`) and `notIn3 x S := TV.not (in3 x S)`. (a) If `none ∈ S`, then `R.filter (fun x => notIn3 x S = .tt) = []` for every table R. (b) For a non-NULL x and NULL-free S, `notIn3 (some a) (S.map some) = .tt ↔ a ∉ S`.
- **Constructs:** induction on the subquery list, three-valued OR absorbing unk, List.filter_eq_nil_iff, case analysis on TV
- **Notes:** Reviewer probe: grind and `induction S <;> simp_all <;> aesop` fail on (a). (b) is closed by `induction S <;> simp_all […] <;> grind`; it stays as a non-vacuity check, showing that without NULLs NOT IN is set non-membership. Key fact for (a): `none ∈ S → in3 x S ≠ .ff`, so NOT IN is never tt.

#### M243 · Three-valued logic collapses to Boolean logic without NULLs

`three_valued_where` · medium · 15-20 min

- **Spec:** Rows are `Row n := Fin n → Option ℤ`. Conditions are `Cond n := eqC (i : Fin n) (c : ℤ) | isNull i | and | or | not`. The spec freezes a Kleene `eval3 : Cond n → Row n → TV`, where eqC is eq3 and isNull is `ofBool (r i).isNone`, and a Boolean `eval2 : Cond n → (Fin n → ℤ) → Bool`, where isNull is false. (a) For NULL-free rows (`∀ i, r i ≠ none`), prove `eval3 c r = ofBool (eval2 c (fun i => (r i).getD 0))`. (b) Excluded middle fails: `∃ c r, eval3 (.or c (.not c)) r ≠ .tt`. (c) De Morgan holds: `eval3 (.not (.and p q)) r = eval3 (.or (.not p) (.not q)) r`.
- **Constructs:** structural induction on a condition language, Option cases, TV case analysis, a concrete witness
- **Notes:** Distinct from the NOT IN medium, which inducts over a subquery list; here the induction runs over condition syntax. Reviewer probe: `induction c <;> simp_all <;> grind […]` fails, and `induction c <;> aesop` times out. (b) says that `WHERE p OR NOT p` can drop rows with NULLs. (c) closes by case analysis on the two TV values, so (a) carries the problem.

#### M244 · Datalog transitive closure is the least fixed point

`datalog_transitive_closure_lfp` · medium · 10-15 min

- **Spec:** For the transitive-closure program with EDB `E : Set (V × V)` and frozen operator `TP E T := E ∪ J E T`, with `J E T := {p | ∃ y, (p.1, y) ∈ E ∧ (y, p.2) ∈ T}` (TP as an OrderHom), prove `OrderHom.lfp (TP E) = {p | Relation.TransGen (fun a b => (a, b) ∈ E) p.1 p.2}`.
- **Constructs:** OrderHom.lfp, OrderHom.lfp_le (prefixed point), OrderHom.map_lfp, Relation.TransGen.head_induction_on, le_antisymm
- **Notes:** Drafter probe: a 10-line solution compiles, and grind fails. Reviewer probe: `aesop (add norm [TP])` fails. Trap: the ⊇ direction is an induction on TransGen that unfolds the lfp once per step with `rw [← OrderHom.map_lfp]`. Do not ban lfp_le, because this problem teaches that API.

#### M245 · Conjunctive-query containment via homomorphisms (Chandra–Merlin)

`cq_containment_homomorphism` · medium · 10-15 min

- **Spec:** With CQ, ans, Contained (over all `V : Type` and `D : Set (V × V)`), IsHom and its Decidable instance frozen: (a) prove `Contained Q₁ Q₂ ↔ ∃ θ : Fin k₂ → Fin k₁, IsHom Q₂ Q₁ θ`. (b) Use (a) to show that `Q(x,z) :- E(x,y), E(y,z), E(x,y'), E(y',z)` (4 variables) and `Q'(x,z) :- E(x,y), E(y,z)` (3 variables) are contained in each other. (c) Use (a) to show that the 2-path query Q' is not contained in the edge query `Qe(x,z) :- E(x,z)`, that is, `¬ Contained Q' Qe`.
- **Constructs:** canonical (frozen) database, valuation composition, quantification over V : Type, deciding containment by searching homomorphisms with decide
- **Notes:** Reviewer probe: (a) takes 5 lines (canonical database `{a | a ∈ Q₁.body}` with valuation id), so this is retimed from 15-20 min. (c) was added because it shows the real payoff, that containment becomes decidable: `decide` proves `¬ ∃ θ, IsHom Qe Q' θ`, and also proves the explicit homomorphisms ![0,1,2,1] and ![0,1,2] for (b). Trap: apply the containment hypothesis as `h (Fin k₁) _ (show Q₁.head ∈ ans Q₁ (canonDB Q₁) from ⟨id, …, rfl⟩)`. grind fails on the ← direction.

#### M246 · Armstrong's axioms: soundness and derived rules

`armstrong_axioms_sound_and_derived_rules` · medium · 15-20 min

- **Spec:** The spec freezes `inductive Derives (F) : Finset A → Finset A → Prop` with the rules mem ((X,Y) ∈ F), refl (Y ⊆ X), augment (from X → Y derive X ∪ Z → Y ∪ Z) and trans. (a) Soundness: `Derives F X Y → SatAll R F → SatFD R X Y` for every R. (b) Using only the four rules, derive union `Derives F X Y → Derives F X Z → Derives F X (Y ∪ Z)`, decomposition `Derives F X (Y ∪ Z) → Derives F X Y`, and pseudotransitivity `Derives F X Y → Derives F (Y ∪ W) Z → Derives F (X ∪ W) Z`.
- **Constructs:** rule induction on an inductive derivation, building derivation trees from augment + trans, Finset.union_comm/union_self rewriting inside derivations
- **Notes:** Reshaped. Reviewer probe: `induction h <;> grind [SatFD, SatAll, Agree]` closes (a), so (a) is the warm-up part and the derived rules carry the problem. grind and aesop (with constructors) fail on the union rule. Hint for union: augmenting X → Y with X gives X → X ∪ Y after `Finset.union_self`; augmenting X → Z with Y gives X ∪ Y → Z ∪ Y; then use trans and union_comm.

#### M247 · Heath's theorem: lossless two-way decomposition

`heath_lossless_decomposition` · medium · 15-20 min

- **Spec:** Let `natJoin R X Y := {t | (∃ u ∈ R, Agree X t u) ∧ (∃ w ∈ R, Agree Y t w)}`, the join of the projections onto X and Y. (a) `R ⊆ natJoin R X Y` always. (b) If `X ∪ Y = Finset.univ` and `SatFD R (X ∩ Y) Y`, then `natJoin R X Y = R`. (c) The FD is needed: over `A = Fin 3` with `X = {0,1}` and `Y = {1,2}`, `¬ ∀ R : Set (Fin 3 → ℕ), natJoin R X Y = R`.
- **Constructs:** Set.ext, funext with a case split on a ∈ X ∪ Y, chaining Agree equalities, a concrete spurious tuple
- **Notes:** Drafter probe: (b) compiles in about 12 lines, and grind and aesop fail. The counterexample is R = {![0,0,0], ![1,0,1]}, which yields the spurious tuple ![0,0,1]. H4 generalises (b) to arbitrary schemas and decomposition trees.

#### M248 · Conflict-equivalent schedules have the same precedence graph

`conflict_equivalence_preserves_precedence` · medium · 15-20 min

- **Spec:** The spec freezes `inductive SwapStep`: `pre ++ a :: b :: post` steps to `pre ++ b :: a :: post` when `¬ Conflict a b`. (a) If `Relation.ReflTransGen SwapStep s s'`, then `∀ Ti Tj, Edge s Ti Tj ↔ Edge s' Ti Tj`. (b) Hence `ConflictSerializable s ↔ ConflictSerializable s'`.
- **Constructs:** Relation.ReflTransGen induction, induction on the prefix list, Edge over append, Conflict symmetry
- **Notes:** BANNED: grind. Drafter probe: `induction pre <;> grind [Edge, Conflict]` closes the swap lemma. Reviewer probe: `induction pre <;> aesop (add norm [Edge, Conflict])` errors and `induction pre <;> simp_all [Edge, Conflict] <;> tauto` times out, so the manual case analysis is the lesson. Trap: the base case (pre = []) needs a case split on whether the moved pair is itself the edge. It cannot be, because a and b do not conflict, and every other pair keeps its relative order.

#### M249 · A serial schedule is serializable in its own order

`serial_schedule_serializable` · medium · 15-20 min

- **Spec:** `serial (ord : List T) (ops : T → List (X × Bool)) := ord.flatMap (fun t => (ops t).map (fun p => ⟨t, p.1, p.2⟩))` runs each transaction's operations as one block, in the order given by `ord`. For `[DecidableEq T]` and `ord.Nodup`, prove `SerializableBy (fun t => ord.idxOf t) (serial ord ops)`.
- **Constructs:** List.flatMap, List.idxOf, List.Nodup, Edge over append (helper lemma), induction on ord
- **Notes:** Connects the rank definition to real serial schedules. Reviewer probe: `induction ord <;> grind [serial, Edge, Conflict]` fails. Helper to prove first: `Edge (l₁ ++ l₂) Ti Tj ↔ Edge l₁ Ti Tj ∨ Edge l₂ Ti Tj ∨ (∃ a ∈ l₁, ∃ b ∈ l₂, Conflict a b ∧ a.txn = Ti ∧ b.txn = Tj)`. Within one block every op has the same txn, so no conflict is possible there.

#### M412 · B+-tree search agrees with the flattened leaves

`bplus_tree_search` · medium · 15-20 min

- **Spec:** Frozen: `inductive Node (V : Type) | leaf (kvs : List (Nat × V)) | inner (seps : List Nat) (kids : List (Node V))`, with any fan-out, and three pairs of mutually recursive functions (one on a node, one on a list of children). `flat t` is the concatenation of the leaves' pairs, left to right: the map the tree stands for. `Bounded t lo hi`: a leaf's keys strictly increase and lie in [lo, hi); an inner node is `BoundedL kids seps lo hi`, where `BoundedL [t] [] lo hi := Bounded t lo hi`, `BoundedL (t :: ts) (s :: ss) lo hi := lo < s ∧ s < hi ∧ Bounded t lo s ∧ BoundedL ts ss s hi`, and every other shape is `False` (so there is one more child than separators, and child i holds keys in [sep_{i-1}, sep_i)). `search t k` is `kvs.lookup k` at a leaf and `searchL kids seps k` at an inner node, where `searchL (t :: ts) (s :: ss) k := if k < s then search t k else searchL ts ss k`, `searchL (t :: _) [] k := search t k` and `searchL [] _ _ := none`: it enters one child per level. Given with proofs in the spec: `lookup_iff` (on a strictly sorted leaf, `kvs.lookup k = some v ↔ (k, v) ∈ kvs`) and the mutual pair `keys_in` / `keysL_in` (under `Bounded t lo hi`, every pair of `flat t` has its key in [lo, hi); the same for a list of children). Prove, for `Bounded t lo hi` and every k and v, (1) `search_iff : search t k = some v ↔ (k, v) ∈ flat t`; (2) `search_none : search t k = none ↔ ∀ v, (k, v) ∉ flat t`; and (3) `needs_bounds : ∃ (t : Node Nat) (k v : Nat), (k, v) ∈ flat t ∧ search t k = none`. Holes: the three proofs, plus the mutual pair of helper lemmas that the learner states.
- **Constructs:** nested inductive type, a `mutual … end` pair of theorems with structural recursion, `match` on two lists, `Or.resolve_left` / `Or.resolve_right`, `List.mem_append`, `Option.eq_none_iff_forall_ne_some`, a `decide` witness
- **Notes:** Core Lean only, no import (this topic otherwise uses Mathlib). It is the one storage-structure problem of the topic, here because R40 is shared: only the search theorem of a static tree, with no pages, updates or recovery. Shared with Dafny M154 (fan-out 3) and Verus H086 (any fan-out). k is unrestricted: outside [lo, hi) both sides are false. `search` is frozen, because a learner-written `search` could scan `flat t` and still satisfy (1). File layout: `search_iff` stands alone in its spec region, so the mutual pair goes before that region, after the definitions, under other names (say `search_iff_aux` / `searchL_iff`), and `search_iff` is then `search_iff_aux t lo hi k v h`. Probed in this layout: everything compiles with standard axioms. The mutual pair takes about 26 lines, `search_none` one `simp only`, and the witness `.inner [3] [.leaf [(5, 0)], .leaf []]` with k = 5 closes by `decide`. With the given lemmas in scope, `simp`, `simp_all`, `grind`, `decide`, `omega`, `exact?` and `try?` fail on (1) and (2), and so does `cases t <;> grind […]` on (1). Traps: `induction t` is rejected ('does not support the type … because it is a nested inductive type') and `fun_induction search t k` has no induction principle, so write `mutual theorem … theorem … end` by `cases` / `match`; in the branch that skips a child, `keys_in` (or `keysL_in`) at that child's own range rules k out, which is the point of the invariant. The given `keys_in` / `keysL_in` pair also shows the mutual pattern. The whole development without givens is about 65 proof lines, over the medium band; that is why the two helpers are given. New relative to M019 and H014 (binary search trees, one key per node, plain induction): separators that are not data, data only in the leaves, any fan-out, mutual recursion.

#### H143 · A selection-pushdown pass is sound under bag semantics

`selection_pushdown_pass_bags` · hard · 1-1.5 h

- **Spec:** The spec freezes a deep predicate language `Pred n` (tt, eqCol i j, eqConst i c, and, not) with `eval`, a helper `leftIdx? : Fin (n+m) → Option (Fin n)` (some ⟨i, h⟩ when i < n), and `Pred.left? : Pred (n+m) → Option (Pred n)`, which succeeds iff only left columns are mentioned. It also freezes `RAp` (RA with `sel (p : Pred n)`), its evalBag, `pushSel` and `push`. pushSel moves a selection into the left operand of a prod when left? succeeds and distributes it over union and diff; push applies pushSel bottom-up. Prove `∀ {n} (q : RAp n), evalBag D (push q) = evalBag D q`.
- **Constructs:** deep embedding with index arithmetic (Fin (n+m) → Fin n), Option do-notation reasoning, Multiset.filter_bind/filter_map/filter_add/filter_sub, induction on indexed families
- **Milestones:**
  1. leftIdx_sound: `leftIdx? i = some i' → Fin.append u v i = u i'`
  2. left?_sound: `p.left? = some p' → p.eval (Fin.append u v) = p'.eval u`
  3. filter_prod_left: filtering a bag product by a predicate that factors through the left tuple equals the product of the filtered left bag with the right bag
  4. pushSel_sound: `evalBag D (pushSel p q) = evalBag D (.sel p q)` for all q, by induction on q, with the union and diff cases closed by filter_add and filter_sub; push_sound then follows by induction
- **Notes:** Solution path: leftIdx_sound, then left?_sound by induction on p, then filter_bind + filter_map for the prod case, then pushSel_sound and push_sound by induction. Reviewer probe: `rw [Fin.append_left]` fails with 'motive is not type correct', but `split at h; cases h; convert Fin.append_left u v ⟨i.val, hlt⟩ using 2; exact Fin.ext rfl` works. The card must state that trap. Other traps: the result of left? is `pure …`, so use Option.pure_def. Pushing into the right operand is optional (it needs Fin.subNat) and is not in the spec. The draft probe closes the union/diff cases by simp with filter_add/filter_sub.

#### H144 · Semi-naive Datalog evaluation equals naive evaluation

`datalog_seminaive_equals_naive` · hard · 1-1.5 h

- **Spec:** For the transitive-closure program (TP and J as in the topic rules), `naive E k := (TP E)^[k] ∅`. `semi E : ℕ → Set (V×V) × Set (V×V)` is frozen: semi 0 = (∅,∅) and semi 1 = (E,E). Then from (T, Δ), the next stage is `(T ∪ new, new)` with `new = J E Δ \ T`, so each round joins only the previous round's new facts. Prove (a) `∀ k, (semi E k).1 = naive E k` and (b) `(⋃ k, naive E k) = OrderHom.lfp (TP E)`.
- **Constructs:** Function.iterate, increasing chains, distributivity of a linear rule over ∪, a strengthened invariant (stage and delta together), Set.mem_iUnion, OrderHom.lfp
- **Milestones:**
  1. naive_mono: `naive E k ⊆ naive E (k+1)`
  2. J_union: `J E (A ∪ B) = J E A ∪ J E B`
  3. semi_invariant: `(semi E (k+1)).1 = naive E (k+1) ∧ (semi E (k+1)).2 = naive E (k+1) \ naive E k`
  4. union_is_prefixed: `TP E (⋃ k, naive E k) ⊆ ⋃ k, naive E k` (for lfp_le), and `naive E k ⊆ OrderHom.lfp (TP E)` by induction with map_lfp
- **Notes:** Solution path: prove the strengthened invariant by induction on k, using naive_mono and J_union: naive(k+2) = E ∪ J(naive k ∪ Δ) = naive(k+1) ∪ (J Δ \ naive(k+1)). For (b), ⊆ is induction with map_lfp, and ⊇ is lfp_le applied to the union (a prefixed point, since J only needs one witness stage). No finiteness is needed. Reviewer probe: the frozen `semi` written with `.1/.2` (not a `let (T, Δ)` pattern) compiles, and `induction k <;> aesop` fails on (a). Builds on the Datalog lfp medium but does not depend on it.

#### H145 · The attribute-closure algorithm is sound and complete

`fd_closure_sound_complete` · hard · 1.5-2 h

- **Spec:** With `[Fintype A]`, `step F X := X ∪ (F.toFinset.filter (fun fd => fd.1 ⊆ X)).biUnion Prod.snd` and `closure F X := (step F)^[Fintype.card A] X` frozen, prove two theorems. (a) Soundness: `Y ⊆ closure F X → ∀ (V : Type) (R : Set (A → V)), SatAll R F → SatFD R X Y`. (b) Completeness: `(∀ R : Set (A → Bool), SatAll R F → SatFD R X Y) → Y ⊆ closure F X`.
- **Constructs:** Function.iterate, Finset.biUnion, a cardinality argument for stabilisation (Finset.card_le_univ, Finset.eq_of_subset_of_card_le), the two-tuple Armstrong relation, semantic FD reasoning
- **Milestones:**
  1. step_extensive_mono: `X ⊆ step F X` and `X ⊆ X' → step F X ⊆ step F X'`
  2. step_sound: `SatAll R F → SatFD R X Z → SatFD R X (step F Z)`
  3. grow_or_stable: `(step F)^[k] X = (step F)^[k+1] X ∨ X.card + k ≤ ((step F)^[k] X).card`, plus 'once equal, stays equal'; together they give `step F (closure F X) = closure F X`
  4. armstrong_relation: with C = closure F X, the relation `{fun _ => true, fun a => decide (a ∈ C)}` satisfies every FD in F
- **Notes:** Solution path: soundness by induction on the iteration count with step_sound. For completeness, apply the hypothesis to the two-tuple relation. Its tuples agree exactly on C ⊇ X, so they agree on Y, which forces Y ⊆ C. Closedness makes the relation satisfy F: if L ⊆ C then M ⊆ step F C = C. The stabilisation milestone is the long part (card is bounded by Fintype.card A). Reviewer probe: the definitions and the grow_or_stable statement compile. The draft's `k ≤ card - card` form was replaced with the subtraction-free `X.card + k ≤ …`.

#### H146 · BCNF-style decomposition trees are lossless

`decomposition_tree_lossless` · hard · 45-75 min

- **Spec:** The spec freezes `cyl S R := {t | ∃ u ∈ R, Agree S t u}` (projection onto S as a cylinder, so a join is an intersection) and `inductive Decomp | leaf | split (L M : Finset A) (l r : Decomp)`. It also freezes `leaves : Decomp → Finset A → List (Finset A)`, where a leaf of S gives [S] and a split of S recurses into L ∪ M and S \ (M \ L), and `Valid R d S`, which requires L ∪ M ⊆ S and SatFD R L M at every split. Prove `Valid R d S → (⋂ S' ∈ leaves d S, cyl S' R) = cyl S R`, and the corollary for `S = Finset.univ`, whose right side is `R`.
- **Constructs:** cylinders as projections, generalised Heath lemma, induction on a decomposition tree generalizing the schema, ⋂ over a list (Set.mem_iInter₂, List.mem_append)
- **Milestones:**
  1. cyl_antitone: `S ⊆ S' → cyl S' R ⊆ cyl S R`
  2. split_lossless: `L ∪ M ⊆ S → SatFD R L M → cyl (L ∪ M) R ∩ cyl (S \ (M \ L)) R = cyl S R`
  3. inter_append: the ⋂ over `l₁ ++ l₂` is the intersection of the two ⋂s
  4. cyl_univ: `cyl Finset.univ R = R`
- **Notes:** Solution path for split_lossless: t agrees with u ∈ R on L ∪ M and with w ∈ R on S \ (M \ L). L lies in both, so u and w agree on L and hence on M. Then w agrees with t on all of S: via u on M \ L, and directly elsewhere. Then induct on d, generalizing S. This extends the Heath medium from one split of univ to arbitrary schemas and trees. Checking that the leaves are in BCNF is out of scope (see open questions); the title says 'BCNF-style' for that reason. The drafter probed that cyl/Decomp/leaves/Valid and the ⋂ statement elaborate.

#### H147 · Conflict-serializable iff the precedence graph is acyclic

`acyclic_precedence_iff_serializable` · hard · 1-1.5 h

- **Spec:** For `[Fintype T] [DecidableEq T]` and any schedule `s : List (Op T X)`, prove `ConflictSerializable s ↔ ∀ t, ¬ Relation.TransGen (Edge s) t t`.
- **Constructs:** TransGen induction, topological ranking by counting ancestors (Finset.filter, Finset.card_lt_card), tie-breaking with Fintype.equivFin, injectivity via div/mod, classical decidability
- **Milestones:**
  1. rank_mono_transGen: `SerializableBy rank s → TransGen (Edge s) a b → rank a < rank b` (gives →)
  2. anc_strict: under acyclicity, `Edge s a b → (anc a).card < (anc b).card` with `anc t := Finset.univ.filter (fun u => TransGen (Edge s) u t)`
  3. tiebreak_injective: `rank t := (anc t).card * Fintype.card T + Fintype.equivFin T t` is injective and preserves a strict increase in card
- **Notes:** Solution path: → follows from milestone 1. For ←, anc a ∪ {a} ⊆ anc b, and a ∉ anc a by acyclicity, so the inclusion is strict. Use `open Classical` for the filter predicate. An alternative is `Finite.wellFounded_of_trans_of_irrefl` plus WellFounded.rank, but the card route avoids ordinals. Together with the swap medium, this is the classic textbook theorem.

#### H148 · Strict two-phase locking: serializable and cascadeless

`strict_2pl_serializable_cascadeless` · hard · 1-1.5 h

- **Spec:** Events are `lock t x | op o | commit t`, and `Holds s t x i := ∃ p ≤ i, s[p]? = some (.lock t x) ∧ ∀ c, p ≤ c → c ≤ i → s[c]? ≠ some (.commit t)`. `structure Strict2PL s` is frozen with four fields: op_locked (every op at i holds its item's lock at i), lock_free (a lock event for t on x at p requires that no t' ≠ t holds x at p), commits (every op is followed by its transaction's commit) and commit_once (a transaction's commit position is unique). For `[Fintype T]`: (a) strict 2PL schedules are conflict-serializable, stated positionally as `∃ rank : T → ℕ, Injective rank ∧ ∀ i j a b, i < j → s[i]? = some (.op a) → s[j]? = some (.op b) → Conflict a b → rank a.txn < rank b.txn`. (b) They are cascadeless: if a writes x at i and a different transaction reads x at j > i, then a.txn commits at some c with i < c < j.
- **Constructs:** spec-level lock-table state machine over event positions, case split on lock-acquisition order, Nat.find for commit positions, injective tie-breaking, getElem? reasoning
- **Milestones:**
  1. commit_between: for conflicting ops at i < j, `∃ c, i < c ∧ c < j ∧ s[c]? = some (.commit a.txn)`
  2. commit_pos_unique: a transaction's commit position is unique, and distinct transactions commit at distinct positions
  3. rank: committed transactions get 2·(commit position) and the others get 2·equivFin t + 1. This rank is injective and strictly increases along conflicts, because c(Ti) < j < c(Tj)
- **Notes:** Solution path for commit_between: take the lock positions pi ≤ i (for a) and pj ≤ j (for b); they differ because they are distinct events. If pj < pi, b's transaction still holds x at pi (no commit in [pj, j] ⊇ [pj, pi]), which contradicts lock_free. If pi < pj, a's transaction must not hold x at pj, so it commits at some c in [pi, pj]; c > i because it holds at i, and c ≠ j because s[j] is an op. (b) is a direct corollary. Frozen model caveats on the card: exclusive locks only, no aborts, no crashes. Reviewer probe: the Strict2PL structure compiles with typed binders; untyped `∀ i o` fails on `.op`.

**Features checked at the pin:**

| Feature | OK | Evidence |
|---|---|---|
| Library names used by the cards (re-verified by the reviewer) | yes | #check OK at the pin: Multiset.filter_add_filter, filter_add_not, mem_sub, count_sub, count_filter, count_bind, bind_bind, filter_bind, filter_map; Finset.eq_of_subset_of_card_le, Finset.card_lt_card; Finite.wellFounded_of_trans_of_irrefl (needs [IsTrans] [Std.Irrefl]); List.idxOf (needs [BEq]); finAddFlip_apply_castAdd/natAdd; OrderHom.lfp_induction, OrderHom.map_lfp; Fin.append_assoc/left/right; Relation.TransGen.head_induction_on; List.filter_eq_nil_iff; Set.mem_iInter₂; Function.iterate_succ_apply'; Fintype.equivFin |
| Names that do not exist (re-verified) | **no** | error(lean.unknownIdentifier): Unknown constant `Multiset.map_filter`, `Multiset.card_filter_le`, `Set.biInter`, `Multiset.filter_or`. None of these is needed: use filter_map, ⋂ notation with Set.mem_iInter₂, and count_filter. |
| Indexed inductive RA : ℕ → Type with evalSet / evalBag / supp / Positive (re-verified) | yes | r_ra.lean compiled: the six-constructor `inductive RA : ℕ → Type`, `def evalSet (D : SetDB) : {n : ℕ} → RA n → Set (Tuple n)`, `def evalBag … → Multiset (Tuple n)` (prod via bind/map Fin.append), plus supp and Positive by structural recursion |
| Easy selection cascade (new E1) closes quickly | yes | `ext t; simp [evalSet]; tauto` closes evalSet D (.sel p (.sel p' q)) = evalSet D (.sel (fun t => p t && p' t) q). `ext t; simp [evalSet]` alone leaves an And-reassociation goal. Fine for an easy. |
| Tier honesty: bag/set agreement on positive queries (draft M4(a)) | **no** | `intro n q; induction q <;> aesop (add norm [evalBag, evalSet, Positive, supp])` CLOSES it (#print axioms: propext, Classical.choice, Quot.sound). `simp_all` leaves goals. It was merged into set_vs_bag_semantics with aesop banned. |
| Tier honesty: exclusive or-split under bags (draft M2(c)) | yes | grind, aesop and simp_all fail on the bare statement, but `ext t; simp [evalBag, Multiset.count_filter]; grind` closes it in one line (axioms clean). This part is short and is kept only as one part of the merged medium. |
| decide on a concrete bag counterexample (re-verified) | yes | `def B1 : BagDB := fun n r => if h : n = 1 ∧ r = 0 then {fun _ => 1} else 0`; `intro h; have := h B1 (fun _ => true) (fun _ => true) (.rel 0 1); revert this; decide` proves `¬ ∀ D p q r, evalBag D (sel (p\|\|q) r) = evalBag D (union …)` at arity 1 |
| Bag join commutativity statement elaborates; automation fails | yes | `evalBag D (.prod q₂ q₁) = evalBag D (.proj finAddFlip (.prod q₁ q₂))` elaborates (finAddFlip : Fin (m+n) ≃ Fin (n+m) is inferred). `simp [evalBag]; grind` fails. |
| Tier honesty: NOT IN with NULL | yes | (a) `grind [notIn3, in3, eq3, TV.not, TV.or]` fails; `induction S <;> simp_all […] <;> aesop` fails. (b) `notIn3 (some a) (S.map some) = .tt ↔ a ∉ S` IS closed by `induction S <;> simp_all [notIn3, in3, eq3, TV.not, TV.or, ofBool] <;> grind [...]`, so (b) is a sanity part and (a) carries the problem. |
| Tier honesty: three-valued collapse to Boolean logic | yes | `induction c <;> simp_all [eval3, eval2] <;> grind [eq3, ofBool, TV.and, TV.or, TV.not]` fails in 5 cases; `induction c <;> aesop (add norm …)` hits the heartbeat timeout |
| Tier honesty: Armstrong soundness (draft M9(a)) | **no** | `induction h <;> grind [SatFD, SatAll, Agree]` CLOSES soundness (axioms clean); aesop times out. Derived rules: `grind [Derives.augment, Derives.trans, Derives.refl, Finset.union_comm, Finset.union_self]` and `aesop (add safe constructors Derives)` both fail on the union rule. The problem was reshaped so the derived rules carry it. |
| Chandra–Merlin proof length and decidable instances | yes | Both directions compile in 5 lines total: ← by `rintro ⟨θ, h1, h2⟩ V D t ⟨ν, hν, rfl⟩; exact ⟨ν ∘ θ, …, by rw [← h2]; rfl⟩`; → by `h (Fin k₁) {a \| a ∈ Q₁.body} (show Q₁.head ∈ ans Q₁ {a \| a ∈ Q₁.body} from ⟨id, fun a ha => ha, rfl⟩)`. `grind [Contained, ans, IsHom]` fails on ←. With `instance : Decidable (IsHom Q₂ Q₁ θ) := by unfold IsHom; infer_instance`, `decide` proves `IsHom Q Q' ![0,1,2,1]`, `IsHom Q' Q ![0,1,2]` and `¬ ∃ θ, IsHom Qe Q' θ` (edge query vs 2-path). |
| Datalog lfp tier honesty | yes | TP as an OrderHom compiles; `aesop (add norm [TP])` fails on lfp = TransGen. The draft's probe reports a 10-line proof with lfp_le + TransGen.head_induction_on + map_lfp. |
| Semi-naive definitions (H2) | yes | `def semi E : ℕ → Set (V×V) × Set (V×V) \| 0 => (∅,∅) \| 1 => (E,E) \| k+2 => ((semi E (k+1)).1 ∪ (J E (semi E (k+1)).2 \ (semi E (k+1)).1), J E (semi E (k+1)).2 \ (semi E (k+1)).1)` compiles; `induction k <;> aesop (add norm [semi, naive, TP, J])` fails on `(semi E k).1 = naive E k` |
| FD closure definitions and stabilisation milestone statement (H3) | yes | `step F X := X ∪ (F.toFinset.filter (fun fd => fd.1 ⊆ X)).biUnion Prod.snd` and `closure F X := (step F)^[Fintype.card A] X` compile; the milestone `(step F)^[k] X = (step F)^[k+1] X ∨ X.card + k ≤ ((step F)^[k] X).card` elaborates |
| Index arithmetic for left-only predicates (H1) | yes | `def leftIdx? (i : Fin (n+m)) : Option (Fin n) := if h : i.val < n then some ⟨i.val, h⟩ else none` compiles. Its soundness `leftIdx? i = some i' → Fin.append u v i = u i'`: `rw [this, Fin.append_left]` fails with 'motive is not type correct'; `split at h; cases h; convert Fin.append_left u v ⟨i.val, hlt⟩ using 2; exact Fin.ext rfl` works |
| Schedule model, swap lemma and serial schedules tier honesty | yes | Op/Conflict/Edge/SerializableBy/SwapStep compile. Swap lemma: `induction pre <;> aesop (add norm [Edge, Conflict])` errors; `induction pre <;> simp_all [Edge, Conflict] <;> tauto` times out. The draft reports that `induction pre <;> grind [Edge, Conflict]` closes it, hence BANNED: grind. Serial: `induction ord <;> grind [serial, Edge, Conflict]` fails. |
| Strict 2PL event model (re-verified) | yes | Ev, Holds and `structure Strict2PL` with fields op_locked, lock_free, commits and commit_once compile with explicitly typed binders such as `∀ (i : ℕ) (o : Op T X), s[i]? = some (.op o) → Holds s o.txn o.item i` |
| Topological ranking ingredients (draft claim, names re-checked) | yes | Finite.wellFounded_of_trans_of_irrefl, Std.Irrefl, Finset.card_lt_card and Fintype.equivFin all #check. The draft compiled the IsTrans/Std.Irrefl instance construction. |

**Open questions for the topic pilot:**

- Count: 5 easy, 11 medium, 6 hard, against a target of 3 easy / about 10 medium / 6 hard. The 5 easies are kept because each introduces a separate model strand (RA, bags, NULL, FDs, schedules). Fold one into a medium's guide only if the easy block must be cut.
- ConflictSerializable is defined by the order characterisation, not by reachability to a serial schedule through swaps. The swap and serial mediums connect the two. A hard 'swap-sort any serializable schedule into its serial form' would take more than 2 h and is not included.
- H4 proves decomposition trees lossless but does not check that the leaves are in BCNF; that would need H3's closure. A 7th hard, 'the BCNF algorithm with closure-based violation detection terminates and yields BCNF leaves', would sit at the top of the 2 h band. Add it?
- Chandra–Merlin is a short medium (the iff takes 5 lines). If a CQ hard is wanted, candidates are Sagiv–Yannakakis containment for unions of CQs and CQ minimisation to the core.
- A physical-operator hard is possible but not included: a sort-merge or hash equi-join over sorted lists, proved equal to evalBag's sel-over-prod (1.5-2 h).
- Integration pass: the Dafny topic 14 (transactions_and_recovery) also covers precedence graphs and strict 2PL. That is cross-language, so it is not a duplicate within the Lean track, but the two could be tagged as a shared [Rnn] pair if desired.

<details><summary>Reviewer's changes to the draft</summary>

- Replaced easy 'product_tuple_columns' (Fin.append plumbing, not database content) with 'selection_cascade', which introduces RA and evalSet. Probed: `ext t; simp [evalSet]; tauto` closes it.
- Merged the draft's 'or_split_sets_vs_bags' and 'bags_agree_with_sets_on_positive_queries' into one medium, 'set_vs_bag_semantics'. Reviewer probe: `induction q <;> aesop (add norm …)` closes the positive-agreement part (axioms checked), and `ext; simp [count_filter]; grind` closes the exclusive or-split in one line, so each original was too thin. Added aesop to BANNED. Medium count goes from 12 to 11.
- Reshaped the Armstrong medium into 'armstrong_axioms_sound_and_derived_rules'. Reviewer probe: `induction h <;> grind [SatFD, SatAll, Agree]` closes soundness. The lesson is now deriving the union, decomposition and pseudotransitivity rules; grind and aesop fail on union.
- Chandra–Merlin: retimed from 15-20 to 10-15 min (the iff is 5 lines). Added part (c), non-containment of the 2-path query in the edge query via the theorem plus decide. Probed decide on the homomorphisms and on `¬ ∃ θ`. The frozen spec must supply a Decidable instance for IsHom.
- NOT IN medium: recorded that part (b) is closed by induction + simp_all + grind, so (a) carries the problem. The tier stays medium because grind/aesop fail on (a).
- H1: added the frozen helper `leftIdx?` and the milestone leftIdx_sound. Probed that `rw [Fin.append_left]` fails with a motive error and that `convert … using 2; exact Fin.ext rfl` works. The draft cited a nonexistent `Fin.toLeft?`.
- H2: wrote semi's recurrence explicitly (with J) and probed that it compiles and that aesop fails. Replaced the 'path_mem_naive' milestone with the prefixed-point milestone that the lfp_le route actually needs.
- H3: restated the stabilisation milestone without nat subtraction (`X.card + k ≤ card`) and probed that it elaborates.
- Bag join commutativity: the frozen statement now gives the explicit type of finAddFlip. Probed that it elaborates and that simp+grind fail.
- Re-verified library names. Confirmed missing: Multiset.map_filter, Multiset.card_filter_le, Set.biInter, and Multiset.filter_or, which means no extra or-split ban is needed. Re-verified the Strict2PL structure, the schedule model, and the tier probes for the swap lemma (aesop errors, simp_all times out, so the grind ban is justified), the serial schedule (grind fails), the Datalog lfp (aesop fails) and the 3VL collapse (grind fails, aesop times out).
- Resolved two draft open questions. Two tuple models (positional for RA, named for dependency theory) are kept and justified in the modeling rules. The grind ban on the swap medium is confirmed. Notes now refer to other problems by slug or title instead of draft-local M/H numbers, which shifted after the merge.
- Duplicate check: lean/INDEX.md (434 problems, topics 01-10) has no database problems; the nearest are M005 (reflexive-transitive closure), H039 (Knaster–Tarski) and H025 (Kleene iteration), and the scope excludes re-teaching those. Lean plan topics 11-23 have no serializability, Datalog or RA content. The Lean topic 22 acyclic-CDG problems use a similar ranking technique but a different domain.

</details>
