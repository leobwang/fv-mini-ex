/- M360 | TLB shootdown keeps every CPU coherent | 15-20 min | operating systems, virtual memory, TLB, invariant, inductive step relation, Relation.ReflTransGen, induction over a run, Function.update, counterexample trace, grind, mathlib [R56]
GOAL
  A page is a block of a program's memory, a frame a block of physical memory; both are named by number. The
  page table `pt` gives each page `v : Fin 4` its frame: `some f`, or `none` if `v` is unmapped. Two CPUs
  (`c : Fin 2`) share `pt`. Each caches entries of it in its own TLB (translation lookaside buffer), `tlb c`,
  and uses a cached entry without looking at `pt` again. So a CPU can go on using a page after the kernel
  unmapped it, unless its TLB entry is removed too. Doing that on every CPU is a TLB shootdown.
  1. `inv_step`, `reachable_safe`: with the shootdown, in every reachable state, each cached entry agrees with
     `pt`, and no CPU reaches through page `v` a frame that `pt` gives to another page.
  2. `local_leaks`: a kernel that clears only one CPU's TLB can reach a state where CPU 1 still reaches frame
     `f` through the unmapped page `v`, while `f` already belongs to page `w`.
  Modeled subset of x86, where the instruction INVLPG removes one page's entry from the TLB of the CPU that runs
  it, and the kernel interrupts the other CPUs to make them run it too. `map`, `fill` and `unmap` with its whole
  shootdown are each one atomic step. Left out: interrupts sent but not yet handled, address-space tags (which
  let one TLB hold entries of several programs), huge pages (one entry for a large block of memory), and
  eviction (a TLB dropping an entry to make room).
  Two sittings are possible: finish 1 (`inv_step`, `reachable_safe`) first, then build the bad run of 2.

GUIDE
  Entries R1–R12: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used. Replace the `sorry` after
  `-- END SPEC` by `by` and an indented block of tactics.
-/
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation

namespace M360

-- BEGIN SPEC
/-- The page table, shared by both CPUs, and one TLB per CPU. `none`: no entry. -/
structure St where
  pt : Fin 4 → Option Nat
  tlb : Fin 2 → Fin 4 → Option Nat

/-- At boot no page is mapped and both TLBs are empty. -/
def init : St := { pt := fun _ => none, tlb := fun _ _ => none }

/-- The correct kernel and its hardware.
`map`: give an unmapped page `v` a frame `f` that no page has. `fill`: CPU `c` caches the entry of `v`.
`unmap`: remove `v` from the page table and from the TLB of every CPU. -/
inductive Step (s : St) : St → Prop
  | map (v : Fin 4) (f : Nat) (h : s.pt v = none) (hf : ∀ w, s.pt w ≠ some f) :
      Step s { s with pt := Function.update s.pt v (some f) }
  | fill (c : Fin 2) (v : Fin 4) (f : Nat) (h : s.pt v = some f) :
      Step s { s with tlb := Function.update s.tlb c (Function.update (s.tlb c) v (some f)) }
  | unmap (v : Fin 4) :
      Step s { pt := Function.update s.pt v none, tlb := fun c => Function.update (s.tlb c) v none }

/-- The buggy kernel: the same, but `unmapLocal` removes `v` only from the TLB of the CPU `c` it runs on. -/
inductive StepLocal (s : St) : St → Prop
  | map (v : Fin 4) (f : Nat) (h : s.pt v = none) (hf : ∀ w, s.pt w ≠ some f) :
      StepLocal s { s with pt := Function.update s.pt v (some f) }
  | fill (c : Fin 2) (v : Fin 4) (f : Nat) (h : s.pt v = some f) :
      StepLocal s { s with tlb := Function.update s.tlb c (Function.update (s.tlb c) v (some f)) }
  | unmapLocal (c : Fin 2) (v : Fin 4) :
      StepLocal s { pt := Function.update s.pt v none, tlb := Function.update s.tlb c (Function.update (s.tlb c) v none) }

/-- Every cached entry agrees with the page table. -/
def Coherent (s : St) : Prop := ∀ c v f, s.tlb c v = some f → s.pt v = some f

/-- No frame is mapped at two pages. -/
def Exclusive (s : St) : Prop := ∀ v w f, s.pt v = some f → s.pt w = some f → v = w

/-- The invariant: true at boot and kept by every step. -/
def Inv (s : St) : Prop := Coherent s ∧ Exclusive s
-- END SPEC

/- SKELETON · inv_step
  1. Take the two parts of `Inv s` apart; name them `hc` and `he`:                      R1
  2. One case per action. Name its arguments as in `Step` (`h` and `hf` are guards):    R2
  3. In each case, two goals, `Coherent …` and `Exclusive …`:                           R3
  4. In each goal, name everything up to the last `=`:                                  R4
     Reads of the new state → `if`s, in the goal and in the hypotheses:                 R5
     Checkpoint, `map`, first goal, with `intro c x g hx`:
       hx : s.tlb c x = some g
       ⊢ (if x = v then some f else s.pt x) = some g
     Checkpoint, `fill`, first goal, with `intro d x g hx`. The inner update stays; step 5 handles it:
       hx : (if d = c then Function.update (s.tlb c) v (some f) else s.tlb d) x = some g
       ⊢ s.pt x = some g
  5. Before you close a goal, decide on paper which of `hc`, `he` and the guards it needs when `x = v`.
     Then close it with `grind` and the definition concerned:                            R6
     One of the six goals needs neither step 4 nor R6: that action does not write what the goal reads.
-/
-- BEGIN SPEC
theorem inv_step {s t : St} (hs : Inv s) (h : Step s t) : Inv t :=
-- END SPEC
  by
  obtain ⟨hc, he⟩ := hs
  cases h with
  | map v f h hf =>
    constructor
    · intro c x g hx
      simp only [Function.update_apply] at *
      grind [Coherent]
    · intro x y g hx hy
      simp only [Function.update_apply] at *
      grind [Exclusive]
  | fill c v f h =>
    constructor
    · intro d x g hx
      simp only [Function.update_apply] at *
      grind [Coherent]
    · exact he  -- WHY: `fill` does not write `pt`
  | unmap v =>
    constructor
    · intro c x g hx
      simp only [Function.update_apply] at *
      grind [Coherent]
    · intro x y g hx hy
      simp only [Function.update_apply] at *
      grind [Exclusive]

/- SKELETON · reachable_safe
  1. The claim is not about `Inv`, so add it as a fact first:   `have hi : Inv s := by …`
     a. Induction over the run:                                                         R7
        Checkpoint, two goals:   `⊢ Inv init`, and `ih : Inv b✝ ⊢ Inv c✝` with a step from `b✝` to `c✝`
     b. At boot: split and name (R3, R4); a hypothesis then says that an empty entry is `some …`:    R8
     c. A step: `inv_step`.
  2. Take `hi` apart (R1) and split the goal (R3). The first part is there already.
  3. The second part: name the hypotheses (R4). `Coherent` turns the TLB entry into a page-table entry,
     and `Exclusive` compares two of those. Both are functions: apply them.
-/
-- BEGIN SPEC
theorem reachable_safe {s : St} (h : Relation.ReflTransGen Step init s) :
    Coherent s ∧ ∀ c v w f, s.tlb c v = some f → s.pt w = some f → v = w :=
-- END SPEC
  by
  have hi : Inv s := by
    induction h with
    | refl =>
      constructor
      · intro c v f hv
        simp [init] at hv
      · intro v w f hv hw
        simp [init] at hv
    | tail _ hst ih => exact inv_step ih hst
  obtain ⟨hc, he⟩ := hi
  constructor
  · exact hc
  · intro c v w f hv hw
    exact he v w f (hc c v f hv) hw

/- SKELETON · local_leaks
  1. On paper: find a run of the buggy kernel. Use a table with one row per action and the columns
     `pt v`, `pt w`, `tlb 0 v`, `tlb 1 v`. The shortest runs have 4 actions.
  2. Give the whole run as one term, with `_` for the final state and `?_` for each guard and
     for each of the three claims:                                                      R9, R10
     Checkpoint: one goal per guard (`map` has two, `fill` one, `unmapLocal` none), then the three claims.
     From the fourth goal on they fill the screen: each state is written out inside the next one.
  3. Every goal is a read of a known state. Close them all with one `simp`:             R11, R12
-/
-- BEGIN SPEC
theorem local_leaks (v w : Fin 4) (f : Nat) (hvw : v ≠ w) :
    ∃ s, Relation.ReflTransGen StepLocal init s ∧
      s.tlb 1 v = some f ∧ s.pt v = none ∧ s.pt w = some f :=
-- END SPEC
  by
  -- WHY: after `unmapLocal 0 v` the page table no longer shows `f`, so the guard of `map w f` lets it be reused.
  refine ⟨_, .head (.map v f ?_ ?_) (.head (.fill 1 v f ?_) (.head (.unmapLocal 0 v)
    (.single (.map w f ?_ ?_)))), ?_, ?_, ?_⟩
  all_goals simp [init, hvw]

end M360

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. `inv_step`: each guard is there for one goal. `map` is safe for the TLBs because an unmapped page has no
    cached entry (that is `hc` with `h`), and for `Exclusive` because `f` is new (`hf`).
    `local_leaks`: CPU 1 must cache the entry before it is unmapped, and another CPU must do the unmapping.
H2. `inv_step`: R1, R2, then per goal R3, R4, R5, R6. `reachable_safe`: R7 for `Inv s`, with R8 at boot and
    `inv_step ih hst` for a step `hst`; then chain `he` and `hc`.
    `local_leaks`: map `v`, fill on CPU 1, unmap on CPU 0, and now the kernel may give `f` to `w` (R9, R10).
H3. A goal of `inv_step`: `intro c x g hx`, `simp only [Function.update_apply] at *`, `grind [Coherent]` (with
    `Exclusive` for the other part). The end of `reachable_safe`: `exact he v w f (hc c v f hv) hw`.
    `local_leaks`: `refine ⟨_, .head (.map v f ?_ ?_) (.head (.fill 1 v f ?_) …), ?_, ?_, ?_⟩`, where the last
    action is `.single (.map w f ?_ ?_)`; then `all_goals simp [init, hvw]`.
-/
