/- M332 | Dateline virtual channels break the ring's dependency cycle | 10-15 min | channel dependency graph, virtual channels, dateline, Dally–Seitz rank, Fin n × Fin 2, obtain, by_cases, if_pos, Nat.mod_eq_sub_mod, Nat.mod_eq_of_lt, omega, Relation.TransGen induction [R48]
GOAL
  A unidirectional ring of `n` nodes `Fin n`. Each link `i → (i + 1) % n` carries two virtual
  channels (VCs), so a channel is a pair `(i, v) : Fin n × Fin 2`. A packet from `s` to `t` takes
  `dist s t = (t + n - s) % n` hops; hop `k` uses `hop s k`: link `(s + k) % n`, on VC 0 until the
  packet has crossed the dateline link `n - 1 → 0` and on VC 1 after (`n ≤ s + k`). `dep c c'`
  says some packet uses channel `c'` right after `c`. Prove that `rank (i, v) = v * n + i` strictly
  increases along `dep`, and hence that the channel dependency graph is `Acyclic` (no chain of
  dependencies returns to its start). With one VC the 4-ring's CDG has a cycle (E173).

GUIDE
  Entries R1–R13: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace M332

/- MODEL: dateline virtual channels on a ring (torus routers such as the Cray T3D), reduced to
  this subset.
  · Nodes are `Fin n`. Channel `(i, v) : Fin n × Fin 2` is virtual channel `v` of the link from
    node `i` to node `(i + 1) % n`.
  · Links are the directed ring `i → i + 1 (mod n)`, reliable; each link has two VCs with separate
    buffers. No crashes, no losses.
  · Routing is minimal and forward only: hop `k` of a packet from `s` goes over link `(s + k) % n`.
    It uses VC 0 until the packet has crossed the dateline link `n - 1 → 0`, and VC 1 from then on.
  · A packet takes `dist s t < n` hops, so it crosses the dateline at most once.
  · The only freedom is which (source, destination) pairs are in flight; `dep` covers every pair.
-/

-- BEGIN SPEC
-- Number of hops from `s` to `t` going forward around the ring.
def dist {n : Nat} (s t : Fin n) : Nat := (t.val + n - s.val) % n

-- The channel used by hop `k` of a packet that starts at `s`: link `(s + k) % n`, on VC 1 once the
-- packet has passed the dateline (the link `n - 1 → 0`), on VC 0 before.
def hop {n : Nat} (s : Fin n) (k : Nat) : Fin n × Fin 2 :=
  (⟨(s.val + k) % n, Nat.mod_lt _ (Fin.pos s)⟩, if n ≤ s.val + k then 1 else 0)

-- Channel dependency graph: some packet from `s` to `t` holds `c` at hop `k` and requests `c'`
-- at hop `k + 1`.
def dep {n : Nat} (c c' : Fin n × Fin 2) : Prop :=
  ∃ s t : Fin n, ∃ k : Nat, k + 1 < dist s t ∧ c = hop s k ∧ c' = hop s (k + 1)

-- A channel dependency graph is acyclic when no channel depends on itself through a chain of one or
-- more dependencies.
def Acyclic {C : Type} (r : C → C → Prop) : Prop := ∀ c, ¬ Relation.TransGen r c c

-- The Dally–Seitz numbering: all VC 0 channels first (by link), then all VC 1 channels.
def rank {n : Nat} (c : Fin n × Fin 2) : Nat := c.2.val * n + c.1.val
-- END SPEC

-- Helper: hop k of a packet from s has rank s + k (one lap of n ranks per VC).
theorem rank_hop {n : Nat} (s : Fin n) (k : Nat) (hk : k < n) : rank (hop s k) = s.val + k := by
  -- WHY: `unfold` alone leaves `(⟨(↑s + k) % n, ⋯⟩, …).fst`, and `rw` on the `%` then fails with
  -- "motive is not type correct": the proof inside `⟨…, ⋯⟩` mentions `(↑s + k) % n` too.
  simp only [rank, hop]
  by_cases h : n ≤ s.val + k
  · rw [if_pos h, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega), Fin.val_one]
    omega
  · rw [if_neg h, Nat.mod_eq_of_lt (by omega), Fin.val_zero]
    omega

/- SKELETON · rank_lt_of_dep
  In this theorem and the next, `:=` ends the spec and the hole is the `sorry` on the line after
  `-- END SPEC`: replace it with `by` and indented tactics. Without `by`, Lean reads the first
  tactic as a term.
  First prove a helper above this theorem, outside the spec: the rank of hop k is s + k,
       theorem rank_hop {n : Nat} (s : Fin n) (k : Nat) (hk : k < n) :
           rank (hop s k) = s.val + k
     a. Unfold `rank` and `hop` and reduce the pair's projections:                    R3
        checkpoint   ⊢ ↑(if n ≤ ↑s + k then 1 else 0) * n + (↑s + k) % n = ↑s + k
     b. Split on whether hop k has passed the dateline (`n ≤ ↑s + k`):                R4
     c. In each case settle the `if`, then remove the `%` (one lap off first when
        the dateline is passed), then evaluate `↑1` or `↑0`:                 R5, R6, R7, R8
     d. Finish the arithmetic:                                                        R9
  Then the theorem:
  1. Unpack `h` into the packet's source, destination and hop number, and
     substitute `c` and `c'`:                                                         R1
     checkpoint   ⊢ rank (hop s k) < rank (hop s (k + 1))
  2. A path is shorter than the ring: `dist s t < n`:                                 R2
  3. Rewrite both ranks with the helper; prove its side conditions `k < n` and
     `k + 1 < n` on the spot:                                rw [rank_hop … (by …)], R9
     checkpoint   ⊢ ↑s + k < ↑s + (k + 1)
  4. Finish:                                                                          R9
-/
-- BEGIN SPEC
theorem rank_lt_of_dep {n : Nat} {c c' : Fin n × Fin 2} (h : dep c c') : rank c < rank c' :=
-- END SPEC
  by
    obtain ⟨s, t, k, hk, rfl, rfl⟩ := h
    -- WHY: `dist s t` is a `% n`, so a packet never crosses the dateline twice. `omega` does not
    -- know that: to it `dist s t` is an unknown number, so the bound has to be in the context.
    have hd : dist s t < n := Nat.mod_lt _ (Fin.pos s)
    rw [rank_hop s k (by omega), rank_hop s (k + 1) (by omega)]
    omega

/- SKELETON · dateline_acyclic
  1. Open `Acyclic`: a channel `c` and a chain `hc` from `c` back to `c`:              R10
     checkpoint   ⊢ False
  2. With `have`, prove for ALL `a b : Fin n × Fin 2` (write the type: `n` cannot be
     inferred) that a chain from `a` to `b` raises the rank, `rank a < rank b`.
     Induction directly on `hc` fails: its two ends are the same `c`.
       one hop: `rank_lt_of_dep`; a longer chain: its `ih`, then one more hop:     R11, R12
  3. Use that fact at `a = b = c`: `rank c < rank c` is impossible:                   R13
-/
-- BEGIN SPEC
theorem dateline_acyclic (n : Nat) : Acyclic (dep (n := n)) :=
-- END SPEC
  by
    intro c hc
    -- WHY: `induction hc` fails ("Type mismatch when assigning motive"): both ends of the chain are
    -- the same `c`. State the fact for two free ends first.
    have key : ∀ a b : Fin n × Fin 2, Relation.TransGen dep a b → rank a < rank b := by
      intro a b h
      induction h with
      | single h => exact rank_lt_of_dep h
      | tail _ h ih => exact Nat.lt_trans ih (rank_lt_of_dep h)
    exact Nat.lt_irrefl _ (key c c hc)

end M332

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The two VCs stack two copies of the ring: VC 0 has ranks 0 … n - 1 and VC 1 has ranks
    n … 2n - 1. So hop k of a packet from s has rank s + k, as long as s + k < 2n, which holds
    because a packet takes fewer than n hops (`dist` is a `% n`, R2). Prove `rank_hop` first.
H2. `rank_hop`: `simp only [rank, hop]` (R3), `by_cases h : n ≤ s.val + k` (R4), then R5, R6, R7,
    R8 and `omega`. `omega` cannot do it alone: to it `(↑s + k) % n` is an unknown number. For
    `dateline_acyclic`, prove `∀ a b : Fin n × Fin 2, Relation.TransGen dep a b → rank a < rank b`
    by induction on the chain (R11), then apply it to `hc`.
H3. `obtain ⟨s, t, k, hk, rfl, rfl⟩ := h`, `have hd : dist s t < n := Nat.mod_lt _ (Fin.pos s)`,
    `rw [rank_hop s k (by omega), rank_hop s (k + 1) (by omega)]`, `omega`. In the induction:
    `| single h => exact rank_lt_of_dep h` and `| tail _ h ih => exact Nat.lt_trans ih (…)`;
    finish with `exact Nat.lt_irrefl _ (key c c hc)`.
-/
