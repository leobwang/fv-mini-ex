/- H241 | Union-find with ranks and path compression | 1.5-2 h | structure, Array, set!, fuel, pigeonhole, representation predicate, ghost function, induction with a visited path, List.Nodup, existential ghost update, grind [R28]
GOAL
  A union-find structure keeps the numbers `0, …, n - 1` in disjoint classes. It is a forest: `parent[x]!` is the
  parent of `x`, and `x` is a root when `parent[x]! = x`. (`a[k]!` is the value in cell `k` of the array `a`.)
  The root is the representative of its class. `rank[x]!` is a number that grows along every parent link.
  `find u x` returns the root of `x` and a forest in which all nodes on the way from `x` point straight at that root
  (path compression). `union u a b` finds the roots of `a` and `b` and hangs the one of smaller rank under the other.
  `rep : Nat → Nat` maps each element to its representative. No program computes it; it occurs only in statements (a
  ghost function). `Valid u rep` says that the forest `u` stands for the classes of `rep`.
  Prove that `find` returns `rep x`, that the parent of `x` is now its root (the theorem does not speak of the other
  nodes on the way), and that `find` keeps `rep` and the number of elements; that `union` joins the classes of `a` and
  `b` and changes nothing else (`Joined`); and that `union` keeps the number of elements.

GUIDE
  Entries R1–R27: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace H241

-- BEGIN SPEC
/-- A forest on the elements `0, …, parent.size - 1`. Element `x` is a root when `parent[x]! = x`. -/
structure UF where
  parent : Array Nat
  rank : Array Nat

/-- `n` elements, each a root of rank 0. -/
def mk (n : Nat) : UF := ⟨Array.range n, Array.replicate n 0⟩

/-- Walk up from `x` to its root, at most `fuel` steps. On the way back, point every node of the path at the
root. Returns the root and the new parent array. -/
def climb : (fuel : Nat) → (p : Array Nat) → (x : Nat) → Nat × Array Nat
  | 0, p, x => (x, p)
  | f + 1, p, x =>
    if p[x]! = x then (x, p)
    else
      let r := climb f p p[x]!
      (r.1, r.2.set! x r.1)

/-- The root of `x`, and the forest after path compression. -/
def find (u : UF) (x : Nat) : Nat × UF :=
  let r := climb u.parent.size u.parent x
  (r.1, { u with parent := r.2 })

/-- Join two roots: the one of smaller rank goes under the other. On a tie the winner's rank grows by 1. -/
def link (u : UF) (a b : Nat) : UF :=
  if a = b then u
  else if u.rank[a]! < u.rank[b]! then { u with parent := u.parent.set! a b }
  else if u.rank[b]! < u.rank[a]! then { u with parent := u.parent.set! b a }
  else ⟨u.parent.set! b a, u.rank.set! a (u.rank[a]! + 1)⟩

def union (u : UF) (a b : Nat) : UF :=
  let r := find u a
  let q := find r.2 b
  link q.2 r.1 q.1

/-- `rep i` is the root of the tree that holds `i`, and ranks grow along every parent link. -/
structure Valid (u : UF) (rep : Nat → Nat) : Prop where
  size : u.rank.size = u.parent.size
  parent_lt : ∀ i, i < u.parent.size → u.parent[i]! < u.parent.size
  rep_lt : ∀ i, i < u.parent.size → rep i < u.parent.size
  rep_parent : ∀ i, i < u.parent.size → rep u.parent[i]! = rep i
  rep_root : ∀ i, i < u.parent.size → u.parent[rep i]! = rep i
  root_rep : ∀ i, i < u.parent.size → u.parent[i]! = i → rep i = i
  rank_lt : ∀ i, i < u.parent.size → u.parent[i]! ≠ i → u.rank[i]! < u.rank[u.parent[i]!]!

/-- `t` puts `x` and `y` in one class exactly when `s` does, or when they come from the classes of `a` and `b`. -/
def Joined (n : Nat) (s t : Nat → Nat) (a b : Nat) : Prop :=
  ∀ x y, x < n → y < n →
    (t x = t y ↔ s x = s y ∨ (s x = s a ∧ s y = s b) ∨ (s x = s b ∧ s y = s a))

/-- Given: the start forest is valid, and every element is its own representative. -/
theorem mk_valid (n : Nat) : Valid (mk n) id := by
  constructor <;> grind [mk]
-- END SPEC

/- SKELETON · two small lemmas of your own, used in every part below
  `get_set`:    for `i < a.size`, `(a.set! i v)[j]! = if j = i then v else a[j]!`       R1
  `climb_size`: `(climb f p x).2.size = p.size`. One goal per branch of `climb`:       R8, R7
-/
theorem get_set (a : Array Nat) (i v j : Nat) (h : i < a.size) :
    (a.set! i v)[j]! = if j = i then v else a[j]! := by
  grind

theorem climb_size (f : Nat) (p : Array Nat) (x : Nat) : (climb f p x).2.size = p.size := by
  fun_induction climb f p x <;> grind

/- SKELETON · nodup_length_le   (milestone 1, the pigeonhole principle: used by `climb_spec` when the fuel is 0)
  1. Induction on `n`, for every list `l`:                                            R9
  2. zero: is `l` empty? If not, its first element would be < 0                       R22, R25, R18, R17
  3. succ: use `ih` for the list `l.erase n`, in which `n` does not occur any more     R21
       its elements are < n: they are in `l`, and they are not `n`                    R21, R17
       `erase` removes at most one element                                            R21, R17
-/
-- MILESTONE (optional: change or delete)
theorem nodup_length_le (n : Nat) (l : List Nat) (hl : l.Nodup) (h : ∀ x ∈ l, x < n) : l.length ≤ n := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => exact Nat.le_refl 0
    | cons a l => exact absurd (h a List.mem_cons_self) (by omega)
  | succ n ih =>
    have h1 : ∀ x ∈ l.erase n, x < n := by
      intro x hx
      have h2 := hl.mem_erase_iff.1 hx
      have h3 := h x h2.2
      omega
    have h4 := ih (l.erase n) (hl.erase n) h1
    have h5 : l.length ≤ (l.erase n).length + 1 := by grind
    omega

/- SKELETON · set_rep_valid   (milestone 2: used by `climb_spec`, once per node of the path)
  1. Take `hv` apart into its seven clauses                                           R4
  2. Two facts about the new parent array: every cell, by `get_set`; its size         R3, R2
  3. One goal per clause of `Valid`, all closed by the same tactic                    R6, R7
     By hand, the case `j = x` of each clause needs `rep (rep x) = rep x` (`rep_root`, then `root_rep`), and
     `rep_root` needs that no representative is `x`: `hk` says that `x` is not a root.
-/
-- MILESTONE (optional: change or delete)
theorem set_rep_valid (u : UF) (rep : Nat → Nat) (hv : Valid u rep) (x : Nat) (hx : x < u.parent.size)
    (hk : u.rank[x]! < u.rank[rep x]!) :
    Valid { u with parent := u.parent.set! x (rep x) } rep := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  -- WHY: without G, `constructor <;> grind` runs into the heartbeat limit.
  have G := fun j => get_set u.parent x (rep x) j hx
  have hz : (u.parent.set! x (rep x)).size = u.parent.size := by simp
  constructor <;> grind

/- SKELETON · climb_spec   (milestone 3: used by `find_spec` with the path `[x]`)
  `path` holds the nodes walked so far, `x` included. They are distinct (hn), and none has a larger rank than `x`
  (hp). hf: fuel and path together are longer than the number of elements.
  1. Induction on the fuel, for every `x` and `path`:                                 R9
  2. zero: `path` would be longer than milestone 1 allows                             R17
  3. succ: `x < u.parent.size`, from hp; one step of `climb`; is `x` a root?          R5, R10, R11
  4. `x` is a root: then `rep x = x`                                                  R5, R25
  5. `x` is not a root. The rank of the parent is larger than the rank of `x`:        R5
       a. so the parent is not in `path`                                              R19, R17
       b. so hp holds for the parent and `u.parent[x]! :: path`                       R19, R20, R5, R25, R17
       c. use `ih` for these two; name its four parts                                 R18, R17, R4
       d. in them, `rep u.parent[x]!` is `rep x`                                      R5, R15
       e. in the goal, the root that comes back is `rep x`                            R12
          Checkpoint: `⊢ True ∧ u.rank[x]! ≤ u.rank[rep x]! ∧
              Valid { parent := (climb f u.parent u.parent[x]!).snd.set! x (rep x), rank := u.rank } rep ∧
              ((climb f u.parent u.parent[x]!).snd.set! x (rep x))[x]! = rep x`
       f. the ranks: c. and the larger rank of the parent                             R13, R17
          `Valid`: milestone 2, for the forest that `ih` speaks of. Its bound on `x`
          is about the size of that forest: `climb_size`                              R27, R25
          the cell `x`: `get_set`                                                     R17, R14
-/
-- MILESTONE (optional: change or delete)
theorem climb_spec (u : UF) (rep : Nat → Nat) (hv : Valid u rep) (f x : Nat) (path : List Nat)
    (hx : x ∈ path) (hn : path.Nodup) (hp : ∀ y ∈ path, y < u.parent.size ∧ u.rank[y]! ≤ u.rank[x]!)
    (hf : u.parent.size < f + path.length) :
    (climb f u.parent x).1 = rep x ∧ u.rank[x]! ≤ u.rank[rep x]! ∧
    Valid { u with parent := (climb f u.parent x).2 } rep ∧ (climb f u.parent x).2[x]! = rep x := by
  induction f generalizing x path with
  | zero =>
    have hl := nodup_length_le u.parent.size path hn (fun y hy => (hp y hy).1)
    omega
  | succ f ih =>
    have hxs := (hp x hx).1
    unfold climb
    split
    · next h =>
      rw [hv.root_rep x hxs h]
      exact ⟨rfl, Nat.le_refl _, hv, h⟩
    · next h =>
      have hlt := hv.rank_lt x hxs h
      have hnew : u.parent[x]! ∉ path := by
        intro hm
        have h1 := (hp _ hm).2
        omega
      have hp' : ∀ y ∈ u.parent[x]! :: path,
          y < u.parent.size ∧ u.rank[y]! ≤ u.rank[u.parent[x]!]! := by
        intro y hy
        rcases List.mem_cons.1 hy with e | hy
        · rw [e]
          exact ⟨hv.parent_lt x hxs, Nat.le_refl _⟩
        · have h1 := hp y hy
          exact ⟨h1.1, by omega⟩
      obtain ⟨i1, i2, i3, _⟩ := ih u.parent[x]! (u.parent[x]! :: path) List.mem_cons_self
        (List.nodup_cons.2 ⟨hnew, hn⟩) hp' (by rw [List.length_cons]; omega)
      rw [hv.rep_parent x hxs] at i1 i2
      simp only [i1]
      have hz := climb_size f u.parent u.parent[x]!
      refine ⟨trivial, by omega, ?_, ?_⟩
      · exact set_rep_valid _ rep i3 x (by simpa only [hz] using hxs) (Nat.lt_of_lt_of_le hlt i2)
      · rw [get_set _ _ _ _ (by omega), if_pos rfl]

/- SKELETON · find_spec
  1. Milestone 3 with fuel `u.parent.size` and the path `[x]`; its four premises:     R19, R20, R25, R2, R4
  2. `find u x` unfolds to `climb` by itself, so three parts of step 1 fit the goal;
     the size is `climb_size`                                                         `exact ⟨…⟩`
-/
-- BEGIN SPEC
theorem find_spec (u : UF) (rep : Nat → Nat) (hv : Valid u rep) (x : Nat) (hx : x < u.parent.size) :
    (find u x).1 = rep x ∧ Valid (find u x).2 rep ∧ (find u x).2.parent[x]! = rep x ∧
    (find u x).2.parent.size = u.parent.size :=
-- END SPEC
  by
  have hp : ∀ y ∈ [x], y < u.parent.size ∧ u.rank[y]! ≤ u.rank[x]! := by
    intro y hy
    rw [List.mem_singleton.1 hy]
    exact ⟨hx, Nat.le_refl _⟩
  obtain ⟨h1, _, h3, h4⟩ := climb_spec u rep hv u.parent.size x [x] (by simp) (by simp) hp (by simp)
  exact ⟨h1, h3, h4, climb_size _ _ _⟩

/- SKELETON · union_size
  1. `find` keeps the size, for every forest and every `x`: `climb_size`              R3
  2. Unfold `union` and `link`; reduce the `let`s                                     R10, R12
  3. One goal per branch of `link`; `set!` and step 1 keep the size                   R11, R2
-/
-- BEGIN SPEC
theorem union_size (u : UF) (a b : Nat) : (union u a b).parent.size = u.parent.size :=
-- END SPEC
  by
  have h : ∀ v x, (find v x).2.parent.size = v.parent.size := fun v x => climb_size _ _ _
  unfold union link
  simp only
  split
  · simp [h]
  split
  · simp [h]
  split <;> simp [h]

/- SKELETON · hang_valid   (milestone 4: used by `link_spec`, once for each direction)
  The root `b` goes under the root `a`; `rk` is the new rank array. The class of `b` gets the representative `a`.
  1. Take `hv` apart; every cell and the size of the new parent array:                R4, R3, R2
     `u.parent[a]! = a`, from `rep_root` at `a`                                       R15
  2. One goal per clause; the size clause is a rewrite. In the other six, write
     the new cells as `if`s:                                                          R6, R12, R24, R19
       Checkpoint, the clause `rank_lt`: `⊢ (if i = b then a else u.parent[i]!) ≠ i →
                                            rk[i]! < rk[if i = b then a else u.parent[i]!]!`
  3. `parent_lt`, `rep_lt`: one goal per branch                                       R11
     `rep_parent`, `root_rep`: is `i = b`? Then the old clause for `i`                R16, R2, R14, R19
     `rep_root`: is `rep i = b`? Then step 1, or the old clause for `i`               R16, R2
     `rank_lt`: is `i = b`? Yes: h3.                                                  R16, R12, R19, R25
       No: the old clause for `i`. `i` is not `a`, so its rank did not change (h1).   R14, R19, R15
       Is its parent `a`? Then the rank there may have grown (h2). If not, h1 again   R16, R15, R17
-/
-- MILESTONE (optional: change or delete)
theorem hang_valid (u : UF) (rep : Nat → Nat) (hv : Valid u rep) (a b : Nat) (rk : Array Nat)
    (ha : a < u.parent.size) (hb : b < u.parent.size) (hab : a ≠ b) (ra : rep a = a) (rb : rep b = b)
    (hz : rk.size = u.rank.size) (h1 : ∀ i, i ≠ a → rk[i]! = u.rank[i]!)
    (h2 : u.rank[a]! ≤ rk[a]!) (h3 : u.rank[b]! < rk[a]!) :
    Valid ⟨u.parent.set! b a, rk⟩ (fun x => if rep x = b then a else rep x) := by
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hv
  have G := fun j => get_set u.parent b a j hb
  have hs : (u.parent.set! b a).size = u.parent.size := by simp
  have pa : u.parent[a]! = a := by
    have h := k5 a ha
    rwa [ra] at h
  constructor
  · simp only [hs, hz, k1]
  all_goals
    intro i hi
    simp only [hs, G] at hi ⊢
  · split
    · exact ha
    · exact k2 i hi
  · split
    · exact ha
    · exact k3 i hi
  · by_cases h : i = b
    · simp [h, ra, rb, hab]
    · simp [h, k4 i hi]
  · by_cases h : rep i = b
    · simp [h, hab, pa]
    · simp [h, k5 i hi]
  · by_cases h : i = b
    · simp [h, rb, hab]
    · rw [if_neg h]
      intro e
      simp [k6 i hi e, h]
  · by_cases h : i = b
    · simp only [h, if_true]
      intro _
      rw [h1 b hab.symm]
      exact h3
    · rw [if_neg h]
      intro e
      have h4 := k7 i hi e
      have h5 : i ≠ a := by
        intro h'
        rw [h'] at e
        exact e pa
      rw [h1 i h5]
      by_cases h6 : u.parent[i]! = a
      · rw [h6] at h4 ⊢
        omega
      · rw [h1 _ h6]
        exact h4

/- SKELETON · link_spec   (milestone 5: used by `union_spec`)
  1. `rep a` and `rep b` are elements, and each is its own representative             R5
  2. Two facts, for the two directions: `Joined v.parent.size rep t a b`, where `t` sends the class of `b`
     to `rep a` (J1), or the class of `a` to `rep b` (J2)                             R19, R7
  3. Unfold `link`, one goal per branch                                               R10, R11
       equal roots: nothing changed, `rep' = rep`                                     R26, R19, R7
       smaller rank on one side: milestone 4 with `rk = v.rank`, and J2 or J1         R26, R25
       a tie: milestone 4 with the raised rank. Leave its three premises on ranks as goals
         Checkpoint: `⊢ ∀ (i : Nat), i ≠ rep a →
                        (v.rank.set! (rep a) (v.rank[rep a]! + 1))[i]! = v.rank[i]!`
         `get_set` for `v.rank` gives all three                                       R3, R19, R14, R17
-/
-- MILESTONE (optional: change or delete)
theorem link_spec (v : UF) (rep : Nat → Nat) (hv : Valid v rep) (a b : Nat)
    (ha : a < v.parent.size) (hb : b < v.parent.size) :
    ∃ rep', Valid (link v (rep a) (rep b)) rep' ∧ Joined v.parent.size rep rep' a b := by
  have la := hv.rep_lt a ha
  have lb := hv.rep_lt b hb
  have ea := hv.root_rep _ la (hv.rep_root a ha)
  have eb := hv.root_rep _ lb (hv.rep_root b hb)
  have J1 : Joined v.parent.size rep (fun x => if rep x = rep b then rep a else rep x) a b := by
    intro x y _ _
    grind
  have J2 : Joined v.parent.size rep (fun x => if rep x = rep a then rep b else rep x) a b := by
    intro x y _ _
    grind
  unfold link
  split
  · next h =>
    refine ⟨rep, hv, ?_⟩
    intro x y _ _
    grind
  · next h =>
    split
    · next h' =>
      exact ⟨_, hang_valid v rep hv _ _ v.rank lb la (Ne.symm h) eb ea rfl (fun _ _ => rfl)
        (Nat.le_refl _) h', J2⟩
    split
    · next h' =>
      exact ⟨_, hang_valid v rep hv _ _ v.rank la lb h ea eb rfl (fun _ _ => rfl)
        (Nat.le_refl _) h', J1⟩
    · have G := fun i => get_set v.rank (rep a) (v.rank[rep a]! + 1) i (by rw [hv.size]; exact la)
      refine ⟨_, hang_valid v rep hv _ _ _ la lb h ea eb (by simp) ?_ ?_ ?_, J1⟩
      · intro i hi
        rw [G, if_neg hi]
      · rw [G, if_pos rfl]
        omega
      · rw [G, if_pos rfl]
        omega

/- SKELETON · union_spec
  1. `find_spec` for `a`. Write `u.parent.size` in ha, hb and the goal as the size of
     the forest it returns                                                            R4, R23
  2. The same for `b`, in the forest after the first `find`                           R4, R23
  3. Unfold `union`; the two roots are `rep a` and `rep b`                            R10, R12
       Checkpoint: `⊢ ∃ rep', Valid (link (find (find u a).snd b).snd (rep a) (rep b)) rep' ∧
                       Joined (find (find u a).snd b).snd.parent.size rep rep' a b`
  4. This is milestone 5                                                              `exact`
-/
-- BEGIN SPEC
theorem union_spec (u : UF) (rep : Nat → Nat) (hv : Valid u rep) (a b : Nat)
    (ha : a < u.parent.size) (hb : b < u.parent.size) :
    ∃ rep', Valid (union u a b) rep' ∧ Joined u.parent.size rep rep' a b :=
-- END SPEC
  by
  obtain ⟨a1, a2, _, a4⟩ := find_spec u rep hv a ha
  rw [← a4] at ha hb ⊢
  obtain ⟨b1, b2, _, b4⟩ := find_spec _ rep a2 b hb
  rw [← b4] at ha hb ⊢
  unfold union
  simp only [a1, b1]
  exact link_spec _ rep b2 a b ha hb

/-- A run: join 0 and 1, then 3 and 1. The roots are 0, 2 and 4. -/
example : (union (union (mk 5) 0 1) 3 1).parent = #[0, 0, 2, 0, 4] := by decide +kernel

end H241

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Draw one path of a forest and compress it by hand. Which clause of `Valid` stops the walk from meeting a node
    twice? Everything about `set!` goes through `get_set`; do not unfold `set!` again. Prove the milestones in file
    order: `set_rep_valid` is one compression step, `hang_valid` is one new link.
H2. `climb_spec`: `induction f generalizing x path with` (R9). For fuel 0, `nodup_length_le` contradicts hf. For
    `f + 1`: `unfold climb; split` (R10, R11), then `ih u.parent[x]! (u.parent[x]! :: path) …`. `hang_valid`: G and
    hs (R3, R2), `constructor` (R6), then `by_cases h : i = b` in the clauses (R16). For the union, the new ghost
    function is `fun x => if rep x = rep b then rep a else rep x`, or the same with `a` and `b` exchanged.
H3. `set_rep_valid`: `obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv`, then
    `have G := fun j => get_set u.parent x (rep x) j hx`, the size by `simp`, and `constructor <;> grind`.
    `climb_spec`: `rw [hv.rep_parent x hxs] at i1 i2`, `simp only [i1]`, then `set_rep_valid _ rep i3 x …`.
    `find_spec`: `climb_spec u rep hv u.parent.size x [x] …`.
    `link_spec`, on a tie: `refine ⟨_, hang_valid v rep hv _ _ _ la lb h ea eb (by simp) ?_ ?_ ?_, J1⟩`.
-/
