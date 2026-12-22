/- H237 | Heapsort on an array | 1.5-2 h | Array, swapIfInBounds, binary heap in an array, fun_induction, invariant with an exception, strong induction, List.Pairwise [R22]
GOAL
  Heapsort sorts an array of integers by swaps only. Read the first `n` cells of the array `a` as a tree: cell
  `j > 0` has the parent `(j - 1) / 2` (division rounds down), so the children of cell `i` are `2 * i + 1` and
  `2 * i + 2`. `Heap a n` says that no cell below position `n` is bigger than its parent. `a[k]!` is the value in
  cell `k` (and `0` when `k` is not a position of `a`).
  `siftDown a n i` moves the value in cell `i` down, each time to the larger child, until no child is bigger.
  `buildHeap` calls it on the cells `a.size / 2 - 1`, …, `0`. `popAll` then swaps the root, which is the largest
  value, to the end of the heap, and repairs the heap, which is now one cell shorter; and so on.
  Prove that `buildHeap a` is a heap, that `heapsort a` is a permutation of `a` (the same values, each as often),
  and that `heapsort a` is sorted: `Pairwise (· ≤ ·)` says `x ≤ y` whenever `x` stands before `y` in the list.

GUIDE
  Entries R1–R28: one per tactic or lemma, with the proof state before and after.
    cheatsheet.md   read
    guide.lean      step through in the infoview
  Each theorem below has a SKELETON: the order in which those entries are used.
-/

namespace H237

-- BEGIN SPEC
/-- Move the value in cell `i` down in the heap `a[0], …, a[n - 1]`; `c` is the larger child of `i`. -/
def siftDown (a : Array Int) (n i : Nat) : Array Int :=
  if 2 * i + 1 < n then
    let c := if 2 * i + 2 < n ∧ a[2 * i + 1]! < a[2 * i + 2]! then 2 * i + 2 else 2 * i + 1
    if a[i]! < a[c]! then siftDown (a.swapIfInBounds i c) n c else a
  else a
termination_by n - i
decreasing_by grind

/-- Sift down the cells `i - 1`, …, `0`, in this order. -/
def buildFrom : Nat → Array Int → Array Int
  | 0, a => a
  | i + 1, a => buildFrom i (siftDown a a.size i)

/-- The cells from `a.size / 2` on have no children, so nothing has to be done for them. -/
def buildHeap (a : Array Int) : Array Int := buildFrom (a.size / 2) a

/-- `popAll e a`: the heap is `a[0], …, a[e - 1]`; the cells from `e` on are final. -/
def popAll : Nat → Array Int → Array Int
  | 0, a => a
  | e + 1, a => popAll e (siftDown (a.swapIfInBounds 0 e) e 0)

def heapsort (a : Array Int) : Array Int := popAll a.size (buildHeap a)

/-- The first `n` cells are a max-heap: no cell is bigger than its parent. -/
def Heap (a : Array Int) (n : Nat) : Prop :=
  ∀ j, 0 < j → j < n → a[j]! ≤ a[(j - 1) / 2]!
-- END SPEC

/- SKELETON · get_swap   (milestone 1: every later step that looks into a swapped array uses it)
  1. Is `k` a position of `a`?                                                      R1
  2. Yes: one `simp` with the definition of `swapIfInBounds`, the three bounds and
     `Array.getElem_swap`                                                           R3, R4, R2
  3. No: then `k` is neither `i` nor `j`, so both `if`s go to `else`;               R5, R16
     both sides are cells outside the array                                         R2
-/
-- MILESTONE (optional: change or delete)
theorem get_swap (a : Array Int) (i j k : Nat) (hi : i < a.size) (hj : j < a.size) :
    (a.swapIfInBounds i j)[k]! = if k = i then a[j]! else if k = j then a[i]! else a[k]! := by
  sorry

/- SKELETON · sift_heap   (milestone 2: used by `buildHeap_heap` with k = i, by `popAll_sorted` with k = i = 0)
  An edge is a cell `j > 0` with its parent. Only edges with parent ≥ k count. h1: all of them hold, except those
  out of `i`. h2: the children of `i` are ≤ the parent of `i`. Then all of them hold after `siftDown a n i`.
  0. Induction along `siftDown`, with hn, hk, h1, h2 in the context:                R13
  Case 1, `a[i]! < a[c]!`, a swap and then the recursive call:
  1. Three facts, stated once with `have`:
       hc:    `c` is one of the two children, and `c < n`                           R15
       hbig:  every child of `i` is ≤ `a[c]!`. First: a cell with parent `i` is
              `2 * i + 1` or `2 * i + 2`                                            R16, R15
       G:     `get_swap a i c x` for every `x`                                      R7, R16
  2. Use the induction hypothesis: the exception is now `c`. Four goals:            R14
       the bound on `n` (swapping keeps the size), and `k ≤ c`                      R28, R16
     h1 at `c`: take the edge `j`; write both cells with G; then the parent is not `c`.
       That `if` is not the first one in the goal, so give R5 the hypothesis by name
       (`(j - 1) / 2 ≠ c`, from the `intro`), not `(by omega)`                      R7, R5
       Checkpoint: `⊢ (if j = i then a[c]! else if j = c then a[i]! else a[j]!) ≤
                      if (j - 1) / 2 = i then a[c]! else a[(j - 1) / 2]!`
       Four kinds of edge:                                                          R1, R5
         j = i, the edge into `i`:           h2, for the child `c`                  R17
         j = c, the swapped edge:            the test that led to this case         R23
         the edge to the other child of `i`: hbig
         any other edge:                     h1
     h2 at `c`: the parent of `c` is `i`; write both cells with G                   R16, R7, R5
       Checkpoint: `⊢ a[j]! ≤ a[c]!`    this is h1 for `j`, whose parent is `c`      R18
  Case 2, no child is bigger:
  3. Is the parent of `j` the cell `i`? Yes: as for hbig. No: h1.                   R1, R16, R15
  Case 3, `i` has no child:
  4. The parent of `j < n` is not `i`, so h1 applies.                               R16
-/
-- MILESTONE (optional: change or delete)
theorem sift_heap (a : Array Int) (n i k : Nat) (hn : n ≤ a.size) (hk : k ≤ i)
    (h1 : ∀ j, 0 < j → j < n → k ≤ (j - 1) / 2 → (j - 1) / 2 ≠ i → a[j]! ≤ a[(j - 1) / 2]!)
    (h2 : ∀ j, 0 < j → j < n → (j - 1) / 2 = i → 0 < i → k ≤ (i - 1) / 2 →
      a[j]! ≤ a[(i - 1) / 2]!) :
    ∀ j, 0 < j → j < n → k ≤ (j - 1) / 2 →
      (siftDown a n i)[j]! ≤ (siftDown a n i)[(j - 1) / 2]! := by
  sorry

/- SKELETON · buildHeap_heap
  Three small lemmas of your own come first: `swap_perm`, `sift_perm` and `buildFrom_heap`.
  1. `sift_perm`: `(siftDown a n i).Perm a`. It also gives the size of `siftDown a n i`. Induction along
     `siftDown`; in the case with a swap, chain `ih` with `swap_perm`:              R13, R10, R11
       `swap_perm`: `(a.swapIfInBounds i j).Perm a`                                 R8, R6, R9, R11
  2. `buildFrom_heap`: if every edge below `a.size` with parent ≥ i holds, then
     `Heap (buildFrom i a) a.size`. Induction on `i`, for every `a`:                R21
       zero: the premise says it                                                    exact
       succ: a. the size after sifting, as an equation `hz`                         R12
             b. write `a.size` in the goal as that size, or `ih` does not fit       R22
                Checkpoint: `⊢ Heap (buildFrom (i + 1) a) (siftDown a a.size i).size`
             c. use `ih`, write the size back                                       R14, rw
             d. milestone 2 with n = a.size and k = i. Its h1 is the premise; its h2
                asks for `0 < i` and `i ≤ (i - 1) / 2` at once, which is
                impossible: R16 closes that `∀ j, …` goal without `intro`           R20, R16
  3. The theorem is `buildFrom_heap` at i = a.size / 2. No cell below `a.size` has a
     parent ≥ a.size / 2, so its premise holds                                      R16
-/
-- BEGIN SPEC
theorem buildHeap_heap (a : Array Int) : Heap (buildHeap a) a.size :=
-- END SPEC
  sorry

/- SKELETON · heapsort_perm
  1. `buildFrom_perm`: `(buildFrom i a).Perm a`, and `popAll_perm`: `(popAll e a).Perm a`. Induction on the
     number, for every `a`; the step chains `ih` with `sift_perm` (and `swap_perm`)  R21, R11, R10
  2. Chain the two                                                                  R10
-/
-- BEGIN SPEC
theorem heapsort_perm (a : Array Int) : (heapsort a).Perm a :=
-- END SPEC
  sorry

/- SKELETON · sift_rest   (milestone 3: used by `popAll_sorted`)
  Sifting in the first `n` cells changes no cell from `n` on, and every upper bound of the first `n` cells stays one.
  1. Induction along `siftDown`, with hn in the context:                            R13
     the two cases without a swap return `a`                                        exact
  2. Case 1: `c < n`, and G as in milestone 2                                       R15, R7
     `i < n` is needed too; R16 gets it from the test `2 * i + 1 < n`               R16
  3. Split `ih` (after you give it the bound on `n`) and the goal                   R28, R19, `constructor`
       cells from `n` on: `ih`, then G; `j` is neither `i` nor `c`                  R18, R5, R16
       upper bounds: `ih` asks for the bound on the swapped array                   R14
         Checkpoint: `⊢ ∀ (j : Nat), j < n → (a.swapIfInBounds i c)[j]! ≤ m`
         write the cell with G, one goal per branch, each closed by the old bound:
         at `c`, at `i`, at `j`                                                     R7, R6
-/
-- MILESTONE (optional: change or delete)
theorem sift_rest (a : Array Int) (n i : Nat) (hn : n ≤ a.size) :
    (∀ j, n ≤ j → (siftDown a n i)[j]! = a[j]!) ∧
    (∀ m : Int, (∀ j, j < n → a[j]! ≤ m) → ∀ j, j < n → (siftDown a n i)[j]! ≤ m) := by
  sorry

/- SKELETON · root_max   (milestone 4: used by `popAll_sorted`)
  1. Strong induction on `j`: the parent `(j - 1) / 2` is smaller, but it is not `j - 1`   R24
  2. j = 0: `a[0]! ≤ a[0]!`                                                         R1, R17, R23
     j > 0: cell `j` ≤ its parent (from `h`) ≤ the root (from `ih`)                 R23, R16
-/
-- MILESTONE (optional: change or delete)
theorem root_max (a : Array Int) (n : Nat) (h : Heap a n) : ∀ j, j < n → a[j]! ≤ a[0]! := by
  sorry

/- SKELETON · popAll_sorted   (milestone 5: used by `heapsort_sorted`)
  The invariant of `popAll`: the first `e` cells are a heap (h), and every cell is ≤ every LATER cell from `e` on
  (hs). hs says two things in one: the end of the array is sorted, and the heap is ≤ the end.
  1. Induction on `e`, for every `a`; for zero, hs is the claim                     R21
  2. succ. Collect facts about the swap of cells 0 and `e` and about the sifting:
       G for this swap; the size after the swap (`simp`) and after the sifting      R7, R12
       the two halves of milestone 3; milestone 4 for the old heap                  R19
  3. Write `a.size` in the goal as the size after sifting; use `ih`                 R22, R14
       the bound on `e`                                                             R16
       the heap: milestone 2 with n = e, i = k = 0. Its h2 asks for `0 < 0`. Its h1:
         `j` and its parent are neither 0 nor `e`, so G leaves the old cells        R20, R7, R5
         Checkpoint: `⊢ a[j]! ≤ a[(j - 1) / 2]!`
       hs for the new array, i < j and e ≤ j. A `have` first:
         hall: every cell `x < e + 1` of the OLD array is ≤ the new cell `j`.
           j = e: the new cell is the old root, milestone 4                         R1, R7, R15
           j > e: the new cell is the old one, hs                                   R5
         New cell `j` did not change by sifting (milestone 3)                       rw
         Checkpoint: `⊢ (siftDown (a.swapIfInBounds 0 e) e 0)[i]! ≤ (a.swapIfInBounds 0 e)[j]!`
         i < e: upper bounds survive sifting (milestone 3), so take a cell x < e of
           the swapped array. G and `split`: it holds the old cell e, 0 or x, and
           hall at e, 0 or x closes the goal                                        R1, R20, R6
         i ≥ e: cell `i` did not change either. G and `split`: hall at e, hall at 0,
           and for i > e both cells are old ones: hs                                R6, R5
-/
-- MILESTONE (optional: change or delete)
theorem popAll_sorted (e : Nat) (a : Array Int) (he : e ≤ a.size) (h : Heap a e)
    (hs : ∀ i j, i < j → e ≤ j → j < a.size → a[i]! ≤ a[j]!) :
    ∀ i j, i < j → j < a.size → (popAll e a)[i]! ≤ (popAll e a)[j]! := by
  sorry

/- SKELETON · heapsort_sorted
  1. The sizes of `buildHeap a` and `heapsort a`, from the permutations             R12
  2. Milestone 5 at e = a.size, for `buildHeap a`: `buildHeap_heap` is its heap; no cell of the array has a
     position ≥ a.size, so its hs is empty                                          R16
  3. The goal: from the list to two cells i < j, bounds in terms of `size`          R25, R26
  4. Apply step 2 to i and j as a fact `h`, and restate it with the name `heapsort a`   R27
       Checkpoint, the fact: `h : (heapsort a)[i]! ≤ (heapsort a)[j]!`
  5. `a[i]!` and `a.toList[i]` are both `a[i]`                                       R28
-/
-- BEGIN SPEC
theorem heapsort_sorted (a : Array Int) : (heapsort a).toList.Pairwise (· ≤ ·) :=
-- END SPEC
  sorry

end H237

/- ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove the milestones in file order. Everything about a swap goes through `get_swap`; do not unfold
    `swapIfInBounds` again. In `sift_heap`, draw the five edges that a swap of `i` and `c` touches: one into `i`,
    two out of `i`, two out of `c`. Sizes come from permutations: `(sift_perm a n i).size_eq` (R12).
H2. `sift_heap`: `fun_induction siftDown a n i with | case1 a i hl c hlt ih => …` (R13), then hc, hbig, G (R15,
    R7), `apply ih` (R14), and in the two long goals `rw [G, G]` followed by `if_pos`/`if_neg` with `(by omega)`
    (R5). `popAll_sorted`: `induction e generalizing a` (R21), `rw [← hz2]; apply ih` (R22, R14).
H3. In `sift_heap`: `have hc : (c = 2 * i + 1 ∨ c = 2 * i + 2) ∧ c < n := by grind`,
    `have hbig : ∀ j, 0 < j → j < n → (j - 1) / 2 = i → a[j]! ≤ a[c]!`,
    `have G := fun x => get_swap a i c x (by omega) (by omega)`; the edge into `i` is
    `h2 c (by omega) hc.2 (by omega) h0 hkj`.
    In `popAll_sorted`: `have hall : ∀ x, x < e + 1 → a[x]! ≤ (a.swapIfInBounds 0 e)[j]!`; for i < e use
    `refine bound _ (fun x hx => ?_) i hi`, where `bound` is the second half of `sift_rest`.
    `buildFrom_heap`: `refine sift_heap a a.size i i (Nat.le_refl _) (Nat.le_refl _) ?_ (by omega)`.
-/
