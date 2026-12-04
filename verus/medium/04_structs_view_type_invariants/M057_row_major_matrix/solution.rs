// M057 | Row-major matrix | 15-20 min | #[verifier::type_invariant], use_type_invariant, nested Seq view, by (nonlinear_arith), =~~=, IndexMut on a field, mod privacy
// GOAL
//   `mod matrix` holds a Matrix of i64 numbers with `rows` rows and `cols` columns, stored row by
//   row ("row-major") in one Vec `data`: the entry in row i, column j sits at data[i * cols + j].
//   Its type invariant (given) is data.len() == rows * cols. For a matrix m, the view m@ is the
//   table as a Seq<Seq<i64>> of rows, so m@[i][j] is the entry in row i, column j; nrows() and
//   ncols() give the two sizes, and the given lemma_shape states that m@ has nrows() rows of
//   ncols() entries.
//   Implement zeros(rows, cols), every entry 0; get(i, j), returning m@[i][j]; and set(i, j, x),
//   which makes entry (i, j) equal to x and changes nothing else (s.update(k, v) is the sequence
//   s with position k replaced by v). The two clients below the module are given and frozen; they
//   verify from the contracts alone (client_any, on any 2 x 3 matrix, calls lemma_shape first).
//
// GUIDE
//   Entries R1–R6, W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each method below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
mod matrix {
    use vstd::prelude::*;

    pub struct Matrix {
        rows: usize,
        cols: usize,
        data: Vec<i64>,
    }

    impl View for Matrix {
        type V = Seq<Seq<i64>>;

        closed spec fn view(&self) -> Seq<Seq<i64>> {
            Seq::new(
                self.rows as nat,
                |i: int| Seq::new(self.cols as nat, |j: int| self.data@[i * self.cols + j]),
            )
        }
    }

    impl Matrix {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            self.data.len() == self.rows * self.cols
        }

        pub closed spec fn nrows(self) -> int {
            self.rows as int
        }

        pub closed spec fn ncols(self) -> int {
            self.cols as int
        }

        // Given: the shape of the view, for clients (they cannot unfold it).
        pub proof fn lemma_shape(&self)
            ensures
                self@.len() == self.nrows(),
                forall|i: int| 0 <= i < self.nrows() ==> #[trigger] self@[i].len() == self.ncols(),
        {
        }
    }
// END SPEC

    // Your helper proof fns can go here (inside mod matrix, outside the spec regions).
    proof fn lemma_cell(i: int, j: int, r: int, c: int)
        requires
            0 <= i < r,
            0 <= j < c,
        ensures
            0 <= i * c + j < r * c,
    {
        // WHY: Verus does not multiply bounds: i < r alone does not give i * c < r * c.
        assert(0 <= i * c + j < r * c) by (nonlinear_arith) requires 0 <= i < r, 0 <= j < c;
    }

    proof fn lemma_cell_unique(a: int, b: int, i: int, j: int, c: int)
        requires
            0 <= b < c,
            0 <= j < c,
            a * c + b == i * c + j,
        ensures
            a == i,
            b == j,
    {
        assert(a == i) by (nonlinear_arith) requires 0 <= b < c, 0 <= j < c, a * c + b == i * c + j;
    }

    /* SKELETON · zeros
      1. One struct literal: the two sizes, and data = vec![0i64; rows * cols] (R1). Its inv goal
         follows from vec!'s length; the product cannot overflow, by the `requires`.
      2. Every entry is 0: `assert forall|i: int, j: int| 0 <= i < rows && 0 <= j < cols implies
         #[trigger] m@[i][j] == 0 by { … }`. Inside the module the closed view's body is known,
         so m@[i][j] is data[i * cols + j], and vec! says that entry is 0 only once
         i * cols + j < rows * cols is known. That is a fact about products: prove it with
         nonlinear_arith in a helper proof fn (R3, W1). get and set need it too.
      3. The ensures compares two Seq<Seq<i64>>. Plain `==` there is checked one level deep:
         ask for both levels with `assert(m@ =~~= <the ensures' right side>);` (R2).
      Checkpoints (measured on the solution). Without step 3: "postcondition not satisfied" on
      the m@ clause, ✘ `m.view() =~= new(old(rows), (|i| new(old(cols), (|j| 0))))`. Without
      the helper call in step 2: "assertion failed" on the assert forall. Without step 2 (step 3
      kept): "assertion failed" on the =~~= assert.
    */
// BEGIN SPEC
    impl Matrix {
        pub fn zeros(rows: usize, cols: usize) -> (m: Matrix)
            requires
                rows * cols <= usize::MAX,
            ensures
                m.nrows() == rows,
                m.ncols() == cols,
                m@ == Seq::new(rows as nat, |i: int| Seq::new(cols as nat, |j: int| 0i64)),
// END SPEC
        {
            let m = Matrix { rows, cols, data: vec![0i64; rows * cols] };
            assert forall|i: int, j: int| 0 <= i < rows && 0 <= j < cols implies #[trigger] m@[i][j] == 0 by {
                lemma_cell(i, j, rows as int, cols as int);
            }
            assert(m@ =~~= Seq::new(rows as nat, |i: int| Seq::new(cols as nat, |j: int| 0i64)));
            m
        }

        /* SKELETON · get
          1. Ask for the invariant of self (R4): data.len() == rows * cols.
          2. Call the index-bound helper from zeros' step 2 for (i, j):
             i * cols + j < rows * cols (R3).
          3. Return data[i * cols + j]. Neither `*` nor `+` overflows: the result is below
             data.len(), a usize.
          Checkpoints. Without step 2: "possible arithmetic underflow/overflow" on `i * self.cols`
          and on `i * self.cols + j`, and "precondition not satisfied" on the index. Without
          step 1: "possible arithmetic underflow/overflow" on `i * self.cols` and on
          `i * self.cols + j` (the helper bounds the index by rows * cols, which nothing ties
          to data.len()).
        */
// BEGIN SPEC
        pub fn get(&self, i: usize, j: usize) -> (r: i64)
            requires
                i < self.nrows(),
                j < self.ncols(),
            ensures
                r == self@[i as int][j as int],
// END SPEC
        {
            proof { use_type_invariant(self); }
            proof { lemma_cell(i as int, j as int, self.rows as int, self.cols as int); }
            self.data[i * self.cols + j]
        }

        /* SKELETON · set
          1. Ask for the invariant of self, a `&mut` reference here (R5).
          2. k = i * cols + j as in get, with the same helper; then `self.data[k] = x;`. This
             IndexMut write on a field is allowed because inv mentions only data's length (R5).
          3. Every entry is right: an assert forall over a < rows, b < cols, triggered on
             self@[a][b], against want = old(self)@.update(i, old(self)@[i].update(j, x)). In its
             body: if a * cols + b == k, the split of k into a row and a column is unique, so
             a == i and b == j (a second nonlinear_arith helper, R6); otherwise data at that
             index did not change.                                                       R3, R6
          4. `assert(self@ =~~= want);` (R2).
          Checkpoints. Without step 1: "possible arithmetic underflow/overflow" on
          `i * self.cols` and on `i * self.cols + j`. Without the uniqueness helper in step 3:
          "assertion failed" on the assert forall. Without step 4: "postcondition not satisfied"
          on the final(self)@ clause, its ✘ an `=~=` followed by "datatype is opaque here". With
          use_type_invariant(self) instead of R5's form: "this type is not a datatype". With
          self.data.set(k, x) instead of the IndexMut write: "this function call takes a &mut
          ref of a field of a datatype with a user-defined type invariant; thus, this function
          should be marked no_unwind".
        */
// BEGIN SPEC
        pub fn set(&mut self, i: usize, j: usize, x: i64)
            requires
                i < old(self).nrows(),
                j < old(self).ncols(),
            ensures
                final(self).nrows() == old(self).nrows(),
                final(self).ncols() == old(self).ncols(),
                final(self)@ == old(self)@.update(i as int, old(self)@[i as int].update(j as int, x)),
// END SPEC
        {
            proof { use_type_invariant(&*self); }
            proof { lemma_cell(i as int, j as int, self.rows as int, self.cols as int); }
            let k = i * self.cols + j;
            self.data[k] = x;
            proof {
                let want = old(self)@.update(i as int, old(self)@[i as int].update(j as int, x));
                assert forall|a: int, b: int| 0 <= a < self.rows && 0 <= b < self.cols implies #[trigger] self@[a][b] == want[a][b] by {
                    if a * self.cols + b == k {
                        lemma_cell_unique(a, b, i as int, j as int, self.cols as int);
                    }
                }
                assert(self@ =~~= want);
            }
        }
    }
}

// Given: two clients outside the module. They cannot see the fields, the view's body or inv;
// they verify from the ensures of zeros, set, get and lemma_shape alone.
// BEGIN SPEC
use matrix::Matrix;

fn client() {
    let mut a = Matrix::zeros(2, 3);
    a.set(1, 2, -7);
    let r = a.get(1, 2);
    let s = a.get(0, 2);
    assert(r == -7 && s == 0);
}

fn client_any(m: &mut Matrix)
    requires
        old(m).nrows() == 2,
        old(m).ncols() == 3,
{
    proof { m.lemma_shape(); }
    m.set(1, 2, -7);
    let r = m.get(1, 2);
    assert(r == -7);
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. All three methods index data at i * cols + j, and Verus does not multiply bounds by itself:
    i < rows and j < cols do not give i * cols + j < rows * cols without nonlinear_arith (R3).
    Equality of two Seq<Seq<…>> needs both levels compared (R2).
H2. Write two helper proof fns, each one `assert … by (nonlinear_arith) requires …;`: the index
    bound (R3, W1) and the uniqueness of the split a * cols + b (R6). zeros: literal with vec!
    (R1), assert forall over (i, j) calling the bound, then =~~=. get: use_type_invariant(self)
    (R4), the bound, index. set: use_type_invariant(&*self) (R5), the bound, `self.data[k] = x;`,
    then assert forall with a case split on a * cols + b == k, then =~~=.
H3. proof fn lemma_cell(i: int, j: int, r: int, c: int)
        requires 0 <= i < r, 0 <= j < c, ensures 0 <= i * c + j < r * c
    proof fn lemma_cell_unique(a: int, b: int, i: int, j: int, c: int)
        requires 0 <= b < c, 0 <= j < c, a * c + b == i * c + j, ensures a == i, b == j
    set: assert forall|a: int, b: int| 0 <= a < self.rows && 0 <= b < self.cols
             implies #[trigger] self@[a][b] == want[a][b] by {
             if a * self.cols + b == k { lemma_cell_unique(a, b, i as int, j as int, self.cols as int); } }
*/
