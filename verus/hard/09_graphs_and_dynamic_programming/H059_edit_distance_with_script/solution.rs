// H059 | Edit distance with an edit script | 60-120 min | edit distance, edit scripts, enum with payload, Option-valued spec fn, induction on a script, optimality spec, 2-D table of rows, row-length trigger, recursive exec fn, Vec::insert, traceback, assert forall, milestones [R25]
// GOAL
//   Return (d, ops): ops turns a into b (apply(ops@, a@) == Some(b@); ops read a from the front:
//   Keep copies one element, Sub(x) writes x for it, Del drops it, Ins(x) writes x), ops costs d
//   (cost counts every op but Keep), and no script that turns a into b costs less than d.
//
// GUIDE
//   Entries R1–R8 and W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used (it also plans
//   the four milestones, where most of the work is).
//   To try a checkpoint, copy this file, edit the copy and run `tools/check-file <copy>`.

use vstd::prelude::*;

verus! {

/* SKELETON · edit_script
  Most of the work is in the four milestones below edit_script. Do them first, in this order.
  Notation: s.drop_first() is s without s[0]; emit(x, r) puts x in front of a Some output;
  suf(s, i) is the last i elements of s; ed(x, y) is the edit distance by its recurrence on first
  elements. The plan: bound ed (A), show no script beats ed (B), build the table
  t[i][j] == ed(suf(a@, i), suf(b@, j)) row by row (C), read a cheapest script off it (D).
  A. lemma_ed_le: ed(x, y) <= x.len() + y.len(), by induction. When both are nonempty, call the
     lemma on the two tails: min3 is at most its first branch, so that one call is enough.      R1
  B. lemma_lower_bound: no script costs less than ed. Induction on the script: when ops is
     nonempty, match on ops[0] and call the lemma once per arm, on ops.drop_first() and what that
     op leaves of x and y (Keep, Sub: both tails; Ins: x and y's tail; Del: x's tail and y).      R2
     For Keep, Sub and Ins the rest's output is a payload r = apply(…)->0 with
     Some(seq![c] + r) == Some(y); the call needs it as y.drop_first(), so assert that with =~=.  R3
  C. next_row: row i of the table, entries ed(suf(a@, i), suf(b@, j)) for j in 0..=m.
     1. A new Vec, push the column-0 entry i, then for j in 1..m + 1.
     2. Invariants: the `requires` restated (loop isolation), row.len() == j, and every entry so
        far is right (the second `ensures` with <= m replaced by < j).
     3. Body: in row 0 the entry is j, with no assert or lemma (ed of an empty x unfolds to
        y.len() by itself). Otherwise unfold suf one element on both sides (R4), bound the
        diagonal entry t[i - 1][j - 1] (R1's call in a proof block; the other two entries unfold
        to at most the diagonal + 1), and push the smallest of the three branches of ed (an exec
        if-else; std::cmp::min is not supported).                                          R1, R4
  D. trace: a cheapest script from suf(a@, i) to suf(b@, j), read off the table, by recursion
     toward (0, 0), choosing an op whose branch of ed gives t[i][j].
     1. At (0, 0): the empty Vec. When i == 0: Ins(b[m - j]) toward (0, j - 1), with no assert
        or lemma (as row 0 in C). When j == 0: Del toward (i - 1, 0), after R4's assert for a.
     2. Inside (i, j >= 1): R4's assert for a and for b and R1's call, as in C. Then Keep or Sub
        toward (i - 1, j - 1), else Del toward (i - 1, j), else Ins toward (i, j - 1). The last
        needs no test: t[i][j] equals neither earlier branch, so min3 makes it the third. Keep
        and Sub may share one test, t[i][j] == t[i - 1][j - 1] + dc with dc = 0 when
        a[n - i] == b[m - j] and 1 otherwise. Only the drop_first form of R4 is needed: the apply `ensures` compares
        seq![c] + suf(b@, j - 1) with suf(b@, j) element by element by itself (R3's last probe).
     3. Call trace on that cell (`decreases i + j`, in the statement, accepts it: R6), put the
        op in front with ops.insert(0, op), then tell the verifier what the rest of ops is (R5).
                                                                                     R1, R4, R5, R6
  E. edit_script itself.
     1. The table: for i in 0..n + 1 { let row = next_row(a, b, &t, i); t.push(row); }, with
        invariants: the `requires` restated, t.len() == i, every row so far has length m + 1
        (trigger it on t[x]@.len(): R7), every entry so far is right.                          R7
     2. ops = trace(a, b, &t, n, m), d = t[n][m]. suf(a@, n) is a@ only after an =~= (R4's
        move), and the same for b.                                                              R4
     3. The optimality `ensures`: assert forall over every script, the body calling
        lemma_lower_bound (R8).                                                                 R8
  Checkpoints (several give two or more errors: ./check -v verus H059 prints each in full). In
  lemma_ed_le, without the call: "postcondition not satisfied" on its `ensures`.
  In lemma_lower_bound, without any one of the four calls: "postcondition not satisfied" on
  ed(x, y) <= cost(ops); without one of the =~= asserts: "precondition not satisfied" at the
  call after it (on apply(ops, x) == Some(y)). In next_row, without the suf assert for b:
  "invariant not satisfied at end of loop body" on the entries invariant and "possible
  arithmetic underflow/overflow" on t[i - 1][j] + 1; without the one for a: that invariant and
  the overflow on row[j - 1] + 1; without the lemma_ed_le call: the overflow on the diagonal's +
  and on t[i - 1][j] + 1. In trace, without the =~= after insert, or without the suf assert for
  a: "postcondition not satisfied" on both `ensures`; without the one for b, or with
  suf(b@, j) =~= seq![b@[m - j]] + suf(b@, j - 1) in its place: on the cost clause, and the
  overflow on t[i - 1][j] + 1; without the lemma_ed_le call: the overflow on the two + 1 in the
  comparisons. In edit_script, with the row-length invariant triggered on
  t[x].len(): "precondition not satisfied" at the next_row and trace calls and at t[n][m];
  without the =~= for a@: "postcondition not satisfied" on apply(res.1@, a@) == Some(b@) and
  "assertion failed" on the assert forall; without the one for b@, or without the
  lemma_lower_bound call: "assertion failed" on the assert forall.
*/
// BEGIN SPEC
enum Op {
    Keep,
    Sub(u8),
    Ins(u8),
    Del,
}

spec fn emit(x: u8, r: Option<Seq<u8>>) -> Option<Seq<u8>> {
    match r {
        Some(s) => Some(seq![x] + s),
        None => None,
    }
}

spec fn apply(ops: Seq<Op>, a: Seq<u8>) -> Option<Seq<u8>>
    decreases ops.len(),
{
    if ops.len() == 0 {
        if a.len() == 0 { Some(Seq::empty()) } else { None }
    } else {
        match ops[0] {
            Op::Keep => if a.len() == 0 { None } else { emit(a[0], apply(ops.drop_first(), a.drop_first())) },
            Op::Sub(x) => if a.len() == 0 { None } else { emit(x, apply(ops.drop_first(), a.drop_first())) },
            Op::Ins(x) => emit(x, apply(ops.drop_first(), a)),
            Op::Del => if a.len() == 0 { None } else { apply(ops.drop_first(), a.drop_first()) },
        }
    }
}

spec fn cost(ops: Seq<Op>) -> nat
    decreases ops.len(),
{
    if ops.len() == 0 { 0 } else { (if ops[0] is Keep { 0nat } else { 1nat }) + cost(ops.drop_first()) }
}

fn edit_script(a: &Vec<u8>, b: &Vec<u8>) -> (res: (u64, Vec<Op>))
    requires
        a.len() <= 10_000,
        b.len() <= 10_000,
    ensures
        apply(res.1@, a@) == Some(b@),
        cost(res.1@) == res.0,
        forall|ops: Seq<Op>| #[trigger] apply(ops, a@) == Some(b@) ==> res.0 <= cost(ops),
// END SPEC
{
    let n = a.len();
    let m = b.len();
    let mut t: Vec<Vec<u64>> = Vec::new();
    for i in 0..n + 1
        invariant
            n == a.len() <= 10_000,
            m == b.len() <= 10_000,
            t.len() == i,
            // WHY: an exec read t[x][k] needs k < t[x]@.len(); a fact triggered on t[x].len() never fires there.
            forall|x: int| 0 <= x < i ==> #[trigger] t[x]@.len() == m + 1,
            forall|x: int, k: int| 0 <= x < i && 0 <= k <= m ==>
                #[trigger] t[x][k] == ed(suf(a@, x), suf(b@, k)),
    {
        let row = next_row(a, b, &t, i);
        t.push(row);
    }
    let ops = trace(a, b, &t, n, m);
    proof {
        // WHY: suf(s, s.len()) is s, but == between sequences needs =~= to be seen.
        assert(suf(a@, n as int) =~= a@);
        assert(suf(b@, m as int) =~= b@);
        assert forall|o: Seq<Op>| #[trigger] apply(o, a@) == Some(b@) implies t[n as int][m as int] <= cost(o) by {
            lemma_lower_bound(o, a@, b@);
        }
    }
    (t[n][m], ops)
}

// Helpers (change or delete freely).
spec fn min3(x: nat, y: nat, z: nat) -> nat {
    if x <= y && x <= z { x } else if y <= z { y } else { z }
}

// The last i elements of s.
spec fn suf(s: Seq<u8>, i: int) -> Seq<u8> {
    s.subrange(s.len() - i, s.len() as int)
}

// The edit distance of x and y, by its recurrence on the first elements: the cheapest of
// Keep/Sub (free when x[0] == y[0]) then both tails, Del then x's tail, Ins then y's tail.
spec fn ed(x: Seq<u8>, y: Seq<u8>) -> nat
    decreases x.len() + y.len(),
{
    if x.len() == 0 {
        y.len()
    } else if y.len() == 0 {
        x.len()
    } else {
        min3(
            (if x[0] == y[0] { 0nat } else { 1nat }) + ed(x.drop_first(), y.drop_first()),
            1 + ed(x.drop_first(), y),
            1 + ed(x, y.drop_first()),
        )
    }
}

// MILESTONE (optional: change or delete)
// Needed so that a table entry + 1 cannot overflow.
proof fn lemma_ed_le(x: Seq<u8>, y: Seq<u8>)
    ensures
        ed(x, y) <= x.len() + y.len(),
    decreases x.len() + y.len(),
{
    if x.len() > 0 && y.len() > 0 {
        lemma_ed_le(x.drop_first(), y.drop_first());
    }
}

// MILESTONE (optional: change or delete)
// No script costs less than ed.
proof fn lemma_lower_bound(ops: Seq<Op>, x: Seq<u8>, y: Seq<u8>)
    requires
        apply(ops, x) == Some(y),
    ensures
        ed(x, y) <= cost(ops),
    decreases ops.len(),
{
    if ops.len() > 0 {
        let rest = ops.drop_first();
        match ops[0] {
            Op::Keep => {
                let r = apply(rest, x.drop_first())->0;
                // WHY: the call needs apply(rest, ..) == Some(y.drop_first()), not Some(r).
                assert(r =~= y.drop_first());
                lemma_lower_bound(rest, x.drop_first(), y.drop_first());
            },
            Op::Sub(c) => {
                let r = apply(rest, x.drop_first())->0;
                assert(r =~= y.drop_first());
                lemma_lower_bound(rest, x.drop_first(), y.drop_first());
            },
            Op::Ins(c) => {
                let r = apply(rest, x)->0;
                assert(r =~= y.drop_first());
                lemma_lower_bound(rest, x, y.drop_first());
            },
            Op::Del => {
                lemma_lower_bound(rest, x.drop_first(), y);
            },
        }
    }
}

// MILESTONE (optional: change or delete)
// Row i of the table from the rows above it.
fn next_row(a: &Vec<u8>, b: &Vec<u8>, t: &Vec<Vec<u64>>, i: usize) -> (row: Vec<u64>)
    requires
        a.len() <= 10_000,
        b.len() <= 10_000,
        i <= a.len(),
        t.len() == i,
        forall|x: int| 0 <= x < i ==> #[trigger] t[x]@.len() == b.len() + 1,
        forall|x: int, k: int| 0 <= x < i && 0 <= k <= b.len() ==>
            #[trigger] t[x][k] == ed(suf(a@, x), suf(b@, k)),
    ensures
        row.len() == b.len() + 1,
        forall|k: int| 0 <= k <= b.len() ==> #[trigger] row[k] == ed(suf(a@, i as int), suf(b@, k)),
{
    let n = a.len();
    let m = b.len();
    let mut row: Vec<u64> = Vec::new();
    row.push(i as u64);
    for j in 1..m + 1
        invariant
            n == a.len() <= 10_000,
            m == b.len() <= 10_000,
            i <= n,
            t.len() == i,
            forall|x: int| 0 <= x < i ==> #[trigger] t[x]@.len() == m + 1,
            forall|x: int, k: int| 0 <= x < i && 0 <= k <= m ==>
                #[trigger] t[x][k] == ed(suf(a@, x), suf(b@, k)),
            row.len() == j,
            forall|k: int| 0 <= k < j ==> #[trigger] row[k] == ed(suf(a@, i as int), suf(b@, k)),
    {
        if i == 0 {
            row.push(j as u64);
        } else {
            proof {
                // WHY: ed peels the first element; suf(b@, j) without it is suf(b@, j - 1) only after =~=.
                assert(suf(b@, j as int).drop_first() =~= suf(b@, j - 1));
                assert(suf(a@, i as int).drop_first() =~= suf(a@, i - 1));
                lemma_ed_le(suf(a@, i - 1), suf(b@, j - 1));
            }
            let diag = t[i - 1][j - 1] + if a[n - i] == b[m - j] { 0 } else { 1 };
            let del = t[i - 1][j] + 1;
            let ins = row[j - 1] + 1;
            let v = if diag <= del && diag <= ins { diag } else if del <= ins { del } else { ins };
            row.push(v);
        }
    }
    row
}

// MILESTONE (optional: change or delete)
// A cheapest script from suf(a@, i) to suf(b@, j), read off the table.
fn trace(a: &Vec<u8>, b: &Vec<u8>, t: &Vec<Vec<u64>>, i: usize, j: usize) -> (ops: Vec<Op>)
    requires
        a.len() <= 10_000,
        b.len() <= 10_000,
        i <= a.len(),
        j <= b.len(),
        t.len() == a.len() + 1,
        forall|x: int| 0 <= x <= a.len() ==> #[trigger] t[x]@.len() == b.len() + 1,
        forall|x: int, k: int| 0 <= x <= a.len() && 0 <= k <= b.len() ==>
            #[trigger] t[x][k] == ed(suf(a@, x), suf(b@, k)),
    ensures
        apply(ops@, suf(a@, i as int)) == Some(suf(b@, j as int)),
        cost(ops@) == t[i as int][j as int],
    decreases i + j,
{
    let n = a.len();
    let m = b.len();
    if i == 0 && j == 0 {
        return Vec::new();
    }
    proof {
        if i > 0 {
            assert(suf(a@, i as int).drop_first() =~= suf(a@, i - 1));
        }
        if i > 0 && j > 0 {
            assert(suf(b@, j as int).drop_first() =~= suf(b@, j - 1));
            lemma_ed_le(suf(a@, i - 1), suf(b@, j - 1));
        }
    }
    let (op, i1, j1) = if i == 0 {
        (Op::Ins(b[m - j]), i, j - 1)
    } else if j == 0 {
        (Op::Del, i - 1, j)
    } else if t[i][j] == t[i - 1][j - 1] && a[n - i] == b[m - j] {
        (Op::Keep, i - 1, j - 1)
    } else if t[i][j] == t[i - 1][j - 1] + 1 {
        (Op::Sub(b[m - j]), i - 1, j - 1)
    } else if t[i][j] == t[i - 1][j] + 1 {
        (Op::Del, i - 1, j)
    } else {
        (Op::Ins(b[m - j]), i, j - 1)
    };
    let mut ops = trace(a, b, t, i1, j1);
    let ghost rest = ops@;
    ops.insert(0, op);
    // WHY: apply and cost peel ops[0]; the verifier must see that what is left is the old ops.
    assert(ops@.drop_first() =~= rest);
    ops
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Four milestones, in order: a bound on ed (R1), the lower bound by induction on the script
    (R2, R3), the table row by row (R1, R4), and the traceback by recursion with insert(0, ..)
    (R5, R6). edit_script then builds the table (R7), traces from (n, m), and proves optimality
    with an assert forall (R8). W1 is the lower bound in miniature, W2 the traceback.
H2. lemma_lower_bound: one call per arm of match ops[0], each after naming the rest's output
    r = apply(rest, ..)->0 and asserting r =~= y.drop_first() (not for Del). next_row/trace: the
    entry at (i, j) reads a[n - i] and b[m - j]; assert suf(s, i).drop_first() =~= suf(s, i - 1)
    for a and b, and call lemma_ed_le on (i - 1, j - 1) before adding 1. trace ends with
    let ghost rest = ops@; ops.insert(0, op); assert(ops@.drop_first() =~= rest).
H3. Table loop invariant (edit_script; next_row's inner loop restates the same two foralls):
        forall|x: int| 0 <= x < i ==> #[trigger] t[x]@.len() == m + 1,
        forall|x: int, k: int| 0 <= x < i && 0 <= k <= m ==>
            #[trigger] t[x][k] == ed(suf(a@, x), suf(b@, k)),
    lemma_lower_bound, Keep arm:  let r = apply(rest, x.drop_first())->0;
        assert(r =~= y.drop_first()); lemma_lower_bound(rest, x.drop_first(), y.drop_first());
    trace, inside the table:  Keep if t[i][j] == t[i - 1][j - 1] && a[n - i] == b[m - j],
        else Sub if t[i][j] == t[i - 1][j - 1] + 1, else Del if t[i][j] == t[i - 1][j] + 1, else Ins.
    edit_script, end:  assert(suf(a@, n as int) =~= a@); assert(suf(b@, m as int) =~= b@);
        assert forall|o: Seq<Op>| #[trigger] apply(o, a@) == Some(b@)
            implies t[n as int][m as int] <= cost(o) by { lemma_lower_bound(o, a@, b@); }
*/
