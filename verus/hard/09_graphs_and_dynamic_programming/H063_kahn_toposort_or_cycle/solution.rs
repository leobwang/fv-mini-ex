// H063 | Kahn's algorithm with a cycle certificate | 1.5-2 h | Kahn's algorithm, in-degree counts with a removal lemma, <==> with exists witnesses, counting the rest of a row (drop_first), Vec as a stack (push/pop), broadcast use, ghost Set decreases, &mut helper contracts, Result ensures
// GOAL
//   A graph on the vertices 0..n-1 (n = g.len()) is a Vec of adjacency lists: g[u] lists the
//   targets of u's edges (repeats and self-loops allowed), and g.deep_view() is the same lists as
//   a Seq<Seq<usize>> (in this header, `..` stands for g.deep_view()). wf(..) says every listed
//   target is a vertex; edge(.., u, v) says u and v are vertices and v occurs in g[u]. Return
//   either Ok(ord), a topological order: is_topo(.., ord@) says every ord[i] is a vertex, no
//   vertex appears twice, every vertex appears, and every edge ord[i] -> ord[j] has i < j. Or
//   Err(rem), a cycle certificate: rem has one flag per vertex, some flag is set, and every
//   flagged vertex has an edge into it from a flagged vertex (walking those edges backwards never
//   leaves the flagged set, so it repeats a vertex: there is a cycle, and no order exists). Use
//   Kahn's algorithm: keep the vertices still present ("alive") and, for each, d[v] = the number
//   of edges into v from alive vertices (its in-degree; repeats count). Remove a vertex with
//   d[v] == 0 and append it to ord, until none is left; the vertices still alive are then the
//   certificate. n <= 1_000_000 and every g[u].len() <= 1_000_000 keep every count far below
//   u64::MAX.
//
// GUIDE
//   Entries R1–R7 and W1–W2: one per construct, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used (it also plans
//   the five milestones).
//   To try a checkpoint, copy this file, edit the copy and run `tools/check-file <copy>`. The
//   SKELETON's step 2 roles and the cheatsheet's "The main loop's invariant" usually give every
//   formula; H3 spells them out if you get stuck.

use vstd::prelude::*;
use vstd::set_lib::set_int_range;

verus! {

broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

// BEGIN SPEC
spec fn wf(g: Seq<Seq<usize>>) -> bool {
    forall|u: int, k: int| 0 <= u < g.len() && 0 <= k < g[u].len() ==> #[trigger] g[u][k] < g.len()
}

spec fn edge(g: Seq<Seq<usize>>, u: int, v: int) -> bool {
    0 <= u < g.len() && 0 <= v < g.len() && g[u].contains(v as usize)
}

spec fn is_topo(g: Seq<Seq<usize>>, ord: Seq<usize>) -> bool {
    &&& forall|i: int| 0 <= i < ord.len() ==> #[trigger] ord[i] < g.len()
    &&& ord.no_duplicates()
    &&& forall|v: usize| v < g.len() ==> #[trigger] ord.contains(v)
    &&& forall|i: int, j: int| 0 <= i < ord.len() && 0 <= j < ord.len() && #[trigger] edge(g, ord[i] as int, ord[j] as int) ==> i < j
}

spec fn cycle_certificate(g: Seq<Seq<usize>>, rem: Seq<bool>) -> bool {
    &&& rem.len() == g.len()
    &&& exists|v: int| 0 <= v < g.len() && #[trigger] rem[v]
    &&& forall|v: int| 0 <= v < g.len() && #[trigger] rem[v] ==>
            exists|u: int| 0 <= u < g.len() && rem[u] && #[trigger] edge(g, u, v)
}
// END SPEC

/* SKELETON · topo_sort
  The vertices still present are alive (alive[v]); d[v] == indeg_alive(.., alive@, n, v) counts
  the edges into v from alive vertices. A vertex waits on a stack (a Vec: push and pop at the
  end) while it is alive with d[v] == 0: stack_ok below. The definitions count, indeg_alive and
  stack_ok and the lemma lemma_count_pos are given. Do the five milestones first:
  A. lemma_toggle: if a and b differ only at u (a[u] on, b[u] off), indeg_alive with a is
     indeg_alive with b plus count(g[u], v), once the prefix x is past u. Induction on x.     R1
  B. lemma_indeg_pos: indeg_alive(.., x, v) > 0 exactly when some alive w < x has edge(w, v).
     Induction on x, plus lemma_count_pos on row x - 1; when row x - 1 is alive and contains v,
     assert the term edge(g, x - 1, v): the witness of the exists.                         R1 R2
  C. lemma_certificate: if d is indeg_alive and no alive vertex has d == 0, the alive flags
     are a cycle certificate. One assert forall … implies … by { } over the alive x: assert
     d[x] != 0, then call lemma B at x.                                                       W1
  D. in_degrees (and E: put #[verifier::loop_isolation(false)] above each, so the loops see
     the requires; forgotten on either, the first symptom is "precondition not satisfied" at
     the read g[u] or g[u][k], not an invariant error). d = vec![0u64; n] and a Vec alive of n false flags (nobody alive, so every
     indeg_alive is 0: lemma B at every x). For u in 0..n make u alive (alive.set(u, true)),
     lemma A at every x (W1), then add row u into d with an inner loop over k that counts the
     REST of row u: d[x] + count(row u from k on, x) == indeg_alive(.., alive@, n, x) (R3).
     Bridge g[u][k] (deep_view assert) before d[v] + 1. Bound: d[x] <= u * 1_000_000 (+ k in
     the inner loop). At the end, alive@ =~= Seq::new(n, |i| true) (R7).                  R3 R7 W1
  E. drop_vertex: the same inner loop counting down: d[x] == indeg_alive(..) + count(row u
     from k on, x), so d[v] >= 1 before d[v] - 1 (W2). Push v when d[v] reaches 0. The loop
     keeps stack_ok; a push keeps its `contains` clause only with R4. Simplest: R4 once at
     module level. (In a fn body it reaches that fn's loops only under loop_isolation(false),
     which E puts on every fn here; loops are isolated by default.)                      R3 R4 W2
  F. topo_sort, with #[verifier::loop_isolation(false)] above it (outside the spec region).
  1. d = in_degrees(g); alive = vec![true; n] with the R7 assert, so d is indeg_alive for
     alive@. Push every v with d[v] == 0 onto a new stack. Invariants: entries are < v with
     d == 0, no duplicates, every x < v with d[x] == 0 is on it.                             R7
  2. ord = a new Vec; a ghost Set live = set_int_range(0, n). Loop `while stack.len() > 0`
     with `decreases live.len()`. Invariants by role (H3 has the formulas):                    R6
       lengths      d.len() == n, alive.len() == n
       counts       every d[x] == indeg_alive(.., alive@, n, x)
       stack        stack_ok(n, alive@, d@, stack@)
       ord          every entry is a removed vertex; no duplicates; every removed x is in ord;
                    every edge between two entries of ord goes forward
       closed       no edge from an alive vertex into a removed one (trigger edge(..))
       termination  every alive x is in live
  3. Body: snapshot s0 = stack@, pop u (R5), call lemma B at u (d[u] == 0: no alive vertex has
     an edge into u, not even u). Snapshot a0 = alive@, alive.set(u, false), ord.push(u),
     live = live.remove(u). Then the requires of drop_vertex, one assert forall each: every
     alive x with d[x] == 0 is still on the stack (it was in s0 and is not u: R5); every target
     of row u is alive (bridge the entry, then assert edge(.., u, target)); lemma A at every x
     (W1). Call drop_vertex.                                                              R5 W1
  4. After the loop, for v in 0..n with the invariant "every x < v is removed" (!alive[x]): if
     alive[v], state lemma C's requires "every alive x has d[x] != 0" in its own assert forall
     whose body mentions stack@.contains(x) (that term fires stack_ok's `contains` clause, and
     the empty stack refutes it); then call lemma C and return Err(alive). After the scan, that
     invariant says every vertex was removed, so every vertex is in ord ("every removed x is in
     ord"): return Ok(ord).                                                                  W1
  Checkpoints. In topo_sort: without step 1's R7 assert, "invariant not satisfied before loop" on
  the counts invariant. Without the termination invariant (every alive x is in live), "decreases
  not satisfied at end of loop". Without "closed", "assertion failed" on the every-target-alive
  assert forall. Without the lemma B call of step 3, the same, plus "invariant not satisfied at
  end of loop body" on "closed". Without assert(stack@[i] == x) (R5), "assertion failed" on that
  assert forall; without the whole block, "precondition not satisfied" at the drop_vertex call.
  Without the lemma C call, "postcondition not satisfied" on the Err clause; without the assert
  forall before it, "precondition not satisfied" at the lemma C call (✘ on d[x] != 0). Without
  the scan's invariant (step 4), "postcondition not satisfied" on the Ok clause (✘ on
  ord.contains(v)).
  Without the module-level broadcast use (R4), "invariant not satisfied at end of loop body" on
  step 1's `contains` invariant, on "every removed x is in ord", and on stack_ok in drop_vertex.
  In lemma A or B without the recursive call, and in lemma B without the edge assert:
  "postcondition not satisfied". In in_degrees without the drop_first assert: "invariant not
  satisfied at end of loop body" on the inner counts invariant; without the bridge assert:
  "precondition not satisfied" at d.set(v, d[v] + 1), and "possible arithmetic underflow/overflow"
  there. In drop_vertex without the counts invariant: "postcondition not satisfied" on final(d)'s
  clause and "possible arithmetic underflow/overflow" on d[v] - 1. Without loop_isolation(false)
  on drop_vertex: "precondition not satisfied" at `let v = g[u][k];` (✘ u < g.view().len()) and
  "assertion failed" on the bridge; on in_degrees: the same at g[u].len() and g[u][k], plus
  "assertion failed" on the rest-from-0 assert.
*/
#[verifier::loop_isolation(false)]
// BEGIN SPEC
fn topo_sort(g: &Vec<Vec<usize>>) -> (r: Result<Vec<usize>, Vec<bool>>)
    requires
        wf(g.deep_view()),
        g.len() <= 1_000_000,
        forall|u: int| 0 <= u < g.len() ==> #[trigger] g[u].len() <= 1_000_000,
    ensures
        r matches Ok(ord) ==> is_topo(g.deep_view(), ord@),
        r matches Err(rem) ==> cycle_certificate(g.deep_view(), rem@),
// END SPEC
{
    let n = g.len();
    let mut d = in_degrees(g);
    let mut alive: Vec<bool> = vec![true; n];
    // WHY: in_degrees speaks of Seq::new(n, |i| true); the invariant speaks of alive@.
    assert(alive@ =~= Seq::new(n as nat, |i: int| true));
    let mut stack: Vec<usize> = Vec::new();
    for v in 0..n
        invariant
            forall|i: int| 0 <= i < stack.len() ==> #[trigger] stack[i] < v && d[stack[i] as int] == 0,
            stack@.no_duplicates(),
            forall|x: usize| x < v && d[x as int] == 0 ==> #[trigger] stack@.contains(x),
    {
        if d[v] == 0 {
            stack.push(v);
        }
    }
    let mut ord: Vec<usize> = Vec::new();
    let ghost mut live = set_int_range(0, n as int);
    while stack.len() > 0
        invariant
            d.len() == n,
            alive.len() == n,
            forall|x: usize| x < n ==> #[trigger] d[x as int] == indeg_alive(g.deep_view(), alive@, n as int, x),
            stack_ok(n as int, alive@, d@, stack@),
            forall|i: int| 0 <= i < ord.len() ==> #[trigger] ord[i] < n && !alive[ord[i] as int],
            ord@.no_duplicates(),
            forall|x: usize| x < n && !alive[x as int] ==> #[trigger] ord@.contains(x),
            forall|i: int, j: int| 0 <= i < ord.len() && 0 <= j < ord.len()
                && #[trigger] edge(g.deep_view(), ord[i] as int, ord[j] as int) ==> i < j,
            forall|w: int, x: int| 0 <= w < n && 0 <= x < n && alive[w] && !alive[x]
                ==> !#[trigger] edge(g.deep_view(), w, x),
            forall|x: int| 0 <= x < n && alive[x] ==> #[trigger] live.contains(x),
        decreases live.len(),
    {
        let ghost s0 = stack@;
        let u = stack.pop().unwrap();
        proof {
            // WHY: d[u] == 0, so no alive vertex (u included) has an edge into u.
            lemma_indeg_pos(g.deep_view(), alive@, n as int, u);
        }
        let ghost a0 = alive@;
        alive.set(u, false);
        ord.push(u);
        proof { live = live.remove(u as int); }
        assert forall|x: usize| x < n && alive[x as int] && d[x as int] == 0 implies stack@.contains(x) by {
            assert(s0.contains(x));
            let i = choose|i: int| 0 <= i < s0.len() && s0[i] == x;
            assert(stack@[i] == x);
        }
        assert forall|k: int| 0 <= k < g[u as int].len() implies alive[#[trigger] g[u as int][k] as int] by {
            assert(g.deep_view()[u as int][k] == g[u as int][k]);
            assert(edge(g.deep_view(), u as int, g[u as int][k] as int));
        }
        assert forall|x: usize| x < n implies #[trigger] indeg_alive(g.deep_view(), a0, n as int, x)
            == indeg_alive(g.deep_view(), alive@, n as int, x) + count(g.deep_view()[u as int], x) by {
            lemma_toggle(g.deep_view(), a0, alive@, u as int, n as int, x);
        }
        drop_vertex(g, u, &alive, &mut d, &mut stack);
    }
    for v in 0..n
        invariant
            forall|x: int| 0 <= x < v ==> !#[trigger] alive[x],
    {
        if alive[v] {
            assert forall|x: usize| x < n && alive[x as int] implies #[trigger] d[x as int] != 0 by {
                // WHY: x would be on the stack (stack_ok), and the stack is empty.
                assert(!stack@.contains(x));
            }
            proof { lemma_certificate(g.deep_view(), alive@, d@); }
            return Err(alive);
        }
    }
    Ok(ord)
}

// ---- definitions the milestones use (given; change them if you like) ------------------------

// count(s, v): how many entries of s equal v. It peels off the FIRST entry.
spec fn count(s: Seq<usize>, v: usize) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { (if s[0] == v { 1nat } else { 0nat }) + count(s.drop_first(), v) }
}

// indeg_alive(g, a, x, v): the number of edges into v from the alive vertices among 0..x-1
// (w is alive when a[w]), counted with repeats. It peels off the LAST vertex, x - 1.
spec fn indeg_alive(g: Seq<Seq<usize>>, a: Seq<bool>, x: int, v: usize) -> nat
    decreases x,
{
    if x <= 0 { 0 } else { indeg_alive(g, a, x - 1, v) + if a[x - 1] { count(g[x - 1], v) } else { 0 } }
}

// stack_ok: the stack holds alive vertices of in-degree 0, each once, and every such vertex.
spec fn stack_ok(n: int, a: Seq<bool>, d: Seq<u64>, stack: Seq<usize>) -> bool {
    &&& forall|i: int| 0 <= i < stack.len() ==> #[trigger] stack[i] < n && a[stack[i] as int] && d[stack[i] as int] == 0
    &&& stack.no_duplicates()
    &&& forall|x: usize| x < n && a[x as int] && d[x as int] == 0 ==> #[trigger] stack.contains(x)
}

// Given (already proved): a count is positive exactly when the value occurs.
proof fn lemma_count_pos(s: Seq<usize>, v: usize)
    ensures
        count(s, v) > 0 <==> s.contains(v),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_pos(s.drop_first(), v);
        if s[0] != v && s.contains(v) {
            let k = choose|k: int| 0 <= k < s.len() && s[k] == v;
            assert(s.drop_first()[k - 1] == v);
        }
    }
}

// MILESTONE (optional: change or delete)
// Removing u (a[u] on, b[u] off, all else equal) lowers every in-degree by u's edges into it.
proof fn lemma_toggle(g: Seq<Seq<usize>>, a: Seq<bool>, b: Seq<bool>, u: int, x: int, v: usize)
    requires
        a.len() == b.len(),
        0 <= u < a.len(),
        a[u],
        !b[u],
        forall|y: int| 0 <= y < a.len() && y != u ==> a[y] == b[y],
        0 <= x <= a.len(),
    ensures
        indeg_alive(g, a, x, v) == indeg_alive(g, b, x, v) + if u < x { count(g[u], v) } else { 0 },
    decreases x,
{
    if x > 0 {
        lemma_toggle(g, a, b, u, x - 1, v);
    }
}

// MILESTONE (optional: change or delete)
// A positive in-degree means an alive vertex with an edge into v, and back.
proof fn lemma_indeg_pos(g: Seq<Seq<usize>>, a: Seq<bool>, x: int, v: usize)
    requires
        0 <= x <= g.len(),
        v < g.len(),
    ensures
        indeg_alive(g, a, x, v) > 0 <==> exists|w: int| 0 <= w < x && a[w] && #[trigger] edge(g, w, v as int),
    decreases x,
{
    if x > 0 {
        lemma_indeg_pos(g, a, x - 1, v);
        lemma_count_pos(g[x - 1], v);
        if a[x - 1] && g[x - 1].contains(v) {
            assert(edge(g, x - 1, v as int));
        }
    }
}

// MILESTONE (optional: change or delete)
// When no alive vertex has in-degree 0, the alive flags are a cycle certificate.
proof fn lemma_certificate(g: Seq<Seq<usize>>, a: Seq<bool>, d: Seq<u64>)
    requires
        g.len() <= 1_000_000,
        a.len() == g.len(),
        d.len() == g.len(),
        forall|x: usize| x < g.len() ==> #[trigger] d[x as int] == indeg_alive(g, a, g.len() as int, x),
        forall|x: usize| x < g.len() && a[x as int] ==> #[trigger] d[x as int] != 0,
        exists|v: int| 0 <= v < g.len() && #[trigger] a[v],
    ensures
        cycle_certificate(g, a),
{
    assert forall|x: int| 0 <= x < g.len() && #[trigger] a[x] implies
        exists|w: int| 0 <= w < g.len() && a[w] && #[trigger] edge(g, w, x) by {
        assert(d[x] != 0);
        lemma_indeg_pos(g, a, g.len() as int, x as usize);
    }
}

// MILESTONE (optional: change or delete)
// The in-degrees with every vertex alive.
#[verifier::loop_isolation(false)]
fn in_degrees(g: &Vec<Vec<usize>>) -> (d: Vec<u64>)
    requires
        wf(g.deep_view()),
        g.len() <= 1_000_000,
        forall|u: int| 0 <= u < g.len() ==> #[trigger] g[u].len() <= 1_000_000,
    ensures
        d.len() == g.len(),
        forall|x: usize| x < g.len() ==> #[trigger] d[x as int]
            == indeg_alive(g.deep_view(), Seq::new(g.len() as nat, |i: int| true), g.len() as int, x),
{
    let n = g.len();
    let mut d: Vec<u64> = vec![0u64; n];
    let mut alive: Vec<bool> = vec![false; n];
    assert forall|x: usize| x < n implies #[trigger] d[x as int] == indeg_alive(g.deep_view(), alive@, n as int, x) by {
        lemma_indeg_pos(g.deep_view(), alive@, n as int, x);
    }
    for u in 0..n
        invariant
            d.len() == n,
            alive.len() == n,
            forall|x: int| 0 <= x < n ==> #[trigger] alive[x] == (x < u),
            forall|x: usize| x < n ==> #[trigger] d[x as int] == indeg_alive(g.deep_view(), alive@, n as int, x),
            forall|x: int| 0 <= x < n ==> #[trigger] d[x] <= u * 1_000_000,
    {
        let ghost a0 = alive@;
        alive.set(u, true);
        assert forall|x: usize| x < n implies #[trigger] indeg_alive(g.deep_view(), alive@, n as int, x)
            == indeg_alive(g.deep_view(), a0, n as int, x) + count(g.deep_view()[u as int], x) by {
            lemma_toggle(g.deep_view(), alive@, a0, u as int, n as int, x);
        }
        assert(g.deep_view()[u as int].subrange(0, g[u as int].len() as int) =~= g.deep_view()[u as int]);
        for k in 0..g[u].len()
            invariant
                d.len() == n,
                forall|x: usize| x < n ==> #[trigger] d[x as int]
                    + count(g.deep_view()[u as int].subrange(k as int, g[u as int].len() as int), x)
                    == indeg_alive(g.deep_view(), alive@, n as int, x),
                forall|x: int| 0 <= x < n ==> #[trigger] d[x] <= u * 1_000_000 + k,
        {
            let v = g[u][k];
            assert(g.deep_view()[u as int][k as int] == v);
            // WHY: count peels the FIRST entry: the rest from k, minus its first, is the rest from k + 1.
            assert(g.deep_view()[u as int].subrange(k as int, g[u as int].len() as int).drop_first()
                =~= g.deep_view()[u as int].subrange(k + 1, g[u as int].len() as int));
            d.set(v, d[v] + 1);
        }
    }
    assert(alive@ =~= Seq::new(n as nat, |i: int| true));
    d
}

// MILESTONE (optional: change or delete)
// Remove u's edges from d (u is already marked removed in alive): every target of u loses one
// in-degree per edge, and a target that reaches 0 joins the stack.
#[verifier::loop_isolation(false)]
fn drop_vertex(g: &Vec<Vec<usize>>, u: usize, alive: &Vec<bool>, d: &mut Vec<u64>, stack: &mut Vec<usize>)
    requires
        wf(g.deep_view()),
        u < g.len(),
        alive.len() == g.len(),
        old(d).len() == g.len(),
        forall|k: int| 0 <= k < g[u as int].len() ==> alive[#[trigger] g[u as int][k] as int],
        forall|x: usize| x < g.len() ==> #[trigger] old(d)[x as int]
            == indeg_alive(g.deep_view(), alive@, g.len() as int, x) + count(g.deep_view()[u as int], x),
        stack_ok(g.len() as int, alive@, old(d)@, old(stack)@),
    ensures
        final(d).len() == g.len(),
        forall|x: usize| x < g.len() ==> #[trigger] final(d)[x as int] == indeg_alive(g.deep_view(), alive@, g.len() as int, x),
        stack_ok(g.len() as int, alive@, final(d)@, final(stack)@),
{
    let n = g.len();
    assert(g.deep_view()[u as int].subrange(0, g[u as int].len() as int) =~= g.deep_view()[u as int]);
    for k in 0..g[u].len()
        invariant
            d.len() == n,
            forall|x: usize| x < n ==> #[trigger] d[x as int] == indeg_alive(g.deep_view(), alive@, n as int, x)
                + count(g.deep_view()[u as int].subrange(k as int, g[u as int].len() as int), x),
            stack_ok(n as int, alive@, d@, stack@),
    {
        let v = g[u][k];
        assert(g.deep_view()[u as int][k as int] == v);
        assert(g.deep_view()[u as int].subrange(k as int, g[u as int].len() as int).drop_first()
            =~= g.deep_view()[u as int].subrange(k + 1, g[u as int].len() as int));
        d.set(v, d[v] - 1);
        if d[v] == 0 {
            stack.push(v);
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Kahn's algorithm with a stack of the vertices that are alive with in-degree 0. The proof has
    three threads: d stays equal to indeg_alive as vertices are removed (lemma A, counting the
    rest of a row: R1, R3, W1, W2); a removed vertex had no alive vertex pointing into it, which
    gives the forward edges of ord and, at the end, the certificate (lemma B and C: R2); and the
    loop ends because the ghost Set of alive vertices shrinks (R6).
H2. Lemma A: one recursive call. Lemma B: the recursive call, lemma_count_pos(g[x - 1], v), and
    assert(edge(g, x - 1, v as int)) when row x - 1 is alive and contains v. Lemma C:
    assert forall over the alive x { assert(d[x] != 0); lemma B at x }. in_degrees and
    drop_vertex: the M110 double loop, but the inner invariant counts the rest of row u (R3);
    in_degrees grows the alive set from nobody to everybody with lemma A (W1). topo_sort: the
    six invariant roles of SKELETON step 2, and three assert forall blocks before drop_vertex.
H3. topo_sort's while invariant:
        d.len() == n, alive.len() == n,
        forall|x: usize| x < n ==> #[trigger] d[x as int] == indeg_alive(g.deep_view(), alive@, n as int, x),
        stack_ok(n as int, alive@, d@, stack@),
        forall|i: int| 0 <= i < ord.len() ==> #[trigger] ord[i] < n && !alive[ord[i] as int],
        ord@.no_duplicates(),
        forall|x: usize| x < n && !alive[x as int] ==> #[trigger] ord@.contains(x),
        forall|i: int, j: int| 0 <= i < ord.len() && 0 <= j < ord.len()
            && #[trigger] edge(g.deep_view(), ord[i] as int, ord[j] as int) ==> i < j,
        forall|w: int, x: int| 0 <= w < n && 0 <= x < n && alive[w] && !alive[x]
            ==> !#[trigger] edge(g.deep_view(), w, x),
        forall|x: int| 0 <= x < n && alive[x] ==> #[trigger] live.contains(x),
    decreases live.len()
    body after the pop: lemma_indeg_pos(g.deep_view(), alive@, n as int, u); then
        assert forall|x: usize| x < n && alive[x as int] && d[x as int] == 0 implies stack@.contains(x) by {
            assert(s0.contains(x)); let i = choose|i: int| 0 <= i < s0.len() && s0[i] == x;
            assert(stack@[i] == x); }
        assert forall|k: int| 0 <= k < g[u as int].len() implies alive[#[trigger] g[u as int][k] as int] by {
            assert(g.deep_view()[u as int][k] == g[u as int][k]);
            assert(edge(g.deep_view(), u as int, g[u as int][k] as int)); }
        assert forall|x: usize| x < n implies #[trigger] indeg_alive(g.deep_view(), a0, n as int, x)
            == indeg_alive(g.deep_view(), alive@, n as int, x) + count(g.deep_view()[u as int], x)
            by { lemma_toggle(g.deep_view(), a0, alive@, u as int, n as int, x); }
    drop_vertex's loop: invariant d.len() == n,
        forall|x: usize| x < n ==> #[trigger] d[x as int] == indeg_alive(g.deep_view(), alive@, n as int, x)
            + count(g.deep_view()[u as int].subrange(k as int, g[u as int].len() as int), x),
        stack_ok(n as int, alive@, d@, stack@),
    in_degrees' inner loop: d[x] + count(…rest of row u from k…, x) == indeg_alive(g.deep_view(), alive@, n as int, x)
        and d[x] <= u * 1_000_000 + k; outer: alive[x] == (x < u), d[x] == indeg_alive(…), d[x] <= u * 1_000_000.
    the final scan's invariant: forall|x: int| 0 <= x < v ==> !#[trigger] alive[x].
*/
