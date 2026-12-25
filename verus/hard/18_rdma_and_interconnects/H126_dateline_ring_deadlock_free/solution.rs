// H126 | Dateline virtual channels break the ring cycle | 1-1.5 h | closed-form route via Seq::new and %, vstd div_mod lemmas, exists in a spec fn, choose of a witness triple, learner-found rank function, induction along a Seq, explicit counterexample witness, wrap-around loop counter, milestones [R48]
// GOAL
//   Model: InfiniBand Architecture (IBA) Vol 1, RC (reliable connected) transport only; this
//   problem is the switch fabric under it, reduced to a unidirectional ring of n switches
//   (packet forwarders), nodes 0 .. n - 1 (2 <= n < 2^32). The link from node i to node
//   (i + 1) % n carries 2 virtual channels (VCs: separate buffers sharing one wire; IBA calls
//   them virtual lanes). Chan { node: i, vc } is VC vc (0 or 1) of the link out of node i. A
//   packet from s to d (s, d < n) goes forward dist(n, s, d) = (d + n - s) % n hops. Hop k
//   (k < dist) uses the link out of node (s + k) % n: on VC 0 up to and including the dateline
//   link n - 1 -> 0, on VC 1 after it, that is once s + k >= n. spec_route(n, s, d) is that
//   sequence of channels. Links are reliable, nothing crashes, and the properties are safety
//   only (no liveness).
//   1. route(n, s, d) builds spec_route(n, s, d) as a Vec, in u32 arithmetic.
//   2. cdg_edge(n, c1, c2) is an edge of the channel dependency graph (CDG): some route uses c2
//      right after c1, so a packet holding c1 may wait for c2. A cycle of such waits is a
//      deadlock. cdg_acyclic: a chain p of CDG edges p[0] -> p[1] -> … never ends at p[0].
//   3. With a single VC a channel is just its link, named by its start node. link_edge(n, a, b):
//      some route uses link b right after link a. one_vc_ring4_cycle: on 4 nodes these links do
//      form a cycle, while 2 shows the 2-VC channels never do. This is one instance: for every
//      n >= 3 the routes i -> i + 2 give the same cycle, but the problem proves only n = 4.
//   The proof of 2 is Dally and Seitz's: invent rank, a number for every channel that every CDG
//   edge increases (a MILESTONE). The other MILESTONEs lead from it to cdg_acyclic.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W3: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The three functions below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_small_mod, lemma_mod_add_multiples_vanish};

verus! {

// BEGIN SPEC
// VC vc (0 or 1) of the link from node `node` to node (node + 1) % n
pub struct Chan {
    pub node: u32,
    pub vc: u8,
}

// the number of hops from s to d, going forward round the ring
spec fn dist(n: int, s: int, d: int) -> int {
    (d + n - s) % n
}

// hop k of a packet from s: the link out of node (s + k) % n, on VC 0 up to and including the
// dateline link n - 1 -> 0, on VC 1 after it
spec fn hop(n: int, s: int, k: int) -> Chan {
    Chan { node: ((s + k) % n) as u32, vc: if s + k < n { 0u8 } else { 1u8 } }
}

spec fn spec_route(n: int, s: int, d: int) -> Seq<Chan> {
    Seq::new(dist(n, s, d) as nat, |k: int| hop(n, s, k))
}

// an edge of the channel dependency graph: some route uses c2 right after c1
spec fn cdg_edge(n: int, c1: Chan, c2: Chan) -> bool {
    exists|s: int, d: int, k: int|
        #![trigger spec_route(n, s, d)[k]]
        0 <= s < n && 0 <= d < n && 0 <= k && k + 1 < dist(n, s, d) && spec_route(n, s, d)[k] == c1
            && spec_route(n, s, d)[k + 1] == c2
}

// with one VC, a channel is its link, named by its start node: some route uses link b right
// after link a
spec fn link_edge(n: int, a: int, b: int) -> bool {
    exists|s: int, d: int, k: int|
        #![trigger spec_route(n, s, d)[k]]
        0 <= s < n && 0 <= d < n && 0 <= k && k + 1 < dist(n, s, d) && spec_route(n, s, d)[k].node == a
            && spec_route(n, s, d)[k + 1].node == b
}
// END SPEC

/* SKELETON · route
  1. The length, in u32: d - s when d >= s, else n - s + d (each part stays below n; the
     order matters). Then two lemma_wrap calls (a MILESTONE below, R1 R2 inside): at
     d + n - s, so the length is dist(n, s, d), and at s, so cur's invariant holds at k = 0.
  2. A loop `for k in 0..len` with cur: u32 (start s) and vc: u8 (start 0). Body: push
     Chan { node: cur, vc }, then move on: from n - 1, cur becomes 0 and vc becomes 1;
     otherwise cur + 1.                                                                   W2
  3. Invariants (a loop forgets the `requires`: restate what it needs):
       s < n                                          restated
       len == dist(…)                                 the length
       r.len() == k                                   where the next push lands
       cur == (s + k) % (n as int)                    the current node
       vc as a function of s + k                      the current VC (read it off hop)
       forall|j: int| 0 <= j < k ==> r[j] == spec_route(n as int, s as int, d as int)[j]
                                                      every entry pushed so far is right   W2
  4. In the body, lemma_wrap at s + k and at s + k + 1: what cur is now, and what it must
     become.                                                                              W1
  Checkpoints (on a copy, `tools/check-file <copy>`). The length as `(d + n - s) % n`:
  "possible arithmetic underflow/overflow" on that line (d + n is computed first). Without
  the lemma_wrap at d + n - s: "invariant not satisfied before loop" on the length invariant;
  without the one at s: the same on cur's.
  Without the lemma_wrap at s + k: "invariant not satisfied at end of loop body" on cur's and
  on vc's invariant (plus a harmless "not all errors may have been reported"); without the one
  at s + k + 1: the same on cur's only. Without `s < n`: "precondition not satisfied" on both
  calls in the body. Without the entries invariant: "postcondition not satisfied" on
  `r@ == spec_route(…)`.
*/
// BEGIN SPEC
fn route(n: u32, s: u32, d: u32) -> (r: Vec<Chan>)
    requires
        2 <= n,
        s < n,
        d < n,
    ensures
        r@ == spec_route(n as int, s as int, d as int),
// END SPEC
{
    // WHY: `d + n - s` can overflow u32; each branch here stays below n
    let len: u32 = if d >= s { d - s } else { n - s + d };
    proof {
        lemma_wrap(n as int, d + n - s);
        lemma_wrap(n as int, s as int);
    }
    let mut r: Vec<Chan> = Vec::new();
    let mut cur: u32 = s;
    let mut vc: u8 = 0;
    for k in 0..len
        invariant
            s < n,
            len == dist(n as int, s as int, d as int),
            r.len() == k,
            cur == (s + k) % (n as int),
            vc == if s + k < n { 0u8 } else { 1u8 },
            forall|j: int| 0 <= j < k ==> r[j] == spec_route(n as int, s as int, d as int)[j],
    {
        r.push(Chan { node: cur, vc: vc });
        proof {
            lemma_wrap(n as int, s + k);
            // WHY: cur's invariant at k + 1 is about (s + k + 1) % n, a second remainder
            lemma_wrap(n as int, s + k + 1);
        }
        if cur == n - 1 {
            cur = 0;
            vc = 1;
        } else {
            cur = cur + 1;
        }
    }
    r
}

/* SKELETON · cdg_acyclic
  The plan (Dally and Seitz): number the channels so that every CDG edge goes up. Then the
  number only grows along a chain, and the last channel cannot be the first. The MILESTONEs
  below are the steps, bottom-up.
  1. lemma_wrap: x % n for 0 <= x < 2n, one case on each side of n.                  R1 R2 W1
  2. lemma_hop: hop k without %. One lemma_wrap call: k < dist(n, s, d) < n is known (a
     remainder is below its modulus), so s + k < 2n.
  3. rank(n, c): you choose it. lemma_hop shows the two kinds of CDG edge: on one side of the
     dateline the VC stays the same and the node goes up by one; across the dateline the
     channel goes from node n - 1 on VC 0 to node 0 on VC 1. The node alone fails at the
     second kind. Find a number that both kinds increase, and test it on a copy:
     lemma_edge_increases must verify with the body of step 4.
  4. lemma_edge_increases: name the route and the hop behind the edge with a choose of three
     values (copy cdg_edge's body), then lemma_hop at k and at k + 1.                       R4
  5. lemma_path_increases: lemma_edge_increases for the first edge, and the recursive call on
     p.drop_first() when p.len() > 2.                                                    R5 W3
  6. cdg_acyclic: lemma_path_increases. Equal channels would have equal ranks.               W3
  Checkpoints (on a copy, `tools/check-file <copy>`). Without the call in cdg_acyclic:
  "postcondition not satisfied" on `p[0] != p.last()`. In lemma_path_increases, without either
  call: "postcondition not satisfied" on its ensures; the recursive call without its `if`:
  "precondition not satisfied" on `p.len() >= 2`. In lemma_edge_increases, without either
  lemma_hop call: "postcondition not satisfied". In lemma_hop without its call, or lemma_wrap
  without any one of its three calls: "postcondition not satisfied". rank left as `0`, or as
  the node alone: "postcondition not satisfied" on lemma_edge_increases' ensures.
*/
// BEGIN SPEC
proof fn cdg_acyclic(n: int, p: Seq<Chan>)
    requires
        2 <= n <= 0xFFFF_FFFF,
        p.len() >= 2,
        forall|j: int| 0 <= j < p.len() - 1 ==> cdg_edge(n, #[trigger] p[j], p[j + 1]),
    ensures
        p[0] != p.last(),
// END SPEC
{
    lemma_path_increases(n, p);
}

/* SKELETON · one_vc_ring4_cycle
  1. The witness: p = seq![0int, 1, 2, 3, 0], all four links once round.                   R6
  2. Each of its four steps a -> b is a link_edge: pick the route from a to a + 2 (mod 4)
     and hop 0, and assert the two nodes it uses: hop 0 is node a, hop 1 node b.            R3
  3. The outer exists fires on p.last() (its trigger): assert a fact that mentions it.      R6
  Checkpoints (on a copy, `tools/check-file <copy>`). Without one of the four step asserts:
  "postcondition not satisfied" on the ensures. Without step 3: the same.
*/
// BEGIN SPEC
proof fn one_vc_ring4_cycle()
    ensures
        exists|p: Seq<int>|
            #![trigger p.last()]
            p.len() >= 2 && p[0] == p.last() && forall|j: int| 0 <= j < p.len() - 1 ==> link_edge(4, #[trigger] p[j], p[j + 1]),
// END SPEC
{
    let p = seq![0int, 1, 2, 3, 0];
    assert(spec_route(4, 0, 2)[0].node == 0 && spec_route(4, 0, 2)[1].node == 1);
    assert(spec_route(4, 1, 3)[0].node == 1 && spec_route(4, 1, 3)[1].node == 2);
    assert(spec_route(4, 2, 0)[0].node == 2 && spec_route(4, 2, 0)[1].node == 3);
    assert(spec_route(4, 3, 1)[0].node == 3 && spec_route(4, 3, 1)[1].node == 0);
    // WHY: the exists over p fires only on a term p.last() at the witness
    assert(p[0] == p.last());
}

// MILESTONE (optional: change or delete)
// One lap at most: for 0 <= x < 2n, x % n is x below n and x - n from n on.
proof fn lemma_wrap(n: int, x: int)
    requires
        0 < n,
        0 <= x < 2 * n,
    ensures
        x % n == if x < n { x } else { x - n },
{
    if x < n {
        lemma_small_mod(x as nat, n as nat);
    } else {
        lemma_mod_add_multiples_vanish(x - n, n);
        lemma_small_mod((x - n) as nat, n as nat);
    }
}

// MILESTONE (optional: change or delete)
// Hop k of a route from s, without %: the node and the VC on each side of the dateline.
proof fn lemma_hop(n: int, s: int, d: int, k: int)
    requires
        2 <= n <= 0xFFFF_FFFF,
        0 <= s < n,
        0 <= d < n,
        0 <= k < dist(n, s, d),
    ensures
        spec_route(n, s, d)[k] == if s + k < n {
            Chan { node: (s + k) as u32, vc: 0u8 }
        } else {
            Chan { node: (s + k - n) as u32, vc: 1u8 }
        },
{
    // WHY: k < dist(n, s, d) < n, since a remainder is below its modulus; so s + k < 2n
    lemma_wrap(n, s + k);
}

// MILESTONE (optional: change or delete; lemma_edge_increases and lemma_path_increases use rank)
// A number for every channel that every CDG edge increases: you choose the body.
spec fn rank(n: int, c: Chan) -> int {
    // WHY: every VC 0 channel below every VC 1 channel; each VC in node order
    c.vc * n + c.node
}

// MILESTONE (optional: change or delete)
// Every CDG edge increases the rank.
proof fn lemma_edge_increases(n: int, c1: Chan, c2: Chan)
    requires
        2 <= n <= 0xFFFF_FFFF,
        cdg_edge(n, c1, c2),
    ensures
        rank(n, c1) < rank(n, c2),
{
    let (s, d, k) = choose|s: int, d: int, k: int|
        #![trigger spec_route(n, s, d)[k]]
        0 <= s < n && 0 <= d < n && 0 <= k && k + 1 < dist(n, s, d) && spec_route(n, s, d)[k] == c1
            && spec_route(n, s, d)[k + 1] == c2;
    lemma_hop(n, s, d, k);
    lemma_hop(n, s, d, k + 1);
}

// MILESTONE (optional: change or delete)
// Along a chain of CDG edges the rank grows from the first channel to the last.
proof fn lemma_path_increases(n: int, p: Seq<Chan>)
    requires
        2 <= n <= 0xFFFF_FFFF,
        p.len() >= 2,
        forall|j: int| 0 <= j < p.len() - 1 ==> cdg_edge(n, #[trigger] p[j], p[j + 1]),
    ensures
        rank(n, p[0]) < rank(n, p.last()),
    decreases p.len(),
{
    lemma_edge_increases(n, p[0], p[1]);
    if p.len() > 2 {
        // WHY: the tail must still have two entries to meet the requires
        lemma_path_increases(n, p.drop_first());
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. route is W2's loop counting up, with lemma_wrap (W1's two-lap proof, with one lap) linking
    cur to (s + k) % n. For cdg_acyclic, find the numbering first: lemma_hop says what one
    edge does, and it either keeps the VC and adds one to the node, or jumps from VC 0 to VC 1.
    Then R4 (choose) for one edge, R5 (induction) for a chain. one_vc_ring4_cycle is R3 four
    times plus R6.
H2. lemma_wrap: small_mod below n; above, vanish at x - n, then small_mod at x - n. rank puts
    all VC 0 channels first, by node, then all VC 1 channels, by node, so hop k of a route from
    s has rank s + k. one_vc_ring4_cycle: routes 0 -> 2, 1 -> 3, 2 -> 0 and 3 -> 1 give the
    four steps of 0 -> 1 -> 2 -> 3 -> 0.
H3. rank:   c.vc * n + c.node
    edge:   let (s, d, k) = choose|s: int, d: int, k: int| #![trigger spec_route(n, s, d)[k]] …;
            lemma_hop(n, s, d, k); lemma_hop(n, s, d, k + 1);
    chain:  lemma_edge_increases(n, p[0], p[1]); if p.len() > 2 { lemma_path_increases(n, p.drop_first()); }
    route:  invariant … cur == (s + k) % (n as int), vc == if s + k < n { 0u8 } else { 1u8 }, …
            body: proof { lemma_wrap(n as int, s + k); lemma_wrap(n as int, s + k + 1); }
    cycle:  assert(spec_route(4, 0, 2)[0].node == 0 && spec_route(4, 0, 2)[1].node == 1); (and 3 more)
            assert(p[0] == p.last());
*/
