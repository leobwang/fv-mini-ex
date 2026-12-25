// H128 | Grouped program ordering is a bijection | 1-2 h | vstd div_mod lemmas at a product divisor (fundamental, converse), a min as an if inside products, nonlinear_arith with requires, let names in nonlinear asserts, product order (lemma_mul_is_commutative), explicit inverse function, injectivity from a left inverse, exists witness from a lemma's ensures, full vs ragged last group, milestones
// GOAL
//   Model: the program-id ordering of Triton tutorial 03 (matrix multiplication), its six lines
//   num_pid_in_group … pid_n, over int; no kernel body and no memory. The output matrix is cut
//   into num_m x num_n tiles (num_pid_m, num_pid_n in Triton), and program pid, for
//   0 <= pid < num_m * num_n, computes tile (pid_m, pid_n): tile row pid_m, tile column pid_n.
//   For L2 reuse the programs go in groups of gm tile rows (gm = GROUP_SIZE_M; the tutorial uses
//   8, here any gm >= 1). A group holds num_pid_in_group = gm * num_n programs. Program pid is in
//   group group_id = pid / num_pid_in_group, which starts at tile row first_pid_m = group_id * gm
//   and has group_size_m = min(num_m - first_pid_m, gm) rows: gm, except in a ragged last group
//   when gm does not divide num_m. Inside its group, at place q = pid % num_pid_in_group, a
//   program goes down the group's rows first: pid_m = first_pid_m + q % group_size_m and
//   pid_n = q / group_size_m. All values are int with num_m, num_n, gm >= 1. Prove that pid
//   ↦ (pid_m, pid_n) is a bijection from [0, num_m * num_n) onto the tiles:
//   (a) lemma_tile_in_range: every program's tile lies in the num_m x num_n grid;
//   (b) lemma_injective: two programs with the same tile are the same program;
//   (c) lemma_surjective: every tile is the tile of some program.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W3, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each main lemma has a SKELETON (the order in which those entries are used), which also
//   covers the MILESTONEs it uses.
//   Five MILESTONEs (optional: change or delete) sit before the lemmas that use them.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse};
use vstd::arithmetic::mul::{lemma_mul_is_commutative};

verus! {

// BEGIN SPEC
// MODELS: Triton tutorial 03-matrix-multiplication: num_pid_in_group = GROUP_SIZE_M * num_pid_n
pub open spec fn num_pid_in_group(num_n: int, gm: int) -> int {
    gm * num_n
}

// MODELS: Triton tutorial 03-matrix-multiplication: group_id = pid // num_pid_in_group
pub open spec fn group_id(pid: int, num_n: int, gm: int) -> int {
    pid / num_pid_in_group(num_n, gm)
}

// MODELS: Triton tutorial 03-matrix-multiplication: first_pid_m = group_id * GROUP_SIZE_M
pub open spec fn first_pid_m(pid: int, num_n: int, gm: int) -> int {
    group_id(pid, num_n, gm) * gm
}

// MODELS: Triton tutorial 03-matrix-multiplication: group_size_m = min(num_pid_m - first_pid_m, GROUP_SIZE_M)
pub open spec fn group_size_m(pid: int, num_m: int, num_n: int, gm: int) -> int {
    if num_m - first_pid_m(pid, num_n, gm) < gm {
        num_m - first_pid_m(pid, num_n, gm)
    } else {
        gm
    }
}

// MODELS: Triton tutorial 03-matrix-multiplication: pid_m = first_pid_m + ((pid % num_pid_in_group) % group_size_m)
pub open spec fn pid_m(pid: int, num_m: int, num_n: int, gm: int) -> int {
    first_pid_m(pid, num_n, gm) + (pid % num_pid_in_group(num_n, gm)) % group_size_m(pid, num_m, num_n, gm)
}

// MODELS: Triton tutorial 03-matrix-multiplication: pid_n = (pid % num_pid_in_group) // group_size_m
pub open spec fn pid_n(pid: int, num_m: int, num_n: int, gm: int) -> int {
    (pid % num_pid_in_group(num_n, gm)) / group_size_m(pid, num_m, num_n, gm)
}
// END SPEC

// MILESTONE (optional: change or delete)
// pid split into its group and its place q in the group, and the two facts about the group
// that (a) needs: it starts inside the grid, and q < group_size_m * num_n even when the group
// is the ragged last one.
proof fn lemma_group_split(pid: int, num_m: int, num_n: int, gm: int)
    requires
        1 <= num_n,
        1 <= gm,
        0 <= pid < num_m * num_n,
    ensures
        pid == group_id(pid, num_n, gm) * num_pid_in_group(num_n, gm) + pid % num_pid_in_group(num_n, gm),
        0 <= pid % num_pid_in_group(num_n, gm),
        0 <= first_pid_m(pid, num_n, gm) < num_m,
        pid % num_pid_in_group(num_n, gm) < group_size_m(pid, num_m, num_n, gm) * num_n,
{
    let np = num_pid_in_group(num_n, gm);
    let f = first_pid_m(pid, num_n, gm);
    let q = pid % np;
    assert(np >= 1) by (nonlinear_arith) requires 1 <= num_n, 1 <= gm, np == gm * num_n;
    lemma_fundamental_div_mod(pid, np);
    // WHY: three unknowns (group_id, gm, num_n) are never regrouped by themselves.
    assert(np * group_id(pid, num_n, gm) == f * num_n) by (nonlinear_arith)
        requires np == gm * num_n, f == group_id(pid, num_n, gm) * gm;
    assert(f < num_m) by (nonlinear_arith) requires pid == f * num_n + q, 0 <= q, pid < num_m * num_n, 1 <= num_n;
    assert(q < (num_m - f) * num_n) by (nonlinear_arith) requires pid == f * num_n + q, pid < num_m * num_n;
}

/* SKELETON · lemma_tile_in_range
  Write q = pid % num_pid_in_group for pid's place in its group and gs = group_size_m for the
  group's height. Then pid_m = first_pid_m + q % gs and pid_n = q / gs, and the lemma comes down
  to two facts about the group (MILESTONE lemma_group_split): first_pid_m < num_m, so gs >= 1
  and pid_m < first_pid_m + gs <= num_m; and q < gs * num_n, so q / gs < num_n.
  1. Call lemma_group_split.
  2. Split q by gs: the division identity (R4), then q / gs < num_n is one nonlinear step whose
     requires carry the identity and the bounds it needs (R1, as in W1).                  R4 R1
  lemma_group_split (MILESTONE). Name np = num_pid_in_group, f = first_pid_m and q with lets.
    a. np >= 1: a product of two values >= 1. np is a let, so its definition goes in the
       requires (R2). The division identity at np needs it (R4).                          R1 R2
    b. The identity for pid and np (R4). It writes np * group_id; the rest of the proof wants
       f * num_n: with np == gm * num_n and f == group_id * gm that is three unknowns
       regrouped (R3).                                                                    R4 R3
    c. f < num_m, by contradiction in your head: f >= num_m would give
       pid >= f * num_n >= num_m * num_n. One nonlinear step from pid == f * num_n + q.       R1
    d. The ragged bound q < (num_m - f) * num_n, from pid == f * num_n + q < num_m * num_n.  R1
       Together with q < np (the identity's remainder) it is q < gs * num_n: the verifier
       splits group_size_m's `if` by itself when the products are in the same order (R5).
  Checkpoints. lemma_group_split without step c: "postcondition not satisfied" on
  0 <= first_pid_m(...) < num_m; without step d: the same on the q < ... * num_n clause.
  lemma_tile_in_range without its nonlinear step: "postcondition not satisfied" on
  0 <= pid_n(...) < num_n. Try a checkpoint on a copy of this file: `tools/check-file <copy>`
  verifies it as it stands.
*/
// BEGIN SPEC
proof fn lemma_tile_in_range(pid: int, num_m: int, num_n: int, gm: int)
    requires
        1 <= num_m,
        1 <= num_n,
        1 <= gm,
        0 <= pid < num_m * num_n,
    ensures
        0 <= pid_m(pid, num_m, num_n, gm) < num_m,
        0 <= pid_n(pid, num_m, num_n, gm) < num_n,
// END SPEC
{
    lemma_group_split(pid, num_m, num_n, gm);
    let q = pid % num_pid_in_group(num_n, gm);
    let gs = group_size_m(pid, num_m, num_n, gm);
    lemma_fundamental_div_mod(q, gs);
    assert(q / gs < num_n) by (nonlinear_arith)
        requires q == gs * (q / gs) + q % gs, 0 <= q % gs, q < gs * num_n, gs >= 1;
}

// MILESTONE (optional: change or delete; 3 other declarations use tile_to_pid)
// The inverse of the ordering: the program that computes tile (pm, pn).
pub open spec fn tile_to_pid(pm: int, pn: int, num_m: int, num_n: int, gm: int) -> int {
    let g = pm / gm;
    let gs = if num_m - g * gm < gm { num_m - g * gm } else { gm };
    g * num_pid_in_group(num_n, gm) + pn * gs + pm % gm
}

// MILESTONE (optional: change or delete)
// tile_to_pid undoes the ordering.
proof fn lemma_left_inverse(pid: int, num_m: int, num_n: int, gm: int)
    requires
        1 <= num_m,
        1 <= num_n,
        1 <= gm,
        0 <= pid < num_m * num_n,
    ensures
        tile_to_pid(pid_m(pid, num_m, num_n, gm), pid_n(pid, num_m, num_n, gm), num_m, num_n, gm) == pid,
{
    lemma_group_split(pid, num_m, num_n, gm);
    let g = group_id(pid, num_n, gm);
    let q = pid % num_pid_in_group(num_n, gm);
    let gs = group_size_m(pid, num_m, num_n, gm);
    lemma_fundamental_div_mod(q, gs);
    lemma_mul_is_commutative(gs, q / gs);
    lemma_fundamental_div_mod_converse(pid_m(pid, num_m, num_n, gm), gm, g, q % gs);
}

/* SKELETON · lemma_injective
  The plan: an explicit inverse. If tile_to_pid(pid_m(p), pid_n(p)) == p for every p in range
  (MILESTONE lemma_left_inverse), two programs with the same tile are tile_to_pid of the same
  arguments, so they are equal.
  1. tile_to_pid (MILESTONE): write the inverse. Walk back through the ordering: tile row pm is
     in group pm / gm, at row pm % gm of it; that group's height gs is group_size_m's min for a
     group starting at row (pm / gm) * gm; before program (pm, pn) come all the earlier groups,
     then pn full columns of gs programs, then pm % gm programs of its own column. Name the
     group and its height with `let`s.
  2. lemma_left_inverse (MILESTONE). With g = group_id, q and gs as before:
     a. lemma_group_split, and the division identity of q by gs (R4).                         R4
     b. pid_m == g * gm + q % gs, with q % gs < gs <= gm: the converse lemma at pid_m and gm
        reads off pid_m / gm == g and pid_m % gm == q % gs (R6). tile_to_pid's height is then
        group_size_m's.                                                                       R6
     c. tile_to_pid adds (q / gs) * gs + q % gs, and the identity wrote gs * (q / gs): turn it
        round (R5), and the sum is g * num_pid_in_group + q == pid.                            R5
  3. lemma_injective: the left inverse at each program (W3).                                  W3
  Checkpoints. lemma_injective without either call: "postcondition not satisfied" on p1 == p2.
  lemma_left_inverse without the converse call (b) or without the commutativity call (c):
  "postcondition not satisfied" on its ensures.
*/
// BEGIN SPEC
proof fn lemma_injective(p1: int, p2: int, num_m: int, num_n: int, gm: int)
    requires
        1 <= num_m,
        1 <= num_n,
        1 <= gm,
        0 <= p1 < num_m * num_n,
        0 <= p2 < num_m * num_n,
        pid_m(p1, num_m, num_n, gm) == pid_m(p2, num_m, num_n, gm),
        pid_n(p1, num_m, num_n, gm) == pid_n(p2, num_m, num_n, gm),
    ensures
        p1 == p2,
// END SPEC
{
    lemma_left_inverse(p1, num_m, num_n, gm);
    lemma_left_inverse(p2, num_m, num_n, gm);
}

// MILESTONE (optional: change or delete)
// The inverse lands in range.
proof fn lemma_pid_in_range(pm: int, pn: int, num_m: int, num_n: int, gm: int)
    requires
        1 <= num_n,
        1 <= gm,
        0 <= pm < num_m,
        0 <= pn < num_n,
    ensures
        0 <= tile_to_pid(pm, pn, num_m, num_n, gm) < num_m * num_n,
{
    let g = pm / gm;
    let r = pm % gm;
    let gs = if num_m - g * gm < gm { num_m - g * gm } else { gm };
    lemma_fundamental_div_mod(pm, gm);
    lemma_mul_is_commutative(gm, g);
    assert(pn * gs + r < gs * num_n) by (nonlinear_arith) requires 0 <= pn < num_n, 0 <= r < gs;
    assert(g * num_pid_in_group(num_n, gm) + gs * num_n <= num_m * num_n) by (nonlinear_arith)
        requires g * gm + gs <= num_m, 1 <= num_n;
}

// MILESTONE (optional: change or delete)
// The ordering undoes tile_to_pid.
proof fn lemma_right_inverse(pm: int, pn: int, num_m: int, num_n: int, gm: int)
    requires
        1 <= num_n,
        1 <= gm,
        0 <= pm < num_m,
        0 <= pn < num_n,
    ensures
        pid_m(tile_to_pid(pm, pn, num_m, num_n, gm), num_m, num_n, gm) == pm,
        pid_n(tile_to_pid(pm, pn, num_m, num_n, gm), num_m, num_n, gm) == pn,
{
    let np = num_pid_in_group(num_n, gm);
    let g = pm / gm;
    let r = pm % gm;
    let gs = if num_m - g * gm < gm { num_m - g * gm } else { gm };
    let q = pn * gs + r;
    let pid = tile_to_pid(pm, pn, num_m, num_n, gm);
    lemma_fundamental_div_mod(pm, gm);
    lemma_mul_is_commutative(gm, g);
    assert(q < gs * num_n) by (nonlinear_arith) requires q == pn * gs + r, 0 <= pn < num_n, 0 <= r < gs;
    assert(gs * num_n <= np) by (nonlinear_arith) requires np == gm * num_n, 1 <= num_n, gs <= gm;
    lemma_fundamental_div_mod_converse(pid, np, g, q);
    lemma_fundamental_div_mod_converse(q, gs, pn, r);
}

/* SKELETON · lemma_surjective
  The witness is tile_to_pid(pm, pn). It is in range (MILESTONE lemma_pid_in_range) and maps to
  (pm, pn) (MILESTONE lemma_right_inverse). The second call's ensures mentions
  pid_m(tile_to_pid(pm, pn, …), …), the exists's trigger term at the witness, so no separate
  assert is needed (R7).
  1. lemma_pid_in_range. With g = pm / gm, r = pm % gm and gs tile_to_pid's height:
     a. the identity for pm and gm, turned round to g * gm + r (R4, R5). Then r < gs is linear:
        r < gm, and g * gm + r = pm < num_m.                                               R4 R5
     b. pn * gs + r < gs * num_n: pn <= num_n - 1 full columns plus a partial one (R1).        R1
     c. the earlier groups plus gs * num_n stay within num_m * num_n, since g * gm + gs <= num_m
        (R1). Inside the assert a spec fn call such as num_pid_in_group unfolds by itself;
        a let name would not (R2).                                                            R1
  2. lemma_right_inverse. Let q = pn * gs + r and pid = tile_to_pid(pm, pn):
     a. as 1a. Then q < num_pid_in_group in two nonlinear steps: q < gs * num_n, and
        gs * num_n <= gm * num_n because gs <= gm (R1).                                    R4 R5 R1
     b. the converse lemma at pid and num_pid_in_group: group_id(pid) == g and
        pid % num_pid_in_group == q (R6). So pid's group starts at g * gm and has height gs.   R6
     c. the converse lemma at q and gs: q % gs == r and q / gs == pn (R6).                     R6
  3. lemma_surjective: the two calls (R7).                                                    R7
  Checkpoints. lemma_surjective without either call: "postcondition not satisfied" on the
  exists. lemma_right_inverse without the converse call of b, or the one of c:
  "postcondition not satisfied" on both its ensures clauses.
*/
// BEGIN SPEC
proof fn lemma_surjective(pm: int, pn: int, num_m: int, num_n: int, gm: int)
    requires
        1 <= num_m,
        1 <= num_n,
        1 <= gm,
        0 <= pm < num_m,
        0 <= pn < num_n,
    ensures
        exists|pid: int|
            0 <= pid < num_m * num_n && #[trigger] pid_m(pid, num_m, num_n, gm) == pm && pid_n(pid, num_m, num_n, gm) == pn,
// END SPEC
{
    lemma_pid_in_range(pm, pn, num_m, num_n, gm);
    lemma_right_inverse(pm, pn, num_m, num_n, gm);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two splits by a variable divisor: pid = group_id * num_pid_in_group + q, then q = pid_n * gs
    + q % gs (R4). (a) needs only the first group facts (first_pid_m < num_m, and q < gs * num_n
    even in the ragged last group), each one nonlinear step (R1, W1). For (b) and (c) build the
    inverse tile_to_pid and prove it is a left inverse (b, as W3) and a right inverse (c, R7).
H2. tile_to_pid(pm, pn) = (group of pm) * num_pid_in_group + pn * (that group's height) +
    (pm's row inside the group). Left inverse: the converse lemma at pid_m and gm (R6) and the
    identity of q by gs turned round (R5). Right inverse: with q = pn * gs + pm % gm, show
    q < num_pid_in_group, then the converse lemma twice: at the program and num_pid_in_group,
    then at q and gs (R6). Lets are opaque inside a nonlinear assert: restate definitions (R2).
H3. pub open spec fn tile_to_pid(pm, pn, num_m, num_n, gm) -> int {
        let g = pm / gm;
        let gs = if num_m - g * gm < gm { num_m - g * gm } else { gm };
        g * num_pid_in_group(num_n, gm) + pn * gs + pm % gm }
    lemma_group_split: assert(np >= 1) by (nonlinear_arith) requires 1 <= num_n, 1 <= gm, np == gm * num_n;
      lemma_fundamental_div_mod(pid, np);
      assert(np * group_id(pid, num_n, gm) == f * num_n) by (nonlinear_arith) requires np == gm * num_n, f == group_id(pid, num_n, gm) * gm;
      then f < num_m and q < (num_m - f) * num_n, each by (nonlinear_arith) from pid == f * num_n + q.
    lemma_left_inverse: lemma_group_split(..); lemma_fundamental_div_mod(q, gs);
      lemma_mul_is_commutative(gs, q / gs); lemma_fundamental_div_mod_converse(pid_m(..), gm, g, q % gs);
    lemma_right_inverse: lemma_fundamental_div_mod(pm, gm); lemma_mul_is_commutative(gm, g);
      q < gs * num_n and gs * num_n <= np by (nonlinear_arith);
      lemma_fundamental_div_mod_converse(pid, np, g, q); lemma_fundamental_div_mod_converse(q, gs, pn, r);
    Main lemmas: (a) lemma_group_split, lemma_fundamental_div_mod(q, gs), q / gs < num_n by
    (nonlinear_arith); (b) lemma_left_inverse at p1 and p2; (c) lemma_pid_in_range and
    lemma_right_inverse at (pm, pn).
*/
