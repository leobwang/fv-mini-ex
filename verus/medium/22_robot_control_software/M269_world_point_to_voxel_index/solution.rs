// M269 | World point to voxel index with floor semantics | 15-20 min | truncating exec / vs floor, lemma_fundamental_div_mod(_converse), nonlinear_arith product bounds, 3-D linearization, decode by / and %, lemma_multiply_divide_lt
// GOAL
//   Where a 3-D point falls in a robot's voxel map, after OctoMap's coordToKey and voxblox's
//   getGridIndexFromPoint. Subset modeled: a fixed box of cubic voxels and integer millimetres,
//   where those libraries use floats.
//   The map m has its corner at the point m.o and m.nx * m.ny * m.nz voxels, each a cube with
//   edge length m.res mm. The key of a point p is the triple (x, y, z) of voxel numbers along the
//   axes: on each axis, floor((p - m.o) / m.res), where floor rounds down. Voxel 0 covers the
//   distances 0 .. m.res - 1 from the corner, and voxel -1, just off the map, covers -m.res .. -1.
//   The classic bug is to round toward zero, as exec `/` does: with m.res = 100, a point 50 mm
//   below the corner has key -1, but -50 / 100 is 0 in Rust, so it would land in voxel 0.
//   A map stores its voxels in one array: voxel (x, y, z) is entry x + nx * (y + ny * z).
//   axis_key: the voxel number of a coordinate along one axis; it is negative below the corner.
//   voxel_index: from a point to its array entry, or None if the point is off the map.
//   voxel_key: from an array entry back to the key.
//   Coordinates lie within ±(2^30 - 1), so a difference of two fits in i32. In spec code `/` by a
//   positive number is floor division.
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::arithmetic::div_mod::{
    lemma_fundamental_div_mod, lemma_fundamental_div_mod_converse, lemma_multiply_divide_lt,
};

verus! {

/* SKELETON · axis_key
  1. Take the difference of the two coordinates. For a difference >= 0, exec `/` is already
     right. No step of this function can overflow, and that needs no proof.                   R1
  2. For a negative difference, the exec quotient and remainder are known only as terms in the
     NEGATED difference. Decide from the remainder when the quotient is one too high.         R2
  3. Prove your result, in three steps (the pattern of W1):                                   W1
       the equation for the negated difference                                                R3
       what the difference leaves over after your result times `res` lies between 0 and `res`:
         a product, so nonlinear_arith, from the equation and the range of the exec remainder.
         Keep its signs in mind.                                                              R5
       that leftover and your result are therefore the spec's remainder and quotient          R4
  Checkpoints.
  - Returning the exec quotient for every difference, or adjusting it but proving nothing:
    "postcondition not satisfied". The same without the last step of 3.
  - Without the equation: "requires not satisfied" on the assert that uses it.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
// The voxel number of coordinate p along one axis, where voxel 0 starts at coordinate o. It is
// negative when p is below o. On int, `/` by res > 0 rounds down (floor).
fn axis_key(p: i32, o: i32, res: i32) -> (k: i32)
    requires
        -0x3FFF_FFFF <= p <= 0x3FFF_FFFF,
        -0x3FFF_FFFF <= o <= 0x3FFF_FFFF,
        res > 0,
    ensures
        k == (p - o) / res as int,
// END SPEC
{
    let a = p - o;
    let t = a / res;
    if a >= 0 {
        return t;
    }
    let r = a % res;
    let k = if r < 0 { t - 1 } else { t };
    proof {
        // WHY: for a < 0 the exec t and r are the spec's -((-a) / res) and -((-a) % res).
        lemma_fundamental_div_mod(-a as int, res as int);
        assert(0 <= a - k * res < res) by (nonlinear_arith)
            requires
                -a == res * (-t) + (-r),
                -res < r <= 0,
                k == if r < 0 { t - 1 } else { t as int },
        ;
        lemma_fundamental_div_mod_converse(a as int, res as int, k as int, a - k * res);
    }
    k
}

/* SKELETON · voxel_index
  1. One key component per axis, each a call of axis_key. Nothing to prove here.
  2. Return None when a component is negative, and only then cast to usize. Return None when a
     component is not below its dimension.                                                    R7
  3. The entry x + nx * (y + ny * z) multiplies two variables twice. Bound each product by a
     number, the inner one first, since the outer bound needs it.                             R5
  Checkpoints.
  - Without the negative test in 2: "postcondition not satisfied" on the `match`. In the ✔/✘ tree
    the three lower bounds `tmp%% <= tmp%%` have a ✘: each is the `0 <= …` of one component. The
    tree is long; plain ./check cuts it, tools/check-file prints all of it.
  - Without the outer bound in 3: "possible arithmetic underflow/overflow", on the outer product
    and on the sum it belongs to. Without the inner bound: the same for the inner product if y +
    ny * z has its own `let`; if the entry is one expression, "requires not satisfied" on the
    outer assert and "possible arithmetic underflow/overflow" on the inner product.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
// A point: its x, y and z coordinates in mm.
#[derive(Clone, Copy)]
struct Pt3 {
    x: i32,
    y: i32,
    z: i32,
}

// The map: the corner `o` where voxel (0, 0, 0) starts, the voxel's edge length `res` in mm, and
// the number of voxels along each axis.
struct VoxelMap {
    o: Pt3,
    res: i32,
    nx: usize,
    ny: usize,
    nz: usize,
}

spec fn in_range(p: Pt3) -> bool {
    &&& -0x3FFF_FFFF <= p.x <= 0x3FFF_FFFF
    &&& -0x3FFF_FFFF <= p.y <= 0x3FFF_FFFF
    &&& -0x3FFF_FFFF <= p.z <= 0x3FFF_FFFF
}

spec fn wf(m: VoxelMap) -> bool {
    &&& in_range(m.o)
    &&& m.res > 0
    &&& 1 <= m.nx <= 512
    &&& 1 <= m.ny <= 512
    &&& 1 <= m.nz <= 512
}

// The voxel that holds p, one component per axis.
spec fn key_of(m: VoxelMap, p: Pt3) -> (int, int, int) {
    (
        (p.x - m.o.x) / m.res as int,
        (p.y - m.o.y) / m.res as int,
        (p.z - m.o.z) / m.res as int,
    )
}

spec fn in_map(m: VoxelMap, k: (int, int, int)) -> bool {
    &&& 0 <= k.0 < m.nx
    &&& 0 <= k.1 < m.ny
    &&& 0 <= k.2 < m.nz
}

// The voxel's place in one array: x runs fastest, then y, then z.
spec fn flat(m: VoxelMap, k: (int, int, int)) -> int {
    k.0 + m.nx * (k.1 + m.ny * k.2)
}

fn voxel_index(m: &VoxelMap, p: Pt3) -> (r: Option<usize>)
    requires
        wf(*m),
        in_range(p),
    ensures
        match r {
            Some(i) => in_map(*m, key_of(*m, p)) && i == flat(*m, key_of(*m, p)),
            None => !in_map(*m, key_of(*m, p)),
        },
// END SPEC
{
    let kx = axis_key(p.x, m.o.x, m.res);
    let ky = axis_key(p.y, m.o.y, m.res);
    let kz = axis_key(p.z, m.o.z, m.res);
    if kx < 0 || ky < 0 || kz < 0 {
        return None;
    }
    let (x, y, z) = (kx as usize, ky as usize, kz as usize);
    if x >= m.nx || y >= m.ny || z >= m.nz {
        return None;
    }
    // WHY: Verus does not multiply bounds; 0x4_0200 = 512 + 512 * 512.
    assert(0 <= m.ny * z <= 512 * 512) by (nonlinear_arith)
        requires 0 <= m.ny <= 512, 0 <= z <= 512;
    let j = y + m.ny * z;
    assert(0 <= m.nx * j <= 512 * 0x4_0200) by (nonlinear_arith)
        requires 0 <= m.nx <= 512, 0 <= j <= 0x4_0200;
    Some(x + m.nx * j)
}

/* SKELETON · voxel_key
  1. x runs fastest: x is i % nx, and i / nx numbers the (y, z) pairs. Split that number the same
     way with ny; what is left over is z.
  2. The verifier knows x < nx and y < ny (R3's first probe). For the sum in `flat` it needs the
     equation of each of the two divisions.                                                   R3
  3. z < nz needs an upper bound on each of the two quotients, in order. The brackets in the
     `requires` say what bounds the first one.                                                R6
  Checkpoints.
  - Without any proof: "postcondition not satisfied" on both clauses. With step 2 alone: only on
    in_map, with its last `<` marked ✘ (that is z < nz).
  - Without either of the two equations: "postcondition not satisfied" on the flat clause.
  - Without the first bound of 3, or with the two in the other order: "precondition not satisfied"
    on the call for the second bound.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
spec fn as_int(k: (usize, usize, usize)) -> (int, int, int) {
    (k.0 as int, k.1 as int, k.2 as int)
}

fn voxel_key(m: &VoxelMap, i: usize) -> (k: (usize, usize, usize))
    requires
        wf(*m),
        i < m.nx * (m.ny * m.nz),
    ensures
        in_map(*m, as_int(k)),
        flat(*m, as_int(k)) == i,
// END SPEC
{
    let j = i / m.nx;
    proof {
        lemma_fundamental_div_mod(i as int, m.nx as int);
        lemma_fundamental_div_mod(j as int, m.ny as int);
        lemma_multiply_divide_lt(i as int, m.nx as int, m.ny * m.nz);
        lemma_multiply_divide_lt(j as int, m.ny as int, m.nz as int);
    }
    (i % m.nx, j % m.ny, j / m.ny)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Exec `/` is one too high exactly when the dividend is negative and the division leaves a
    remainder (R1, R2). voxel_index calls axis_key three times and proves nothing about division.
    voxel_key is W2 done twice.
H2. axis_key: with a = p - o, k = t or t - 1, where t and r are the exec quotient and remainder. Use
    lemma_fundamental_div_mod on the negated a (R3), show 0 <= a - k * res < res by
    nonlinear_arith (R5), then lemma_fundamental_div_mod_converse with that leftover (R4).
    voxel_index: with every component in 0 .. 512, ny * z <= 512 * 512 and then
    nx * (y + ny * z) <= 512 * (512 + 512 * 512) (R5). voxel_key: with j = i / nx, first
    j < ny * nz, then j / ny < nz (R6).
H3. axis_key, for a < 0:  let t = a / res; let r = a % res; let k = if r < 0 { t - 1 } else { t };
        lemma_fundamental_div_mod(-a as int, res as int);
        assert(0 <= a - k * res < res) by (nonlinear_arith)
            requires -a == res * (-t) + (-r), -res < r <= 0, k == if r < 0 { t - 1 } else { t as int };
    voxel_key:  lemma_multiply_divide_lt(i as int, m.nx as int, m.ny * m.nz);
*/
