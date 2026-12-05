// M230 | Triton grouped tile ordering covers a ragged output once | 12-18 min | method, method call, opaque/reveal, lemma call, / and %, min, forall statement, inverse of an index map, witness, GPU kernel, Triton, tiling
// GOAL
//   The program ordering and masked store of the Triton matmul tutorial, on an output C of
//   M = 150 rows and N = 100 columns cut into TILE x TILE tiles (TILE = 16): PM = 10 tile rows
//   and PN = 7 tile columns, the last of each only partly inside C (ragged). Program pid
//   (0 <= pid < PM * PN) computes tile (PidM(pid), PidN(pid)). Programs are dealt out in groups
//   of GM = 4 tile rows (GROUP_SIZE_M): group GroupId(pid) = pid / (GM * PN) starts at tile row
//   FirstM(pid) and has GSize(pid) = min(PM - FirstM(pid), GM) rows (4, 4, then 2: the last
//   group is ragged too), and inside a group consecutive programs go down a tile column, then
//   on to the next column. Element (ty, tx) of a tile (0 <= ty, tx < TILE) is C[Row][Col] with
//   Row(pid, ty) = PidM(pid) * TILE + ty and Col(pid, tx) = PidN(pid) * TILE + tx, and the mask
//   stores it only when Row < M and Col < N. Writes(pid, ty, tx, r, c) says that this store
//   writes C[r][c]. (a) Write TileToPid, the inverse of the ordering: the program that computes
//   tile (m, n). (b) Write WriterOf: for each C[r][c] inside C, the (pid, ty, tx) that writes it;
//   its second postcondition says no other store writes C[r][c]. PidM and PidN divide by
//   GSize(pid), which is not a constant, so they are opaque: their bodies are known only after
//   `reveal PidM();` / `reveal PidN();`. Two facts are given with their proofs: DivModUnique
//   (division with remainder is unique; MulAtLeast is a step of its proof) and OneProgramPerTile
//   (no two programs compute the same tile). Background, not stated in the spec: the kernel has
//   no shared memory and no barrier, so with exactly one writer per element the order in which
//   the programs run cannot change C. Indices are mathematical ints.
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two methods below each have a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const TILE: int := 16                  // BLOCK_SIZE_M == BLOCK_SIZE_N
const M: int := 150                    // rows of C
const N: int := 100                    // columns of C
const PM: int := (M + TILE - 1) / TILE // num_pid_m = tl.cdiv(M, BLOCK_SIZE_M), 10
const PN: int := (N + TILE - 1) / TILE // num_pid_n = tl.cdiv(N, BLOCK_SIZE_N), 7
const GM: int := 4                     // GROUP_SIZE_M

// Triton matmul tutorial, matmul_kernel (L2-friendly grouped ordering, masked store):
//   num_pid_in_group = GROUP_SIZE_M * num_pid_n                        -> GM * PN
//   group_id = pid // num_pid_in_group                                 -> GroupId(pid)
//   first_pid_m = group_id * GROUP_SIZE_M                              -> FirstM(pid)
//   group_size_m = min(num_pid_m - first_pid_m, GROUP_SIZE_M)          -> GSize(pid)
//   pid_m = first_pid_m + ((pid % num_pid_in_group) % group_size_m)    -> PidM(pid)
//   pid_n = (pid % num_pid_in_group) // group_size_m                   -> PidN(pid)
//   offs_cm = pid_m * BLOCK_SIZE_M + tl.arange(0, BLOCK_SIZE_M)        -> Row(pid, ty)
//   offs_cn = pid_n * BLOCK_SIZE_N + tl.arange(0, BLOCK_SIZE_N)        -> Col(pid, tx)
//   c_mask = (offs_cm[:, None] < M) & (offs_cn[None, :] < N)           -> the guard in Writes
//   tl.store(c_ptrs, c, mask=c_mask)                                   -> Writes
function GroupId(pid: int): int { pid / (GM * PN) }
function FirstM(pid: int): int { GroupId(pid) * GM }
function GSize(pid: int): int { if PM - FirstM(pid) < GM then PM - FirstM(pid) else GM }

opaque function PidM(pid: int): int
  requires 0 <= pid < PM * PN
{
  FirstM(pid) + (pid % (GM * PN)) % GSize(pid)
}

opaque function PidN(pid: int): int
  requires 0 <= pid < PM * PN
{
  (pid % (GM * PN)) / GSize(pid)
}

function Row(pid: int, ty: int): int
  requires 0 <= pid < PM * PN
{
  PidM(pid) * TILE + ty
}

function Col(pid: int, tx: int): int
  requires 0 <= pid < PM * PN
{
  PidN(pid) * TILE + tx
}

// Program pid's store of its tile element (ty, tx) writes C[r][c].
ghost predicate Writes(pid: int, ty: int, tx: int, r: int, c: int) {
  0 <= pid < PM * PN && 0 <= ty < TILE && 0 <= tx < TILE
  && Row(pid, ty) < M && Col(pid, tx) < N
  && Row(pid, ty) == r && Col(pid, tx) == c
}

// Given facts, proved here: call them, do not change them.
lemma MulAtLeast(a: int, d: int)
  requires a >= 1 && d > 0
  ensures a * d >= d
{
}

// Division with remainder is unique: x == q * d + r with 0 <= r < d means q == x / d, r == x % d.
lemma DivModUnique(x: int, d: int, q: int, r: int)
  requires 0 < d && 0 <= r < d && x == q * d + r
  ensures x / d == q && x % d == r
{
  var q0, r0 := x / d, x % d;
  assert (q - q0) * d == r0 - r;
  if q > q0 { MulAtLeast(q - q0, d); } else if q < q0 { MulAtLeast(q0 - q, d); }
}

// No two programs compute the same tile.
lemma OneProgramPerTile(p: int, q: int)
  requires 0 <= p < PM * PN && 0 <= q < PM * PN
  requires PidM(p) == PidM(q) && PidN(p) == PidN(q)
  ensures p == q
{
  reveal PidM(), PidN();
  assert GroupId(p) == PidM(p) / GM == GroupId(q);
}
// END SPEC

/* SKELETON · TileToPid
  Run the frozen formulas backwards, from the tile (m, n) to pid. Reveal PidM and PidN first:
  then you can also probe them on literal pids to see the ordering.                        R1
  1. The group: tile row m lies in group g = m / GM, which starts at tile row g * GM and has
     gs rows: GM, or only PM - g * GM in the last group. Write gs as an if-expression, the
     way GSize is written.                                                                 R3
  2. The offset j inside the group: programs go down each tile column of gs rows, so tile
     (m, n) comes after n whole columns of gs programs, plus m's row inside the group.
  3. pid is g whole groups of GM * PN programs, plus j.
  4. The proof: run each division of PidM and PidN backwards with DivModUnique, once for
     pid / (GM * PN) (quotient g, remainder j) and once for j / gs (quotient n, remainder
     m's row in the group).                                                                R2
     Its requires wants each remainder below its divisor. For j / gs in the short last
     group that holds only because m < PM.                                                 R3
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The stub
  `pid := 0;`, or steps 1-4 without the reveal: "a postcondition could not be proved on this
  return path", twice (related locations: PidM(pid) == m and PidN(pid) == n). Steps 1-4 with
  neither DivModUnique call: "Verification out of resource" on TileToPid; either call alone is
  enough. GM in place of gs: the postcondition error on `pid < PM * PN` and on PidN(pid) == n,
  from tiles in the short last group.
  Step 4 makes the proof reliable; it is not the only route. gs is only ever 4 or 2, so without
  the calls the verifier sometimes inverts the divisions by itself, depending on how pid is
  written and on the solver's random choices. A split on the group (m < 4, m < 8, else) makes
  every divisor a literal and also verifies, with the same caveat.
*/

// BEGIN SPEC
method TileToPid(m: int, n: int) returns (pid: int)
  requires 0 <= m < PM && 0 <= n < PN
  ensures 0 <= pid < PM * PN && PidM(pid) == m && PidN(pid) == n
// END SPEC
{
  var g := m / GM;
  // WHY: the last group has only PM - g * GM = 2 rows. Dividing by GM there sends tile (9, 1) to
  // pid 61, and program 61 computes tile (9, 2).
  var gs := if PM - g * GM < GM then PM - g * GM else GM;
  var j := n * gs + m % GM;
  pid := g * (GM * PN) + j;
  reveal PidM(), PidN();
  DivModUnique(pid, GM * PN, g, j);
  DivModUnique(j, gs, n, m % GM);
}

/* SKELETON · WriterOf
  1. C[r][c] lies in tile (r / TILE, c / TILE), at element (r % TILE, c % TILE) of it.
     Division by the constant TILE needs no step.
  2. Its program: call TileToPid on that tile. After the call the verifier knows TileToPid's
     ensures, not its body, and that is enough for the first postcondition.               W1
  3. The second postcondition (no other store writes C[r][c]): a forall statement over the
     (p, y, x) with Writes(p, y, x, r, c), whose body calls OneProgramPerTile on p and your
     pid. That y and x are your ty and tx then follows by itself.                     R4, W1
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The stub
  `pid, ty, tx := 0, 0, 0;`: "a postcondition could not be proved on this return path" on
  Writes(pid, ty, tx, r, c) (related locations: its clauses) and on the forall. Steps 1-2
  without step 3: the same error on the forall only. Step 3 as one call,
  OneProgramPerTile(0, pid);, instead of a forall statement: the same error, plus "a
  precondition for this call could not be proved" on the call, twice (related locations:
  PidM(p) == PidM(q) and PidN(p) == PidN(q)). Calling TileToPid(r, c) (the element, not the
  tile): among the errors, "a precondition for this call could not be proved" on that call
  (related location: n < PN in TileToPid's requires).
*/

// BEGIN SPEC
method WriterOf(r: int, c: int) returns (pid: int, ty: int, tx: int)
  requires 0 <= r < M && 0 <= c < N
  ensures Writes(pid, ty, tx, r, c)
  ensures forall p, y, x :: Writes(p, y, x, r, c) ==> p == pid && y == ty && x == tx
// END SPEC
{
  pid := TileToPid(r / TILE, c / TILE);
  ty := r % TILE;
  tx := c % TILE;
  forall p, y, x | Writes(p, y, x, r, c) ensures p == pid && y == ty && x == tx {
    OneProgramPerTile(p, pid);
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Reveal PidM and PidN and probe them on literals (R1): which pids compute tiles (8, 0),
    (9, 0) and (8, 1)? Then read the formulas backwards: which group holds tile row m, how many
    rows does that group have, and where inside the group is tile (m, n)?
H2. g = m / GM; gs is GM, or PM - g * GM when that is smaller (R3); the offset in the group is
    j = n * gs + m % GM; pid = g * (GM * PN) + j. Prove it with DivModUnique on both divisions
    (R2). WriterOf: TileToPid of (r / TILE, c / TILE), the two remainders, and
    OneProgramPerTile lifted to every other writer by a forall statement (R4, W1).
H3. In TileToPid, with var j := n * gs + m % GM; and pid := g * (GM * PN) + j;
      reveal PidM(), PidN();
      DivModUnique(pid, GM * PN, g, j);
      DivModUnique(j, gs, n, m % GM);
    and in WriterOf, after the call and the remainders:
      forall p, y, x | Writes(p, y, x, r, c) ensures p == pid && y == ty && x == tx {
        OneProgramPerTile(p, pid);
      }
*/
