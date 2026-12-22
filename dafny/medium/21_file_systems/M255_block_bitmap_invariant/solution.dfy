// M255 | Bitmap agrees with block lists | 15-20 min | forall statement, exists witness, trigger terms, datatype invariant, map, block bitmap, file systems
// GOAL
//   A disk has NB = 16 blocks, numbered 0 .. NB - 1. A state S has two parts: blocks, a map from
//   inode numbers (Ino, a nat) to the list of block numbers each inode uses, in file order; and
//   bm, the block bitmap, a seq<bool> where bm[b] means block b is allocated. Owner(s, i, b)
//   says inode i lists block b. Consistent(s) is what fsck (the file-system consistency
//   checker) checks: bm has NB entries, every listed block is < NB, bm[b] is set exactly when
//   SOME inode owns b, no block has two owners, and no inode lists a block twice.
//   AppendBlock(s, i, b) gives inode i the free block b at the end of its list and sets bm[b];
//   Truncate(s, i) empties inode i's list and clears the bits of all its blocks. Prove that
//   both keep Consistent: fill the bodies of AppendKeeps and TruncateKeeps. The model and both
//   operations are given; the work is in the proofs.
//   Model: ext2/ext4 inode block pointers and the block bitmap (fsck passes 1 and 5), one block
//   group (the run of blocks one bitmap covers) of 16 blocks, no indirect blocks (blocks that
//   hold further block pointers).
//
// GUIDE
//   Entries R1–R4, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each lemma below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
type Ino = nat
const NB: nat := 16

datatype S = S(blocks: map<Ino, seq<nat>>, bm: seq<bool>)

predicate Owner(s: S, i: Ino, b: nat)
{
  i in s.blocks && b in s.blocks[i]
}

ghost predicate Consistent(s: S)
{
  && |s.bm| == NB
  && (forall i: Ino, b: nat :: Owner(s, i, b) ==> b < NB)
  && (forall b: nat :: b < NB ==> (s.bm[b] <==> exists i: Ino :: Owner(s, i, b)))
  && (forall i: Ino, j: Ino, b: nat :: Owner(s, i, b) && Owner(s, j, b) ==> i == j)
  && (forall i: Ino, k: nat, l: nat :: i in s.blocks && k < l < |s.blocks[i]| ==> s.blocks[i][k] != s.blocks[i][l])
}

function AppendBlock(s: S, i: Ino, b: nat): S
  requires |s.bm| == NB && i in s.blocks && b < NB && !s.bm[b]
{
  S(s.blocks[i := s.blocks[i] + [b]], s.bm[b := true])
}

function Truncate(s: S, i: Ino): S
  requires |s.bm| == NB && i in s.blocks
{
  S(s.blocks[i := []], seq(NB, b requires 0 <= b < NB => s.bm[b] && b !in s.blocks[i]))
}
// END SPEC

/* SKELETON · AppendKeeps
  1. Name the new state: var t := AppendBlock(s, i, b);. Consistent(t) is five facts about
     Owner(t, …) terms, and Consistent(s) is five facts about Owner(s, …) terms. The verifier
     never links the two by itself.
  2. The bridge: a forall statement over every inode j and block c, with an empty body, that
     says when j owns c in t, in terms of who owned what in s: the old owners, plus i for b.
     With it, "every listed block is < NB" and "no block has two owners" (b had no owner,
     since its bit was clear) follow by themselves.                                           R1
  3. No repeats in i's new list: a forall statement over the pairs of positions k < l of
     t.blocks[i]. In its body, assert that the block at position k was already i's in s. That
     term makes the bitmap fact fire: an owned block's bit is set and b's bit is clear, so the
     block at k is not b, the new last entry.                                            R4, R3
  4. The bit just set: some inode now owns b. The `exists` needs a witness.                   R2
  Checkpoints. Without step 2: three errors "a postcondition could not be proved on this return
  path", with related locations the "< NB" line, the bitmap line and the "no two owners" line
  of Consistent. Without step 3: the same error once, related location the "no repeats" line.
  Step 3 with an empty body: "possible violation of postcondition of forall statement" on that
  forall. Without step 4: the postcondition error, related location the bitmap line. Asserting
  the `exists` itself instead of a witness: "assertion might not hold" on that assert.
*/

// BEGIN SPEC
lemma AppendKeeps(s: S, i: Ino, b: nat)
  requires Consistent(s) && i in s.blocks && b < NB && !s.bm[b]
  ensures Consistent(AppendBlock(s, i, b))
// END SPEC
{
  var t := AppendBlock(s, i, b);
  forall j: Ino, c: nat ensures Owner(t, j, c) <==> Owner(s, j, c) || (j == i && c == b) { }
  forall k: nat, l: nat | k < l < |t.blocks[i]| ensures t.blocks[i][k] != t.blocks[i][l] {
    // WHY: an owned block's bit is set and b's is clear, so the block at k is not b.
    assert Owner(s, i, t.blocks[i][k]);
  }
  assert Owner(t, i, b);
}

/* SKELETON · TruncateKeeps
  1. Name the new state: var t := Truncate(s, i);.
  2. The bridge, as in AppendKeeps: j owns c in t exactly when j owned c in s and j is not i.  R1
  3. The disjointness argument for the cleared bits: a block that some inode still owns in t
     was not one of i's blocks in s, because in s no block has two owners. Write it as a forall
     statement over the pairs (j, c) with j owning c in t, ensuring that i did not own c in s,
     with Owner on both sides: the "no two owners" fact fires only on two Owner terms. The body
     can stay empty.                                                                     R4, R3
  Checkpoints. Without step 2: three errors "a postcondition could not be proved on this return
  path" (the "< NB", bitmap and "no two owners" lines), and "possible violation of postcondition
  of forall statement" on step 3's forall. Without step 3: the postcondition error once, related
  location the bitmap line. Step 3 ensuring c !in s.blocks[i] (the same fact, with no Owner
  term): "possible violation of postcondition of forall statement" on that forall.
*/

// BEGIN SPEC
lemma TruncateKeeps(s: S, i: Ino)
  requires Consistent(s) && i in s.blocks
  ensures Consistent(Truncate(s, i))
// END SPEC
{
  var t := Truncate(s, i);
  forall j: Ino, c: nat ensures Owner(t, j, c) <==> Owner(s, j, c) && j != i { }
  // WHY: ensuring `c !in s.blocks[i]` states the same fact with no Owner(s, i, c) term, so
  // "no two owners" never fires.
  forall j: Ino, c: nat | Owner(t, j, c) ensures !Owner(s, i, c) { }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Consistent(t) talks about Owner(t, …) and Consistent(s) about Owner(s, …): connect them first
    with a bridge (R1, the first line of W1). Then supply the terms the quantifiers need: a witness
    for the bit just set (R2), and the block at position k, or the second owner, inside a forall
    statement (R3 in an R4 range).
H2. AppendKeeps: the bridge, a forall statement over positions k < l of t.blocks[i] whose body
    asserts Owner(s, i, …) of the block at k, then the witness Owner(t, i, b). TruncateKeeps: the
    bridge, then a forall statement over (j, c) with Owner(t, j, c) that ensures !Owner(s, i, c).
H3. AppendKeeps, after naming t:
      forall j: Ino, c: nat ensures Owner(t, j, c) <==> Owner(s, j, c) || (j == i && c == b) { }
      forall k: nat, l: nat | k < l < |t.blocks[i]| ensures t.blocks[i][k] != t.blocks[i][l] {
        assert Owner(s, i, t.blocks[i][k]);
      }
      assert Owner(t, i, b);
    TruncateKeeps, after naming t and writing its bridge (AppendKeeps' bridge with the right side
    changed to step 2's description):
      forall j: Ino, c: nat | Owner(t, j, c) ensures !Owner(s, i, c) { }
*/
