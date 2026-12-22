// E125 | Cache address split | 2-3 min | const, Euclidean / and %, function postcondition, tag/index/offset, memory hierarchy
// GOAL
//   A byte address a: nat is cut into three fields when a cache looks it up. The cache stores
//   memory in lines of LINE = 64 consecutive bytes (line k holds addresses k * LINE ..
//   k * LINE + LINE - 1), and has SETS = 64 sets; line k may live only in set k % SETS. So
//   Offset(a) is the byte's position inside its line, Index(a) the set its line belongs to, and
//   Tag(a) the rest of the address: what the cache compares to tell apart the lines of one set.
//   Write the three function bodies. The ensures bound Offset below LINE and Index below SETS,
//   and the lemma Recompose (frozen, with an empty body: it is your test) says the three fields
//   put back together give a again. Together they pin each function to one answer.
//   Fixed geometry only (no ways, no replacement, no bit operations); these are the sizes of a
//   common 32 KiB 8-way L1 data cache.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each function below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const LINE: nat := 64
const SETS: nat := 64
// END SPEC

/* SKELETON · Offset
  1. The body is one expression: the low part of a, what is left over after the whole lines
     below a. It is below LINE for every a, so the ensures needs no step.                 R1, R3
  Checkpoints. The stub body 0 meets the ensures, so the error shows up in Recompose: "a
  postcondition could not be proved on this return path", related location its ensures.
*/

// BEGIN SPEC
function Offset(a: nat): (o: nat)
  ensures o < LINE
// END SPEC
{
  a % LINE
}

/* SKELETON · Index
  1. Two operations in one expression: first the line number of a (drop the offset), then
     that line's set (keep the low part of the line number).                                R2
  2. The ensures is a goal for the body (R3): the line number alone is not below SETS.      R3
  Checkpoints. The line number without the second operation: "a postcondition could not be
  proved on this return path", related location `ensures i < SETS`. a % SETS (the low bits
  of the address, not of the line number) meets the ensures; Recompose then fails.
*/

// BEGIN SPEC
function Index(a: nat): (i: nat)
  ensures i < SETS
// END SPEC
{
  a / LINE % SETS
}

/* SKELETON · Tag
  1. What is left above offset and index: a divided by the bytes that all sets together hold
     (one line in each set), or the line number divided by SETS; the two are equal.         R2
  Checkpoints. With Offset and Index right and Tag still 0, or Tag(a) = a / SETS: "a
  postcondition could not be proved on this return path" on Recompose.
*/

// BEGIN SPEC
function Tag(a: nat): nat
// END SPEC
{
  a / (LINE * SETS)
}

// BEGIN SPEC
lemma Recompose(a: nat)
  ensures Tag(a) * (LINE * SETS) + Index(a) * LINE + Offset(a) == a
{}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Read the address as a number in mixed radix: the offset is the lowest digit (base LINE),
    the index the next one (base SETS), the tag everything above. R1 gives the lowest digit
    and the rest; R2 gives a digit in the middle.
H2. Offset: the remainder by LINE (R1). Index: divide by LINE, then take the remainder by
    SETS (R2, and R3 for why the remainder is needed). Tag: divide by LINE * SETS.
H3. Offset: a % LINE    Index: a / LINE % SETS    Tag: a / (LINE * SETS)
*/
