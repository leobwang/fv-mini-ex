// M289 | A write-back cache refines memory | 15-20 min | abstraction function, refinement, index and tag arithmetic, datatype and seq update, tuple result, counterexample lemma, computer architecture [R36]
// GOAL
//   A cache is a small fast copy of part of memory. Here memory has WORDS = 16 words (addresses
//   Addr: ints in 0..15, each word an int) and the cache has LINES = 4 lines of one word each. It
//   is direct-mapped: address a may only sit in line Idx(a) = a % 4, and Tag(a) = a / 4 tells
//   apart the four addresses that share that line. Hit(s, a): the line holds a now; otherwise a
//   misses. It is write-back: a store changes the cached copy only and marks the line dirty (every
//   store does, whatever value it stores), and memory is updated when a dirty line is evicted
//   (replaced by another address). It is write-allocate: a store to an address that misses first
//   brings the address into the cache.
//   One CPU, one atomic step per read or write; no timing.
//   View(s) is the memory the CPU sees through the cache, and Inv(s) says every clean line (valid,
//   not dirty) equals the memory word it copies. Both are given.
//   1. Write the controller: Fill(s, a) makes a a hit, evicting the line in its place; Read(s, a)
//      returns the word at a and the new state; Write(s, a, v) stores v at a. The tests FillOk,
//      FillFrame, ReadOk and WriteOk have empty bodies and must then verify: the cache behaves
//      like the plain memory View(s).
//   2. Prove StaleCleanLine: without Inv, a Fill can change what the CPU sees. Give one state s
//      with WF(s) (right sizes, tags in range) and two addresses a, b that show it.
//
// GUIDE
//   Entries R1–R6, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Fill, Read, Write and StaleCleanLine below each have a SKELETON: the order in which those
//   entries are used.

// BEGIN SPEC
const WORDS: int := 16
const LINES: int := 4
type Addr = a: int | 0 <= a < WORDS

// One cache line. valid: it holds a copy of a memory word; dirty: the CPU has written the copy
// since it was loaded; tag: which of the addresses that share the line it holds; data: the copy.
datatype Line = Line(valid: bool, dirty: bool, tag: int, data: int)

// lines[i] is cache line i; mem[a] is the memory word at address a.
datatype Sys = Sys(lines: seq<Line>, mem: seq<int>)

// The one line address a may use, and the tag that tells a from the other addresses of that line.
function Idx(a: Addr): int { a % LINES }
function Tag(a: Addr): int { a / LINES }

ghost predicate WF(s: Sys)
{
  && |s.lines| == LINES && |s.mem| == WORDS
  && (forall i :: 0 <= i < LINES ==> 0 <= s.lines[i].tag < WORDS / LINES)
}

function Hit(s: Sys, a: Addr): bool
  requires WF(s)
{
  s.lines[Idx(a)].valid && s.lines[Idx(a)].tag == Tag(a)
}

// The abstraction function: the plain memory that cache and mem together stand for.
ghost function View(s: Sys): seq<int>
  requires WF(s)
{
  seq(WORDS, a requires 0 <= a < WORDS => if Hit(s, a) then s.lines[Idx(a)].data else s.mem[a])
}

// The invariant: a valid line that is not dirty equals the memory word it copies.
ghost predicate Inv(s: Sys)
{
  && WF(s)
  && (forall i :: 0 <= i < LINES && s.lines[i].valid && !s.lines[i].dirty ==>
        s.lines[i].data == s.mem[s.lines[i].tag * LINES + i])
}

// An empty cache satisfies Inv and stands for the memory behind it (already verified).
lemma ColdStart(m: seq<int>)
  requires |m| == WORDS
  ensures var s := Sys(seq(LINES, _ => Line(false, false, 0, 0)), m); Inv(s) && View(s) == m
{
}
// END SPEC

/* SKELETON · Fill
  A function body is one expression: `var x := e;` names a part, `if … then … else …` chooses.
  1. A hit: a is already in its line, so the result is s itself.                               R3
  2. A miss: name the line number i and the line that is there now (the victim).               R3
  3. The memory after the eviction. When does the victim hold a word that memory does not have?
     Only then write it back, and to the address it came from: rebuild that address from the
     victim's tag and the line number. Otherwise memory stays s.mem.                   R1, R2, W1
  4. The result: line i replaced by a new Line, the other lines as they were, and the memory of
     step 3. Choose the new line's four fields: it now holds a's word, just copied from memory.
                                                                                           R2, R4
  Checkpoints, all "a postcondition could not be proved on this return path" (read the errors of
  FillOk and FillFrame first: Read and Write call Fill, so its mistakes show up in their tests
  too). No step 1: one error, FillOk's Hit(s, a) ==> Fill(s, a) == s. No write-back, or a
  write-back to address a: FillOk's View(Fill(s, a)) == View(s). A write-back that asks only
  whether the victim is dirty: that error, and FillFrame's last ensures. One that asks only
  whether it is valid: FillFrame's last ensures (and StaleCleanLine cannot be proved). A new line
  marked dirty: FillOk's last ensures.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
function Fill(s: Sys, a: Addr): Sys
  requires WF(s)
// END SPEC
{
  if Hit(s, a) then s
  else
    var i := Idx(a);
    var victim := s.lines[i];
    // WHY: the evicted word goes back to its own address, not to a; dirty counts only if valid.
    var mem :=
      if victim.valid && victim.dirty then s.mem[victim.tag * LINES + i := victim.data]
      else s.mem;
    Sys(s.lines[i := Line(true, false, Tag(a), mem[a])], mem)
}

/* SKELETON · Read
  1. Name the state t after making a a hit.                                                    R3
  2. The result is a pair: the word that is now in a's line, and t.                            R5
  Checkpoints. The word taken from t.mem instead of the line: one error, "a postcondition could
  not be proved on this return path", at Read(s, a).0 == View(s)[a]. The pair with s instead of
  t: one error, at Read(s, a).1 == Fill(s, a).
*/

// BEGIN SPEC
function Read(s: Sys, a: Addr): (int, Sys)
  requires WF(s)
// END SPEC
{
  var t := Fill(s, a);
  (t.lines[Idx(a)].data, t)
}

/* SKELETON · Write
  1. Write-allocate: name the state t after making a a hit.                                    R3
  2. The result is t with one line replaced: a's line holds v. Which value must dirty have, now
     that memory does not have v? Every store sets it, even one that stores the word already
     there. Memory itself is not touched.                                                  R2, R4
  Checkpoints, all "a postcondition could not be proved on this return path" in WriteOk. The line
  left clean: two errors, at Inv(Write(s, a, v)) && … (related location: Inv's clause) and at
  Write(s, a, v).lines[Idx(a)].dirty. Dirty only if v differs from the word in memory: one error,
  at Write(s, a, v).lines[Idx(a)].dirty. A dirty line, and v stored in t.mem as well: one error, at
  Write(s, a, v).mem == Fill(s, a).mem. Replacing the line in s, with no Fill: two errors, at that
  ensures and at View(Write(s, a, v)) == View(s)[a := v]. On a miss, storing v in memory only: two
  errors, at Inv(Write(s, a, v)) && Hit(Write(s, a, v), a) (related locations: the two halves of
  Hit).
*/

// BEGIN SPEC
function Write(s: Sys, a: Addr, v: int): Sys
  requires WF(s)
// END SPEC
{
  var t := Fill(s, a);
  t.(lines := t.lines[Idx(a) := Line(true, true, Tag(a), v)])
}

// BEGIN SPEC
// The tests. Their bodies are empty: they verify once Fill, Read and Write are right.
lemma FillOk(s: Sys, a: Addr)
  requires Inv(s)
  ensures Inv(Fill(s, a)) && Hit(Fill(s, a), a)
  ensures View(Fill(s, a)) == View(s)
  ensures Hit(s, a) ==> Fill(s, a) == s
  ensures !Hit(s, a) ==> !Fill(s, a).lines[Idx(a)].dirty
{
}

// From WF alone: what Fill may not touch.
lemma FillFrame(s: Sys, a: Addr)
  requires WF(s)
  ensures WF(Fill(s, a))
  ensures forall i :: 0 <= i < LINES && i != Idx(a) ==> Fill(s, a).lines[i] == s.lines[i]
  ensures forall b: Addr :: Idx(b) != Idx(a) ==> Fill(s, a).mem[b] == s.mem[b]
  ensures !(s.lines[Idx(a)].valid && s.lines[Idx(a)].dirty) ==> Fill(s, a).mem == s.mem
{
}

lemma ReadOk(s: Sys, a: Addr)
  requires Inv(s)
  ensures Read(s, a).1 == Fill(s, a)
  ensures Inv(Read(s, a).1) && View(Read(s, a).1) == View(s)
  ensures Read(s, a).0 == View(s)[a]
{
}

lemma WriteOk(s: Sys, a: Addr, v: int)
  requires Inv(s)
  ensures Inv(Write(s, a, v)) && Hit(Write(s, a, v), a)
  ensures View(Write(s, a, v)) == View(s)[a := v]
  ensures Write(s, a, v).mem == Fill(s, a).mem
  ensures Write(s, a, v).lines[Idx(a)].dirty
  ensures forall i :: 0 <= i < LINES && i != Idx(a) ==> Write(s, a, v).lines[i] == s.lines[i]
{
}
// END SPEC

/* SKELETON · StaleCleanLine
  No proof steps: assign a concrete s, a and b, and the verifier evaluates both sides.         R6
  1. Break Inv while keeping WF: a line that claims to be a clean copy and is not.             W2
  2. Choose a so that Fill evicts that line, and b so that the CPU looks at the word that was
     lost. What do Idx(a), Idx(b), Tag(a) and Tag(b) have to be?                               R1
  3. s := Sys(…, …), with a list of 4 lines and one of 16 words; then a and b.                 R6
  Checkpoints. The empty body: "a postcondition could not be proved on this return path", and
  "out-parameter 'a', which is subject to definite-assignment rules, might be uninitialized at
  this return point" (the same for b). With H3's s: a == b, or a and b in different lines, or the
  lines marked dirty: one error, the postcondition. A memory of the wrong length: the same error,
  with a related location in WF.
*/

// BEGIN SPEC
lemma StaleCleanLine() returns (s: Sys, a: Addr, b: Addr)
  ensures WF(s) && View(Fill(s, a))[b] != View(s)[b]
// END SPEC
{
  s := Sys(seq(LINES, i => Line(true, false, 0, 1)), seq(WORDS, _ => 0));
  a, b := 4, 0;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Fill is W1 with a hit test in front: settle the old entry in its own place, then install the
    new one. Read and Write both start from t := Fill(s, a), so that a is a hit. StaleCleanLine is
    W2: a cached copy that claims to be right and is not.
H2. Fill: on a miss the victim is s.lines[Idx(a)]. Write its data back only if it is valid and
    dirty, at tag * LINES + Idx(a) (R1), then load a's word from that memory into a clean line.
    Write leaves the line dirty: Inv says nothing about dirty lines, and the next eviction writes v
    back. StaleCleanLine: a valid clean line whose data differs from memory; b is the address
    it holds, a another address with the same Idx.
H3. var mem := if victim.valid && victim.dirty
                 then s.mem[victim.tag * LINES + i := victim.data] else s.mem;
      (i is Idx(a), victim is s.lines[i])
    Write: t.(lines := t.lines[Idx(a) := Line(true, true, Tag(a), v)])
    s := Sys(seq(LINES, i => Line(true, false, 0, 1)), seq(WORDS, _ => 0));  then a := 4, b := 0
*/
