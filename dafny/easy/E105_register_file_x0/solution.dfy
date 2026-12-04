// E105 | Register file with hardwired x0 | 1-2 min | seq update, if-then-else expression, register file, computer architecture
// GOAL
//   A register file rf is a seq<int> of 32 values; register r (0 <= r < 32) is stored in slot
//   rf[r]. As in RISC-V, register x0 is hardwired to zero: Rd(rf, r), the value an instruction
//   reads from register r, is 0 for r = 0 whatever slot 0 holds. Write the body of Wr(rf, rd, v),
//   the register file after an instruction writes value v to its destination register rd. A
//   write to x0 is dropped, so slot 0 is never written. The lemma WrSpec pins Wr down: the length
//   stays 32, slot 0 keeps its value, and reading any register r after the write gives v when r is
//   the destination (and not x0), and the old value otherwise.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Wr
  1. The body is ONE expression of type seq<int>: the new register file. rf itself never
     changes; you return a new sequence built from it.                                      R1
  2. A write to register rd is a sequence update of slot rd. It keeps the length 32 and every
     other slot.                                                                             R1
  3. A write to x0 is dropped: a conditional expression whose arm for rd == 0 returns rf
     itself.                                                                                 R2
  4. Nothing to write in WrSpec: its empty body verifies exactly when Wr is right, because the
     verifier unfolds Wr and Rd at the lemma. Read its errors as tests that fail. Slot 0 has
     its own ensures because Rd never looks at it.                                       R3, W1
  Checkpoints (errors are reported at WrSpec, related location the ensures named). The
  placeholder rf: one error, "a postcondition could not be proved on this return path", on
  the read-after-write ensures. Only the update, with no test for x0: the same error on
  Wr(rf, rd, v)[0] == rf[0] (every read still agrees, R3). Zeroing slot 0 on a write to x0
  (rf[0 := 0] in the rd == 0 arm) instead of dropping it: the same error, same ensures.
*/

// BEGIN SPEC
function Rd(rf: seq<int>, r: nat): int
  requires |rf| == 32 && r < 32
{
  if r == 0 then 0 else rf[r]
}

function Wr(rf: seq<int>, rd: nat, v: int): seq<int>
  requires |rf| == 32 && rd < 32
// END SPEC
{
  if rd == 0 then rf else rf[rd := v]
}

// BEGIN SPEC
lemma WrSpec(rf: seq<int>, rd: nat, v: int, r: nat)
  requires |rf| == 32 && rd < 32 && r < 32
  ensures |Wr(rf, rd, v)| == 32
  ensures Wr(rf, rd, v)[0] == rf[0]
  ensures Rd(Wr(rf, rd, v), r) == (if rd != 0 && r == rd then v else Rd(rf, r))
{}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Wr returns a new sequence (R1). Two cases: a real register, and x0.
H2. A conditional expression (R2): for rd == 0 the answer is rf itself (a dropped write, as in
    W1); otherwise update slot rd (R1).
H3. if rd == 0 then rf else rf[rd := v]
*/
