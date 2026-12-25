// M182 | Oblivious table lookup | 12-18 min | classes, ghost trace, old() in invariants, value-capture invariant, iff accumulator, no early exit, side channels [R54]
// GOAL
//   Side channels, address-trace model only. A Memory m holds a table of ints. Code gets a value
//   only through m.Read(i), which returns cell i and appends the event Rd(i) to m's ghost trace.
//   Specs see the cells through the ghost function m.Cells(), the trace through m.Trace(), and
//   the table length through m.Len() (code may use Len). The attacker sees the trace: which
//   addresses are read, in order. It never sees the values read, the branches taken or the
//   time, so `if i == secret { … }` leaks nothing here. A method is oblivious when its trace is
//   fixed by public data alone. Scan(n) is Rd(0), …, Rd(n - 1), and Pairs(n, k) is Rd(0),
//   Rd(n), Rd(1), Rd(n + 1), …, Rd(k - 1), Rd(n + k - 1).
//   Write Lookup: the table is public (the attacker may even choose it) and the index secret is
//   the secret. Return cell secret, with trace Scan(m.Len()) whatever secret is. Write CtEqual:
//   the first n cells are secret (say a MAC tag) and the attacker supplies at most the next n
//   (its guess). Say whether the two halves are equal, with trace Pairs(n, n) whatever the
//   cells hold, so it cannot stop at the first mismatch as memcmp does: the trace would then
//   show how long a prefix of the secret the guess got right. Prove that leak in EarlyExitLeaks:
//   EarlyExit(s, n, 0) is the answer (.0) and the trace (.1) of a compare that stops at the first
//   mismatch, on a table with cells s. Return a length n and two tables of 2 * n cells with the
//   same guess and different secrets, where the answers agree and the traces differ. The storage
//   and trace fields are banned outside the frozen spec, and the spec functions are ghost.
// BANNED: contents, trace
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method or lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · Lookup
  1. Give v a start value (it must be assigned on every path), then one loop over every
     address: for i := 0 to m.Len().                                                         R2
  2. Two invariants, by role:
       the trace is the trace at the method's start plus the reads done so far               R2
       from the pass after secret on, v holds cell secret                                    R3
  3. In the body: read address i through m.Read, and keep the value when i == secret. The
     postcondition after the loop needs nothing more.                                        R1
  Steps 1-3 are W1, with every address read.
  Checkpoints. Without the trace invariant: "a postcondition could not be proved on this return
  path", related location the trace postcondition; without the value invariant, the same error
  on the value postcondition. The value invariant without its "from the pass after secret"
  condition: "this loop invariant could not be proved on entry". The trace invariant written
  from an empty trace instead of the start trace: the same error on it. Reading only address
  secret with no loop, or returning from the loop right after it: the postcondition error on
  the trace postcondition. Keeping the loop but reading only when i == secret: "this invariant
  could not be proved to be maintained by the loop", on the trace invariant. No start value for
  v: two errors, "variable 'v', which is subject to definite-assignment rules, might be
  uninitialized here" on the value invariant and "out-parameter 'v', which is subject to
  definite-assignment rules, might be uninitialized at this return point" at the closing brace.
  v := m.Cells()[secret]: rejected before verification, "a call to a ghost function is allowed
  only in specification contexts".
*/

// BEGIN SPEC
datatype Event = Rd(addr: nat)

class Memory {
  const contents: seq<int>
  ghost var trace: seq<Event>

  constructor (c: seq<int>)
    ensures Cells() == c && Trace() == []
  {
    contents := c;
    trace := [];
  }

  ghost function Cells(): seq<int> { contents }
  function Len(): nat { |contents| }
  ghost function Trace(): seq<Event> reads this { trace }

  method Read(i: nat) returns (x: int)
    requires i < Len()
    modifies this
    ensures x == Cells()[i]
    ensures Trace() == old(Trace()) + [Rd(i)]
  {
    x := contents[i];
    trace := trace + [Rd(i)];
  }
}

ghost function Scan(n: nat): seq<Event>
{
  seq(n, i requires 0 <= i < n => Rd(i))
}

method Lookup(m: Memory, secret: nat) returns (v: int)
  requires secret < m.Len()
  modifies m
  ensures v == m.Cells()[secret]
  ensures m.Trace() == old(m.Trace()) + Scan(m.Len())
// END SPEC
{
  v := 0;
  for i := 0 to m.Len()
    invariant m.Trace() == old(m.Trace()) + Scan(i)
    invariant i > secret ==> v == m.Cells()[secret]  // WHY: before the pass at secret, v is not cell secret yet
  {
    var x := m.Read(i);
    if i == secret { v := x; }
  }
}

/* SKELETON · CtEqual
  1. eq starts true, then one loop over the pair indices: for i := 0 to n.                    R4
  2. Two invariants, by role:
       the trace is the trace at the method's start plus the pairs read so far               R2
       eq is true exactly when every pair compared so far matched, stated pointwise (one
       index at a time), not as a slice equality                                             R4
  3. In the body: read address i, THEN address n + i (the order is part of the trace), and
     fold the comparison into eq. Never leave the loop early.                                R1, R4
  Steps 1-3 are W2, with the pattern replaced by the second half of the table.
  Checkpoints. Without the trace invariant: "a postcondition could not be proved on this return
  path", related location the trace postcondition; without the eq invariant, the same error on
  the eq postcondition. The eq invariant written as the postcondition with n replaced by i (a
  slice equality): "this invariant could not be proved to be maintained by the loop", on it.
  The eq invariant with ==> instead of <==>: the postcondition error on the eq postcondition.
  Reading address n + i before address i: "this invariant could not be proved to be maintained
  by the loop", on the trace invariant. Leaving the loop at the first mismatch: the
  postcondition error at that return, on the trace postcondition.
*/

// BEGIN SPEC
ghost function Pairs(n: nat, k: nat): seq<Event>
{
  if k == 0 then [] else Pairs(n, k - 1) + [Rd(k - 1), Rd(n + k - 1)]
}

method CtEqual(m: Memory, n: nat) returns (eq: bool)
  requires 2 * n <= m.Len()
  modifies m
  ensures eq <==> m.Cells()[..n] == m.Cells()[n..2 * n]
  ensures m.Trace() == old(m.Trace()) + Pairs(n, n)
// END SPEC
{
  eq := true;
  for i := 0 to n
    invariant m.Trace() == old(m.Trace()) + Pairs(n, i)
    invariant eq <==> forall j :: 0 <= j < i ==> m.Cells()[j] == m.Cells()[n + j]  // WHY: pointwise; a slice equality is not kept by one pass
  {
    var x := m.Read(i);
    var y := m.Read(n + i);
    eq := eq && x == y;  // WHY: no early exit, or the trace would depend on the data
  }
}

/* SKELETON · EarlyExitLeaks
  One multiple assignment to n, s and t, then nothing: Dafny evaluates EarlyExit on concrete
  sequences by itself. Both answers must be the same and the traces must not, so pick two
  secrets that are both wrong for one guess, at different indices.                          R5
  Checkpoints. An empty body: five errors. The first three are postcondition errors on the
  first ensures; also expect "out-parameter 's', which is subject to definite-assignment rules,
  might be uninitialized at this return point", and the same for t. n = 1 with two wrong secrets,
  or n = 2 with both wrong at the same index: "a postcondition could not be proved on this return
  path", related location the .1 ensures. One right secret and one wrong: the same error on the .0
  ensures. Two different guesses: the same error on the first ensures.
*/

// BEGIN SPEC
// The early-exit compare, from pair i on: its answer and the trace of its reads.
ghost function EarlyExit(s: seq<int>, n: nat, i: nat): (bool, seq<Event>)
  requires i <= n && 2 * n <= |s|
  decreases n - i
{
  if i == n then (true, [])
  else if s[i] != s[n + i] then (false, [Rd(i), Rd(n + i)])
  else var (eq, rest) := EarlyExit(s, n, i + 1); (eq, [Rd(i), Rd(n + i)] + rest)
}

// Same length, same guess, same answer, but different traces.
lemma EarlyExitLeaks() returns (n: nat, s: seq<int>, t: seq<int>)
  ensures |s| == |t| == 2 * n && s[n..] == t[n..]
  ensures EarlyExit(s, n, 0).0 == EarlyExit(t, n, 0).0
  ensures EarlyExit(s, n, 0).1 != EarlyExit(t, n, 0).1
// END SPEC
{
  n, s, t := 2, [1, 0, 0, 0], [0, 1, 0, 0];  // WHY: both secrets are wrong for the guess [0, 0], at index 0 and at index 1
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both traces have a fixed length, so both loops run to the end whatever the data: Lookup
    reads every address and keeps one value (W1), CtEqual reads every pair and keeps a flag
    (W2). Each loop needs one invariant for the trace and one for the result.
    EarlyExitLeaks needs no proof steps, only good witnesses (R5).
H2. The trace invariant extends old(m.Trace()) by the part done so far: Scan(i) in Lookup,
    Pairs(n, i) in CtEqual (R2). Lookup's value invariant holds only once secret is passed
    (R3). CtEqual's flag invariant is an <==> over the indices compared so far (R4).
    EarlyExitLeaks: two pairs are enough. One secret differs from the guess in its first cell,
    the other only in its last, so the compare stops after one pair or after two.
H3. Lookup:  invariant m.Trace() == old(m.Trace()) + Scan(i)
             invariant i > secret ==> v == m.Cells()[secret]
    CtEqual: invariant m.Trace() == old(m.Trace()) + Pairs(n, i)
             invariant eq <==> forall j :: 0 <= j < i ==> m.Cells()[j] == m.Cells()[n + j]
    (body: x := m.Read(i); y := m.Read(n + i); eq := eq && x == y;)
    EarlyExitLeaks: n := 2 and the guess [0, 0], so s and t both end in 0, 0; the secret in s is
    [1, 0]. Choose the one in t.
*/
