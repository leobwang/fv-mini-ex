// M147 | IP fragment reassembly | 15-20 min | method, map update in a loop, datatype update, Option, building a seq in a loop, search loop, first-missing postcondition, RFC 791 fragmentation
// GOAL
//   IPv4 (RFC 791) splits a datagram's payload P (a ghost seq<int> of bytes) into fragments.
//   This is the RFC's subset with byte offsets: a fragment Frag(off, data, mf) carries the bytes
//   data = P[off..off + |data|] (at least one), and its More Fragments flag mf is false exactly
//   for the fragment that ends the payload. FragOf(P, f) says f is such a fragment of P.
//   Channel model: SetNetwork-style, with no state machine here: any fragment of P may arrive at
//   any time, in any order and any number of times, and each arrival is one call of Add.
//   The receiver keeps a reassembly state RS(buf, total): buf maps a payload index to the byte
//   received for it, and total is Some(length of P) once that length is known, None before.
//   Consistent(rs, P) says every buffered byte is P's byte at its index and a known total is |P|.
//   Implement Add, which buffers the bytes of one fragment f, and TryAssemble, which returns
//   Done(P) when every byte below the total is buffered, NoTotal while the total is unknown, and
//   otherwise Hole(at), where at is the first index below the total that is not buffered. Add
//   keeps Consistent, keeps every index already buffered, buffers f's indices, and knows the
//   total afterwards when f is the last fragment or the total was already known. Option is
//   defined here (no standard library).
//
// GUIDE
//   Entries R1–R5, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
datatype Option<T> = None | Some(v: T)

// One fragment: the payload offset of its first byte, its bytes, and the More Fragments flag.
datatype Frag = Frag(off: nat, data: seq<int>, mf: bool)

ghost predicate FragOf(P: seq<int>, f: Frag)
{
  && |f.data| > 0
  && f.off + |f.data| <= |P|
  && f.data == P[f.off..f.off + |f.data|]
  && f.mf == (f.off + |f.data| < |P|)
}

// The reassembly state: buffered bytes by payload index, and the payload length once known.
datatype RS = RS(buf: map<nat, int>, total: Option<nat>)

ghost predicate Consistent(rs: RS, P: seq<int>)
{
  && (forall i :: i in rs.buf ==> i < |P| && rs.buf[i] == P[i])
  && (rs.total.Some? ==> rs.total.v == |P|)
}

// What TryAssemble reports: the whole payload, no total yet, or the first missing index.
datatype Result = Done(payload: seq<int>) | NoTotal | Hole(at: nat)
// END SPEC

/* SKELETON · Add
  1. Start rs' as a copy of rs and change its fields with record updates (R2), so buf keeps
     its key type nat (cheatsheet Traps).                                                    R2
  2. One loop, j from 0 to |f.data|: byte j of the fragment is the payload byte at index
     f.off + j. Write it into rs'.buf there.                                                 R1
  3. The loop assigns rs', so at its head it forgets every fact about rs' it does not restate.
     Invariants, by role:
       every buffered byte is right, and so is a known total (one predicate says both)       R1
       no index buffered before the call is lost                                             R1
       the fragment's indices written so far are buffered                                    R1
       the field the loop never updates still has its old value                              R2
  4. After the loop, the total: only one kind of fragment tells the receiver |P|. Which one,
     and what is |P| in terms of its fields (FragOf)?                                        R2
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty body
  (the stub): five errors "a postcondition could not be proved on this return path", two on
  `ensures Consistent(rs', P)` (related locations: its buf conjunct and its total conjunct)
  and one on each of the other three ensures. Without the first role of step 3: one error, on
  `ensures Consistent(rs', P)`, related location the buf conjunct `forall i :: i in rs.buf ==>
  …`. Without the second, or the third: one error, on the ensures that says the same thing
  about rs'.buf. Without the fourth, or without step 4: one error, on the last ensures
  `(!f.mf || rs.total.Some?) ==> rs'.total.Some?`. Setting the total from every fragment: one
  error, on `ensures Consistent(rs', P)`, related location the total conjunct.
*/

// BEGIN SPEC
method Add(rs: RS, f: Frag, ghost P: seq<int>) returns (rs': RS)
  requires Consistent(rs, P) && FragOf(P, f)
  ensures Consistent(rs', P)
  ensures forall i :: i in rs.buf ==> i in rs'.buf
  ensures forall i :: f.off <= i < f.off + |f.data| ==> i in rs'.buf
  ensures (!f.mf || rs.total.Some?) ==> rs'.total.Some?
// END SPEC
{
  // WHY: updating a copy of rs keeps buf a map<nat, int>; `var buf := rs.buf;` followed by
  // `buf := buf[f.off + j := …]` makes Dafny infer map<int, int> for buf.
  rs' := rs;
  for j := 0 to |f.data|
    invariant Consistent(rs', P)
    invariant forall i :: i in rs.buf ==> i in rs'.buf
    invariant forall i :: f.off <= i < f.off + j ==> i in rs'.buf
    // WHY: the loop assigns rs', so without this it forgets rs'.total too.
    invariant rs'.total == rs.total
  {
    rs' := rs'.(buf := rs'.buf[f.off + j := f.data[j]]);
  }
  // WHY: only the last fragment (MF clear) ends the payload, so only it gives |P|.
  if !f.mf {
    rs' := rs'.(total := Some(f.off + |f.data|));
  }
}

/* SKELETON · TryAssemble
  1. No total yet: the answer is NoTotal. After that test, the total may be read.            R5
  2. One loop, i from 0 to the total: if index i is not buffered, return Hole(i) at once;
     otherwise append the buffered byte to a sequence out that starts empty.             R3, R4
  3. Two invariants, by role:
       out is the part of the payload read so far                                            R3
       every index below the cursor is buffered                                              R4
  4. After the loop, return Done(out). The first invariant at the loop's end, and what
     Consistent says about the total, make out all of P.                                     R3
  Checkpoints (try each on a copy of this file with `tools/check-file <copy>`). The empty body
  (the stub): five errors "a postcondition could not be proved on this return path", on the
  Done ensures, the NoTotal ensures, and the three conjuncts of the first Hole ensures (Dafny
  reports at most five errors per method, so the second Hole ensures is not listed). Without
  the first invariant: one error, at `return Done(out);`, related location `ensures r.Done? ==>
  r.payload == P`. Without the second: one error, at the early return, related location the
  second Hole ensures (the `forall`). Appending without the early return: one error, "element
  might not be in domain", at the lookup of byte i in rs.buf.
*/

// BEGIN SPEC
method TryAssemble(rs: RS, ghost P: seq<int>) returns (r: Result)
  requires Consistent(rs, P)
  ensures r.Done? ==> r.payload == P
  ensures r.NoTotal? ==> rs.total.None?
  ensures r.Hole? ==> rs.total.Some? && r.at < rs.total.v && r.at !in rs.buf
  ensures r.Hole? ==> forall i :: 0 <= i < r.at ==> i in rs.buf
// END SPEC
{
  if rs.total.None? { return NoTotal; }
  var out := [];
  for i := 0 to rs.total.v
    invariant out == P[..i]
    // WHY: the Hole postcondition asks for the FIRST missing index, so the loop must remember
    // that every index it passed was buffered.
    invariant forall k :: 0 <= k < i ==> k in rs.buf
  {
    if i !in rs.buf { return Hole(i); }
    out := out + [rs.buf[i]];
  }
  return Done(out);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Add: rs' := rs, then a for loop that updates rs'.buf one byte at a time (R1, W1); the loop
    forgets rs', so restate all four facts. Only the fragment with mf false knows |P|: it ends
    at f.off + |f.data|. TryAssemble: test rs.total first (R5), then one loop like W2: stop at
    the first index not in rs.buf (R4), otherwise append (R3).
H2. Add's invariants: Consistent(rs', P); the old keys of rs.buf are in rs'.buf; every index
    from f.off up to f.off + j is in rs'.buf; rs'.total == rs.total. After the loop, set
    rs'.total only when !f.mf. TryAssemble's invariants: out is P up to i; every k < i is in
    rs.buf.
H3. Add, loop body: rs' := rs'.(buf := rs'.buf[f.off + j := f.data[j]]);
    after it:       if !f.mf { rs' := rs'.(total := Some(f.off + |f.data|)); }
    TryAssemble:    invariant out == P[..i]   invariant forall k :: 0 <= k < i ==> k in rs.buf
                    body: if i !in rs.buf { return Hole(i); } out := out + [rs.buf[i]];
*/
