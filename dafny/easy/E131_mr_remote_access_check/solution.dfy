// E131 | Memory region remote access check | 2-3 min | method, early return, set membership, implication, %, ghost predicate, forall witness, memory region, R_Key, RDMA
// GOAL
//   InfiniBand subset: RC transport, memory regions only (no memory windows). A memory region
//   MR(base, length, rkey, access) is the registered byte range base .. base + length - 1 of the
//   responder's memory. rkey is its R_Key, the number the owner hands to peers and that every
//   remote request must carry. access is its set of flags: LocalWrite lets the owner's own NIC
//   write it; RemoteRead, RemoteWrite and RemoteAtomic let a peer READ, WRITE, or run an atomic
//   (CMP_SWAP, FETCH_ADD). A request (rkey, addr, len, op) touches the bytes addr .. addr+len-1,
//   with len > 0 (zero-length requests are not modeled). Write CheckRemote: ok exactly when
//   RemoteOk holds, that is
//     op is a remote operation (LocalWrite never lets a peer in), the R_Key matches, op's flag
//     is in mr.access, every byte of the request lies in the region (Covers), and an atomic is
//     one aligned 8-byte word: len == 8 and addr a multiple of 8.
//   This is the check the responder makes before it touches memory; a failed check is answered
//   with a "remote access error" NAK. The spec predicates are ghost: compute ok with code.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · CheckRemote
  1. Check in the responder's order and return false at the first rule that fails. First
     one if for the three rules with no arithmetic: op is LocalWrite, the R_Key differs,
     op's flag is not in mr.access (`in` and `!in` work in code on a set).                R1, R2
  2. Bounds: the request is inside exactly when its first byte addr and its last byte
     addr + len - 1 are. A second if compares the two ends with the region's ends, one
     comparison each, and returns false when either end is outside.                      R2
  3. In that out-of-bounds branch, before the return: Covers is a forall over bytes, and
     the verifier refutes it only at a byte you name. Assert that the first byte or the
     last byte is not InRegion.                                                          R3
  4. Last, the atomic rule as one assignment to ok: an implication, which code may use
     like any boolean operator. "addr is a multiple of 8" is a remainder test (E004 R3). R4
  Checkpoints. The stub's empty body: "a postcondition could not be proved on this return
  path", reported at the body's opening brace (the path that runs off the end), plus
  "out-parameter 'ok' ... might be uninitialized". Steps 1, 2 and 4 without the step 3 assert:
  the postcondition error at the out-of-bounds return false. The end test written with <=
  (rejecting a request that ends exactly at the region's end), or the start test written
  addr <= mr.base: "assertion might not hold" on the step 3 assert. Naming addr + len instead
  of the last byte addr + len - 1: the assert holds, and the postcondition fails at the
  out-of-bounds return. ok := RemoteOk(...); in code: rejected before verification, "a call to
  a ghost predicate is allowed only in specification contexts".
*/

// BEGIN SPEC
datatype Access = LocalWrite | RemoteRead | RemoteWrite | RemoteAtomic
datatype MR = MR(base: nat, length: nat, rkey: nat, access: set<Access>)

ghost predicate InRegion(mr: MR, b: nat) {
  mr.base <= b < mr.base + mr.length
}

ghost predicate Covers(mr: MR, addr: nat, len: nat) {
  forall b: nat :: addr <= b < addr + len ==> InRegion(mr, b)
}

ghost predicate RemoteOk(mr: MR, rkey: nat, addr: nat, len: nat, op: Access) {
  && op != LocalWrite
  && rkey == mr.rkey
  && op in mr.access
  && Covers(mr, addr, len)
  && (op == RemoteAtomic ==> len == 8 && addr % 8 == 0)
}

method CheckRemote(mr: MR, rkey: nat, addr: nat, len: nat, op: Access) returns (ok: bool)
  requires 0 < len
  ensures ok <==> RemoteOk(mr, rkey, addr, len, op)
// END SPEC
{
  if op == LocalWrite || rkey != mr.rkey || op !in mr.access { return false; }
  if addr < mr.base || mr.base + mr.length < addr + len {
    // WHY: Covers is a forall over bytes; to refute it, name a byte of the request that is outside.
    assert !InRegion(mr, addr) || !InRegion(mr, addr + len - 1);
    return false;
  }
  ok := op == RemoteAtomic ==> len == 8 && addr % 8 == 0;
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two kinds of rule. Three are direct tests on op, rkey and mr.access (R1). The bounds rule
    talks about every byte, so rejecting a request needs a byte that is outside (R3).
H2. if (any of the three simple rules fails) { return false; }, then an if for the bounds with
    an R3 assert before its return false, then ok := the atomic rule (R2, R4).
H3. if addr < mr.base || mr.base + mr.length < addr + len {
      assert !InRegion(mr, addr) || !InRegion(mr, addr + len - 1);   return false; }
*/
