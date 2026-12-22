// M204 | ASID-tagged TLB | 15-20 min | array of datatypes, modifies and old, per-entry frame invariant, loop with break, ghost parameter, memory hierarchy
// GOAL
//   A TLB (translation lookaside buffer) is the small cache in which a CPU keeps recent address
//   translations. Each process has an address space, named by an ASID (address-space identifier),
//   and a page table that maps its virtual page numbers (VPNs) to physical frame numbers (PFNs).
//   Here all page tables together are the ghost map pt: PageTables, ASID to (VPN to PFN), and
//   Maps(pt, asid, vpn, pfn) says pt translates page vpn of address space asid to frame pfn. The
//   TLB is an array of SIZE = 8 entries Entry(valid, asid, vpn, pfn). An entry is TAGGED with its
//   ASID, so the entries of several processes live side by side: a context switch only changes
//   which ASID the CPU looks up with, and needs no TLB change at all. Hit(e, asid, vpn) says the
//   valid entry e answers a lookup of (asid, vpn). Valid(tlb, pt): every valid entry agrees with
//   pt, and no two valid entries answer the same (asid, vpn) (real hardware raises a "multiple
//   hit" fault on that). pt is a ghost parameter (E047): specs and proofs may use it, compiled
//   code may not, since the hardware never sees the page tables during a lookup. Write four
//   methods.
//   1. Lookup: a hit returns the right frame; a miss means no entry answers (asid, vpn).
//   2. Fill: put the translation pt gives for (asid, vpn) in the TLB and return its slot j.
//      The caller need not have just missed: on MIPS, whose TLB the OS fills in software, the OS
//      may also load a translation the TLB already holds. So Fill probes first (MIPS TLBP): if
//      an entry already answers (asid, vpn), it rewrites that slot (TLBWI); otherwise it writes
//      the slot victim chosen by the replacement policy (TLBWR). Nothing else changes.
//   3. InvalidatePage, after the OS unmapped or remapped one page: pt' is the new page table,
//      SameExcept(pt, pt', asid, vpn) (it differs from pt only at that page). Invalidate exactly
//      the entries that answer (asid, vpn); every other entry stays as it was.
//   4. RecycleAsid, before an ASID is reused for a new process (whose page table starts empty):
//      invalidate exactly the valid entries of that ASID, and nothing else.
//   Model: ARMv8-A ASIDs (x86 calls them PCIDs; MIPS TLB entries are ASID-tagged too, and Fill
//   is MIPS's software fill) and one level of TLB, with only two invalidations: by page (ARM
//   TLBI VAE1, x86 INVLPG) and by ASID (ARM TLBI ASIDE1, x86 INVPCID single-context). No global
//   pages, page sizes or permission bits. No timing, single core (TLB shootdown, invalidating
//   the TLBs of several cores at once, is a hard problem).
//
// GUIDE
//   Entries R1–R4, W1–W2: one per construct, each an experiment (toggle its step, see the error
//   it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each method below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const SIZE: int := 8

// ASID -> (VPN -> PFN): one page table per address space.
type PageTables = map<int, map<int, int>>

datatype Entry = Entry(valid: bool, asid: int, vpn: int, pfn: int)

ghost predicate Maps(pt: PageTables, asid: int, vpn: int, pfn: int)
{
  asid in pt && vpn in pt[asid] && pt[asid][vpn] == pfn
}

// The entry e answers a lookup of page vpn in address space asid.
predicate Hit(e: Entry, asid: int, vpn: int)
{
  e.valid && e.asid == asid && e.vpn == vpn
}

// SIZE entries; every valid entry agrees with pt; no two valid entries answer the same pair.
ghost predicate Valid(tlb: array<Entry>, pt: PageTables)
  reads tlb
{
  && tlb.Length == SIZE
  && (forall i :: 0 <= i < tlb.Length && tlb[i].valid ==> Maps(pt, tlb[i].asid, tlb[i].vpn, tlb[i].pfn))
  && (forall i, j :: 0 <= i < tlb.Length && 0 <= j < tlb.Length && i != j && tlb[i].valid ==>
        !Hit(tlb[j], tlb[i].asid, tlb[i].vpn))
}

// pt' translates every page other than (asid, vpn) exactly as pt does.
ghost predicate SameExcept(pt: PageTables, pt': PageTables, asid: int, vpn: int)
{
  forall a, v, p :: a != asid || v != vpn ==> (Maps(pt, a, v, p) <==> Maps(pt', a, v, p))
}
// END SPEC

/* SKELETON · Lookup
  1. One loop over the entries: for i := 0 to tlb.Length.                                    R1
  2. One invariant: none of the entries scanned so far answers (asid, vpn).                  R1
     (The miss postcondition with the bound tlb.Length replaced by i.)
  3. In the body: if entry i answers, return a hit with its pfn. That the frame is right
     comes from Valid's agreement line with no step.                                         R1
  4. After the loop: return a miss (any pfn).                                                R1
  Checkpoints. Without the invariant: one error, "a postcondition could not be proved on this
  return path", at the miss return (related location: the !hit ==> … postcondition).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Lookup(tlb: array<Entry>, ghost pt: PageTables, asid: int, vpn: int) returns (hit: bool, pfn: int)
  requires Valid(tlb, pt)
  ensures hit ==> Maps(pt, asid, vpn, pfn)
  ensures !hit ==> forall i :: 0 <= i < tlb.Length ==> !Hit(tlb[i], asid, vpn)
// END SPEC
{
  for i := 0 to tlb.Length
    invariant forall k :: 0 <= k < i ==> !Hit(tlb[k], asid, vpn)
  {
    if Hit(tlb[i], asid, vpn) {
      return true, tlb[i].pfn;
    }
  }
  return false, 0;
}

/* SKELETON · Fill
  1. Start with j := victim, then Lookup's scan (same loop, same invariant). The scan is
     needed because Fill has no miss precondition: an entry may already answer.          R1, R2
  2. In the body: when entry i answers, remember it (j := i) and leave the loop with
     break (E060). The invariant is not checked at a break, so it may stay "none so far".    R2
  3. After the loop, ONE write: tlb[j] := the new valid entry. Every other entry is
     unchanged with no step, since the only write is after the loop.                     R3, W1
  4. Nothing else: Valid's no-two-hits line follows from the invariant (no entry answers,
     so the victim slot is safe) or from the old Valid (the entry at j was the only one).    W1
  Checkpoints. Writing at victim without the scan (a multiple hit when another entry already
  answers): one error, "a postcondition could not be proved on this return path" at Valid(tlb,
  pt) (related location: the no-two-hits line of Valid). Without the invariant: the same error.
  Without the break (j := i only): three errors, the same postcondition error at
  j == victim || Hit(old(tlb[j]), asid, vpn), "this invariant could not be proved to be
  maintained by the loop" on your invariant, and "index out of range" at the write tlb[j].
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method Fill(tlb: array<Entry>, ghost pt: PageTables, asid: int, vpn: int, pfn: int, victim: int) returns (j: int)
  requires Valid(tlb, pt) && Maps(pt, asid, vpn, pfn)
  requires 0 <= victim < tlb.Length
  modifies tlb
  ensures Valid(tlb, pt)
  ensures 0 <= j < tlb.Length && tlb[j] == Entry(true, asid, vpn, pfn)
  ensures j == victim || Hit(old(tlb[j]), asid, vpn)
  ensures forall k :: 0 <= k < tlb.Length && k != j ==> tlb[k] == old(tlb[k])
// END SPEC
{
  j := victim;
  for i := 0 to tlb.Length
    invariant forall k :: 0 <= k < i ==> !Hit(tlb[k], asid, vpn)
  {
    if Hit(tlb[i], asid, vpn) {
      j := i;
      break;  // WHY: the invariant is not checked at a break, so it stays "no entry so far answers"
    }
  }
  tlb[j] := Entry(true, asid, vpn, pfn);
}

/* SKELETON · InvalidatePage
  1. One loop over the entries: for i := 0 to tlb.Length.                                    R4
  2. In the body: if entry i answers (asid, vpn), write it back with valid := false (a
     datatype update of the cell, E031). Leave every other entry alone.                      R3
  3. Two invariants, both about old(tlb[k]) (E011), the entry before the method started.
     The first: the entries already visited are as the frame postcondition says
     (forall k :: 0 <= k < i ==> …, the postcondition with i for tlb.Length).
     The second is the one every loop that writes an array in place needs. Write the first
     alone and read the error: it is "not maintained". What must the body know about
     tlb[i] to compare it with old(tlb[i])?                                                  R4
  4. Nothing else: Valid(tlb, pt') follows from the old Valid, the invariants at
     i = tlb.Length and SameExcept, with no step.                                            W2
  Checkpoints. Without the "untouched" invariant: one error, "this invariant could not be
  proved to be maintained by the loop", on the "already visited" invariant. Without the "already
  visited" invariant: three errors, "a postcondition could not be proved on this return path":
  two at Valid(tlb, pt') (related locations: the agreement line and the no-two-hits line of
  Valid) and one at the frame postcondition. A full flush (invalidate every entry, with the
  invariant "every visited entry is invalid"): one error, the same message, at the frame
  postcondition. tlb[k] instead of old(tlb[k]) in the test of the "already visited" invariant:
  that invariant is "not maintained" (an invalidated entry no longer answers).
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method InvalidatePage(tlb: array<Entry>, ghost pt: PageTables, ghost pt': PageTables, asid: int, vpn: int)
  requires Valid(tlb, pt) && SameExcept(pt, pt', asid, vpn)
  modifies tlb
  ensures Valid(tlb, pt')
  ensures forall i :: 0 <= i < tlb.Length ==>
    if Hit(old(tlb[i]), asid, vpn) then !tlb[i].valid else tlb[i] == old(tlb[i])
// END SPEC
{
  for i := 0 to tlb.Length
    invariant forall k :: 0 <= k < i ==>
      if Hit(old(tlb[k]), asid, vpn) then !tlb[k].valid else tlb[k] == old(tlb[k])
    invariant forall k :: i <= k < tlb.Length ==> tlb[k] == old(tlb[k])  // WHY: the loop writes tlb, so unvisited cells are forgotten without it
  {
    if Hit(tlb[i], asid, vpn) {
      tlb[i] := tlb[i].(valid := false);
    }
  }
}

/* SKELETON · RecycleAsid
  1. InvalidatePage's loop and its two invariants, with "entry i is valid and has this
     asid" in place of "entry i answers (asid, vpn)".                                    R3, R4
  2. Nothing else: Valid(tlb, pt[asid := map[]]) needs no step.                              W2
  Checkpoints. Without the "untouched" invariant: one error, "this invariant could not be
  proved to be maintained by the loop", on the "already visited" invariant, as in
  InvalidatePage.
  Try a checkpoint on a copy: tools/check-file <copy>.
*/

// BEGIN SPEC
method RecycleAsid(tlb: array<Entry>, ghost pt: PageTables, asid: int)
  requires Valid(tlb, pt)
  modifies tlb
  ensures Valid(tlb, pt[asid := map[]])
  ensures forall i :: 0 <= i < tlb.Length ==>
    if old(tlb[i]).valid && old(tlb[i]).asid == asid then !tlb[i].valid else tlb[i] == old(tlb[i])
// END SPEC
{
  for i := 0 to tlb.Length
    invariant forall k :: 0 <= k < i ==>
      if old(tlb[k]).valid && old(tlb[k]).asid == asid then !tlb[k].valid else tlb[k] == old(tlb[k])
    invariant forall k :: i <= k < tlb.Length ==> tlb[k] == old(tlb[k])
  {
    if tlb[i].valid && tlb[i].asid == asid {
      tlb[i] := tlb[i].(valid := false);
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Lookup and Fill are scans (R1); Fill leaves its scan with break at the first entry that
    answers (R2, W1). InvalidatePage and RecycleAsid rewrite the array in place, so their loops
    need two invariants about old(tlb[k]): visited entries and untouched ones (R3, R4, W2).
H2. In Fill the victim slot is safe only when no entry answers (asid, vpn): otherwise there
    would be two valid entries for one pair, which Valid forbids. The postconditions of
    InvalidatePage and RecycleAsid are their "already visited" invariants at i = tlb.Length.
H3. Lookup and Fill:  invariant forall k :: 0 <= k < i ==> !Hit(tlb[k], asid, vpn)
    Fill's body:      if Hit(tlb[i], asid, vpn) { j := i; break; }   then after the loop
                      tlb[j] := Entry(true, asid, vpn, pfn);
    InvalidatePage:   invariant forall k :: 0 <= k < i ==>
                        if Hit(old(tlb[k]), asid, vpn) then !tlb[k].valid else tlb[k] == old(tlb[k])
                      invariant forall k :: i <= k < tlb.Length ==> tlb[k] == old(tlb[k])
*/
