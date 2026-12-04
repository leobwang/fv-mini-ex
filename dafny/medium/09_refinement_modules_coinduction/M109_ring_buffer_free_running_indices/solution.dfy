// M109 | Descriptor ring with free-running indices | 12-18 min | const refinement, data invariant, total abstraction function, seq comprehension, modular indexing
// GOAL
//   A descriptor ring, as in a NIC or a virtio queue: a driver posts values (descriptors) into a
//   ring of Cap slots, and the device takes them out in the order they were posted.
//   BoundedQueueSpec is the interface. Abs(q) is the queue a ring q stands for (the values posted
//   and not yet taken, oldest first), Inv(q) is the ring's invariant, Enq(q, x) posts x, Front(q)
//   reads the oldest value, Deq(q) takes it, Size(q) counts the queue, and Init() is the empty
//   ring. Ring4 refines it with Cap = 4 and Ring(slots, prod, cons): prod counts every value ever
//   posted and cons every value ever taken. Both only grow and are never reduced modulo Cap
//   ("free-running"). Real rings (virtio, Linux kfifo) keep them in 16- or 32-bit words that wrap
//   at 2^16 or 2^32, which is harmless because Cap divides that power of two; this model ignores
//   that wrap by using nat. The value posted as number n (counting from 0) sits in slot n % Cap,
//   so the queue is in the slots cons % Cap, (cons + 1) % Cap, ..., (prod - 1) % Cap. Write Inv,
//   Abs and the bodies of Init, Size, Enq, Front and Deq: Dafny checks BoundedQueueSpec's ensures
//   against them, and the frozen lemmas of Nic (the device's view, which reads the fields) must
//   verify with their empty bodies. A refining function cannot add a requires, so Abs must be
//   defined on every Ring, not only on those that satisfy Inv.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each declaration with a hole below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
abstract module BoundedQueueSpec {
  const Cap: nat

  type C

  ghost predicate Inv(q: C)

  ghost function Abs(q: C): seq<int>

  function Init(): C
    ensures Inv(Init()) && Abs(Init()) == []

  function Size(q: C): nat
    requires Inv(q)
    ensures Size(q) == |Abs(q)|

  function Enq(q: C, x: int): C
    requires Inv(q) && |Abs(q)| < Cap
    ensures Inv(Enq(q, x)) && Abs(Enq(q, x)) == Abs(q) + [x]

  function Front(q: C): int
    requires Inv(q) && |Abs(q)| > 0
    ensures Front(q) == Abs(q)[0]

  function Deq(q: C): C
    requires Inv(q) && |Abs(q)| > 0
    ensures Inv(Deq(q)) && Abs(Deq(q)) == Abs(q)[1..]

  lemma FirstInFirstOut(x: int, y: int)
    requires Cap >= 2
    ensures Front(Enq(Enq(Init(), x), y)) == x
    ensures Front(Deq(Enq(Enq(Init(), x), y))) == y
  {}
}

module Ring4 refines BoundedQueueSpec {
  const Cap: nat := 4

  datatype Ring = Ring(slots: seq<int>, prod: nat, cons: nat)

  type C = Ring
// END SPEC

/* SKELETON · Inv
  Inv(q) is what every ring built from Init by Enq and Deq satisfies. Write it one conjunct per
  line (R2), each for a body or a Nic lemma that needs it. Cap is 4 here (R1).
  1. The slots: exactly Cap of them, so every slot index n % Cap is in range.                 R1, R2
  2. The device never takes more than was posted: cons <= prod. Then prod - cons, the number
     of values in the ring, is a nat, and a seq of that length is allowed.                    R2, R4
  3. The driver is never more than Cap ahead: prod <= cons + Cap, or it would overwrite a slot
     the device has not read. Nic.RingIsFourSlots checks all three.                           R2
  Checkpoints, each conjunct left out of a finished file. The slot count: 8 errors, "index out
  of range" at the slot reads and writes (in Abs, Enq, Front and twice in the ensures of
  Nic.SlotIsCounterModCap), and "a postcondition could not be proved on this return path" at
  Enq's body (related location: its ensures), at Nic.RingIsFourSlots (at |q.slots| == R.Cap)
  and at Nic.SlotIsCounterModCap. cons <= prod: 6 errors, among them "sequence size might be
  negative" in Abs and "value does not satisfy the subset constraints of 'nat'" in Size.
  prod <= cons + Cap: 1 error, the postcondition of Nic.RingIsFourSlots (at
  q.cons <= q.prod <= q.cons + R.Cap). The interface alone does not need this one: Enq's
  requires already says the ring is not full.
*/

// BEGIN SPEC
  ghost predicate Inv(q: C)
// END SPEC
  {
    && |q.slots| == Cap
    && q.cons <= q.prod
    && q.prod <= q.cons + Cap
  }

/* SKELETON · Abs
  Abs(q) is the queue the ring stands for: the values posted and not yet taken, oldest first.
  1. Abs has no requires in BoundedQueueSpec, and a refining function cannot add one. So guard
     the definition with Inv and return [] on any other Ring.                                 R3
  2. The queue has prod - cons values. Value i (0 is the oldest) was posted as number cons + i,
     so it sits in slot (cons + i) % Cap. Build the queue with seq(n, i => …). The % keeps the
     index in range for every i, so this lambda needs no requires. W1 is the same design on a
     recorder with one counter.                                                       R4, R5, W1
  Checkpoints. Without the guard: 2 errors in Abs, "sequence size might be negative" and "index
  out of range". With `requires Inv(q)` instead: rejected before verification, "a refining
  function is not allowed to add preconditions". Slot cons + i without % Cap: 3 errors, "index
  out of range" in Abs and "a postcondition could not be proved on this return path" at Enq's
  and Front's bodies. Value i read from slot (prod + i) % Cap: 3 such postcondition errors, at
  Enq, Front and Deq.
*/

// BEGIN SPEC
  ghost function Abs(q: C): seq<int>
// END SPEC
  {
    if !Inv(q) then [] else
    seq(q.prod - q.cons, i => q.slots[(q.cons + i) % Cap])
  }

/* SKELETON · Init
  1. Cap slots (any values), and both counters at 0, where Nic.CountersRunFree expects the
     device to start.                                                                         R2
  Checkpoints. The stub: 1 error, "a postcondition could not be proved on this return path" at
  Init's body, related locations Inv(Init()) and the slot-count line of Inv. Counters that
  start at 2: 1 error, in Nic.CountersRunFree (at R.Init().prod == 0 && R.Init().cons == 0).
*/

// BEGIN SPEC
  function Init(): C
// END SPEC
  {
    Ring([0, 0, 0, 0], 0, 0)
  }

/* SKELETON · Size
  1. The ring holds prod - cons values. The counters are never wrapped, so a full ring
     (prod - cons == Cap) and an empty one (prod == cons) look different; Inv makes it a nat.  R2
  Checkpoint. (q.prod - q.cons) % Cap, as with wrapped indices: 1 error, "a postcondition could
  not be proved on this return path" at Size's body (related location Size(q) == |Abs(q)|): a
  full ring would report 0.
*/

// BEGIN SPEC
  function Size(q: C): nat
// END SPEC
  {
    q.prod - q.cons
  }

/* SKELETON · Enq
  1. Write x into slot prod % Cap (a sequence update s[k := v]) and add 1 to prod; cons stays.
     Enq's requires says the ring is not full, so that slot holds no value still queued.      R5
  Checkpoints. Slot prod instead of prod % Cap: 2 errors, "index out of range" at Enq's body and
  the postcondition of Nic.SlotIsCounterModCap (at R.Enq(q, x).slots[q.prod % R.Cap] == x).
  Wrapping the counter, (q.prod + 1) % Cap: 2 postcondition errors at Enq's body, one per side
  of the && in its ensures (the first with the related location the cons <= prod line of Inv).
  Appending x (q.slots + [x]): 1 postcondition error, related location the slot-count line.
*/

// BEGIN SPEC
  function Enq(q: C, x: int): C
// END SPEC
  {
    Ring(q.slots[q.prod % Cap := x], q.prod + 1, q.cons)
  }

/* SKELETON · Front
  1. The oldest value was posted as number cons: read slot cons % Cap.                        R5
  Checkpoints. q.slots[q.cons]: 1 error, "index out of range". The newest value instead,
  q.slots[(q.prod - 1) % Cap]: 1 error, "a postcondition could not be proved on this return
  path" (related location Front(q) == Abs(q)[0]).
*/

// BEGIN SPEC
  function Front(q: C): int
// END SPEC
  {
    q.slots[q.cons % Cap]
  }

/* SKELETON · Deq
  1. Add 1 to cons with a datatype update q.(cons := …); prod and the slots stay. The slot is
     free for the driver again once cons has moved past it.                                   R2
  Checkpoint. Wrapping the counter, (q.cons + 1) % Cap: 2 errors at Deq's body, one per side of
  the && in its ensures (the first with the related location the prod <= cons + Cap line).
*/

// BEGIN SPEC
  function Deq(q: C): C
// END SPEC
  {
    q.(cons := q.cons + 1)
  }

// BEGIN SPEC
}

module Nic {
  import R = Ring4

  lemma RingIsFourSlots(q: R.C)
    requires R.Inv(q)
    ensures |q.slots| == R.Cap
    ensures q.cons <= q.prod <= q.cons + R.Cap
  {}

  lemma CountersRunFree(q: R.C, x: int)
    requires R.Inv(q)
    ensures R.Init().prod == 0 && R.Init().cons == 0
    ensures R.Size(q) < R.Cap ==> R.Enq(q, x).prod == q.prod + 1 && R.Enq(q, x).cons == q.cons
    ensures R.Size(q) > 0 ==> R.Deq(q).prod == q.prod && R.Deq(q).cons == q.cons + 1
  {}

  lemma SlotIsCounterModCap(q: R.C, x: int)
    requires R.Inv(q)
    ensures R.Size(q) < R.Cap ==> R.Enq(q, x).slots[q.prod % R.Cap] == x
    ensures R.Size(q) > 0 ==> R.Front(q) == q.slots[q.cons % R.Cap]
  {}
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Inv first: one conjunct per line, each for a fact some body, Abs or Nic needs (R2);
    Nic.RingIsFourSlots says which facts. Then Abs, guarded by Inv as CellStack's Abs is (R3),
    because Abs cannot take a requires. After that the five bodies are one line each.
H2. The queue holds prod - cons values, oldest first, and the value posted as number n sits in
    slot n % Cap. Abs is a seq(n, i => …) over them (R4, R5): W1's Abs with the oldest counter
    cons where W1 has r.w - Held(r.w).
H3. Inv:  && |q.slots| == Cap  && q.cons <= q.prod  && q.prod <= q.cons + Cap
    Abs:  if !Inv(q) then [] else seq(q.prod - q.cons, i => q.slots[(q.cons + i) % Cap])
    Enq:  Ring(q.slots[q.prod % Cap := x], q.prod + 1, q.cons)
*/
