/* Guide for M123 (MSI coherence: single writer, many readers).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/10_computer_architecture/M123_msi_coherence_three_caches/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M123` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (two
write-through caches, and a bank of lamps).
Part W: entries combined, on the same write-through caches: an inductive invariant proved for
every step.
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes, datatype update `d.(f := v)`,
`match`, sequences, `forall`).
*/
module M123Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Two WRITE-THROUGH caches (Slot = 0, 1) in front of one memory word. A slot's tag is Valid
  // (it holds a copy) or Gone (no copy). A write goes through to memory at once, so memory is
  // never stale, and the other slot's copy is dropped. `last` is a ghost field: the value of the
  // most recent write, seen only by the proof. Rd returns (new state, value read): a hit reads
  // the copy, a miss fetches memory into the slot. (The exercise's caches are write-BACK: a
  // store does not reach memory until the copy is written back.)
  const K := 2
  type Slot = c: int | 0 <= c < K

  datatype Tag = Valid | Gone

  datatype WT = WT(tag: seq<Tag>, copy: seq<int>, mem: int, ghost last: int)

  ghost predicate WFw(w: WT)
  {
    |w.tag| == K && |w.copy| == K
  }

  ghost function Rd(w: WT, c: Slot): (WT, int)
    requires WFw(w)
  {
    if w.tag[c] == Valid then (w, w.copy[c])
    else (w.(tag := w.tag[c := Valid], copy := w.copy[c := w.mem]), w.mem)
  }

  ghost function Wr(w: WT, c: Slot, v: int): WT
    requires WFw(w)
  {
    w.(tag := [Gone, Gone][c := Valid], copy := w.copy[c := v], mem := v, last := v)
  }

  ghost function Drop(w: WT, c: Slot): WT
    requires WFw(w)
  {
    w.(tag := w.tag[c := Gone])
  }

  // ==== Part R ===============================================================================

  // R1 · `requires WFw(w)` on a predicate changes the CONTEXT of its body: there the verifier
  // knows both sequences have K entries, so w.tag[c] and w.copy[c] are in range for every
  // c: Slot. Without it, every index in the body is an error. In return, every use R1_Agree(w)
  // must prove WFw(w) first, which is why the lemmas below require it.
  ghost predicate R1_Agree(w: WT)
    requires WFw(w)                      // ◀ R1
  {
    forall c: Slot :: w.tag[c] == Valid ==> w.copy[c] == w.mem
  }

  // R2 · a conjunct that mentions the ghost field changes the CONTEXT of every lemma that
  // assumes the invariant. "Copies agree with memory" (R1_Agree) pins what a read returns, but
  // to memory's value: a property of the hardware alone never says the read returns the last
  // write. The conjunct linking memory to `last` does; without it R2_Value fails.
  ghost predicate R2_Inv(w: WT)
    requires WFw(w)
  {
    && R1_Agree(w)
    && w.mem == w.last                   // ◀ R2
  }

  lemma R2_Value(w: WT, c: Slot)
    requires WFw(w) && R2_Inv(w)
    ensures Rd(w, c).1 == w.last
  {
    // ? assert Rd(w, c).1 == w.mem;
  }

  // R3 · Inv && step ==> Inv after the step changes the GOAL LIST: one goal per conjunct of the
  // invariant in the new state, and the error's related location names the conjunct that broke.
  // A conjunct can break because ANOTHER one is missing: "every copy holds last" is true in every
  // reachable state, but a miss copies memory into the slot, so it is preserved only when memory
  // holds last too. Comment out the step: the error points at the copies line, not at the line
  // that is missing.
  ghost predicate R3_Inv(w: WT)
    requires WFw(w)
  {
    && (forall c: Slot :: w.tag[c] == Valid ==> w.copy[c] == w.last)
    && w.mem == w.last                   // ◀ R3
  }

  lemma R3_RdKeeps(w: WT, c: Slot)
    requires WFw(w) && R3_Inv(w)
    ensures R3_Inv(Rd(w, c).0)
  {
    // ? assert Rd(w, c).0.copy[c] == w.mem;
  }

  // R4 · `assert P(t);` before a goal whose LEFT side is a forall changes the CONTEXT. A goal
  // (forall i :: Q(i)) ==> R is proved either from R or by showing the forall false, and that
  // needs one i where Q fails. The verifier never invents that i: it tries only terms already in
  // the proof. Here lamp k has just been switched on, so "every lamp is off" is false, but the
  // term on[k := true][k] appears nowhere until you assert it.
  type Idx = i: int | 0 <= i < 3

  ghost predicate Dark(on: seq<bool>, meter: int)
    requires |on| == 3
  {
    (forall i: Idx :: !on[i]) ==> meter == 0
  }

  lemma R4_SwitchOn(on: seq<bool>, k: Idx, meter: int)
    requires |on| == 3
    ensures Dark(on[k := true], meter)
  {
    // ? assert exists i: Idx :: on[k := true][i];
    assert on[k := true][k];             // ◀ R4
  }

  // ==== Part W ===============================================================================

  // W1 · R1–R3 + a case split on the step: R3_Inv holds after EVERY step of the write-through
  // machine. WNext is a match over the operation; the lemma's match gives one goal per
  // operation, a place to put a line for that case only. Here no case needs one, because no
  // conjunct of R3_Inv has a forall on its left (R4). The probes show what each case knows.
  datatype WOp = RdOp(c: Slot) | WrOp(c: Slot, v: int) | DropOp(c: Slot)

  ghost function WNext(w: WT, op: WOp): WT
    requires WFw(w)
  {
    match op
    case RdOp(c) => Rd(w, c).0
    case WrOp(c, v) => Wr(w, c, v)
    case DropOp(c) => Drop(w, c)
  }

  lemma W1_Step(w: WT, op: WOp)
    requires WFw(w) && R3_Inv(w)
    ensures R3_Inv(WNext(w, op))
  {
    match op
    case RdOp(c) =>
      // ? assert Rd(w, c).1 == w.last;
    case WrOp(c, v) =>
      // ? assert WNext(w, op).mem == w.last;
      // ? assert WNext(w, op).last == v;
    case DropOp(c) =>
  }
}
