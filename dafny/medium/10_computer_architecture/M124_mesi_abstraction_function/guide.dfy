/* Guide for M124 (MESI without a ghost history).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see. A step can be one line of a predicate: commenting it out
    removes that clause.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/10_computer_architecture/M124_mesi_abstraction_function/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M124` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a write-through cache system).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, sequences).
*/
module M124Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Idx is a subset type: an int in 0..2. A quantifier `forall k: Idx :: …` ranges over the
  // three indices only, so an index of a length-3 sequence is in range.
  type Idx = k: int | 0 <= k < 3

  // A WRITE-THROUGH cache system: three caches over one memory word. valid[k] says cache k holds a
  // copy, line[k] is that copy. Every write goes to memory at once, so memory always holds the
  // current value: the abstraction of this system is simply mem (W1). The exercise's protocol is
  // write-BACK: a store does not reach memory.
  datatype WT = WT(valid: seq<bool>, line: seq<int>, mem: int)

  ghost predicate Sized(t: WT)
  {
    |t.valid| == 3 && |t.line| == 3
  }

  // A hit returns the copy; a miss fills the line from memory.
  function Read(t: WT, k: Idx): (WT, int)
    requires Sized(t)
  {
    if t.valid[k] then (t, t.line[k])
    else (t.(valid := t.valid[k := true], line := t.line[k := t.mem]), t.mem)
  }

  // A write updates memory and cache k, and invalidates every other cache (a broadcast).
  function Write(t: WT, k: Idx, v: int): WT
    requires Sized(t)
  {
    t.(valid := seq(3, d requires 0 <= d < 3 => d == k), line := t.line[k := v], mem := v)
  }

  function Drop(t: WT, k: Idx): WT
    requires Sized(t)
  {
    t.(valid := t.valid[k := false])
  }

  // ==== Part R ===============================================================================

  // R1 · a clause `forall k: Idx :: P(k)` in an invariant changes the CONTEXT of every lemma that
  // requires the invariant: P(k) is known for each index k. Here: every valid copy equals memory.
  // Without the clause, a hit may return any old copy.
  ghost predicate R1_Inv(t: WT)
  {
    && Sized(t)
    && (forall k: Idx :: t.valid[k] ==> t.line[k] == t.mem)    // ◀ R1
  }

  lemma R1_read(t: WT, k: Idx)
    requires R1_Inv(t)
    ensures Read(t, k).1 == t.mem
  {
    // ? assert t.valid[k] ==> t.line[k] == t.mem;
    // ? assert t.line[k] == t.mem;
  }

  // R2 · the size conjunct FIRST changes the GOAL LIST. Each conjunct of a predicate is checked
  // for well-formedness assuming the conjuncts before it, so the clause that indexes t.valid[k]
  // needs the sizes above it. And a lemma that requires the predicate may apply Read (which
  // requires Sized) only if the predicate gives Sized.
  ghost predicate R2_Inv(t: WT)
  {
    && Sized(t)                                                 // ◀ R2
    && (forall k: Idx :: t.valid[k] ==> t.line[k] == t.mem)
  }

  lemma R2_read(t: WT, k: Idx)
    requires R2_Inv(t)
    ensures Read(t, k).1 == t.mem
  {
  }

  // R3 · a two-binder clause `forall i: Idx, j: Idx :: i != j && P(i) ==> Q(j)` changes the
  // CONTEXT: for every pair of different indices. Here: whoever holds the token is the only
  // holder. That is what makes a SILENT step safe: passing the token from i to j touches only
  // i and j, and no other index can still hold it.
  ghost predicate OneToken(tok: seq<bool>)
  {
    && |tok| == 3
    && (forall i: Idx, j: Idx :: i != j && tok[i] ==> !tok[j])  // ◀ R3
  }

  lemma R3_pass(tok: seq<bool>, i: Idx, j: Idx, k: Idx)
    requires OneToken(tok) && tok[i]
    ensures tok[i := false][j := true][k] <==> k == j
  {
    // ? assert k != i ==> !tok[k];
  }

  // R4 · `seq(n, d requires 0 <= d < n => e)` changes the CONTEXT: the result has length n and
  // element d is e at d, for every d, with no step. The lambda body is checked on its own: it
  // knows nothing about d unless the `requires` says so, so indexing a sequence with d needs it.
  function Refresh(t: WT): WT
    requires Sized(t)
  {
    t.(line := seq(3, d
                   requires 0 <= d < 3                          // ◀ R4
                   => if t.valid[d] then t.line[d] else t.mem))
  }

  lemma R4_broadcast(t: WT, k: Idx, v: int, d: Idx)
    requires Sized(t)
  {
    var u := Write(t, k, v);
    // ? assert |u.valid| == 3;
    // ? assert d != k ==> !u.valid[d];
    // ? assert u.valid[k];
    // ? assert Refresh(t).line[d] == (if t.valid[d] then t.line[d] else t.mem);
  }

  // R5 · an abstraction function computed from the state changes the GOAL of every test that
  // mentions it: the verifier unfolds the body and compares values. Here a counter kept in three
  // shards: the counter's value is not stored anywhere; Total adds the shards. Its `requires`
  // must hold wherever Total is applied, in a lemma's ensures too.
  ghost function Total(c: seq<int>): int
    requires |c| == 3
  {
    c[0] + c[1] + c[2]
  }

  lemma R5_inc(c: seq<int>, k: Idx)
    requires |c| == 3                                           // ◀ R5
    ensures Total(c[k := c[k] + 1]) == Total(c) + 1
  {
    // ? assert Total(c) == c[0] + c[1] + c[2];
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R4 + R5: the write-through system's test suite, in the exercise's style:
  // frozen tests with EMPTY bodies, an abstraction function WAbs and an invariant WInv that make
  // them verify. For write-through, WAbs is just mem. WInv: sizes first (R2), then every valid
  // copy equals memory (R1). Write's broadcast (R4) keeps that clause.
  ghost function WAbs(t: WT): int
  {
    t.mem
  }

  ghost predicate WInv(t: WT)
  {
    && Sized(t)
    && (forall k: Idx :: t.valid[k] ==> t.line[k] == t.mem)    // ◀ W1
  }

  lemma W1_init(v: int)
    ensures WInv(WT([false, false, false], [0, 0, 0], v))
    ensures WAbs(WT([false, false, false], [0, 0, 0], v)) == v
  {
  }

  lemma W1_read(t: WT, k: Idx)
    requires WInv(t)
    ensures WInv(Read(t, k).0)
    ensures Read(t, k).1 == WAbs(t)
    ensures WAbs(Read(t, k).0) == WAbs(t)
  {
  }

  lemma W1_write(t: WT, k: Idx, v: int)
    requires WInv(t)
    ensures WInv(Write(t, k, v))
    ensures WAbs(Write(t, k, v)) == v
  {
    // ? assert WInv(t.(line := t.line[k := v], mem := v));
  }

  lemma W1_drop(t: WT, k: Idx)
    requires WInv(t)
    ensures WInv(Drop(t, k))
    ensures WAbs(Drop(t, k)) == WAbs(t)
  {
  }
}
