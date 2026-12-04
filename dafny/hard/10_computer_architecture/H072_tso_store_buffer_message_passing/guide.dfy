/* Guide for H072 (TSO store buffers and message passing).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/10_computer_architecture/H072_tso_store_buffer_message_passing/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H072` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's: a counter with a queue of
pending increments (Part A's dual: it is consumed from the FRONT, where the exercise's Apply peels
off the BACK), and one writer core with an observer on ONE location (no second address, no
message passing).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and `d.(f := v)`, sequences and
slices, maps), and from this topic: an inductive invariant with frozen obligations and Option
steps run over an event list (M125).
*/
module H072Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  datatype Option<T> = None | Some(value: T)

  // Total(c, q): the counter c after the queued increments q, oldest first. It consumes q from
  // the FRONT: add q[0], then the rest.
  function Total(c: int, q: seq<int>): int
    decreases |q|
  {
    if |q| == 0 then c else Total(c + q[0], q[1..])
  }

  // Sum(q): q[0] + q[1] + …, also from the front.
  function Sum(q: seq<int>): int
    decreases |q|
  {
    if |q| == 0 then 0 else q[0] + Sum(q[1..])
  }

  // A map read with a default: -1 for a key that is not there.
  function Get(m: map<int, int>, k: int): int
  {
    if k in m then m[k] else -1
  }

  // One writer core on ONE memory location. Store number k (k = 1, 2, 3, …) writes the value k:
  // it goes into the FIFO buffer buf (oldest first), and pc counts the stores issued. Flush writes
  // the oldest buffered value to mem. Peek is an observer elsewhere reading mem into r.
  datatype Core = Core(mem: int, buf: seq<int>, pc: nat, r: int)

  datatype Act = Store | Flush | Peek

  const CInit := Core(0, [], 0, 0)

  function CStep(c: Core, a: Act): Option<Core>
  {
    match a
    case Store => Some(c.(buf := c.buf + [c.pc + 1], pc := c.pc + 1))
    case Flush => if |c.buf| == 0 then None else Some(c.(mem := c.buf[0], buf := c.buf[1..]))
    case Peek => Some(c.(r := c.mem))
  }

  function CRun(c: Core, acts: seq<Act>): Option<Core>
    decreases |acts|
  {
    if |acts| == 0 then Some(c)
    else match CStep(c, acts[0])
      case None => None
      case Some(c1) => CRun(c1, acts[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `{:induction false}` plus a recursive call on a smaller sequence changes the CONTEXT.
  // With automatic induction off, the lemma's own ensures at a smaller argument is known only
  // where the body calls it. Call it on the argument the functions recurse on (here q[1..], the
  // front peeled off): the call is the induction hypothesis. Without it the base case still
  // verifies and the `if` branch fails.
  lemma {:induction false} R1_total_sum(c: int, q: seq<int>)
    ensures Total(c, q) == c + Sum(q)
    decreases |q|
  {
    if |q| > 0 {
      // ? assert Total(c, q) == Total(c + q[0], q[1..]);
      R1_total_sum(c + q[0], q[1..]);   // ◀ R1
    }
  }

  // R2 · `assert (q + [x])[1..] == q[1..] + [x];` changes the CONTEXT. Total unfolds on q + [x] to
  // Total(c + (q + [x])[0], (q + [x])[1..]). The first element is known, but the verifier does not
  // see that the tail is q[1..] + [x] until the assert makes it compare the two sequences element
  // by element (extensionality). After it, every fact about one is a fact about the other.
  lemma R2_unfold_append(c: int, q: seq<int>, x: int)
    requires |q| > 0
    ensures Total(c, q + [x]) == Total(c + q[0], q[1..] + [x])
  {
    // ? assert (q + [x])[0] == q[0];
    assert (q + [x])[1..] == q[1..] + [x];   // ◀ R2
  }

  // R3 · `m[k := v]` (map update) changes the CONTEXT: k is a key with value v, and every other
  // key keeps its membership and value. Map equality is proved key by key with no step. A read
  // at a key j that might be k is not known: split on j == k. No `// ◀ R3` step: the lesson is
  // what is known without one, so R3 is probes only.
  method R3_map(m: map<int, int>, k: int, j: int, v: int, u: int)
  {
    // ? assert Get(m[k := v], k) == v;
    // ? assert Get(m[k := v], j) == Get(m, j);
    // ? assert j != k ==> Get(m[k := v], j) == Get(m, j);
    // ? assert m[k := v][k := u] == m[k := u];
    // ? assert j != k ==> m[k := v][j := u] == m[j := u][k := v];
  }

  // R4 · induction along an Option-valued run changes the CONTEXT. In the branch |acts| > 0, the
  // requires CRun(c, acts).Some? unfolds CRun one step, so CStep(c, acts[0]) is known to be Some
  // and its .value may be written. The recursive call on that state and acts[1..] is the
  // induction hypothesis, and it gives the ensures for CRun(c, acts) because that run IS the run
  // from the next state.
  lemma {:induction false} R4_run(c: Core, acts: seq<Act>)
    requires |c.buf| <= c.pc && CRun(c, acts).Some?
    ensures |CRun(c, acts).value.buf| <= CRun(c, acts).value.pc
    decreases |acts|
  {
    if |acts| > 0 {
      // ? assert CStep(c, acts[0]).Some?;
      R4_run(CStep(c, acts[0]).value, acts[1..]);   // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: appending an increment at the BACK of a queue consumed from the FRONT. Induct
  // on q from the front (R1); the recursive call is about q[1..] + [x], so first turn the tail of
  // q + [x] into that (R2).
  lemma {:induction false} W1_snoc(c: int, q: seq<int>, x: int)
    ensures Total(c, q + [x]) == Total(c, q) + x
    decreases |q|
  {
    if |q| > 0 {
      assert (q + [x])[1..] == q[1..] + [x];   // ◀ W1
      W1_snoc(c + q[0], q[1..], x);            // ◀ W1
    }
  }

  // W2 · using a lemma stated on q + [x] for a plain q. W1's ensures mentions Total(c, p + [x]);
  // to learn something about Total(c, q), call W1 at p = q[..|q| - 1] and x = the last element,
  // then tell the verifier that p + [x] is q (an extensionality assert, as in R2).
  lemma W2_last(c: int, q: seq<int>)
    requires |q| > 0
    ensures Total(c, q) == Total(c, q[..|q| - 1]) + q[|q| - 1]
  {
    W1_snoc(c, q[..|q| - 1], q[|q| - 1]);      // ◀ W2
    assert q[..|q| - 1] + [q[|q| - 1]] == q;   // ◀ W2
  }

  // W3 · an invariant for a FIFO buffer in front of memory. Its conjuncts:
  //   the buffer holds the stores issued but not yet flushed, in program order. pc - |buf| stores
  //   have been flushed, so buf[i] is store number pc - |buf| + 1 + i;
  //   memory holds what the last flush wrote (0 before any);
  //   a remembered read: the observer's r was read from mem earlier, and mem never goes down.
  // Each conjunct is needed by an obligation: comment one out and see which.
  ghost predicate CInv(c: Core)
  {
    && (forall i :: 0 <= i < |c.buf| ==> c.buf[i] == c.pc - |c.buf| + 1 + i)   // ◀ W3
    && c.mem == c.pc - |c.buf|                                                // ◀ W3
    && c.r <= c.mem                                                           // ◀ W3
  }

  lemma W3_init()
    ensures CInv(CInit)
  {
  }

  lemma W3_next(c: Core, a: Act)
    requires CInv(c) && CStep(c, a).Some?
    ensures CInv(CStep(c, a).value)
  {
  }

  // After the buffer drains, memory holds the LAST store, and the observer never saw more.
  lemma W3_safe(c: Core)
    requires CInv(c)
    ensures c.r <= c.mem
    ensures c.buf == [] ==> c.mem == c.pc
  {
  }
}
