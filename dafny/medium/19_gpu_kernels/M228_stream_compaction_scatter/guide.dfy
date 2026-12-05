/* Guide for M228 (Scan-based stream compaction scatters without races).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/19_gpu_kernels/M228_stream_compaction_scatter/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M228` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a rain log (no flags, no Filter, no Pos).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, sequences and slices, sets, `forall` in
specs, helper lemmas called from a proof).
*/
module M228Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A rain log: r[d] is the rainfall (in mm) on day d, and day d is wet when r[d] > 0.
  // Wet(r) is the number of wet days. Like most recursive functions on sequences it peels off the
  // LAST day: Wet(r) is defined from Wet(r[..|r| - 1]).
  function Wet(r: seq<int>): nat {
    if |r| == 0 then 0 else Wet(r[..|r| - 1]) + (if r[|r| - 1] > 0 then 1 else 0)
  }

  // Diary(r): the rainfall of each wet day, in order (dry days are left out).
  function Diary(r: seq<int>): seq<int> {
    if |r| == 0 then [] else Diary(r[..|r| - 1]) + (if r[|r| - 1] > 0 then [r[|r| - 1]] else [])
  }

  // Line(r, d) = Wet(r[..d]): the number of wet days before day d.
  function Line(r: seq<int>, d: int): nat
    requires 0 <= d <= |r|
  {
    Wet(r[..d])
  }

  // The race stand-in, as in earlier guides. N = 90 workers. An Op is (who, cell, store): which
  // worker, which cell, a store or a load. Two Ops Clash when different workers touch the same
  // cell and at least one stores; a set of Ops is Clean when no two of them clash.
  const N: int := 90

  datatype Op = Op(who: int, cell: int, store: bool)

  predicate Clash(x: Op, y: Op) { x.who != y.who && x.cell == y.cell && (x.store || y.store) }

  ghost predicate Clean(ops: set<Op>) { forall x, y :: x in ops && y in ops ==> !Clash(x, y) }

  // ==== Part R ===============================================================================

  // R1 · `{:induction false}` with a recursive call `R1(r[..|r| - 1]);` changes the CONTEXT.
  // Dafny normally tries an induction by itself; the attribute turns that off, so nothing about
  // shorter sequences is known. The recursive call is the induction hypothesis: it adds the
  // lemma's `ensures` at the shorter argument. The function then unfolds one level by itself
  // (Wet(r) to Wet(r[..|r| - 1]) plus the last day), and the step case is linear.
  lemma {:induction false} R1_induct(r: seq<int>)
    ensures Wet(r) <= |r|
  {
    if |r| > 0 {
      // ? assert Wet(r[..|r| - 1]) <= |r| - 1;
      R1_induct(r[..|r| - 1]);                    // ◀ R1
    }
  }

  // R2 · `assert s[..n][..d] == s[..d];` (a slice of a slice) changes the CONTEXT. A function
  // applied to s[..n][..d] and to s[..d] gives two different terms to the verifier, even though
  // the two sequences are equal. It knows their lengths and their elements, but it does not
  // compare two sequences unless asked. The assert makes it compare them element by element
  // (extensionality); afterwards the two terms are equal, so Wet of one is Wet of the other.
  lemma R2_slice(r: seq<int>, n: int, d: int)
    requires 0 <= d <= n <= |r|
    ensures Line(r[..n], d) == Line(r, d)
  {
    // ? assert |r[..n][..d]| == d;
    // ? assert forall i :: 0 <= i < d ==> r[..n][..d][i] == r[i];
    assert r[..n][..d] == r[..d];                 // ◀ R2
  }

  // R3 · a call on a nonempty sequence, `Diary(r)` with |r| > 0, changes the CONTEXT:
  // it unfolds one level by itself, to Diary(r[..|r| - 1]) plus the last day if it is wet. An
  // index into a concatenation `A + B` below |A| is an index into A, and index |A| is B[0], with
  // no step. What does not come by itself is anything that needs an induction, such as the
  // length of a Diary. No step: every probe is either known or unknown.
  lemma R3_unfold(r: seq<int>)
    requires |r| > 0 && r[|r| - 1] > 0
  {
    // ? assert Diary(r) == Diary(r[..|r| - 1]) + [r[|r| - 1]];
    // ? assert Diary(r)[|Diary(r[..|r| - 1])|] == r[|r| - 1];
    // ? assert |Diary(r[..|r| - 1])| > 0 ==> Diary(r)[0] == Diary(r[..|r| - 1])[0];
    // ? assert |Diary(r)| == Wet(r);
  }

  // R4 · `forall t, u | t < u ensures A(t) < A(u) { … }` changes the CONTEXT: afterwards
  // `forall t, u :: t < u ==> A(t) < A(u)` is known. For a goal about every PAIR of members of a
  // set, such as Clean, that is enough: the verifier tries both orders of the two members by
  // itself, so the pairs with u < t need no second forall. Here the address Seat is opaque, so
  // that the verifier knows nothing about it except what the forall statement proves (its body
  // reveals it).
  opaque function Seat(t: int): int { 3 * t + 1 }

  lemma R4_ordered(busy: seq<bool>)
    requires |busy| == N
    ensures Clean(set t | 0 <= t < N && busy[t] :: Op(t, Seat(t), true))
  {
    forall t, u | 0 <= t < u < N ensures Seat(t) < Seat(u) { reveal Seat(); }   // ◀ R4
    // ? assert forall t, u :: 0 <= u < t < N ==> Seat(t) != Seat(u);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: Line never decreases. Induction on u, with the hypothesis at u - 1 from the
  // recursive call (R1), and a slice-of-slice step so that Wet(r[..u]) unfolds to
  // Wet(r[..u - 1]) plus day u - 1 (R2, with n = u and d = u - 1).
  lemma {:induction false} W1_line_mono(r: seq<int>, t: int, u: int)
    requires 0 <= t <= u <= |r|
    ensures Line(r, t) <= Line(r, u)
    decreases u
  {
    if t < u {
      assert r[..u][..u - 1] == r[..u - 1];       // ◀ W1
      W1_line_mono(r, t, u - 1);                  // ◀ W1
    }
  }

  // W2 · R4 + W1: day d stamps its record into cell Stamp(r, d) = Line(r, d) + d. Different days
  // get different cells: for t < u, Line(r, t) <= Line(r, u) (W1) and t < u. Lift W1 over the
  // ordered pairs (R4); the verifier handles the other order and the set itself.
  function Stamp(r: seq<int>, d: int): int
    requires 0 <= d <= |r|
  {
    Line(r, d) + d
  }

  lemma W2_stamps_clean(r: seq<int>)
    ensures Clean(set d | 0 <= d < |r| :: Op(d, Stamp(r, d), true))
  {
    forall t, u | 0 <= t < u <= |r| ensures Line(r, t) <= Line(r, u) { W1_line_mono(r, t, u); }   // ◀ W2
  }
}
