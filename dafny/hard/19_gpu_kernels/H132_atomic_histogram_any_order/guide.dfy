/* Guide for H132 (atomicAdd histogram equals the sequential histogram in any order).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/19_gpu_kernels/H132_atomic_histogram_any_order/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H132` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a raffle tally (no histogram, no thread order, no bins).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, recursive functions, sequences and
slices, sets and set comprehensions, calling a lemma from a proof).
*/
module H132Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A raffle. d is the sequence of ticket numbers pulled from the drum, in order, and a ticket u
  // wins when its number is even: Win(u). The doorman's hand counter Clicks(c, d) starts at c and
  // clicks once per winning ticket, taking d from the FRONT (c is a running value passed along,
  // an accumulator). The announcer's Tally(d) counts the winners, peeling the LAST ticket.
  // NoRepeats(d): no ticket number is pulled twice.
  predicate Win(u: int) { u % 2 == 0 }

  function Clicks(c: int, d: seq<int>): int
    decreases |d|
  {
    if |d| == 0 then c else Clicks(if Win(d[0]) then c + 1 else c, d[1..])
  }

  function Tally(d: seq<int>): int {
    if |d| == 0 then 0 else Tally(d[..|d| - 1]) + (if Win(d[|d| - 1]) then 1 else 0)
  }

  predicate NoRepeats(d: seq<int>) { forall i, j :: 0 <= i < j < |d| ==> d[i] != d[j] }

  // ==== Part R ===============================================================================

  // R1 · a recursive lemma call `L(c', d[1..]);` with a CHANGED accumulator changes the CONTEXT:
  // the induction hypothesis, L's ensures at (c', d[1..]), becomes known. With
  // {:induction false} Dafny supplies no hypothesis by itself, so each call is yours. For a
  // function that passes an accumulator along (Clicks(c, d) is Clicks(c', d[1..]) for the
  // updated c'), the hypothesis is needed at that updated value, so the lemma must be stated
  // for EVERY starting value c, not only 0. Here it is used twice: once at c + w, once at w.
  lemma {:induction false} R1_accumulator(c: int, d: seq<int>)
    ensures Clicks(c, d) == c + Clicks(0, d)
    decreases |d|
  {
    if |d| > 0 {
      var w := if Win(d[0]) then 1 else 0;
      // ? assert Clicks(c, d) == Clicks(c + w, d[1..]);
      R1_accumulator(c + w, d[1..]);   // ◀ R1
      R1_accumulator(w, d[1..]);       // ◀ R1
    }
  }

  // R2 · `assert A == B + {v};` on set comprehensions changes the CONTEXT. The verifier knows
  // who is IN each set (member by member), but it does not relate two different comprehensions
  // by itself, so it knows nothing about their sizes. Asserting the equality makes it check the
  // members both ways; afterwards A is B + {v}, and since v is not in B, |A| == |B| + 1 follows
  // with no further step.
  lemma R2_split(s: seq<int>, v: int)
    requires Win(v) && v !in s
    ensures |set u | u in s + [v] && Win(u)| == |set u | u in s && Win(u)| + 1
  {
    // ? assert v in (set u | u in s + [v] && Win(u));
    // ? assert v !in (set u | u in s && Win(u));
    // ? assert |set u | u in s && Win(u)| < |set u | u in s + [v] && Win(u)|;
    assert (set u | u in s + [v] && Win(u)) == (set u | u in s && Win(u)) + {v};   // ◀ R2
  }

  // R3 · a distinctness `requires` changes the CONTEXT: with "no two positions hold the same
  // value" known, the verifier sees by itself that the first element does not occur again in
  // d[1..], and that d[1..] has no repeats either. That is the "v is not in B" that R2's size
  // fact needs when B is built from the rest of the sequence.
  lemma R3_distinct(d: seq<int>)
    requires |d| > 0
    requires NoRepeats(d)        // ◀ R3
    ensures d[0] !in d[1..]
  {
    // ? assert NoRepeats(d[1..]);
  }

  // R4 · `assert A == B;` for two comprehensions with the SAME members, written differently,
  // changes the CONTEXT. To the verifier, `set k | 0 <= k < n && Win(d[..n][k])` and
  // `set k | 0 <= k < n && Win(d[k])` are two different sets, even though it knows d[..n][k] is
  // d[k]. After the assert they are one set, so a fact about one's size is about the other's.
  // The same goes for any two descriptions of one set, e.g. "listed in a sequence p" and "in
  // the range 0 .. n - 1" when p lists exactly those numbers.
  lemma R4_same_members(d: seq<int>, n: int)
    requires 0 <= n <= |d|
    ensures |set k | 0 <= k < n && Win(d[..n][k])| == |set k | 0 <= k < n && Win(d[k])|
  {
    // ? assert forall k :: 0 <= k < n ==> d[..n][k] == d[k];
    assert (set k | 0 <= k < n && Win(d[..n][k])) == (set k | 0 <= k < n && Win(d[k]));   // ◀ R4
  }

  // R5 · `forall c | R(c) ensures Q(c) { … }` (a forall statement) changes the CONTEXT. A lemma
  // call gives its fact at ONE value; the forall statement proves Q for an arbitrary c with R(c)
  // (its body runs once, on a fresh c), and afterwards `forall c :: R(c) ==> Q(c)` is known.
  // Two sequences with the same length that agree at every index are equal with no further
  // step, so knowing every element's value is enough for an equality of whole sequences.
  lemma R5_lift(d: seq<int>)
    ensures seq(4, c => Clicks(c, d)) == seq(4, c => c + Clicks(0, d))
  {
    // ? assert Clicks(1, d) == 1 + Clicks(0, d);
    forall c | 0 <= c < 4 ensures Clicks(c, d) == c + Clicks(0, d) { R1_accumulator(c, d); }   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: with no repeats, the announcer's Tally is the number of winning ticket
  // numbers drawn. Induction peeling the last ticket, as Tally does (R1); name the smaller set
  // exactly as the induction hypothesis writes it (over d[..n]); the set for d is that set plus
  // the last ticket when it wins (R2), and the last ticket is new (R3, no step).
  lemma {:induction false} W1_tally(d: seq<int>)
    requires NoRepeats(d)
    ensures Tally(d) == |set u | u in d && Win(u)|
  {
    if |d| > 0 {
      var n := |d| - 1;
      W1_tally(d[..n]);                                          // ◀ W1
      var S := set u | u in d[..n] && Win(u);
      if Win(d[n]) {
        assert (set u | u in d && Win(u)) == S + {d[n]};        // ◀ W1
      } else {
        assert (set u | u in d && Win(u)) == S;                 // ◀ W1
      }
    }
  }
}
