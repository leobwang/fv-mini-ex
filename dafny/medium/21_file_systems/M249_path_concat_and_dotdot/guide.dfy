/* Guide for M249 (Path concatenation and .. at the root).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/21_file_systems/M249_path_concat_and_dotdot/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M249` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a transit card: no inodes, no
paths).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `if`, sequences, slices and `+`, datatypes,
`match`), and E140's induction on a sequence.
*/
module M249Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A fare is an int; a negative fare is a top-up (money put on the card).
  // Fares(s) = the total of the fares in s, peeled from the FRONT: s[0] + Fares(s[1..]).
  ghost function Fares(s: seq<int>): int {
    if |s| == 0 then 0 else s[0] + Fares(s[1..])
  }

  // Miles(m, s) = a loyalty count m after adding the trip lengths s in order, FRONT to back. The
  // running count is the FIRST parameter, and it changes: Miles(m, s) is Miles(m + s[0], s[1..]).
  ghost function Miles(m: nat, s: seq<nat>): nat
    decreases |s|
  {
    if |s| == 0 then m else Miles(m + s[0], s[1..])
  }

  // Back(s) = Fares peeled from the BACK: Back(s[..|s| - 1]) + the last fare.
  ghost function Back(s: seq<int>): int {
    if |s| == 0 then 0 else Back(s[..|s| - 1]) + s[|s| - 1]
  }

  // Card is a prepaid transit card after some taps: Blocked (a tap was refused), or Bal(cents).
  datatype Card = Blocked | Bal(cents: nat)

  // Tap(b, f) is one tap at a reader, a compiled function (code may call it): with balance b, a
  // fare f the card can pay leaves Bal(b - f) (more than b for a top-up); a fare it cannot pay
  // gives Blocked.
  function Tap(b: nat, f: int): Card {
    if f <= b then Bal(b - f) else Blocked
  }

  // Ride(b, s) taps the fares of s in order, FRONT to back, from balance b. The first refused tap
  // blocks the card for the rest of the ride.
  ghost function Ride(b: nat, s: seq<int>): Card
    decreases |s|
  {
    if |s| == 0 then Bal(b)
    else match Tap(b, s[0])
      case Blocked => Blocked
      case Bal(c) => Ride(c, s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases s` on a lemma changes the GOAL LIST: every recursive call must make s smaller.
  // Without it Dafny compares the parameters in order, and here the FIRST one, the count, is
  // replaced by a new value (m + s[0]) that is not smaller under that order. So the recursive call
  // fails "cannot prove termination". The call itself is the induction hypothesis: with
  // {:induction false}, the lemma's ensures at the smaller arguments is known only through it.
  lemma {:induction false} R1_measure(m: nat, s: seq<nat>)
    ensures Miles(m, s) >= m
    decreases s                 // ◀ R1
  {
    if |s| > 0 {
      R1_measure(m + s[0], s[1..]);
    }
  }

  // R2 · `assert s + t == t;` for an empty s changes the CONTEXT. Knowing |s| == 0 (even s == [])
  // does not make the verifier rewrite s + t to t inside a function call. The assert compares the
  // two sequences element by element (extensionality); afterwards Fares(s + t) is Fares(t).
  lemma R2_empty(s: seq<int>, t: seq<int>)
    requires |s| == 0
    ensures Fares(s + t) == Fares(t)
  {
    // ? assert s == [];
    assert s + t == t;          // ◀ R2
  }

  // R3 · `assert (s + t)[1..] == s[1..] + t;` changes the CONTEXT. Fares(s + t) unfolds by itself
  // to (s + t)[0] + Fares((s + t)[1..]), and (s + t)[0] is s[0]. But "(s + t) without its first
  // element is s[1..] + t" is a fact about two whole sequences, and the verifier does not see it
  // until the assert compares them element by element.
  lemma R3_concat(s: seq<int>, t: seq<int>)
    requires |s| > 0
    ensures Fares(s + t) == s[0] + Fares(s[1..] + t)
  {
    // ? assert (s + t)[0] == s[0];
    assert (s + t)[1..] == s[1..] + t;   // ◀ R3
  }

  // R4 · `match F(x) { case Blocked => … case Bal(c) => … }` inside a lemma changes the CONTEXT:
  // in each case the verifier knows F(x) is that constructor (with c naming the field) and, since
  // Tap is a function it can unfold, WHY that case happened. In a proof the match is how you get
  // a name, c, for the value inside, to pass to another lemma call. R4 has no step to toggle, only
  // probes: what each case knows.
  lemma R4_case(b: nat, f: int)
    ensures Tap(b, f) == Blocked || Tap(b, f).cents == b - f
  {
    match Tap(b, f) {
      case Blocked =>
        // ? assert f > b;
      case Bal(c) =>
        // ? assert f <= b && c == b - f;
    }
  }

  // R5 · `assert seq(k, i => 3)[1..] == seq(k - 1, i => 3);` changes the CONTEXT. seq(k, f) is the
  // sequence of length k whose element i is f(i): the verifier knows its length and every element
  // by itself (the probe), but not that dropping its first element gives seq(k - 1, …). That is
  // again a fact about whole sequences, proved by the extensionality assert. The base case k == 0
  // needs nothing: seq(0, f) has length 0, so Fares unfolds to 0.
  lemma {:induction false} R5_seq(k: nat)
    ensures Fares(seq(k, i => 3)) == 3 * k
  {
    if k > 0 {
      // ? assert |seq(k, i => 3)| == k && seq(k, i => 3)[0] == 3;
      assert seq(k, i => 3)[1..] == seq(k - 1, i => 3);   // ◀ R5
      R5_seq(k - 1);                                       // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3, mirrored: Back peels the LAST element, so the induction is on the SECOND list t
  // and the two facts are the mirror images of R2 and R3. Base: an empty t, s + t == s. Step:
  // (s + t) without its last element is s + (t without its last element).
  lemma {:induction false} W1_back(s: seq<int>, t: seq<int>)
    ensures Back(s + t) == Back(s) + Back(t)
  {
    if |t| == 0 {
      assert s + t == s;                                   // ◀ W1
    } else {
      assert (s + t)[..|s + t| - 1] == s + t[..|t| - 1];   // ◀ W1
      W1_back(s, t[..|t| - 1]);                            // ◀ W1
    }
  }

  // W2 · R1 + R4: a ride that is not blocked ends with balance b - Fares(s), on a card that can
  // refuse a tap. Induction on the fares, with the balance changing in the call; a top-up makes
  // it grow, so R1's decreases is needed. Match on the first tap (R4): Blocked makes the whole
  // ride Blocked and the ensures holds at once; on Bal(c) the rest of the ride starts from c, and
  // the recursive call on (c, the rest) is the induction hypothesis.
  lemma {:induction false} W2_balance(b: nat, s: seq<int>)
    ensures Ride(b, s) == Blocked || Ride(b, s).cents == b - Fares(s)
    decreases s                                            // ◀ W2
  {
    if |s| > 0 {
      match Tap(b, s[0]) {
        case Blocked =>
        case Bal(c) =>
          W2_balance(c, s[1..]);                           // ◀ W2
      }
    }
  }
}
