/* Guide for M279 (Torus Life commutes with translation).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/23_discrete_event_and_physics_simulation/M279_life_translation_equivariance/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M279` runs every experiment and
    prints what it says (it needs all four files of the folder: if you moved solution.dfy away to
    avoid spoilers, put it back first).
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (necklaces, turned over; no
cells, no translation).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, sequences, `forall` statements).
*/
module M279Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A necklace is a closed string of beads: a sequence of weights whose last bead touches the
  // first. Round(k, n) is the number of bead k when k may lie outside 0 .. n - 1.
  function Round(k: int, n: int): int
    requires -n <= k < 2 * n
  {
    if k >= n then k - n else if k < 0 then k + n else k
  }

  // The necklace turned over: bead m comes to place 0, bead m - 1 to place 1, and so on.
  ghost function Mirror(s: seq<int>, m: int): seq<int>
    requires 0 <= m < |s|
    ensures |Mirror(s, m)| == |s|
  {
    seq(|s|, k requires 0 <= k < |s| => s[Round(m - k, |s|)])
  }

  // The weight of the two beads that touch bead k.
  ghost function Sides(s: seq<int>, k: int): int
    requires 0 <= k < |s|
  {
    s[Round(k - 1, |s|)] + s[Round(k + 1, |s|)]
  }

  // A tray holds necklaces of n beads each. Glow gives every bead the weight of its two
  // neighbours, all beads at once; MirrorAll turns every necklace over; GlowN glows t times.
  ghost predicate Tray(a: seq<seq<int>>, n: int)
  {
    n > 0 && forall i :: 0 <= i < |a| ==> |a[i]| == n
  }

  ghost function Glow(a: seq<seq<int>>, n: int): seq<seq<int>>
    requires Tray(a, n)
    ensures |Glow(a, n)| == |a| && Tray(Glow(a, n), n)
  {
    seq(|a|, i requires 0 <= i < |a| => seq(n, k requires 0 <= k < n => Sides(a[i], k)))
  }

  ghost function MirrorAll(a: seq<seq<int>>, n: int, m: int): seq<seq<int>>
    requires Tray(a, n) && 0 <= m < n
    ensures |MirrorAll(a, n, m)| == |a| && Tray(MirrorAll(a, n, m), n)
  {
    seq(|a|, i requires 0 <= i < |a| => Mirror(a[i], m))
  }

  ghost function GlowN(a: seq<seq<int>>, n: int, t: nat): seq<seq<int>>
    requires Tray(a, n)
    ensures |GlowN(a, n, t)| == |a| && Tray(GlowN(a, n, t), n)
    decreases t
  {
    if t == 0 then a else Glow(GlowN(a, n, t - 1), n)
  }

  // Echo(w): the word w with every letter written twice. EchoN(w, t): t times over.
  function Echo(w: string): string { if w == "" then "" else [w[0], w[0]] + Echo(w[1..]) }

  function EchoN(w: string, t: nat): string { if t == 0 then w else Echo(EchoN(w, t - 1)) }

  // ==== Part R ===============================================================================

  // R1 · an index lemma, then a call of it, changes the CONTEXT. The verifier knows what a sequence
  // comprehension holds at an index: Mirror(s, m)[j] == s[Round(m - j, |s|)] (first two probes).
  // So the bead next to k, read in the mirrored necklace, is a bead of s, but its number comes
  // out as a different expression from the one in the ensures (third probe). That the two numbers
  // are equal is a fact about integers and Round only, with no sequence in it. The verifier proves
  // it as soon as someone asks (fourth probe, and the empty body of R1_index), but here it does
  // not ask itself. The lemma call puts the equation into the proof, and equal numbers read equal
  // beads. Note the sign: turning a necklace over makes the next bead (+ e) the previous (- e).
  lemma R1_index(k: int, e: int, m: int, n: int)
    requires 0 <= k < n && 0 <= m < n && -1 <= e <= 1
    ensures Round(m - Round(k + e, n), n) == Round(Round(m - k, n) - e, n)
  {
  }

  lemma R1_read(s: seq<int>, m: int, k: int, e: int)
    requires 0 <= m < |s| && 0 <= k < |s| && -1 <= e <= 1
    ensures Mirror(s, m)[Round(k + e, |s|)] == s[Round(Round(m - k, |s|) - e, |s|)]
  {
    // ? assert Mirror(s, m)[k] == s[Round(m - k, |s|)];
    // ? assert Mirror(s, m)[Round(k + e, |s|)] == s[Round(m - Round(k + e, |s|), |s|)];
    // ? assert Mirror(s, m)[Round(k + e, |s|)] == s[Round(Round(m - k, |s|) - e, |s|)];
    // ? assert Round(m - Round(k + e, |s|), |s|) == Round(Round(m - k, |s|) - e, |s|);
    R1_index(k, e, m, |s|);                            // ◀ R1
  }

  // R2 · one lemma call per term changes the CONTEXT. Sides adds up two reads. R1_read(s, m, k, e)
  // speaks about one offset e, so a sum over the offsets -1 and 1 needs one call for each. The
  // sums on the two sides may list the terms in another order; the verifier sorts that out.
  lemma R2_sides(s: seq<int>, m: int, k: int)
    requires 0 <= m < |s| && 0 <= k < |s|
    ensures Sides(Mirror(s, m), k) == Sides(s, Round(m - k, |s|))
  {
    // ? assert Sides(Mirror(s, m), k) == Sides(s, Round(m - k, |s|));
    R1_read(s, m, k, -1);                              // ◀ R2
    R1_read(s, m, k, 1);                               // ◀ R2
  }

  // R3 · equality of sequences of sequences changes the GOAL. s == t on sequences is proved
  // element by element. Here the elements are sequences again, so the verifier would have to
  // compare a[i] with b[i], for every i, element by element once more, and it does not start that
  // by itself. It does it for one row that you name (second probe), not for all (third probe).
  // The forall statement names an arbitrary row: its ensures a[i] == b[i] is an equality of two
  // simple sequences, proved with an empty body, and "all rows equal" then gives a == b.
  lemma R3_same(a: seq<seq<int>>, b: seq<seq<int>>, n: int)
    requires |a| == |b| && Tray(a, n) && Tray(b, n)
    requires forall i, k :: 0 <= i < |a| && 0 <= k < n ==> a[i][k] == b[i][k]
    ensures a == b
  {
    // ? assert |a| > 0 ==> a[0][0] == b[0][0];
    // ? assert |a| > 0 ==> a[0] == b[0];
    // ? assert a == b;
    forall i | 0 <= i < |a| ensures a[i] == b[i] { }   // ◀ R3
  }

  // R4 · `forall i | R(i) ensures Q(i) { L(i); }` changes the CONTEXT: L's ensures at one arbitrary i
  // proves Q(i), and afterwards Q(i) is known for every i with R(i). R4_one needs an induction
  // (Dafny does it by itself there), so without the call the fact is not known for any ws[i].
  lemma R4_one(w: string)
    ensures |Echo(w)| == 2 * |w|
  {
  }

  lemma R4_all(ws: seq<string>)
    ensures forall i :: 0 <= i < |ws| ==> |Echo(ws[i])| == 2 * |ws[i]|
  {
    // ? assert |ws| > 0 ==> |Echo(ws[0])| == 2 * |ws[0]|;
    forall i | 0 <= i < |ws| ensures |Echo(ws[i])| == 2 * |ws[i]| {
      R4_one(ws[i]);                                   // ◀ R4
    }
  }

  // R5 · induction on the number of rounds changes the CONTEXT twice. EchoN(w, t) is Echo of the
  // word after t - 1 rounds. The recursive call gives the lemma's ensures for t - 1, the induction
  // hypothesis. R4_one then says what one more Echo does, and it must be called on the word that
  // this Echo is applied to, EchoN(w, t - 1). Called on the start word w it does not help (probe).
  // ({:induction false} turns off Dafny's automatic induction, which would make the first call.)
  lemma {:induction false} R5_rounds(w: string, t: nat)
    ensures |EchoN(w, t)| >= |w|
  {
    if t > 0 {
      // ? R4_one(w); assert |EchoN(w, t)| >= |w|;
      R5_rounds(w, t - 1);                             // ◀ R5
      R4_one(EchoN(w, t - 1));                         // ◀ R5
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3 + R4: glowing and turning over can be done in either order. A forall statement for
  // the necklaces (R3), inside it one for the beads (R4), and in the innermost body the lemma for
  // one bead (R2). x and y are short names for the two sides. The verifier unfolds Glow and
  // MirrorAll at a given necklace and bead by itself (the two inner probes).
  lemma W1_tray(a: seq<seq<int>>, n: int, m: int)
    requires Tray(a, n) && 0 <= m < n
    ensures Glow(MirrorAll(a, n, m), n) == MirrorAll(Glow(a, n), n, m)
  {
    var x, y := Glow(MirrorAll(a, n, m), n), MirrorAll(Glow(a, n), n, m);
    // ? assert x == y;
    forall i | 0 <= i < |a| ensures x[i] == y[i] {
      forall k | 0 <= k < n ensures x[i][k] == y[i][k] {
        // ? assert x[i][k] == Sides(Mirror(a[i], m), k);
        // ? assert y[i][k] == Sides(a[i], Round(m - k, n));
        R2_sides(a[i], m, k);                          // ◀ W1
      }
    }
  }

  // W2 · R5 + W1: a tray that looks the same turned over still does after t rounds of Glow. The
  // induction hypothesis is about GlowN(a, n, t - 1), and W1_tray is called on that same tray.
  lemma {:induction false} W2_symmetric(a: seq<seq<int>>, n: int, m: int, t: nat)
    requires Tray(a, n) && 0 <= m < n
    requires MirrorAll(a, n, m) == a
    ensures MirrorAll(GlowN(a, n, t), n, m) == GlowN(a, n, t)
  {
    if t > 0 {
      W2_symmetric(a, n, m, t - 1);                    // ◀ W2
      W1_tray(GlowN(a, n, t - 1), n, m);               // ◀ W2
    }
  }
}
