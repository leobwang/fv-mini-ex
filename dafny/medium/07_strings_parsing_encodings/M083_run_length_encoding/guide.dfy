/* Guide for M083 (Run-length encoding).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/07_strings_parsing_encodings/M083_run_length_encoding/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M083` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no runs, no Repeat, no Decode).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences, slices and concatenation).
*/
module M083Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Squares(n) = [0, 1, 4, ..., (n-1)^2], built with a sequence comprehension.
  function Squares(n: nat): seq<int> { seq(n, i => i * i) }

  // Total(s) = s[0] + s[1] + ... Like Decode, it recurses from the FRONT: Total(s) is defined from
  // s[0] and Total(s[1..]).
  function Total(s: seq<int>): int { if |s| == 0 then 0 else s[0] + Total(s[1..]) }

  // ==== Part R ===============================================================================

  // R1 · a tuple `(x, n)` changes the CONTEXT: afterwards its components are known, as p.0 == x
  // and p.1 == n. A tuple type is written `(int, nat)`; a sequence of them `seq<(int, nat)>`, and
  // `qs[k].1` is the second component of the k-th pair.
  method R1_tuple(ps: seq<(int, nat)>, x: int) returns (qs: seq<(int, nat)>)
    ensures |qs| == |ps| + 1 && qs[|ps|].0 == x && qs[|ps|].1 == 1
  {
    qs := ps;
    qs := qs + [(x, 1)];          // ◀ R1
    // ? assert qs[|ps|] == (x, 1);
    // ? assert qs[..|ps|] == ps;
  }

  // R2 · `assert E(n + 1) == E(n) + [e];` for a comprehension E changes the CONTEXT. A sequence
  // equality as a GOAL is proved by itself (element by element). But a function applied to the
  // two sides, Total(Squares(n + 1)) and Total(Squares(n) + [n * n]), is rewritten from one to the
  // other only after the equation is stated.
  lemma R2_grow(n: nat)
    ensures Total(Squares(n + 1)) == Total(Squares(n) + [n * n])
  {
    // ? assert |Squares(n)| == n;
    // ? assert Squares(n + 1)[n] == n * n;
    assert Squares(n + 1) == Squares(n) + [n * n];   // ◀ R2
  }

  // R3 · `assert (s + [x])[1..] == s[1..] + [x];` changes the CONTEXT. Total(s + [x]) unfolds to
  // (s + [x])[0] + Total((s + [x])[1..]); to use what is known about s[1..], the verifier needs
  // "(s + [x]) without its first element is s[1..] + [x]". The assert makes it compare the two
  // sequences element by element (extensionality). Here Dafny's automatic induction supplies the
  // statement for s[1..]; it still cannot do this step.
  lemma R3_snoc_auto(s: seq<int>, x: int)
    ensures Total(s + [x]) == Total(s) + x
  {
    if |s| > 0 {
      assert (s + [x])[1..] == s[1..] + [x];   // ◀ R3
    }
  }

  // R4 · induction: a lemma that calls itself on a smaller argument, `L(s[1..], x);`, changes the
  // CONTEXT: the statement for s[1..] becomes known (the induction hypothesis). Dafny tries simple
  // inductions by itself; `{:induction false}` switches that off, so here the call is the proof.
  // The statement adds an element at the BACK of a function that recurses from the FRONT.
  lemma {:induction false} R4_snoc(s: seq<int>, x: int)
    ensures Total(s + [x]) == Total(s) + x
  {
    if |s| > 0 {
      assert (s + [x])[1..] == s[1..] + [x];
      // ? assert Total(s[1..] + [x]) == Total(s[1..]) + x;
      R4_snoc(s[1..], x);                    // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · the R4 lemma in a loop with a CLOSED part and an OPEN part. Cut s at its zeros into
  // blocks and return the block totals. `sums` holds the totals of the finished blocks, `part`
  // the total of the block in progress.
  //   invariant: closed part + open part = what was scanned;
  //   in the body: the lemma at the OLD values, before they change (for s[..i] and for sums);
  //   after the loop: close the open block once more, with the lemma again.
  method W1_blocks(s: seq<int>) returns (sums: seq<int>)
    ensures Total(sums) == Total(s)
  {
    sums := [];
    var part := 0;
    for i := 0 to |s|
      invariant Total(sums) + part == Total(s[..i])   // ◀ W1
    {
      assert s[..i + 1] == s[..i] + [s[i]];   // ◀ W1
      R4_snoc(s[..i], s[i]);                  // ◀ W1
      if s[i] == 0 {
        R4_snoc(sums, part);                  // ◀ W1
        sums, part := sums + [part], 0;
      } else {
        part := part + s[i];
      }
    }
    // ? assert Total(sums + [part]) == Total(sums) + part;
    R4_snoc(sums, part);
    sums := sums + [part];
    assert s[..|s|] == s;                     // ◀ W1
  }

  // W2 · a BOUNDARY invariant. Records: out lists the running maxima of s, each time it is beaten,
  // and ends with the overall maximum. cur is the record in progress, not yet in out. Keeping
  // "out is strictly increasing" through `out := out + [cur]` needs a fact about the boundary:
  // the last closed record is below cur.
  method W2_records(s: seq<int>) returns (out: seq<int>)
    requires |s| > 0
    ensures forall k :: 0 <= k < |out| - 1 ==> out[k] < out[k + 1]
  {
    out := [];
    var cur := s[0];
    for i := 1 to |s|
      invariant forall k :: 0 <= k < |out| - 1 ==> out[k] < out[k + 1]   // ◀ W2
      invariant |out| > 0 ==> out[|out| - 1] < cur                         // ◀ W2
    {
      if s[i] > cur {
        out, cur := out + [cur], s[i];
      }
    }
    out := out + [cur];
  }

  // W3 · R2 + R4: Total of one more square. The lemma R4_snoc speaks about `s + [x]`, so the
  // comprehension must first be shown to have that form (R2); then a call at s = Squares(n) gives
  // the rest.
  lemma W3_one_more(n: nat)
    ensures Total(Squares(n + 1)) == Total(Squares(n)) + n * n
  {
    assert Squares(n + 1) == Squares(n) + [n * n];   // ◀ W3
    R4_snoc(Squares(n), n * n);                      // ◀ W3
  }
}
