/* Guide for M081 (Split on a separator).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/07_strings_parsing_encodings/M081_split_join_round_trip/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M081` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no separator, no
joining with one).
Part W: entries combined, on objects that are not the exercise's (pieces of two characters, the
widest piece).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, `for` loops with invariants,
sequences and slices; a `string` is a `seq<char>`).
*/
module M081Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Two recursive ghost functions on a list of strings (a seq<string>). Both peel off the LAST
  // string, as the exercise's Join does.
  // Concat(ws): the strings of ws one after another, with nothing in between. Concat([]) == "".
  ghost function Concat(ws: seq<string>): string {
    if |ws| == 0 then "" else Concat(ws[..|ws| - 1]) + ws[|ws| - 1]
  }
  // Widest(ws): the length of the longest string in ws. Only a NON-EMPTY list has a longest
  // string, so the function has a `requires`, and its base case is the list of one string.
  ghost function Widest(ws: seq<string>): nat
    requires |ws| > 0
  {
    if |ws| == 1 then |ws[0]|
    else if |ws[|ws| - 1]| > Widest(ws[..|ws| - 1]) then |ws[|ws| - 1]|
    else Widest(ws[..|ws| - 1])
  }

  // ==== Part R ===============================================================================

  // R1 · `x !in t` on a string changes the CONTEXT: it is the same fact as "no position of t
  // holds x", and the verifier converts between the two forms by itself. Appending a character
  // other than x keeps it; the empty string "" has it. So a loop that appends only characters
  // that differ from x keeps the invariant `x !in t`.
  method R1_drop(s: string, x: char) returns (t: string)
    ensures x !in t
  {
    t := "";
    for i := 0 to |s|
      invariant x !in t           // ◀ R1
    {
      // ? assert x !in [s[i]];
      if s[i] != x {
        // ? assert x !in t + [s[i]];
        t := t + [s[i]];
      }
    }
    // ? assert forall k :: 0 <= k < |t| ==> t[k] != x;
  }

  // R2 · a list of strings, `seq<string>`, changes the CONTEXT when it grows: `ws + [w]` has ONE
  // more element, the string w (note the brackets: `ws + w` does not even type-check), and the
  // elements of ws keep their positions. So "every string in the list has property P" is an
  // invariant that appending a string with P keeps.
  method R2_singletons(s: string, x: char) returns (ws: seq<string>)
    ensures forall k :: 0 <= k < |ws| ==> x !in ws[k]
  {
    ws := [];
    for i := 0 to |s|
      invariant forall k :: 0 <= k < |ws| ==> x !in ws[k]   // ◀ R2
    {
      // ? assert (ws + ["ab"])[|ws|] == "ab";
      // ? assert |ws + ["ab"]| == |ws| + 2;
      if s[i] != x {
        ws := ws + [[s[i]]];
      }
    }
  }

  // R3 · a function with `requires |ws| > 0` changes the GOAL LIST: every application
  // Widest(e), in code, in an ensures or in an invariant, must know |e| > 0 there. A list
  // with one more string at the back, ws + [w], is non-empty by itself. A function that peels
  // off the last element unfolds one level at ws + [w] with no step: Widest(ws + [w]) is
  // computed from Widest(ws) and w. It does not unfold all the way down.
  lemma R3_widest(ws: seq<string>, w: string)
    requires |ws| > 0             // ◀ R3
    ensures Widest(ws + [w]) >= Widest(ws)
  {
    // ? assert Widest(ws + [w]) >= |w|;
    // ? assert Widest([w]) == |w|;
    // ? assert Widest(ws + [w]) >= |ws[0]|;
  }

  // R4 · the invariant "closed pieces, then the open piece, give the part scanned so far"
  // changes the GOAL LIST. Cut s into pieces of two characters (the last may be shorter): the
  // closed pieces are in ws, the piece being built is cur. Each pass appends one character to
  // cur and may close it; neither changes Concat(ws) + cur except by the new character. After
  // the loop the open piece must still be closed, and here only when it is non-empty.
  method R4_pairs(s: string) returns (ws: seq<string>)
    ensures Concat(ws) == s
    ensures forall k :: 0 <= k < |ws| ==> 0 < |ws[k]| <= 2
  {
    ws := [];
    var cur := "";
    for i := 0 to |s|
      invariant Concat(ws) + cur == s[..i]     // ◀ R4
      invariant |cur| < 2
      invariant forall k :: 0 <= k < |ws| ==> 0 < |ws[k]| <= 2
    {
      cur := cur + [s[i]];
      if |cur| == 2 {
        ws := ws + [cur];
        cur := "";
      }
    }
    // ? assert Concat(ws) + cur == s;
    if |cur| > 0 {
      // ? assert Concat(ws + [cur]) == Concat(ws) + cur;
      ws := ws + [cur];
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4: the open piece inside the list a non-empty-list function sees. Cut s into
  // pieces of two characters as R4 does, but now close the open piece after the loop even when
  // it is empty, so the result is never [], and promise that no piece is wider than 2 with
  // Widest (R3), which needs a non-empty list.
  //   invariant: Widest of the closed pieces WITH the open piece: ws + [cur] is never empty (R3),
  //     and it holds at the start, where it is Widest([""]) == 0. Widest(ws) alone is not even
  //     well-formed before the first pass, where ws == [];
  //   in the body: Widest(ws + [cur]) unfolds one level by itself (R3), so no step is needed;
  //   after the loop: close the open piece, whatever its length (R4), and the invariant is the
  //     ensures.
  method W1_pairs_widest(s: string) returns (ws: seq<string>)
    ensures |ws| > 0 && Widest(ws) <= 2
  {
    ws := [];
    var cur := "";
    for i := 0 to |s|
      invariant Widest(ws + [cur]) <= 2     // ◀ W1
      invariant |cur| < 2
    {
      // ? assert Widest(ws) <= 2;
      cur := cur + [s[i]];
      if |cur| == 2 {
        ws := ws + [cur];
        cur := "";
      }
    }
    // ? assert Widest(ws + [cur]) <= 2;
    ws := ws + [cur];                       // ◀ W1
  }
}
