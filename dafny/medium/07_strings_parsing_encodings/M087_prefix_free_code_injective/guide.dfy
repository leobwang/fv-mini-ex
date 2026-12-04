/* Guide for M087 (Prefix-free codes decode uniquely).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/07_strings_parsing_encodings/M087_prefix_free_code_injective/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M087` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects (no codes, no
messages, no encodings). There is no Part W: R3 already combines R2 with a helper call, R4 is the
induction, and putting the four together is the exercise.
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sequences, slices and concatenation; a
`string` is a `seq<char>`), and E098's Cancel step.
*/
module M087Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Initials(ws): a list of words, each non-empty, in which words at two different positions
  // start with different characters (like the initials on a row of mailboxes).
  ghost predicate Initials(ws: seq<string>) {
    (forall i :: 0 <= i < |ws| ==> |ws[i]| > 0) &&
    (forall i, j :: 0 <= i < |ws| && 0 <= j < |ws| && i != j ==> ws[i][0] != ws[j][0])
  }
  // Pre(p, s): p is a prefix of s, written as a recursion (M080's placeholder for `p <= s`).
  ghost predicate Pre(p: string, s: string) {
    |p| == 0 || (|s| > 0 && p[0] == s[0] && Pre(p[1..], s[1..]))
  }
  // Drop is E098's Cancel under another name: what follows a known prefix is determined. Its
  // body is E098's step. It carries {:induction false} as every added lemma does (M080's rule).
  lemma {:induction false} Drop(a: string, x: string, y: string)
    requires a + x == a + y
    ensures x == y
  {
    assert x == (a + x)[|a|..];
  }

  // ==== Part R ===============================================================================

  // R1 · `assert u <= u + v;` changes the CONTEXT. That u is a prefix of u + v is true and proved
  // the moment it is asked, but the verifier never asks by itself: from a hypothesis about the
  // whole strings (u + v == w + z) it gets nothing about u and w (first probe). After the step,
  // u and w are both prefixes of one string, and the verifier compares them by their lengths on
  // its own (second probe). Asking `u <= w + z` instead of `u <= u + v` works the same way.
  lemma R1_same_length(u: string, v: string, w: string, z: string)
    requires u + v == w + z && |u| == |w|
    ensures u == w
  {
    // ? assert u == w;
    assert u <= u + v;            // ◀ R1
    // ? assert u <= w && w <= u;
  }

  // R2 · a quantifier over two DIFFERENT positions, `forall i, j :: … && i != j ==> Q(i, j)`,
  // changes the CONTEXT: at positions i, j whose terms occur, the verifier reads it backwards
  // with no step. When Q fails at i, j (here: the first characters agree), then i == j. It says
  // nothing about one position with itself, which is why the last probe fails at k == i. There is
  // no step to toggle: this entry is probes only.
  lemma R2_distinct(ws: seq<string>, i: int, j: int)
    requires Initials(ws) && 0 <= i < |ws| && 0 <= j < |ws|
  {
    // ? assert |ws[i]| > 0;
    // ? assert ws[i][0] == ws[j][0] ==> i == j;
    // ? assert ws[i] == ws[j] ==> i == j;
    // ? assert forall k :: 0 <= k < |ws| ==> ws[k][0] != ws[i][0];
  }

  // R3 · a call to a helper lemma, `L(args);`, changes the CONTEXT: L's requires at args becomes
  // a goal right there, and L's ensures becomes known after it. So the facts its requires needs
  // must come first. Here Drop needs ws[i] + v == ws[i] + z, which holds only once i == j. The
  // first step writes down the first character of ws[i] + v; R2's quantifier then gives i == j
  // by itself. The first probe calls Drop before that step, and its requires fails.
  lemma R3_order(ws: seq<string>, i: int, j: int, v: string, z: string)
    requires Initials(ws) && 0 <= i < |ws| && 0 <= j < |ws|
    requires ws[i] + v == ws[j] + z
    ensures v == z
  {
    // ? Drop(ws[i], v, z);
    assert (ws[i] + v)[0] == ws[i][0];   // ◀ R3
    // ? assert i == j;
    Drop(ws[i], v, z);                   // ◀ R3
  }

  // R4 · induction on two sequences at once. Under `{:induction false}`, the call of the lemma on
  // both tails, `L(p[1..], s[1..]);`, changes the CONTEXT: its ensures at the tails becomes known
  // (the induction hypothesis). The if keeps both slices in range; when one string is empty, the
  // predicate unfolds one level and settles the case by itself (first probe). A call on p and s
  // themselves is rejected (second probe), and so is one outside the if (third probe).
  lemma {:induction false} R4_antisym(p: string, s: string)
    requires Pre(p, s) && Pre(s, p)
    ensures p == s
  {
    // ? assert |p| == 0 ==> |s| == 0;
    // ? R4_antisym(p, s);
    // ? R4_antisym(p[1..], s[1..]);
    if |p| > 0 && |s| > 0 {
      R4_antisym(p[1..], s[1..]);   // ◀ R4
    }
  }
}
