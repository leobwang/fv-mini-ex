/* Guide for M099 (Maximal-munch lexer).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/08_languages_compilers_automata/M099_maximal_munch_lexer/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M099` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, copy your problem.dfy (or solution.dfy), edit the copy and run
    `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (sequences of ints, not strings;
  W1 has one run class and single elements, W2 one two-element token; the exercise has three run
  classes and two operators with lookahead).
Assumed: Dafny basics (functions, lemmas, `requires`/`ensures`, datatypes, sequences and slices).
*/
module M099Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Every object here works on seq<int>. Each entry declares the ones it uses, next to it.

  // ==== Part R ===============================================================================

  // R1 · a recursive function's `ensures` changes the CONTEXT at every use: callers know the
  // ensures at any argument, while the body unfolds only about two levels by itself. Pos(w) is
  // the length of the longest prefix of w whose elements are all > 0. The three ensures are the
  // bound (so w[..Pos(w)] and w[Pos(w)..] are legal slices), the run (every element before
  // Pos(w) is > 0), and maximality (the element AT Pos(w), if any, is not > 0). The body proves
  // them by induction Dafny does by itself: at the recursive call the ensures is already known.
  function Pos(w: seq<int>): nat
    ensures Pos(w) <= |w|                                   // ◀ R1
    ensures forall i :: 0 <= i < Pos(w) ==> w[i] > 0        // ◀ R1
    ensures Pos(w) < |w| ==> w[Pos(w)] <= 0                 // ◀ R1
  {
    if |w| > 0 && w[0] > 0 then 1 + Pos(w[1..]) else 0
  }

  // Two uses, each with {:induction false} so that only Pos's ensures can help them (with
  // automatic induction a lemma about Pos(w) could redo Pos's induction by itself).
  // Any non-positive element stops the run: Pos(w) is at most its index. Needs the run ensures.
  lemma {:induction false} R1_Before(w: seq<int>, j: int)
    requires 0 <= j < |w| && w[j] <= 0
    ensures Pos(w) <= j
  {
    // On a literal argument Pos unfolds more than two levels by itself: both probes hold.
    // ? assert Pos([1, 2, 0]) == 2;
    // ? assert Pos([1, 2, 3, 4, 0]) == 4;
  }

  // An all-positive w is one run: Pos(w) == |w|. Needs the bound and maximality.
  lemma {:induction false} R1_All(w: seq<int>)
    requires forall i :: 0 <= i < |w| ==> w[i] > 0
    ensures Pos(w) == |w|
  {
  }

  // R2 · a lookahead guard `|w| > 1 && w[1] == 7` changes the CONTEXT of both branches. In the
  // then-branch the verifier knows |w| > 1 and w[1] == 7, so the two-element token is there. In
  // the else-branch it knows the negation, |w| <= 1 || w[1] != 7: the rest w[1..] is empty or does
  // NOT start with 7. That is the longest-match rule: take the short token only when the long one
  // is not there, and then the next token cannot complete it. The guard must come first: `&&`
  // checks w[1] only when |w| > 1 is known.
  lemma R2_Look(w: seq<int>)
    requires |w| > 0 && w[0] == 7
  {
    if |w| > 1 && w[1] == 7 {
      // ? assert w[..2] == [7, 7];
    } else {
      // ? assert |w[1..]| > 0 ==> w[1..][0] != 7;
      // ? assert w[1] != 7;
    }
    // ? var bad := w[1] == 7;
  }

  // R3 · in a lemma marked {:induction false}, the same if/else chain as the function plus a call
  // on the SAME suffix the function recursed on changes the CONTEXT: the call is the induction
  // hypothesis for that suffix. In each branch the verifier knows the branch condition, so the
  // function unfolds one level there by itself (the first probe). The suffix is a slice w[k..]
  // with k >= 1, so the call needs no `decreases`.
  // Hop(w): a 0 jumps over the element after it (both are dropped); any other element is kept.
  function Hop(w: seq<int>): seq<int>
  {
    if |w| == 0 then []
    else if w[0] == 0 && |w| > 1 then Hop(w[2..])
    else [w[0]] + Hop(w[1..])
  }

  lemma {:induction false} R3_HopShort(w: seq<int>)
    ensures |Hop(w)| <= |w|
  {
    if |w| == 0 {
    } else if w[0] == 0 && |w| > 1 {
      // ? assert Hop(w) == Hop(w[2..]);
      // ? assert |Hop(w[2..])| <= |w| - 2;
      R3_HopShort(w[2..]);   // ◀ R3
    } else {
      R3_HopShort(w[1..]);   // ◀ R3
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: cut w into pieces, a maximal run of 0s (Zs) or one non-zero element (One).
  // Part(p) is the elements a piece stands for, Expand glues them back, Good(p) says a piece is
  // well-formed. The lemma proves: the pieces glue back to w, every piece is Good, and no two
  // runs of 0s are adjacent (maximality). ZRun is R1's Pos for the class "== 0". The lemma follows
  // Split's branches (R3); everything else is automatic: Split(w) unfolds in the branch, Expand
  // unfolds on [p] + rest, and the first piece of the rest starts with w[ZRun(w)], which is not 0.
  datatype Piece = Zs(part: seq<int>) | One(v: int)

  function Part(p: Piece): seq<int>
  {
    match p
    case Zs(z) => z
    case One(v) => [v]
  }

  function Expand(ps: seq<Piece>): seq<int>
  {
    if |ps| == 0 then [] else Part(ps[0]) + Expand(ps[1..])
  }

  predicate Good(p: Piece)
  {
    match p
    case Zs(z) => |z| > 0 && forall i :: 0 <= i < |z| ==> z[i] == 0
    case One(v) => v != 0
  }

  function ZRun(w: seq<int>): nat
    ensures ZRun(w) <= |w|
    ensures forall i :: 0 <= i < ZRun(w) ==> w[i] == 0
    ensures ZRun(w) < |w| ==> w[ZRun(w)] != 0
  {
    if |w| > 0 && w[0] == 0 then 1 + ZRun(w[1..]) else 0
  }

  function Split(w: seq<int>): seq<Piece>
  {
    if |w| == 0 then []
    else if w[0] == 0 then [Zs(w[..ZRun(w)])] + Split(w[ZRun(w)..])
    else [One(w[0])] + Split(w[1..])
  }

  lemma {:induction false} W1_SplitOk(w: seq<int>)
    ensures Expand(Split(w)) == w
    ensures forall i :: 0 <= i < |Split(w)| ==> Good(Split(w)[i])
    ensures forall i :: 0 <= i < |Split(w)| - 1 ==> !(Split(w)[i].Zs? && Split(w)[i + 1].Zs?)
  {
    if |w| == 0 {
    } else if w[0] == 0 {
      W1_SplitOk(w[ZRun(w)..]);   // ◀ W1
      // ? assert |Split(w[ZRun(w)..])| > 0 ==> !Split(w[ZRun(w)..])[0].Zs?;
    } else {
      W1_SplitOk(w[1..]);         // ◀ W1
    }
  }

  // W2 · R2 + R3: pair up 7s. Two 7s in a row become one Dbl token; any other element, and a 7
  // with no 7 after it, becomes Sgl(v). Unpair glues them back and First(q) is the first element
  // a token stands for. The lemma proves: the tokens glue back to w, and after Sgl(7) the next
  // token never starts with 7 (else the two would have been a Dbl). Pair looks ahead (R2) and
  // the lemma follows Pair's branches with one call each (R3).
  datatype Q = Dbl | Sgl(v: int)

  function Unpair(qs: seq<Q>): seq<int>
  {
    if |qs| == 0 then [] else (if qs[0].Dbl? then [7, 7] else [qs[0].v]) + Unpair(qs[1..])
  }

  function First(q: Q): int { if q.Dbl? then 7 else q.v }

  function Pair(w: seq<int>): seq<Q>
  {
    if |w| == 0 then []
    else if w[0] == 7 && |w| > 1 && w[1] == 7 then [Dbl] + Pair(w[2..])
    else [Sgl(w[0])] + Pair(w[1..])
  }

  lemma {:induction false} W2_PairOk(w: seq<int>)
    ensures Unpair(Pair(w)) == w
    ensures forall i :: 0 <= i < |Pair(w)| - 1 ==> Pair(w)[i] == Sgl(7) ==> First(Pair(w)[i + 1]) != 7
  {
    if |w| == 0 {
    } else if w[0] == 7 && |w| > 1 && w[1] == 7 {
      W2_PairOk(w[2..]);   // ◀ W2
    } else {
      W2_PairOk(w[1..]);   // ◀ W2
    }
  }
}
