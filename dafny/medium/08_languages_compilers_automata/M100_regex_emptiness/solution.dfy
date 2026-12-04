// M100 | Is a regular expression empty? | 15-20 min | regular expressions, decision procedure, forall statement, existential witness, function preconditions, structural induction
// GOAL
//   A regular expression (Regex) describes a set of words, its language; a word is a seq<char>.
//   Matches(r, w) says w is in r's language: Empty matches no word, Eps only the empty word [],
//   Chr(c) only the one-letter word [c], Alt(r1, r2) every word r1 or r2 matches, Cat(r1, r2) a
//   word that splits as w[..i] + w[i..] with r1 matching the front and r2 the back, and Star(s)
//   the empty word plus every word that splits into a non-empty front matching s and a back
//   matching Star(s) again (in that case of Matches, r names the whole Star(s), s the inner
//   expression). Write IsEmpty(r), true exactly when no word matches r, and Witness(r), a word
//   that r matches, for every r that IsEmpty calls non-empty. Prove EmptySound (when IsEmpty(r)
//   is true, r matches no word) and WitnessOk (when it is false, r matches Witness(r)).
//   IsEmptyDecides, given in full at the end, puts them together: IsEmpty(r) holds exactly when
//   no word matches r. It calls both lemmas, so a requires you add to one of them must hold at
//   that call. Words are finite and every function here is total: nothing can fail or run
//   forever. Both lemmas carry {:induction false}: Dafny would otherwise prove EmptySound with
//   an empty body and supply WitnessOk's recursive calls by automatic induction, so your proofs
//   make the recursive calls themselves. Write no lemma of your own: a helper lemma without
//   {:induction false} would get that automatic induction back.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The functions and the lemmas below have a SKELETON: the order in which those entries are used.

/* SKELETON · IsEmpty
  1. match r, one case per constructor. The answer for r is read off the answers for its
     parts (structural recursion), so the cases for Alt and Cat call IsEmpty on r1 and r2.
  2. Empty: true. Eps and Chr(_): false; they match [] and [c].
  3. Alt(r1, r2) and Cat(r1, r2): combine IsEmpty(r1) and IsEmpty(r2) with && or ||. Ask which
     words each one needs: Alt needs a word of r1 OR one of r2; Cat needs a front from r1 AND a
     back from r2.
  4. Star(_): look at the definition of Matches before you recurse. Which word does Star(s)
     match whatever s is?
  Checkpoints. IsEmpty has no ensures, so nothing checks it until the two lemmas below are
  proved; a wrong case shows up there. With the finished lemmas of the solution:
  Star(s) => IsEmpty(s) gives one error, "missing case in match statement: Star(_)", at
  EmptySound's match (Star(Empty) matches [], so EmptySound would be false for it). Alt with
  || instead of && gives five errors, "a precondition for this call could not be proved", at
  the calls of EmptySound's Alt case, related location requires IsEmpty(r) (./check prints the
  first two and counts all five on its last line; ./check -v prints all five).
*/

// BEGIN SPEC
datatype Regex = Empty | Eps | Chr(c: char) | Alt(r1: Regex, r2: Regex) | Cat(r1: Regex, r2: Regex) | Star(r: Regex)

predicate Matches(r: Regex, w: seq<char>)
  decreases r, |w|
{
  match r
  case Empty => false
  case Eps => w == []
  case Chr(c) => w == [c]
  case Alt(r1, r2) => Matches(r1, w) || Matches(r2, w)
  case Cat(r1, r2) => exists i :: 0 <= i <= |w| && Matches(r1, w[..i]) && Matches(r2, w[i..])
  case Star(s) => w == [] || exists i :: 1 <= i <= |w| && Matches(s, w[..i]) && Matches(r, w[i..])
}

function IsEmpty(r: Regex): bool
// END SPEC
{
  match r
  case Empty => true
  case Eps => false
  case Chr(_) => false
  case Alt(r1, r2) => IsEmpty(r1) && IsEmpty(r2)
  case Cat(r1, r2) => IsEmpty(r1) || IsEmpty(r2)
  // WHY: Star(Empty) still matches [], so a starred expression is never empty.
  case Star(_) => false
}

/* SKELETON · EmptySound
  1. Structural induction: match r. Only the constructors for which IsEmpty can be true need a
     case: requires IsEmpty(r) rules the others out, and Dafny checks that.               R1
  2. Empty: nothing to do; Matches(Empty, w) is false by definition.
  3. Alt(r1, r2): both parts are empty. Call EmptySound on each, with the same w.           R1
  4. Cat(r1, r2): the goal is that NO split of w works. A forall statement over every split
     point i with 0 <= i <= |w| proves that split fails: its ensures says r1 does not match
     w[..i] or r2 does not match w[i..], and its body calls EmptySound on the part that is
     empty, at w[..i] or at w[i..]. An if on IsEmpty(r1) picks the part.                  R2, W1
  Checkpoints. An empty body: one error, "a postcondition could not be proved on this return
  path", at the body's opening brace, related location !Matches(r, w). In the Alt case without
  the call on r2: the same error at case Alt(r1, r2). The Cat case without its forall
  statement: the same error at case Cat(r1, r2). The forall statement with an empty body: one
  error, "possible violation of postcondition of forall statement", at its ensures.
*/

// BEGIN SPEC
lemma {:induction false} EmptySound(r: Regex, w: seq<char>)
  requires IsEmpty(r)
  ensures !Matches(r, w)
// END SPEC
{
  match r
  case Empty =>
  case Alt(r1, r2) =>
    EmptySound(r1, w);
    EmptySound(r2, w);
  case Cat(r1, r2) =>
    forall i | 0 <= i <= |w|
      ensures !(Matches(r1, w[..i]) && Matches(r2, w[i..]))
    {
      if IsEmpty(r1) {
        EmptySound(r1, w[..i]);
      } else {
        EmptySound(r2, w[i..]);
      }
    }
}

/* SKELETON · Witness
  1. match r. The requires !IsEmpty(r) rules Empty out, so Witness needs no case for it:
     Dafny checks that the case cannot occur.                                             R1
  2. Eps: the empty word. Chr(c): the word [c]. Star(_): the empty word, which every Star
     matches.
  3. Alt(r1, r2): a witness of a part that is not empty. An if on IsEmpty(r1) chooses it:
     each recursive call must prove Witness's requires for its own argument.             R1
  4. Cat(r1, r2): a witness of r1 followed by a witness of r2 (both parts are non-empty).
  Checkpoints. Alt(r1, r2) => Witness(r1), with no if: one error, "function precondition could
  not be proved", at that call, related location requires !IsEmpty(r) (r1 may be the empty
  part); the finished WitnessOk then fails too, at the else branch of its Alt case.
*/

// BEGIN SPEC
function Witness(r: Regex): seq<char>
  requires !IsEmpty(r)
// END SPEC
{
  match r
  case Eps => []
  case Chr(c) => [c]
  case Alt(r1, r2) => if !IsEmpty(r1) then Witness(r1) else Witness(r2)
  case Cat(r1, r2) => Witness(r1) + Witness(r2)
  case Star(_) => []
}

/* SKELETON · WitnessOk
  1. Structural induction: match r, with the cases Witness has.                            R1
  2. Eps, Chr(_), Star(_): nothing to do. Matches unfolds one level by itself, and Star's
     w == [] half holds.
  3. Alt(r1, r2): the same if as in Witness; in each branch, call WitnessOk on that part.   W2
  4. Cat(r1, r2): call WitnessOk on r1 and on r2, and name u := Witness(r1) and
     v := Witness(r2). The goal is Matches(Cat(r1, r2), u + v), an exists over split points.
     The verifier never invents the split: assert a fact about (u + v)[..|u|], the front
     at i = |u|, so that the term is in the proof.                                         R3, W2
  Checkpoints. An empty body: two errors, "a postcondition could not be proved on this return
  path", at the body's opening brace, with related locations in Matches at Alt's || and at
  Cat's exists. The Cat case without the assert: one error of that kind at case Cat(r1, r2),
  related location Cat's exists. Without the call on r2: the same.
*/

// BEGIN SPEC
lemma {:induction false} WitnessOk(r: Regex)
  requires !IsEmpty(r)
  ensures Matches(r, Witness(r))
// END SPEC
{
  match r
  case Eps =>
  case Chr(_) =>
  case Alt(r1, r2) =>
    if !IsEmpty(r1) {
      WitnessOk(r1);
    } else {
      WitnessOk(r2);
    }
  case Cat(r1, r2) =>
    WitnessOk(r1);
    WitnessOk(r2);
    var u, v := Witness(r1), Witness(r2);
    // WHY: the exists in Matches needs its split point i = |u| as a term in the proof.
    assert (u + v)[..|u|] == u;
  case Star(_) =>
}

// BEGIN SPEC
lemma IsEmptyDecides(r: Regex)
  ensures IsEmpty(r) <==> !exists w :: Matches(r, w)
{
  if IsEmpty(r) {
    forall w ensures !Matches(r, w) {
      EmptySound(r, w);
    }
  } else {
    WitnessOk(r);
    assert Matches(r, Witness(r));
  }
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. IsEmpty and Witness are structural recursions on r. EmptySound and WitnessOk are
    structural inductions with the same cases; Cat is the interesting case of each: a goal
    over every split of w (R2, W1) and a goal over some split (R3, W2).
H2. IsEmpty: Alt is empty when both parts are, Cat when either part is, Star never.
    EmptySound's Cat case: a forall statement over the split points, calling the lemma on the
    empty part. WitnessOk's Cat case: the two recursive calls, then an assert that names the
    split at |Witness(r1)|.
H3. IsEmpty:     case Alt(r1, r2) => IsEmpty(r1) && IsEmpty(r2)   case Cat(r1, r2) => IsEmpty(r1) || IsEmpty(r2)
    Witness:     case Alt(r1, r2) => if !IsEmpty(r1) then Witness(r1) else Witness(r2)
    EmptySound:  forall i | 0 <= i <= |w| ensures !(Matches(r1, w[..i]) && Matches(r2, w[i..]))
                 { if IsEmpty(r1) { EmptySound(r1, w[..i]); } else { EmptySound(r2, w[i..]); } }
    WitnessOk:   case Cat(r1, r2) => WitnessOk(r1); WitnessOk(r2);
                 var u, v := Witness(r1), Witness(r2); assert (u + v)[..|u|] == u;
*/
