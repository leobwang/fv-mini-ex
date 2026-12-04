// E103 | Infinite sets and total maps | 1-3 min | iset, imap, iset and imap comprehensions, iset union and intersection, imap update
// GOAL
//   iset<T> is a set of T values that may be infinite, and imap<K, V> a map that may have
//   infinitely many keys; both exist only for the verifier (ghost). Odds() is the iset of all odd
//   integers x (x % 2 == 1; Dafny's % never returns a negative number, so -3 % 2 == 1). Define
//   Evens(), the iset of all even integers, and Square(), the total imap sending every integer x
//   (every int is a key) to x * x. Each body is one comprehension. The four lemmas at the end are
//   frozen together with their empty proofs: they verify by themselves once both bodies are right.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two functions below each have a SKELETON: the order in which those entries are used.

/* SKELETON · Evens
  1. The body is ONE iset comprehension, iset x: int | <range>: no recursion. Unlike a set, an
     iset may be infinite, so the range need not bound x: it only says which x are members.    R1
  2. The range is the membership test EvensMembers asks for. EvensOddsPartition then follows
     by itself: * (intersection) and + (union) on isets mean "in both" and "in either", and
     every int is even or odd.                                                                R2, W1
  Checkpoints. The stub iset{}: two errors, "a postcondition could not be proved on this return
  path", on EvensMembers and on EvensOddsPartition's second ensures (the union is not every
  int); the intersection ensures still verifies. Range x % 2 == 1 (odd, not even): three, on
  EvensMembers and on both ensures of EvensOddsPartition. Keyword set for iset: rejected before
  verification, "Function body type mismatch (expected iset<int>, got set<int>)". Range true:
  "Warning: Could not find a trigger for this quantifier" (warnings fail the check), and then
  postconditions on EvensMembers and on the intersection ensures.
*/

// BEGIN SPEC
ghost function Odds(): iset<int> { iset x: int | x % 2 == 1 }

ghost function Evens(): iset<int>
// END SPEC
{
  iset x: int | x % 2 == 0
}

/* SKELETON · Square
  1. The body is ONE imap comprehension, imap x: int | <range> :: <value>.                   R3
  2. The range is the key set. SquareTotal wants every int as a key, so the range must allow
     every x: write `true`, or leave the range out (imap x: int :: <value>).                  R3
  3. After :: comes the value stored under x: what SquareTotal says Square()[x] equals.
     SquareUpdate then follows: m[3 := 0] maps 3 to 0 and keeps every other key and value.     R4, W2
  Checkpoints. The stub imap[]: three errors, a postcondition on SquareTotal, and on
  SquareUpdate both "element might not be in domain" (at the lookup of 4) and a postcondition.
  Range x >= 0: one error, the postcondition of SquareTotal (SquareUpdate looks up only 3 and 4,
  which are still keys). Value 2 * x: postconditions on SquareTotal and SquareUpdate. Value x
  or x + x: first "Warning: Could not find a trigger for this quantifier", then the same two.
  Keyword map for imap: "Function body type mismatch (expected imap<int, int>, got map<int,
  int>)".
*/

// BEGIN SPEC
ghost function Square(): imap<int, int>
// END SPEC
{
  imap x: int | true :: x * x
}

// BEGIN SPEC
lemma EvensMembers()
  ensures forall x :: x in Evens() <==> x % 2 == 0
{}

lemma EvensOddsPartition()
  ensures Evens() * Odds() == iset{}
  ensures forall x :: x in Evens() + Odds()
{}

lemma SquareTotal()
  ensures forall x :: x in Square() && Square()[x] == x * x
{}

lemma SquareUpdate()
  ensures Square()[3 := 0][3] == 0 && Square()[3 := 0][4] == 16
{}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Each body is one comprehension: an iset comprehension for Evens (R1), an imap comprehension
    for Square (R3). The lemmas need no proof from you.
H2. Evens' range is the even test, nothing else: an iset need not be bounded (R1). Square's
    range must let every int be a key (R3: `true`, or no range); after :: goes the value (W2).
H3. iset x: int | <x is even>        imap x: int | true :: <the square of x>
*/
