// H002 | A sort spec pins down its output | 40-75 min | spec uniqueness, multiset, induction on two sequences, forall statement, milestones
// GOAL
//   A sort's spec should leave it no choice of output; prove that it does. Part 1: Sorted(s)
//   means s[i] <= s[j] for all indices i < j, and multiset(s) is the bag of s's elements (each
//   value with its number of copies). SortedUnique: two sorted sequences with the same multiset
//   are equal. Part 2: an Item(key, tag) is sorted by key only (tag is a payload the order
//   ignores). A stable sort of an input s returns a key-sorted t with WithKey(t, k) ==
//   WithKey(s, k) for every key k, where WithKey(s, k) lists the items of s with key k, in order.
//   StableUnique: two key-sorted sequences with the same WithKey(·, k) for every k are equal.
//   The milestones WithKeyMem and WithKeyHead are {:induction false}: automatic induction would
//   prove them with an empty body, so their induction call is yours.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The two lemmas below each have a SKELETON: the order in which those entries are used, by milestone.

/* SKELETON · SortedUnique
  The milestones HeadsAgree and TailMultiset below are one decomposition; change or delete them.
  1. Induction on a and b together: split on |a| > 0. When a is empty, b is empty too (equal
     multisets have equal sizes); nothing to write there.
  2. The heads agree. a[0] is in multiset(a), which is multiset(b), so a[0] is some element of b,
     and b is sorted: b[0] <= a[0]. The same the other way round. The verifier finds this only
     by an expensive search, so state it: assert the membership AT THE MULTISET, once for each
     head (milestone HeadsAgree; then call it).                                        R2
  3. The tails have equal multisets. The verifier cannot cancel the head out of
     multiset(a) == multiset(b) by looking at slices; it needs each tail's multiset as "the whole
     multiset minus one copy of the head": a lemma of its own with one extensionality step
     (milestone TailMultiset), called at a and at b.                                   R3, W1
  4. The induction hypothesis: SortedUnique on the two tails (both sorted, equal multisets by
     step 3). With equal heads and equal tails, a == b follows by itself.              R1
  Checkpoints. Without either TailMultiset call: "a precondition for this call could not be
  proved", at the recursive call. Without the recursive call: "a postcondition could not be
  proved on this return path", at the `if`, on SortedUnique's ensures. Without the HeadsAgree
  call the outcome is luck: SortedUnique then costs 9.5M resource units with Z3's default
  seed, so ./check (10M) passes, just, and the 5M solution check reports "Verification out of
  resource" (other Z3 random seeds give 3M to 9.5M). With the call it costs 35K. Keep the
  call. In HeadsAgree, without either assert: the postcondition error on its ensures.
  In TailMultiset, without the extensionality assert: the same, on its ensures.
*/

// BEGIN SPEC
ghost predicate Sorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] <= s[j] }

lemma SortedUnique(a: seq<int>, b: seq<int>)
  requires Sorted(a) && Sorted(b) && multiset(a) == multiset(b)
  ensures a == b
// END SPEC
{
  if |a| > 0 {
    HeadsAgree(a, b);
    TailMultiset(a);
    TailMultiset(b);
    SortedUnique(a[1..], b[1..]);
  }
}

// MILESTONE (optional: change or delete)
// Each head is in the other sequence, so (both sorted) each is <= the other.
lemma HeadsAgree(a: seq<int>, b: seq<int>)
  requires Sorted(a) && Sorted(b) && multiset(a) == multiset(b) && |a| > 0
  ensures |b| > 0 && a[0] == b[0]
{
  assert a[0] in multiset(b);   // WHY: the verifier does not ask whether a[0] is in b by itself
  assert b[0] in multiset(a);
}

// MILESTONE (optional: change or delete)
// The multiset of the tail is the whole multiset minus one copy of the head.
lemma TailMultiset(s: seq<int>)
  requires |s| > 0
  ensures multiset(s[1..]) == multiset(s) - multiset{s[0]}
{
  assert s == [s[0]] + s[1..];
}

/* SKELETON · StableUnique
  The milestones WithKeyMem and WithKeyHead below are one decomposition; change or delete them.
  1. WithKeyMem: x is in WithKey(s, k) exactly when x is in s and has key k. Induction on s: when
     s is non-empty, the recursive call at s[1..] (R1). Membership in "s[0] or nothing" + the rest
     is automatic.                                                                    R1
  2. WithKeyHead: if WithKey(s, k) is not empty, then s is not empty and s[0].key <= k. Call
     WithKeyMem at x = WithKey(s, k)[0]: then x is in s with key k, and s is key-sorted.
  3. StableUnique, the minimum-key argument: when a is non-empty, WithKey(b, a[0].key) equals
     WithKey(a, a[0].key), which contains a[0]: WithKeyHead(b, a[0].key). The same with a and b
     swapped. This also settles the cases where exactly one of a, b is empty (|s| > 0 in
     WithKeyHead's ensures), and when both are non-empty the head keys are equal.
  4. Both non-empty: the heads are equal. Both WithKey(a, k) and WithKey(b, k), with k the
     common head key, start with their head, but the goal mentions no WithKey: assert what
     WithKey(a, a[0].key)[0] is.                                                       R6
  5. The tails have the same WithKey(·, k) for every k: a forall statement over k (R4). In its
     body, WithKey(a, k) is "a[0] or nothing" + WithKey(a[1..], k): slice that front (1 element
     or 0) off WithKey(a, k) to name the tail's filter (as in W2). The b side then follows
     from the requires at k: one slicing assert is enough.                         R4, R5, W2
  6. The induction hypothesis on the tails.                                            R1
  Checkpoints. Without either step 3 call: "a postcondition could not be proved on this return
  path", at the last `if` (the path that skips it), on StableUnique's ensures, plus "possible
  violation of postcondition of forall statement" at the forall. Without the step 4 assert, or
  without the recursive call: the postcondition error, at the `{` of the last `if`. Without the
  slicing assert: the forall error alone, at the forall.
  In WithKeyMem without the recursive call, and in WithKeyHead without the WithKeyMem call: the
  postcondition error on their ensures.
*/

// BEGIN SPEC
datatype Item = Item(key: int, tag: int)

ghost predicate SortedByKey(s: seq<Item>) { forall i, j :: 0 <= i < j < |s| ==> s[i].key <= s[j].key }

// WithKey(s, k): the items of s whose key is k, in their order in s.
function WithKey(s: seq<Item>, k: int): seq<Item>
{
  if |s| == 0 then [] else (if s[0].key == k then [s[0]] else []) + WithKey(s[1..], k)
}

lemma StableUnique(a: seq<Item>, b: seq<Item>)
  requires SortedByKey(a) && SortedByKey(b)
  requires forall k :: WithKey(a, k) == WithKey(b, k)
  ensures a == b
// END SPEC
{
  if |a| > 0 { WithKeyHead(b, a[0].key); }
  if |b| > 0 { WithKeyHead(a, b[0].key); }
  if |a| > 0 && |b| > 0 {
    assert WithKey(a, a[0].key)[0] == a[0];   // WHY: the goal mentions no WithKey term
    forall k ensures WithKey(a[1..], k) == WithKey(b[1..], k) {
      var n := if a[0].key == k then 1 else 0;
      assert WithKey(a, k)[n..] == WithKey(a[1..], k);
    }
    StableUnique(a[1..], b[1..]);
  }
}

// MILESTONE (optional: change or delete)
lemma {:induction false} WithKeyMem(s: seq<Item>, k: int, x: Item)
  ensures x in WithKey(s, k) <==> x in s && x.key == k
{
  if |s| > 0 {
    WithKeyMem(s[1..], k, x);
  }
}

// MILESTONE (optional: change or delete)
// If some item of a key-sorted s has key k, then s is not empty and its head's key is <= k.
lemma {:induction false} WithKeyHead(s: seq<Item>, k: int)
  requires SortedByKey(s) && WithKey(s, k) != []
  ensures |s| > 0 && s[0].key <= k
{
  WithKeyMem(s, k, WithKey(s, k)[0]);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both lemmas are inductions on the two sequences at once (R1). To call the lemma on the
    tails, what must you know about the heads, and about the tails?
H2. SortedUnique: the heads agree because each head is in the other's multiset (R2, HeadsAgree);
    each tail's multiset is "whole minus head" (R3, TailMultiset, called at a and b as in W1);
    then recurse. StableUnique: WithKeyHead both ways gives the empty cases and equal head keys;
    one assert about WithKey(a, a[0].key)[0] gives equal heads (R6); a forall statement whose
    body slices the head's contribution off a's filter gives the tails' equations (R4, R5, W2).
H3. HeadsAgree: assert a[0] in multiset(b); and the mirror for b[0].
    TailMultiset: assert s == [s[0]] + s[1..];
    StableUnique, once both are non-empty with equal heads, before the recursive call:
      forall k ensures WithKey(a[1..], k) == WithKey(b[1..], k) { W2's two lines, at a }
*/
