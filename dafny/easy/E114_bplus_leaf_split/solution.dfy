// E114 | B+-tree leaf split (copy-up) | 1-2 min | tuple, seq slice, sorted seq, B+-tree, storage engines
// GOAL
//   A B+-tree index keeps every key in its leaves; an internal node only holds separators that
//   steer a search (keys < sep go to the child on the left of sep, keys >= sep to the right).
//   Here the fan-out is 3, so a leaf holds 1 or 2 keys, in strictly increasing order
//   (StrictlySorted: s[i] < s[j] whenever i < j). Inserting a third key overflows the leaf, and it
//   splits. Write SplitLeaf(keys) for the 3 sorted keys of an overflowing leaf: it returns the
//   triple (l, sep, r), a left leaf l and a right leaf r of 1 or 2 keys each with l + r == keys,
//   and the separator sep that goes up to the parent. Copy-up: sep is r's first key and it also
//   STAYS in r, so every key is still in a leaf. Keys are ints.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · SplitLeaf
  1. Choose where to cut keys: l is a prefix of keys and r is the rest, 1 or 2 keys each.
     Cutting after the first key and cutting after the second are both correct.
     Both leaves are slices of keys, so l + r == keys holds with no step.                   R2
  2. The separator is r's first key. It is copied up, not moved: it stays in r too
     (W1 is the B-tree split, which moves it).                                         R2, W1
  3. Return one tuple (l, sep, r), in the order the ensures names them.                      R1
  4. "Every key of l is below sep" then follows from StrictlySorted, with no step.           R3
  Checkpoints. The stub ([], 0, []): one error "a postcondition could not be proved on this
  return path", related location l + r == keys (only the first failing conjunct is reported).
  The B-tree split (keys[..1], keys[1], keys[2..]): the same error at l + r == keys, since the
  middle key is in neither leaf. Taking the separator from the left leaf,
  (keys[..2], keys[1], keys[2..]): the same error at sep == r[0].
*/

// BEGIN SPEC
ghost predicate StrictlySorted(s: seq<int>) { forall i, j :: 0 <= i < j < |s| ==> s[i] < s[j] }

function SplitLeaf(keys: seq<int>): (seq<int>, int, seq<int>)
  requires |keys| == 3 && StrictlySorted(keys)
  ensures var (l, sep, r) := SplitLeaf(keys);
            l + r == keys && 1 <= |l| <= 2 && 1 <= |r| <= 2 && sep == r[0]
            && forall x :: x in l ==> x < sep
// END SPEC
{
  (keys[..2], keys[2], keys[2..])  // WHY: keys[2] is copied up AND stays in the right leaf
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The result is one tuple of three parts (R1). Both leaves are slices of keys (R2): which
    prefix goes left?
H2. Cut keys after position 1 or after position 2; either works. The separator is the first key
    of the right slice (R2's s[k..][0] == s[k]), and it stays there: W1 without the dropped key.
H3. (keys[..2], keys[2], keys[2..])    (or (keys[..1], keys[1], keys[1..]))
*/
