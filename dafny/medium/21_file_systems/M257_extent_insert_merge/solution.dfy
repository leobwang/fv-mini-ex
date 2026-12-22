// M257 | Extent map insert with merge | 10-15 min | recursive function with requires, {:induction false}, induction lemma, pointwise forall postcondition, exists requires, early return, Option, datatypes, extents, file systems
// GOAL
//   A file's block map is a list of extents, as in an ext4 extent-tree leaf (one leaf only: no
//   tree, no cap on an extent's length, no "unwritten" flag). Extent(lstart, len, pstart) maps the
//   file's logical blocks lstart, ..., lstart + len - 1 to the physical disk blocks pstart, ...,
//   pstart + len - 1 (logical lstart + k goes to physical pstart + k). Sorted(es): every extent
//   has len > 0, and the extents are in logical order without overlap (each one ends at or before
//   the next one's lstart). MapOf(es, l) is Some(physical block) for the extent that covers the
//   logical block l, or None when l is a hole. EndsAt(e, L, P) says that extent e ends right
//   before logical block L and physical block P, so growing it by one block would map L to P.
//   Write the body of Insert(es, L, P), which maps the hole L to the physical block P. Prove
//   InsertOK: the result is Sorted and maps L to P and every other block as before. Prove
//   MergeNoLonger: when some extent EndsAt L and P, Insert grows it instead of adding a new
//   extent, so the list gets no longer (a merge, as ext4 does to keep extent lists short). If the
//   next extent also starts right after L and P, ext4 joins all three into one extent and the list
//   gets shorter: the spec allows that three-way merge and does not require it. Both lemmas carry
//   {:induction false}, which turns off Dafny's automatic induction: without it, Dafny would
//   supply the induction hypothesis itself and the lemmas would need no proof.
//
// GUIDE
//   Entries R1–R3, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function and each lemma below have a SKELETON: the order in which those entries are used.

/* SKELETON · Insert
  Insert has no ensures: the two lemmas below are its spec, so its mistakes show up there.
  It recurses on the front of es, as MapOf does, with one case per place L can be. Test them
  in this order:
  1. No extents: the answer is one new one-block extent, logical L to physical P.            R1
  2. The front extent EndsAt L and P: grow it by one block and keep the rest of es as it is.
     This is the merge; it is a stop case, with no recursive call.                            R1
  3. L lies before the front extent: put a new one-block extent in front of es. Also a stop
     case.                                                                                     R1
  4. Otherwise L lies after the front extent (L is a hole, so it is not inside it): keep the
     front extent and insert into the rest. The recursive call must meet Insert's requires at
     the rest; Dafny proves both parts by itself, because the front extent does not cover L.  R1
  Checkpoints (try them on a copy with tools/check-file <copy>, with both lemmas proved).
  Without case 2 (the merge falls through to case 4): "a postcondition could not be proved on
  this return path" in MergeNoLonger, related location its ensures; InsertOK still verifies.
  Case 2 testing only the logical end, es[0].lstart + es[0].len == L: that error in InsertOK,
  related location its second ensures (L now maps to the wrong physical block). Without case 3:
  that error in InsertOK, related location the first ensures and the ordering half of Sorted.
  The stub's placeholder es: that error in InsertOK, related location its second ensures.
*/

// BEGIN SPEC
datatype Option<T> = None | Some(v: T)
datatype Extent = Extent(lstart: nat, len: nat, pstart: nat)

ghost predicate Sorted(es: seq<Extent>) {
  (forall i: nat :: i < |es| ==> es[i].len > 0) &&
  (forall i: nat, j: nat :: i < j < |es| ==> es[i].lstart + es[i].len <= es[j].lstart)
}

function MapOf(es: seq<Extent>, l: nat): Option<nat>
  decreases |es|
{
  if |es| == 0 then None
  else if es[0].lstart <= l < es[0].lstart + es[0].len then Some(es[0].pstart + (l - es[0].lstart))
  else MapOf(es[1..], l)
}

predicate EndsAt(e: Extent, L: nat, P: nat) {
  e.lstart + e.len == L && e.pstart + e.len == P
}

function Insert(es: seq<Extent>, L: nat, P: nat): seq<Extent>
  requires Sorted(es) && MapOf(es, L) == None
// END SPEC
{
  if |es| == 0 then [Extent(L, 1, P)]
  else if EndsAt(es[0], L, P) then [Extent(es[0].lstart, es[0].len + 1, es[0].pstart)] + es[1..]
  else if L < es[0].lstart then [Extent(L, 1, P)] + es
  else [es[0]] + Insert(es[1..], L, P)
}

/* SKELETON · InsertOK
  1. Induction on es, the list Insert and MapOf peel from the front: when es is not empty,
     call InsertOK on es[1..]. That is the induction hypothesis, and its requires hold by
     themselves. The empty case needs no step.                                                R2
  2. Nothing else: with the hypothesis for es[1..], Dafny unfolds Insert and MapOf one step
     on each of Insert's cases and proves both ensures, the forall over every block l
     included. In the merge and "before" cases the call is not needed, and it does no harm.   R2
  Checkpoints (once Insert is written: with the stub's placeholder es, Insert(es, L, P) is es,
  so the first ensures holds with no step and only the second one fails). The empty body: three
  errors "a postcondition could not be proved on this return path", related locations the two
  halves of Sorted and the second ensures. The call without the test that es is not empty:
  "lower bound out of range" at es[1..].
*/

// BEGIN SPEC
lemma {:induction false} InsertOK(es: seq<Extent>, L: nat, P: nat)
  requires Sorted(es) && MapOf(es, L) == None
  ensures Sorted(Insert(es, L, P))
  ensures forall l: nat :: MapOf(Insert(es, L, P), l) == if l == L then Some(P) else MapOf(es, l)
// END SPEC
{
  if |es| > 0 {
    InsertOK(es[1..], L, P);
  }
}

/* SKELETON · MergeNoLonger
  1. The second requires says some extent of es EndsAt L and P, so es is not empty and es[0]
     is defined. If es[0] is that extent, Insert merges there (case 2) and the ensures holds
     with no step: return right there.                                                         R3
  2. Otherwise call MergeNoLonger on es[1..], the induction hypothesis. Its exists requires
     holds for es[1..]: the extent that ends at L comes later, and Dafny finds it (one index
     lower) by itself once the front case is excluded. You need not name the index.       R3, R2
  Checkpoints (once Insert is written: with the stub's placeholder es, |es| <= |es| holds, so
  the empty body verifies, and that says nothing about your proof). The empty body: "a
  postcondition could not be proved on this return path", related location the ensures. The
  call under "es is not empty" instead of the front test:
  "a precondition for this call could not be proved", related location the exists requires
  (when es[0] is the extent that ends at L, no later one need end there).
*/

// BEGIN SPEC
lemma {:induction false} MergeNoLonger(es: seq<Extent>, L: nat, P: nat)
  requires Sorted(es) && MapOf(es, L) == None
  requires exists i: nat :: i < |es| && EndsAt(es[i], L, P)
  ensures |Insert(es, L, P)| <= |es|
// END SPEC
{
  // WHY: when es[0] is the extent that ends at L, Insert merges there and stops; a call on
  // es[1..] in that case would need a later extent ending at L, and there is none.
  if EndsAt(es[0], L, P) { return; }
  MergeNoLonger(es[1..], L, P);
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Insert is written like MapOf: one case per place of L relative to the front extent, with
    stop cases that return at once and one recursive case (R1). Each lemma is an induction on es
    with one recursive call (R2); in MergeNoLonger the call goes only where the front extent is
    not the one that ends at L (R3, W1).
H2. Insert: [] gives one new extent; a front extent that EndsAt L and P grows by one; L before
    the front extent gives a new extent in front; otherwise keep the front one and Insert into
    es[1..]. InsertOK: the hypothesis for es[1..] whenever es is not empty. MergeNoLonger: stop
    when es[0] EndsAt L and P, else the hypothesis for es[1..].
H3. if |es| == 0 then [Extent(L, 1, P)]
    else if EndsAt(es[0], L, P) then [Extent(es[0].lstart, es[0].len + 1, es[0].pstart)] + es[1..]
    else if L < es[0].lstart then [Extent(L, 1, P)] + es
    else [es[0]] + Insert(es[1..], L, P)
    InsertOK:        if |es| > 0 { InsertOK(es[1..], L, P); }
    MergeNoLonger:   if EndsAt(es[0], L, P) { return; }  MergeNoLonger(es[1..], L, P);
*/
