// H139 | Capability revocation removes exactly the descendants | 45-90 min | ghost method, while-exists loop, map removal, fuel-indexed recursive function, decreases on a lemma, forall statement, witness, set comprehension over map keys, maximum of a finite set, recursion on a set, ghost datatype field, milestones, capabilities, seL4, processes
// GOAL
//   seL4-style capabilities, as in M247. A capability (cap) names a kernel object obj (a
//   thread, an IPC endpoint, a page of memory, ...; here just an int) and carries a set of
//   rights over it, drawn from R (read), W (write) and G (grant). A CSpace cs
//   maps cap ids (ints >= 0) to caps. Each cap records its parent, the cap it was minted from
//   (-1 for an original cap), so the caps form the capability derivation tree (CDT). Each cap
//   also carries depth, its number of parent links up to its original cap: a ghost field, kept
//   only for the proof (seL4 stores no depth). Up(cs, c, n) follows parent links from c at most
//   n times (n is the fuel), stopping early at an original cap or at an id not in cs. WF(cs):
//   every id is >= 0; an original cap has depth 0; a minted cap's parent is in cs, and the cap
//   has its parent's depth plus one, its parent's obj, and a subset of its parent's rights.
//   Desc(cs, c, d): d is a descendant of c, a cap other than c that reaches c by parent links.
//   NoChild(cs, k): no cap in cs has parent k (k is a leaf). After(cs, del) deletes the ids
//   del[0], del[1], ... from cs in that order, and LeafByLeaf(cs, del) says each of them is in
//   the CSpace and has no children at the moment it is deleted.
//   Write Revoke(cs, c), seL4's cteRevoke on this subset. It returns the new CSpace cs' and the
//   order del of its deletions. It deletes exactly the descendants of c: every other cap of cs,
//   c included, stays with its entry unchanged, and cs' is WF. Revoke is not one atomic step:
//   cteRevoke deletes one cap per iteration and may be preempted between two of them (the
//   kernel lock, which keeps everything else from running, is released there), so every
//   CSpace in between is a state the rest of the system sees. In this subset the only way to
//   delete is M247's Delete, which removes a leaf, so Revoke must work bottom-up: LeafByLeaf
//   says del is a run of Delete steps. Real seL4 works top-down instead. It keeps the CDT as
//   the MDB (mapping database), a list of caps in depth-first order; each iteration deletes
//   the cap right after c in that list (a child of c, which may have children of its own) and
//   reparents that cap's children to c. Revoke is a ghost method: its loop asks a ghost
//   question (is a descendant of c left?), so it is the specification-level model of the
//   operation. Named subset: rights {R, W, G}, Delete of leaves, Revoke; no badges, no untyped
//   memory, no CNode slots, no MDB, and Mint only as the history that built cs.
//   The MILESTONEs below Revoke are optional lemmas; the SKELETON uses them in order.
//
// GUIDE
//   Entries R1–R7, W1: one per construct, each an experiment (toggle its step, see the error it
//   fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Revoke has a SKELETON: the order in which those entries are used, milestones first.

// BEGIN SPEC
// Access rights: read, write, grant.
datatype Right = R | W | G

// A capability: its object, its rights, the cap it was minted from (-1: an original), and its
// depth in the derivation tree (ghost: only the proof reads it).
datatype Cap = Cap(obj: int, rights: set<Right>, parent: int, ghost depth: nat)

// The CSpace: cap id -> cap.
type CSpace = map<int, Cap>

// The ancestor reached from c by at most n parent links.
ghost function Up(cs: CSpace, c: int, n: nat): int
  decreases n
{
  if n == 0 || c !in cs || cs[c].parent == -1 then c else Up(cs, cs[c].parent, n - 1)
}

// Well-formed CDT: ids >= 0; originals at depth 0; a minted cap one deeper than its parent,
// which is present, with the parent's object and at most the parent's rights.
ghost predicate WF(cs: CSpace)
{
  forall c :: c in cs ==>
    && c >= 0
    && (cs[c].parent == -1 ==> cs[c].depth == 0)
    && (cs[c].parent != -1 ==>
          && cs[c].parent in cs
          && cs[c].depth == cs[cs[c].parent].depth + 1
          && cs[c].obj == cs[cs[c].parent].obj
          && cs[c].rights <= cs[cs[c].parent].rights)
}

// d is a descendant of c: a cap other than c from which parent links lead to c.
ghost predicate Desc(cs: CSpace, c: int, d: int)
{
  d in cs && d != c && exists n: nat :: Up(cs, d, n) == c
}

// No cap in cs was minted from k: k is a leaf (the guard of a Delete step).
ghost predicate NoChild(cs: CSpace, k: int)
{
  forall x :: x in cs ==> cs[x].parent != k
}

// cs after deleting del[0], del[1], ... in that order.
ghost function After(cs: CSpace, del: seq<int>): CSpace
  decreases |del|
{
  if del == [] then cs else After(cs, del[..|del| - 1]) - {del[|del| - 1]}
}

// Every deletion in del removes a cap that is present and has no children at that moment.
ghost predicate LeafByLeaf(cs: CSpace, del: seq<int>)
  decreases |del|
{
  || del == []
  || (&& LeafByLeaf(cs, del[..|del| - 1])
      && del[|del| - 1] in After(cs, del[..|del| - 1])
      && NoChild(After(cs, del[..|del| - 1]), del[|del| - 1]))
}
// END SPEC

/* SKELETON · Revoke
  The plan, bottom-up as this subset's Delete demands: while c still has a descendant,
  delete one that is a leaf. Prove the milestones below Revoke first, in this order; Revoke's
  loop uses them.
  1. UpStable: deleting a leaf k changes Up from no other cap x, at any fuel n (the path up
     from x never steps onto k: that would mean standing on a child of k). Induction on n:
     add `decreases n`, and Dafny's automatic induction needs no other step. (An explicit
     recursive call at x's parent with fuel n - 1 works too, and needs the same clause.)     R1
  2. Deeper: in a WF CSpace, a cap d whose path reaches c is c itself or strictly deeper
     than c. Same shape as step 1: `decreases n`, no other step.                             R1
  3. DescStable: the same leaf deletion keeps "x is a descendant of c" for every x other than
     k (when k is not c). Desc hides an `exists n`: one forall statement over n, calling
     step 1 in its body.                                                                     R2
  4. Deepest: a member of a nonempty set S of cap ids with the greatest depth. Recursion on
     the set: pick x in S with :|; if S is {x}, that is the answer; otherwise recurse on
     S - {x} and keep the deeper of x and the result. R5's split assert is not needed here
     (the bound mentions cs[x].depth, which Dafny matches too): no step beyond R5's shape.  R5
  5. LeafDesc: if c has a descendant, some descendant d of c has no children. Take the set of
     c's descendants (a comprehension bounded by the keys of cs), show it is nonempty with the
     descendant the requires promises, and let d be its deepest member (step 4). Then a
     forall statement over every cap k of cs: if k's parent were d, k would be a descendant of
     c (name d's fuel n with :|, then give k the witness n + 1), and deeper than d. Step 2 at
     d is what rules out k == c. Nothing else is needed: the contradiction with step 4 is
     found by Dafny. (The witness unfolds Up once at k, through k's parent d; that d is not
     -1, the "original" mark, follows from WF, whose ids are >= 0. Dafny uses it unasked.)
                                                                                      R4, R3, W1
  6. Revoke: start from cs, [] and loop while some descendant of c is still in cs' (a ghost
     method may test a ghost `exists`). In the body, d := LeafDesc(cs', c), then append d to
     del and delete d from cs'. Termination: decreases |cs'|; that the size drops needs no
     step (Dafny knows |m - {k}| < |m| for a key k).                                    R7, R6
  7. The invariants, by role (the formulas are yours; HINTS H3, at the end of this file, has
     them):
       cs' is WF (no step: deleting a leaf keeps it, R6);
       every cap of cs' is a cap of cs with the same entry;
       every cap of cs that is not a descendant of c is still in cs' (this one also gives
         c in cs', which LeafDesc requires, since Desc excludes c: no extra invariant);
       the lesson: something that lets "descendant of c" be read in cs' or in the original cs
         interchangeably. Step 3 keeps it, through one forall statement (R2) over the caps x
         of cs' - {d}, placed in the body before the deletion. Its ensures is DescStable's
         with cs' in the place of cs: Desc(cs' - {d}, c, x) <==> Desc(cs', c, x);
       del is the run so far: LeafByLeaf and After (no step: Dafny unfolds both at del + [d]).
     After the loop, the postconditions follow with no step.
  Checkpoints. Try each on a copy of your finished file with `tools/check-file <copy>` (one
  change at a time, the rest as solved).
  - The stub as given: 16 errors. Revoke: 5, "a postcondition could not be proved on this
    return path" at its `{` for four parts of its ensures, and "out-parameter 'del', which is
    subject to definite-assignment rules, might be uninitialized at this return point".
    UpStable, Deeper, DescStable: the postcondition message once each. Deepest: 3, the two
    halves of its ensures and the same out-parameter message for 'm'. LeafDesc: 5, the three
    parts of Desc (related locations inside Desc), NoChild, and the out-parameter message
    for 'd'.
  - UpStable with the recursive call but without `decreases n`: 2 errors at the call, "cannot
    prove termination; try supplying a decreases clause" and "decreases expression at index 2
    must be bounded below by 0" (the default measure is the parameters in order, and x, which
    comes before n, changes). Deeper the same way: 1 error, the termination message. With
    `decreases n` and no call, both verify (automatic induction).
  - DescStable without its forall statement: 1 error, the postcondition message at its `{`.
    With the forall statement but no UpStable call in it: 1 error, "possible violation of
    postcondition of forall statement".
  - Deepest that always recurses (no `if S == {x}` case): 1 error, "a precondition for this
    call could not be proved" at the recursive call (related location S != {}).
  - LeafDesc without `assert d0 in S;`: 1 error, the precondition message at the Deepest call.
    Without the witness assert, or without the Deeper call at d: 1 error, "possible violation
    of postcondition of forall statement" at `ensures cs[k].parent != d`. The comprehension
    written `set x | Desc(cs, c, x)`: rejected before verification, "the result of a set
    comprehension must be finite, but Dafny's heuristics can't figure out how to produce a
    bounded set of values for 'x'".
  - Revoke without the forall statement in the body, or with it after the deletion: 1 error,
    "this invariant could not be proved to be maintained by the loop", on the lesson invariant.
  - Revoke picking any descendant (`var d :| Desc(cs', c, d);`) instead of LeafDesc: 1 error,
    "a precondition for this call could not be proved" at the DescStable call, related
    location NoChild's body.
  - Revoke without the lesson invariant: no clean error. Dafny searched until its time limit
    and reported "Verification of 'Revoke' timed out after 30 seconds": nothing links the
    guard's descendants in cs' to the postcondition's in cs.
  - Without `decreases |cs'|`: 1 error, "cannot prove termination; try supplying a decreases
    clause for the loop". Without the WF invariant: 2 errors, the postcondition WF(cs') and
    "a precondition for this call could not be proved" at LeafDesc (related location WF(cs)).
    Without "not a descendant: still in cs'": 2 errors, the postcondition
    `d in cs' <==> !Desc(cs, c, d)` and the LeafDesc precondition (related location
    `c in cs`). Without the frame invariant: 1 error, its postcondition. Without the run
    invariant: 2 errors, both halves of the first ensures.
*/

// BEGIN SPEC
ghost method Revoke(cs: CSpace, c: int) returns (cs': CSpace, del: seq<int>)
  requires WF(cs) && c in cs
  ensures LeafByLeaf(cs, del) && cs' == After(cs, del)
  ensures forall d :: d in cs ==> (d in cs' <==> !Desc(cs, c, d))
  ensures forall d :: d in cs' ==> d in cs && cs'[d] == cs[d]
  ensures WF(cs')
// END SPEC
{
  cs', del := cs, [];
  while exists d :: Desc(cs', c, d)
    invariant WF(cs')
    invariant forall d :: d in cs' ==> d in cs && cs'[d] == cs[d]
    invariant forall d :: d in cs && !Desc(cs, c, d) ==> d in cs'
    // WHY: the descendants of c are defined in cs, but the loop can only find them in cs'.
    // This invariant lets the guard and the postcondition speak about the same caps.
    invariant forall d :: d in cs' ==> (Desc(cs', c, d) <==> Desc(cs, c, d))
    invariant LeafByLeaf(cs, del) && cs' == After(cs, del)
    decreases |cs'|
  {
    // WHY: not just any descendant: only deleting a leaf keeps WF and the run LeafByLeaf, and
    // DescStable requires one.
    var d := LeafDesc(cs', c);
    forall x | x in cs' - {d}
      ensures Desc(cs' - {d}, c, x) <==> Desc(cs', c, x)
    {
      DescStable(cs', c, d, x);
    }
    del := del + [d];
    cs' := cs' - {d};
  }
}

// MILESTONE (optional: change or delete)
// Deleting a leaf k does not change the path up from any other cap.
lemma UpStable(cs: CSpace, k: int, x: int, n: nat)
  requires NoChild(cs, k) && x != k
  ensures Up(cs - {k}, x, n) == Up(cs, x, n)
  decreases n  // WHY: the call below changes x and n; only n shrinks
{
  if n > 0 && x in cs && cs[x].parent != -1 {
    // cs[x].parent != k, since k has no children
    UpStable(cs, k, cs[x].parent, n - 1);
  }
}

// MILESTONE (optional: change or delete)
// A path that reaches c starts at c or at a deeper cap.
lemma Deeper(cs: CSpace, c: int, d: int, n: nat)
  requires WF(cs) && d in cs && Up(cs, d, n) == c
  ensures d == c || (c in cs && cs[d].depth > cs[c].depth)
  decreases n
{
  if n > 0 && cs[d].parent != -1 {
    Deeper(cs, c, cs[d].parent, n - 1);
  }
}

// MILESTONE (optional: change or delete)
// Deleting a leaf k other than c keeps the descendants of c among the remaining caps.
lemma DescStable(cs: CSpace, c: int, k: int, x: int)
  requires NoChild(cs, k) && k != c && x != k
  ensures Desc(cs - {k}, c, x) <==> Desc(cs, c, x)
{
  // WHY: Desc hides `exists n`; equal paths at every n make the two exists agree.
  forall n: nat
    ensures Up(cs - {k}, x, n) == Up(cs, x, n)
  {
    UpStable(cs, k, x, n);
  }
}

// MILESTONE (optional: change or delete)
// A deepest member of a nonempty set of cap ids.
lemma Deepest(cs: CSpace, S: set<int>) returns (m: int)
  requires S != {} && S <= cs.Keys
  ensures m in S && forall x :: x in S ==> cs[x].depth <= cs[m].depth
{
  var x :| x in S;
  if S == {x} {
    m := x;
  } else {
    var m' := Deepest(cs, S - {x});  // S - {x} is nonempty here, and smaller
    m := if cs[x].depth > cs[m'].depth then x else m';
  }
}

// MILESTONE (optional: change or delete)
// If c has a descendant, it has one that is a leaf.
lemma LeafDesc(cs: CSpace, c: int) returns (d: int)
  requires WF(cs) && c in cs && exists d :: Desc(cs, c, d)
  ensures Desc(cs, c, d) && NoChild(cs, d)
{
  var S := set x | x in cs && Desc(cs, c, x);  // WHY: `x in cs` bounds the comprehension
  var d0 :| Desc(cs, c, d0);
  assert d0 in S;  // WHY: makes S != {} known (membership needs the term d0 in S)
  d := Deepest(cs, S);
  var n: nat :| Up(cs, d, n) == c;
  Deeper(cs, c, d, n);
  forall k | k in cs
    ensures cs[k].parent != d
  {
    if cs[k].parent == d {
      // WHY: the witness for k's `exists n`: k is a descendant of c, deeper than d
      assert Up(cs, k, n + 1) == c;
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A deepest descendant of c is a leaf: a child of it would be a deeper descendant (W1 is
    the same argument with post ids; R5 is the maximum). Deleting a leaf changes no other
    cap's path up (R1, R2), so while the loop deletes, the descendants of c that remain are
    the same caps as before. That is the invariant the loop needs (R7).
H2. UpStable and Deeper need only `decreases n` (R1). DescStable is one forall statement over
    the fuel n whose body calls UpStable (R2). LeafDesc: S is the set of c's descendants,
    bounded by the keys of cs (R4); name a member of it with :| and assert that it is in S
    before calling Deepest; then the forall statement over the caps k of cs gives a child of
    the deepest d the fuel n + 1 (R3, W1). Revoke's body: d from LeafDesc; before deleting d,
    a forall statement over the caps of cs' - {d} that calls DescStable at each (R2); then
    extend del and delete d. The invariants are those of SKELETON step 7.
H3. Loop body: var d := LeafDesc(cs', c);
               forall x | x in cs' - {d} ensures Desc(cs' - {d}, c, x) <==> Desc(cs', c, x)
                 { DescStable(cs', c, d, x); }
               del := del + [d];  cs' := cs' - {d};
    DescStable: forall n: nat ensures Up(cs - {k}, x, n) == Up(cs, x, n)
                  { UpStable(cs, k, x, n); }
    invariant WF(cs')
    invariant forall d :: d in cs' ==> d in cs && cs'[d] == cs[d]
    invariant forall d :: d in cs && !Desc(cs, c, d) ==> d in cs'
    invariant forall d :: d in cs' ==> (Desc(cs', c, d) <==> Desc(cs, c, d))
    invariant LeafByLeaf(cs, del) && cs' == After(cs, del)
    decreases |cs'|
    LeafDesc: var S := set x | x in cs && Desc(cs, c, x);
      var d0 :| Desc(cs, c, d0);  assert d0 in S;  d := Deepest(cs, S);
      var n: nat :| Up(cs, d, n) == c;  Deeper(cs, c, d, n);
      forall k | k in cs ensures cs[k].parent != d
        { if cs[k].parent == d { assert Up(cs, k, n + 1) == c; } }
*/
