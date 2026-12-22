/* Guide for H139 (Capability revocation removes exactly the descendants).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    `var` line asks whether that line is accepted at all.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/20_processes_and_scheduling/H139_capability_revocation_cdt/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H139` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (posts on a message board,
  not caps in a CSpace).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, datatypes, maps and
`m[k]`, sets, `forall`/`exists`, `var x :| P(x);`) and M247's fuel function and fuel induction.
*/
module H139Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A message board b maps post ids to posts. A post has an author and replies to another post
  // (replyTo), or opens a thread (replyTo == -1). level is how deeply the post is nested: 0 for
  // an opening post, one more than the post it replies to. It is a ghost field: the board
  // software never shows it, only proofs read it.
  datatype Post = Post(author: int, replyTo: int, ghost level: nat)

  type Board = map<int, Post>

  // Above(b, p, n): from post p, go up the replyTo links at most n times (fewer at an opening
  // post or at an id that is not on the board).
  ghost function Above(b: Board, p: int, n: nat): int
    decreases n
  {
    if n == 0 || p !in b || b[p].replyTo == -1 then p
    else Above(b, b[p].replyTo, n - 1)
  }

  // Tidy(b): ids are >= 0, and every reply's target is on the board, one level up.
  ghost predicate Tidy(b: Board)
  {
    forall p :: p in b ==>
      && p >= 0
      && (b[p].replyTo == -1 ==> b[p].level == 0)
      && (b[p].replyTo != -1 ==> b[p].replyTo in b && b[p].level == b[b[p].replyTo].level + 1)
  }

  // Under(b, t, p): going up from p reaches t (p itself counts).
  ghost predicate Under(b: Board, t: int, p: int)
  {
    exists n: nat :: Above(b, p, n) == t
  }

  // Unanswered(b, k): no post replies to k.
  ghost predicate Unanswered(b: Board, k: int)
  {
    forall p :: p in b ==> b[p].replyTo != k
  }

  // SameLinks(b, b'): the same posts with the same replyTo links (authors may differ).
  ghost predicate SameLinks(b: Board, b': Board)
  {
    b'.Keys == b.Keys && forall x :: x in b ==> b'[x].replyTo == b[x].replyTo
  }

  // ==== Part R ===============================================================================

  // R1 · `decreases n` on a lemma changes the CONTEXT: it names the measure, and Dafny's
  // automatic induction then assumes the lemma's own ensures at every smaller n (for every
  // value of the other parameters). A lemma about a fuel function then verifies with an empty
  // body. Without the clause the default measure is the parameters in order (b first), and the
  // automatic induction does not give the hypothesis at the parent post with n - 1.
  lemma R1_AboveOnBoard(b: Board, p: int, n: nat)
    requires Tidy(b) && p in b
    ensures Above(b, p, n) in b
    decreases n                                  // ◀ R1
  {
    // ? assert n > 0 && b[p].replyTo != -1 ==> Above(b, b[p].replyTo, n - 1) in b;
  }

  // R2 · `forall n: nat ensures A(n) == B(n) { L(n); }` changes the CONTEXT: afterwards the
  // equality is known at EVERY fuel n. A predicate that hides `exists n` (Under) needs exactly
  // that: Dafny proves `Under(b', t, p) <==> Under(b, t, p)` once the two Above terms agree at
  // every n, and not from the lemma alone, which is about one n. LinksKeep is the one-n fact
  // (R1's shape: decreases n, empty body).
  lemma LinksKeep(b: Board, b': Board, p: int, n: nat)
    requires SameLinks(b, b')
    ensures Above(b', p, n) == Above(b, p, n)
    decreases n
  {
  }

  lemma R2_SameUnder(b: Board, b': Board, t: int, p: int)
    requires SameLinks(b, b')
    ensures Under(b', t, p) <==> Under(b, t, p)
  {
    // ? assert Under(b', t, p) <==> Under(b, t, p);
    forall n: nat
      ensures Above(b', p, n) == Above(b, p, n)
    {
      LinksKeep(b, b', p, n);                    // ◀ R2
    }
  }

  // R3 · a witness for an `exists n`. `var n: nat :| Above(b, p, n) == t;` turns the known
  // Under(b, t, p) into a fuel n you can use. Dafny never invents a witness: to show that a
  // reply k of p is Under t too, assert the fact at the concrete fuel n + 1 (one more link: k's
  // first step goes to p). That puts the term in the proof, and the `exists` follows.
  lemma R3_ReplyIsUnder(b: Board, t: int, p: int, k: int)
    requires Under(b, t, p) && k in b && b[k].replyTo == p && p != -1
    ensures Under(b, t, k)
  {
    var n: nat :| Above(b, p, n) == t;
    // ? assert exists m: nat :: Above(b, k, m) == t;
    assert Above(b, k, n + 1) == t;              // ◀ R3
  }

  // R4 · `set x | x in b && P(x)` changes the CONTEXT: y is a member exactly when y in b and
  // P(y). The range must bound x: `x in b` (the board's keys) does; a ghost predicate such as
  // Under alone does not, and the line is rejected. Membership of a given p, and so "the set is
  // not empty", is known only once the term `p in S` is in the proof: assert it.
  lemma R4_Some(b: Board, t: int, p: int)
    requires p in b && Under(b, t, p)
    ensures (set x | x in b && Under(b, t, x)) != {}
  {
    // ? var T := set x | Under(b, t, x);
    var S := set x | x in b && Under(b, t, x);
    assert p in S;                               // ◀ R4
  }

  // R5 · a lemma that RETURNS a maximum, by recursion on a finite set: pick x in S with :|; if
  // S is {x}, x is the answer; otherwise recurse on S - {x} (smaller, so the default measure
  // decreases; nonempty, so the recursive call's requires holds) and keep the larger. The
  // ensures `forall y :: y in S ==> y <= m` has only `y in S` to match, so Dafny does not split
  // S into x and S - {x} by itself: the assert does. (When the bound mentions a map lookup on
  // y, as `cs[y].depth`, that term also matches and the split is found without the assert.)
  lemma R5_Newest(S: set<int>) returns (m: int)
    requires S != {}
    ensures m in S && forall y :: y in S ==> y <= m
  {
    var x :| x in S;
    if S == {x} {
      m := x;
    } else {
      var m' := R5_Newest(S - {x});
      // ? var bad := R5_Newest(S);
      assert forall y :: y in S ==> y == x || y in S - {x};   // ◀ R5
      m := if x > m' then x else m';
    }
  }

  // R6 · `b - {k}` (map minus a set of keys) changes the CONTEXT: k is no longer a key, every
  // other key keeps its membership and its value, and when k was a key the size drops by one.
  // Removing a post keeps the board Tidy only when nothing replies to it: otherwise a reply
  // would point at a missing post.
  lemma R6_Remove(b: Board, k: int)
    requires Tidy(b) && k in b
    requires Unanswered(b, k)                    // ◀ R6
    ensures Tidy(b - {k})
  {
    // ? assert k !in b - {k};
    // ? assert forall x :: x in b && x != k ==> x in b - {k} && (b - {k})[x] == b[x];
    // ? assert |b - {k}| < |b|;
  }

  // R7 · a `ghost method` with `while exists x :: P(x)` changes the GOAL LIST. In a ghost method
  // every statement is ghost, so the guard and `:|` may call a ghost predicate. (In a compiled
  // method such a guard makes the loop body a ghost context, and the assignment to b' there is
  // rejected. This guard, bounded by b', would compile; the exercise's, which calls Desc, would
  // not.) Inside the body the guard is known, so `var x :| P(x);` needs no proof of existence;
  // after the loop its negation is known. Dafny guesses no measure for such a guard: write
  // `decreases |b'|` when each pass deletes a key.
  ghost method R7_Purge(b: Board, a: int) returns (b': Board)
    ensures forall x :: x in b' ==> x in b && b'[x] == b[x] && b[x].author != a
    ensures forall x :: x in b && b[x].author != a ==> x in b'
  {
    b' := b;
    while exists x :: x in b' && b'[x].author == a
      invariant forall x :: x in b' ==> x in b && b'[x] == b[x]
      invariant forall x :: x in b && b[x].author != a ==> x in b'
      decreases |b'|                             // ◀ R7
    {
      // ? var y :| y in b' && b'[y].author == a;
      var x :| x in b' && b'[x].author == a;
      b' := b' - {x};
    }
    // ? assert forall x :: !(x in b' && b'[x].author == a);
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R5 + R3: on a Tidy board where every reply has a larger id than the post it
  // answers (ids grow over time), the newest post under t has no replies. Collect the posts
  // under t (R4: bounded by the board, not empty because of p), take the largest id (R5), and
  // name its fuel n. If some post k replied to it, k would be under t too, with fuel n + 1
  // (R3), and newer: a contradiction with R5's ensures, once `k in S` is written (R5's forall
  // matches only `y in S`, as in R4).
  lemma W1_NewestUnder(b: Board, t: int, p: int) returns (m: int)
    requires Tidy(b) && p in b && Under(b, t, p)
    requires forall q :: q in b && b[q].replyTo != -1 ==> b[q].replyTo < q
    ensures m in b && Under(b, t, m) && Unanswered(b, m)
  {
    var S := set x | x in b && Under(b, t, x);
    assert p in S;                               // ◀ W1
    m := R5_Newest(S);
    var n: nat :| Above(b, m, n) == t;
    forall k | k in b
      ensures b[k].replyTo != m
    {
      if b[k].replyTo == m {
        // ? assert k in S;
        assert Above(b, k, n + 1) == t;          // ◀ W1
        assert k in S;                           // ◀ W1
      }
    }
  }
}
