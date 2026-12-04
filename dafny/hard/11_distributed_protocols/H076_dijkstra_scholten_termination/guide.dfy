/* Guide for H076 (No false termination detection).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/11_distributed_protocols/H076_dijkstra_scholten_termination/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H076` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a club, not a protocol).
Assumed: Dafny basics, and M127 and E108: a protocol as a ghost state machine, the three
obligations of an inductive invariant, splitting Next with `if exists … { var … :| …; }`, and
induction over the indices of a behavior.
*/
module H076Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Who is one of three people, 0, 1 and 2.
  // Part R1 and W1: a club. Person 0 founded it; any other person x is a member when it has a
  // sponsor (sponsor[x] != -1). The ghost fields record joining order: a person who joins gets
  // stamp next, and next grows by 1.
  type Who = x: int | 0 <= x < 3

  datatype Club = Club(sponsor: seq<int>, ghost stamp: seq<nat>, ghost next: nat)

  ghost predicate WFc(c: Club)
  {
    |c.sponsor| == 3 && |c.stamp| == 3 && forall x: Who :: -1 <= c.sponsor[x] < 3
  }

  ghost predicate In(c: Club, x: Who)
    requires WFc(c)
  {
    x == 0 || c.sponsor[x] != -1
  }

  // Part R2: a 3 x 3 table g of counts (g[a][b] is a nat) and Col(g, b), the sum of column b,
  // written out term by term.
  ghost function Col(g: seq<seq<nat>>, b: Who): int
    requires |g| == 3 && forall a: Who :: |g[a]| == 3
  {
    g[0][b] + g[1][b] + g[2][b]
  }

  // ==== Part R ===============================================================================

  // R1 · a ghost stamp that decreases along every pointer changes the CONTEXT: following sponsor
  // pointers, the stamp goes down at each step, so the pointers cannot go round in a circle.
  // With three people the verifier does the case analysis by itself (take the member with the
  // least stamp: its sponsor can only be the founder). Here: sponsors are members, and the
  // founder sponsors nobody, so nobody but the founder is a member. Without the stamps, 1 and 2
  // could sponsor each other.
  lemma R1_founderAlone(c: Club)
    requires WFc(c)
    requires forall x: Who :: c.sponsor[x] != -1 ==> In(c, c.sponsor[x])
    requires forall x: Who :: c.sponsor[x] != -1 ==> c.stamp[c.sponsor[x]] < c.stamp[x]   // ◀ R1
    requires forall x: Who :: c.sponsor[x] != 0
    ensures forall x: Who :: x != 0 ==> c.sponsor[x] == -1
  {
    // ? assert !(c.sponsor[1] == 2 && c.sponsor[2] == 1);
  }

  // R2 · `assert tot[b] <= 0;` changes the CONTEXT. A known `forall` (here the requires
  // tot[b] == Col(g, b)) is used only at terms already in the proof: the verifier does not try
  // every b. The goal g[a][b] == 0 mentions no tot[_] and no Col(_, _), so the forall is never
  // used. Asserting any fact that mentions tot[b] puts that term in, the forall fires at b, and
  // Col(g, b) <= 0 with nat entries gives every entry of column b. Inside a forall statement,
  // the assert runs once for each a and b.
  lemma R2_instantiate(g: seq<seq<nat>>, tot: seq<int>)
    requires |g| == 3 && (forall a: Who :: |g[a]| == 3) && |tot| == 3
    requires forall b: Who :: tot[b] == Col(g, b)
    requires forall b: Who :: tot[b] <= 0
    ensures forall a: Who, b: Who :: g[a][b] == 0
  {
    forall a: Who, b: Who
      ensures g[a][b] == 0
    {
      // ? assert g[a][b] == 0;
      assert tot[b] <= 0;   // ◀ R2
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 on a machine, one lemma per kind of step. Join(p, q): a non-member p joins with
  // member q as sponsor, and gets stamp next. Leave(p): a member whom nobody names as sponsor
  // leaves. ClubInv keeps R1's facts. The stamp order alone is not inductive: Join gives p the
  // stamp next, and q's stamp must be below it. The last conjunct says so (every member's stamp
  // is below next). Comment it out: the Join lemma fails, and the related location is the
  // conjunct that Join could no longer keep (the stamp order), not the one that is missing.
  ghost predicate Join(c: Club, c': Club, p: Who, q: Who)
  {
    && WFc(c)
    && p != 0 && c.sponsor[p] == -1 && In(c, q)
    && c' == c.(sponsor := c.sponsor[p := q], stamp := c.stamp[p := c.next], next := c.next + 1)
  }

  ghost predicate Leave(c: Club, c': Club, p: Who)
  {
    && WFc(c)
    && p != 0 && c.sponsor[p] != -1 && (forall x: Who :: c.sponsor[x] != p)
    && c' == c.(sponsor := c.sponsor[p := -1])
  }

  ghost predicate ClubInv(c: Club)
  {
    && WFc(c)
    // a sponsor is a member
    && (forall x: Who :: c.sponsor[x] != -1 ==> In(c, c.sponsor[x]))
    // a sponsor joined before the person it sponsors
    && (forall x: Who :: c.sponsor[x] != -1 ==> c.stamp[c.sponsor[x]] < c.stamp[x])
    // every member's stamp is below next
    && (forall x: Who :: In(c, x) ==> c.stamp[x] < c.next)   // ◀ W1
  }

  lemma W1_join(c: Club, c': Club, p: Who, q: Who)
    requires ClubInv(c) && Join(c, c', p, q)
    ensures ClubInv(c')
  {
    // ? assert c.stamp[q] < c'.stamp[p];
  }

  lemma W1_leave(c: Club, c': Club, p: Who)
    requires ClubInv(c) && Leave(c, c', p)
    ensures ClubInv(c')
  {
  }
}
