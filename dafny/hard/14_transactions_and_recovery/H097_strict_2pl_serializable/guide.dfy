/* Guide for H097 (Strict 2PL orders conflicts by commit).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/14_transactions_and_recovery/H097_strict_2pl_serializable/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H097` runs every experiment and prints what it says.
    To try a SKELETON checkpoint, edit a copy of solution.dfy and run `tools/check-file <copy>`.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a counter machine, and the
pairs of a sorted sequence).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and `match`, sequences and slices,
maps, sets, `exists`/`forall`), and from M165 and M166: forall statements, mentioning a term so a
`forall` fact fires, and induction by a recursive lemma call.
*/
module H097Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A counter machine (R1, R2, W1). A command is Add(d), Sub(d) or Clear. Run(s) replays the
  // commands s from 0. Like most replay functions it peels off the LAST command: Run(s) is Do
  // applied to Run(s[..|s| - 1]) and the last command. Guarded(s): every Sub(d) runs only when
  // the counter is at least d.
  datatype Cmd = Add(d: nat) | Sub(d: nat) | Clear

  function Do(v: int, c: Cmd): int {
    match c
    case Add(d) => v + d
    case Sub(d) => v - d
    case Clear => 0
  }

  function Run(s: seq<Cmd>): int {
    if |s| == 0 then 0 else Do(Run(s[..|s| - 1]), s[|s| - 1])
  }

  ghost predicate Guarded(s: seq<Cmd>) {
    forall n :: 0 <= n < |s| ==> (s[n].Sub? ==> s[n].d <= Run(s[..n]))
  }

  // Colour tags (R3). m[x] == c says item x has colour c. Tag(m, x) reads it, -1 for no colour.
  // Unique(m): no two items share a colour. Drop(m, c) takes colour c off every item.
  function Tag(m: map<nat, nat>, x: nat): int {
    if x in m then m[x] else -1
  }

  ghost predicate Unique(m: map<nat, nat>) {
    forall x: nat, y: nat :: x != y && Tag(m, x) >= 0 ==> Tag(m, y) != Tag(m, x)
  }

  function Drop(m: map<nat, nat>, c: nat): map<nat, nat> {
    map x | x in m && m[x] != c :: m[x]
  }

  // Sign changes (R4). StaysLow (given, proved): if s starts at or below 0 and never steps from
  // at-or-below 0 to above 0 in its first n entries, entry n - 1 is still at or below 0.
  lemma StaysLow(s: seq<int>, n: nat)
    requires 0 < n <= |s| && s[0] <= 0
    requires forall c :: 0 <= c < n - 1 ==> !(s[c] <= 0 < s[c + 1])
    ensures s[n - 1] <= 0
  {
    if n > 1 {
      StaysLow(s, n - 1);
    }
  }

  // Sorted pairs (R5, W2). Sorted(s): each entry is at most the next. SortedAt (given, proved):
  // then any earlier entry is at most any later one. Pairs(s): the pairs of values at positions
  // i < j. Steps(s): the same, for the pairs of DIFFERENT values only.
  ghost predicate Sorted(s: seq<nat>) {
    forall k :: 0 <= k < |s| - 1 ==> s[k] <= s[k + 1]
  }

  lemma SortedAt(s: seq<nat>, i: nat, j: nat)
    requires Sorted(s) && i <= j < |s|
    ensures s[i] <= s[j]
  {
    if i < j {
      SortedAt(s, i, j - 1);
    }
  }

  ghost function Pairs(s: seq<nat>): set<(nat, nat)> {
    set i, j | 0 <= i < j < |s| :: (s[i], s[j])
  }

  ghost function Steps(s: seq<nat>): set<(nat, nat)> {
    set i, j | 0 <= i < j < |s| && s[i] != s[j] :: (s[i], s[j])
  }

  // Positions (R6). Where(s, x): a position of x in s, or |s| when x is not in s. Distinct(s):
  // no value appears twice.
  ghost function Where(s: seq<nat>, x: nat): nat {
    if exists c :: 0 <= c < |s| && s[c] == x then var c :| 0 <= c < |s| && s[c] == x; c else |s|
  }

  ghost predicate Distinct(s: seq<nat>) {
    forall a, b :: 0 <= a < b < |s| ==> s[a] != s[b]
  }

  // Scores (R7, W2). Climbs(P, q): q follows pairs of P. Ascend (given, proved): when every pair
  // of P raises a score f, the score of a climb's last entry is at least its first's.
  // Score(x): the last decimal digit of x.
  ghost predicate Climbs(P: set<(nat, nat)>, q: seq<nat>) {
    forall k :: 0 <= k < |q| - 1 ==> (q[k], q[k + 1]) in P
  }

  lemma Ascend(P: set<(nat, nat)>, f: nat -> nat, q: seq<nat>)
    requires forall x | x in P :: f(x.0) < f(x.1)
    requires |q| >= 1 && Climbs(P, q)
    ensures f(q[0]) <= f(q[|q| - 1])
  {
    if |q| > 1 {
      assert (q[0], q[1]) in P;
      Ascend(P, f, q[1..]);
    }
  }

  ghost function Score(x: nat): nat { x % 10 }

  // ==== Part R ===============================================================================

  // R1 · `assert s[..n][..n - 1] == s[..n - 1];` changes the CONTEXT. Run(s[..n]) unfolds to
  // Do(Run(s[..n][..n - 1]), …): the prefix of the PREFIX. That is s[..n - 1], but the verifier
  // does not see it by itself. The assert makes it compare the two sequences element by element
  // (extensionality), and afterwards Run(s[..n]) is Do(Run(s[..n - 1]), s[n - 1]).
  lemma R1_unfold(s: seq<Cmd>, n: nat)
    requires 0 < n <= |s|
    ensures Run(s[..n]) == Do(Run(s[..n - 1]), s[n - 1])
  {
    // ? assert Run(s[..n]) == Do(Run(s[..n][..n - 1]), s[n - 1]);
    assert s[..n][..n - 1] == s[..n - 1];   // ◀ R1
  }

  // R2 · a recursive call `L(s, n - 1);` changes the CONTEXT: the induction hypothesis, L's
  // ensures at the prefix one shorter. A fact about EVERY prefix s[..n] of a replay goes by
  // induction on n: n = 0 is the start state; for n > 0, the call gives the fact at n - 1, R1
  // unfolds the last command, and the guard at n - 1 (here Guarded) covers that command.
  // {:induction false} turns off Dafny's own induction, so the call is what you watch.
  lemma {:induction false} R2_prefix(s: seq<Cmd>, n: nat)
    requires Guarded(s) && n <= |s|
    ensures Run(s[..n]) >= 0
  {
    if n > 0 {
      // ? assert Run(s[..n - 1]) >= 0;
      R2_prefix(s, n - 1);                    // ◀ R2
      assert s[..n][..n - 1] == s[..n - 1];
    }
  }

  // R3 · in a forall statement that proves a `forall` about a NEW map (Unique(Drop(m, c))),
  // `var a, b := Tag(m, x), Tag(m, y);` changes the CONTEXT. The old fact Unique(m) is used only
  // at terms Tag(m, _); the goal has only Tag(Drop(m, c), _). The mention puts the old map's
  // terms in, at the forall statement's own x and y, and Unique(m) fires there (M165).
  lemma R3_mention(m: map<nat, nat>, c: nat)
    requires Unique(m)
    ensures Unique(Drop(m, c))
  {
    forall x: nat, y: nat | x != y && Tag(Drop(m, c), x) >= 0
      ensures Tag(Drop(m, c), y) != Tag(Drop(m, c), x)
    {
      // ? assert Tag(Drop(m, c), x) == Tag(m, x);
      var a, b := Tag(m, x), Tag(m, y);       // ◀ R3
    }
  }

  // R4 · `if forall c :: R(c) ==> !P(c) { … }` proves an `exists c :: R(c) && P(c)` goal by
  // contradiction, and changes the GOAL LIST. Outside the branch the negated condition is the
  // exists, so that path needs nothing. Inside, the condition is known and the ensures is still a
  // goal: reach a contradiction there, usually with a lemma whose requires IS the condition (here
  // StaysLow). Then false is known and the branch is done.
  lemma R4_contra(s: seq<int>)
    requires |s| >= 2 && s[0] <= 0 < s[|s| - 1]
    ensures exists c :: 0 <= c < |s| - 1 && s[c] <= 0 < s[c + 1]
  {
    if forall c :: 0 <= c < |s| - 1 ==> !(s[c] <= 0 < s[c + 1]) {
      // ? assert s[|s| - 1] <= 0;
      StaysLow(s, |s|);                       // ◀ R4
      // ? assert false;
    }
  }

  // R5 · `var i, j :| 0 <= i < j < |s| && e == (s[i], s[j]);` changes the CONTEXT: it names two
  // positions behind a member e of the set comprehension Pairs(s). Membership already means such
  // positions exist; the names are what you need to call a lemma AT them (here SortedAt).
  lemma R5_name(s: seq<nat>, e: (nat, nat))
    requires Sorted(s) && e in Pairs(s)
    ensures e.0 <= e.1
  {
    // ? assert exists i, j :: 0 <= i < j < |s| && e == (s[i], s[j]);
    var i, j :| 0 <= i < j < |s| && e == (s[i], s[j]);
    SortedAt(s, i, j);                        // ◀ R5
  }

  // R6 · a ghost function that picks a witness, `if exists c :: P(c) then var c :| P(c); c else d`
  // (Where above), changes the CONTEXT wherever it is used: when the exists holds, P(Where(..)) is
  // known. Which witness it picks is not: to know that Where(s, x) is a GIVEN position c, P must
  // have only one solution. Here that is Distinct(s), the step.
  lemma R6_choice(s: seq<nat>, x: nat, c: nat)
    requires c < |s| && s[c] == x
    requires Distinct(s)                      // ◀ R6
    ensures Where(s, x) == c
  {
    // ? assert s[Where(s, x)] == x;
  }

  // The guard is what makes the pick legal: `var c :| P(c)` is allowed only where exists c ::
  // P(c) is known. With no fact about x, it is not, so Where needs its else-branch.
  lemma R6_guard(s: seq<nat>, x: nat)
  {
    // ? var c :| 0 <= c < |s| && s[c] == x;
    // ? assert x in s ==> s[Where(s, x)] == x;
  }

  // R7 · a lambda `x => Score(x)` passed for a parameter r: nat -> nat changes the GOAL of the
  // call: the requires about r(e.0) < r(e.1) becomes one about Score(e.0) < Score(e.1), because
  // the verifier applies the lambda by itself (beta reduction); so does the ensures it gives back.
  // A ghost function may appear in a lambda inside a lemma.
  lemma R7_lambda(E: set<(nat, nat)>, p: seq<nat>)
    requires forall e | e in E :: Score(e.0) < Score(e.1)
    requires |p| >= 1 && Climbs(E, p)
    ensures Score(p[0]) <= Score(p[|p| - 1])
  {
    // ? assert (x => Score(x))(p[0]) == Score(p[0]);
    Ascend(E, x => Score(x), p);              // ◀ R7
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 from a start position: once s[i] is an Add, the counter stays at least
  // Run(s[..i]) + s[i].d as long as only Adds follow. Induction on n starting at n = i + 1: the
  // extensionality step first (both cases unfold Run(s[..n])), then the call at n - 1 when
  // n - 1 > i. At n = i + 1 the unfolded Run IS the claim.
  lemma {:induction false} W1_from(s: seq<Cmd>, i: nat, n: nat)
    requires i < n <= |s| && s[i].Add?
    requires forall c :: i < c < n ==> s[c].Add?
    ensures Run(s[..n]) >= Run(s[..i]) + s[i].d
  {
    assert s[..n][..n - 1] == s[..n - 1];     // ◀ W1
    if n - 1 > i {
      W1_from(s, i, n - 1);                   // ◀ W1
    }
  }

  // W2 · R5 + R7 inside a forall statement: in a sorted sequence, every pair of different values
  // goes up, so every climb through such pairs ends at least where it starts. A forall statement
  // proves Ascend's requires for every pair; its body names the positions (R5) and calls SortedAt
  // at them. Then Ascend with the lambda x => x (R7).
  lemma W2_climb(s: seq<nat>, p: seq<nat>)
    requires Sorted(s)
    requires |p| >= 1 && Climbs(Steps(s), p)
    ensures p[0] <= p[|p| - 1]
  {
    forall e | e in Steps(s)
      ensures e.0 < e.1
    {
      var i, j :| 0 <= i < j < |s| && s[i] != s[j] && e == (s[i], s[j]);
      SortedAt(s, i, j);                      // ◀ W2
    }
    Ascend(Steps(s), x => x, p);              // ◀ W2
  }
}
