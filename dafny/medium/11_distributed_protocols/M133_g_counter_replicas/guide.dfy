/* Guide for M133 (G-counter replicas never overcount).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/11_distributed_protocols/M133_g_counter_replicas/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M133` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no replicas, no vectors, no
network).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
sequences and slices, sets, `exists`/`forall`).
*/
module M133Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Count(s) = how many elements of s are positive. Like the exercise's Sum it peels off the
  // FIRST element: Count(s) is defined from s[0] and Count(s[1..]).
  function Count(s: seq<int>): nat
  {
    if |s| == 0 then 0 else (if s[0] > 0 then 1 else 0) + Count(s[1..])
  }

  // A tiny state machine: a Box holds a list of items and a ghost set seen of every count ever
  // noted. Grow appends a 0. Note(k) notes the count of the first k items (k is the step's
  // parameter). BoxInv: every noted count is at most the number of items.
  datatype Box = Box(items: seq<int>, seen: set<nat>)

  ghost predicate Grow(b: Box, b': Box)
  {
    b' == b.(items := b.items + [0])
  }

  ghost predicate Note(b: Box, b': Box, k: nat)
  {
    && k <= |b.items|
    && b' == b.(seen := b.seen + {Count(b.items[..k])})
  }

  ghost predicate Step(b: Box, b': Box)
  {
    || Grow(b, b')
    || (exists k: nat :: Note(b, b', k))
  }

  ghost predicate BoxInv(b: Box)
  {
    forall r :: r in b.seen ==> r <= |b.items|
  }

  // ==== Part R ===============================================================================

  // R1 · `{:induction false}` with a recursive call `R1_len(s[1..]);` changes the CONTEXT. The
  // attribute turns off Dafny's own induction, so the lemma's ensures at s[1..] (the induction
  // hypothesis) is known only after the call. Count(s) unfolds one level by itself (first
  // probe); the hypothesis about the tail does not (second probe). The guard |s| > 0 keeps the
  // slice s[1..] in range.
  lemma {:induction false} R1_len(s: seq<int>)
    ensures Count(s) <= |s|
  {
    if |s| > 0 {
      // ? assert Count(s) == (if s[0] > 0 then 1 else 0) + Count(s[1..]);
      // ? assert Count(s[1..]) <= |s[1..]|;
      R1_len(s[1..]);   // ◀ R1
    }
  }

  // R2 · a lemma call `R1_len(s);` changes the CONTEXT: its ensures at s, Count(s) <= |s|, is
  // known after it. A forall fact that bounds every member of a set by Count(s) then bounds them
  // by |s| too: the verifier chains the two inequalities by itself, for every member at once. It
  // never finds the middle fact Count(s) <= |s| alone, because that needs induction (the probe).
  lemma R2_chain(seen: set<nat>, s: seq<int>)
    requires forall r :: r in seen ==> r <= Count(s)
    ensures forall r :: r in seen ==> r <= |s|
  {
    // ? assert Count(s) <= |s|;
    R1_len(s);   // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: Step keeps BoxInv. Split Step on its parameterised kind and name k with :|
  // inside that branch. The Note branch adds Count(b.items[..k]) to seen, and one lemma call
  // bounds it. The Grow branch needs nothing: old bounds still hold for a longer list.
  lemma W1_step(b: Box, b': Box)
    requires BoxInv(b) && Step(b, b')
    ensures BoxInv(b')
  {
    if exists k: nat :: Note(b, b', k) {
      var k: nat :| Note(b, b', k);
      // ? assert Count(b.items[..k]) <= |b.items|;
      R1_len(b.items[..k]);   // ◀ W1
    } else {
      // ? assert Grow(b, b');
    }
  }
}
