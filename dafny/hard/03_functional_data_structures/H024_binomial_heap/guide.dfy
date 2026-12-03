/* Guide for H024 (Binomial heap).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/03_functional_data_structures/H024_binomial_heap/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H024` runs every experiment and prints what it says.
    To try a variant without touching the exercise (a SKELETON checkpoint, say), copy problem.dfy
    or guide.dfy anywhere and run `tools/guide_sync.py --verify <copy>.dfy`: it verifies that one
    file as it stands. (tools/check-file accepts only the four files of a problem folder.)
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no trees with ranks, no heaps,
no linking).
Assumed: Dafny basics (datatypes, recursive functions with `requires`/`ensures`, lemmas, sequences
and multisets), and M035's lemma pairs over a datatype nested through a sequence.
*/
module H024Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A directory holds some files and a sequence of subdirectories (a datatype nested through a
  // sequence, as in M035). Counts(d) is the multiset of the file counts of d and of every
  // directory below it; CountsAll is its partner on a sequence of directories.
  datatype Dir = Dir(files: nat, subs: seq<Dir>)

  ghost function Counts(d: Dir): multiset<nat> {
    multiset{d.files} + CountsAll(d.subs)
  }

  ghost function CountsAll(ds: seq<Dir>): multiset<nat> {
    if |ds| == 0 then multiset{} else Counts(ds[0]) + CountsAll(ds[1..])
  }

  // Fewer(d): every directory holds at most as many files as each of its subdirectories.
  ghost predicate Fewer(d: Dir) {
    forall i :: 0 <= i < |d.subs| ==> d.files <= d.subs[i].files && Fewer(d.subs[i])
  }

  // Incr(s): s is strictly increasing.
  ghost predicate Incr(s: seq<nat>) {
    forall i, j :: 0 <= i < j < |s| ==> s[i] < s[j]
  }

  // Total(s) = the sum of s, peeling off the FIRST element. Tri(n) = 0 + 1 + ... + (n - 1).
  ghost function Total(s: seq<nat>): nat {
    if |s| == 0 then 0 else s[0] + Total(s[1..])
  }

  ghost function Tri(n: nat): nat {
    if n == 0 then 0 else n - 1 + Tri(n - 1)
  }

  // ==== Part R ===============================================================================

  // R1 · where a new element goes changes the GOAL LIST. In FRONT, `[x] + s`, there is nothing to
  // prove: its tail `([x] + s)[1..] == s`, its other elements `([x] + s)[i + 1] == s[i]`, and a
  // partner function on it (CountsAll([d] + ds), which unfolds through the tail) are known by
  // themselves (the probes in R1_front). At the BACK, `ds + [d]`, they are not: CountsAll(ds + [d])
  // peels ds[0] first, and splitting it is a lemma by induction, R1_back, whose tail
  // `(ds + [d])[1..] == ds[1..] + [d]` needs an assert of its own. So a new element goes in front
  // whenever the order allows.
  lemma R1_front(x: nat, s: seq<nat>, d: Dir, ds: seq<Dir>)
  {
    // ? assert ([x] + s)[1..] == s;
    // ? assert forall i :: 0 <= i < |s| ==> ([x] + s)[i + 1] == s[i];
    // ? assert CountsAll([d] + ds) == Counts(d) + CountsAll(ds);
    // ? assert CountsAll(ds + [d]) == CountsAll(ds) + Counts(d);
  }

  lemma {:induction false} R1_back(ds: seq<Dir>, d: Dir)
    ensures CountsAll(ds + [d]) == CountsAll(ds) + Counts(d)
  {
    if |ds| > 0 {
      assert (ds + [d])[1..] == ds[1..] + [d];     // ◀ R1
      R1_back(ds[1..], d);                         // ◀ R1
    }
  }

  // R2 · `decreases s` changes the GOAL LIST of a recursive function: every recursive call must
  // make s smaller, and nothing else. Without it Dafny's default measure is the parameters in
  // order, (acc, s), and a call whose FIRST argument grows (acc + s[0]) does not lower that tuple,
  // even though s shrinks: "cannot prove termination".
  function R2_sum(acc: nat, s: seq<nat>): nat
    decreases s             // ◀ R2
  {
    if |s| == 0 then acc else R2_sum(acc + s[0], s[1..])
  }

  // R3 · an extra `ensures` on a helper changes the CONTEXT at every call of it: a caller knows of
  // the result only what the ensures say. R3_from(p, s) drops the elements of s below p from its
  // front. R3_push puts q in front of R3_from's result, which is Incr only if every element of that
  // result is above q. R3_from's own body does not need the lower bound, but its callers do.
  function R3_from(p: nat, s: seq<nat>): seq<nat>
    requires Incr(s)
    ensures Incr(R3_from(p, s))
    ensures |R3_from(p, s)| == 0 || p <= R3_from(p, s)[0]    // ◀ R3
  {
    if |s| == 0 then [] else if s[0] < p then R3_from(p, s[1..]) else s
  }

  function R3_push(q: nat, p: nat, s: seq<nat>): seq<nat>
    requires q < p && Incr(s)
    ensures Incr(R3_push(q, p, s))
  {
    [q] + R3_from(p, s)
  }

  // R4 · a value built in place, met through another function's ensures. R4_put's ensures speaks of
  // Counts(d) at d = Dir(n, []). Counts(Dir(n, [])) unfolds to multiset{n} + CountsAll([]), but a
  // term that arrives inside an ensures is unfolded less deeply than one you write, and
  // CountsAll([]) stays unknown. Mentioning it in an assert changes the CONTEXT: it unfolds to the
  // empty multiset.
  function R4_put(d: Dir, ds: seq<Dir>): seq<Dir>
    ensures CountsAll(R4_put(d, ds)) == Counts(d) + CountsAll(ds)
  {
    if |ds| == 0 then [d] else [ds[0]] + R4_put(d, ds[1..])
  }

  function R4_leaf(n: nat, ds: seq<Dir>): seq<Dir>
    ensures CountsAll(R4_leaf(n, ds)) == CountsAll(ds) + multiset{n}
  {
    assert CountsAll([]) == multiset{};     // ◀ R4
    R4_put(Dir(n, []), ds)
  }

  // R5 · a lemma pair whose partner carries a BOUND. R5_low says the top directory's count is
  // below every count in it. Its partner cannot speak of "the top" (a sequence has none), so it
  // takes the bound b as a parameter, with a `requires` that every directory in ds starts at or
  // above b. The tree lemma calls the partner with b := d.files, which Fewer(d) makes true. The
  // calls change the CONTEXT, as in M035: each adds its ensures there.
  lemma R5_low(d: Dir)
    requires Fewer(d)
    ensures forall y :: y in Counts(d) ==> d.files <= y
  {
    R5_lowAll(d.subs, d.files);         // ◀ R5
  }

  lemma {:induction false} R5_lowAll(ds: seq<Dir>, b: nat)
    requires forall i :: 0 <= i < |ds| ==> Fewer(ds[i]) && b <= ds[i].files
    ensures forall y :: y in CountsAll(ds) ==> b <= y
  {
    if |ds| > 0 {
      R5_low(ds[0]);                    // ◀ R5
      R5_lowAll(ds[1..], b);            // ◀ R5
    }
  }

  // R6 · a lemma call inside a FUNCTION body, `L(x); e`, changes the CONTEXT of e and of the
  // function's own ensures: L's ensures at x are known there. A function's body is an expression,
  // so the call comes first, followed by a `;` and the result.
  function R6_top(d: Dir): nat
    requires Fewer(d)
    ensures forall y :: y in Counts(d) ==> R6_top(d) <= y
  {
    R5_low(d);                          // ◀ R6
    d.files
  }

  // R7 · an indexed `requires` passed on to the tail. "s counts down from r - 1 to 0",
  // s[i] == r - 1 - i, holds for s[1..] with r - 1 in place of r by itself (the probe): the
  // verifier shifts the index. So a recursive call on (s[1..], r - 1) needs no step for its
  // requires; the call itself adds the hypothesis (CONTEXT).
  lemma {:induction false} R7_down(s: seq<nat>, r: nat)
    requires |s| == r
    requires forall i :: 0 <= i < |s| ==> s[i] == r - 1 - i
    ensures Total(s) == Tri(r)
  {
    if |s| > 0 {
      // ? assert forall i :: 0 <= i < |s[1..]| ==> s[1..][i] == (r - 1) - 1 - i;
      R7_down(s[1..], r - 1);           // ◀ R7
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R4: the union of two strictly increasing sequences (a value in both is kept once).
  //   The smaller first element goes in front of the union of the rest (R1). Putting a[0] in front
  //   of m keeps Incr only if m's first element is above a[0] (n in the equal case, where a[0] is
  //   kept once). m is a recursive call, so only W1_union's ensures are known of it: as in R4,
  //   mentioning the term in an assert makes the verifier unfold W1_union at m one level and read
  //   off its first element.
  function W1_union(a: seq<nat>, b: seq<nat>): seq<nat>
    requires Incr(a) && Incr(b)
    ensures Incr(W1_union(a, b))
  {
    if |a| == 0 then b
    else if |b| == 0 then a
    else if a[0] < b[0] then
      var m := W1_union(a[1..], b);
      assert |m| == 0 || a[0] < m[0];   // ◀ W1
      [a[0]] + m
    else if b[0] < a[0] then
      var m := W1_union(a, b[1..]);
      assert |m| == 0 || b[0] < m[0];   // ◀ W1
      [b[0]] + m
    else
      var n := W1_union(a[1..], b[1..]);
      assert |n| == 0 || a[0] < n[0];   // ◀ W1
      [a[0]] + n
  }

  // W2 · R5 + R6: the smaller of the top counts of two directories is below every count in
  //   either. Each top count is below the counts of its own directory (R5_low, called in the body
  //   as in R6); the comparison does the rest. Both calls are needed, whichever top is returned.
  function W2_least(d: Dir, e: Dir): nat
    requires Fewer(d) && Fewer(e)
    ensures W2_least(d, e) in Counts(d) + Counts(e)
    ensures forall y :: y in Counts(d) + Counts(e) ==> W2_least(d, e) <= y
  {
    R5_low(d);                          // ◀ W2
    R5_low(e);                          // ◀ W2
    if d.files <= e.files then d.files else e.files
  }
}
