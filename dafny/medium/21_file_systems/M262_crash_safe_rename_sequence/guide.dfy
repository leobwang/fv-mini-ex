/* Guide for M262 (Crash-safe rename).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/21_file_systems/M262_crash_safe_rename_sequence/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M262` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no disks, no blocks, no renames).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, recursive functions, sequences, slices and
`+`, datatypes), and induction lemmas with `{:induction false}` and `decreases` (E140). R1 reviews
that `decreases`.
*/
module M262Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Ride(f, ms) is the floor an elevator reaches from floor f after the moves ms (+2 means two
  // floors up, -1 one floor down). It peels the moves from the FRONT and carries the floor reached
  // so far in its first argument, so the recursive call has a new first argument.
  function Ride(f: int, ms: seq<int>): int
    decreases ms
  {
    if |ms| == 0 then f else Ride(f + ms[0], ms[1..])
  }

  // Sum(s) adds the elements of s, front to back.
  function Sum(s: seq<int>): int
  {
    if |s| == 0 then 0 else s[0] + Sum(s[1..])
  }

  // Dbl(s) writes every element of s twice: Dbl([3, 5]) == [3, 3, 5, 5]. Each element becomes a
  // block of 2 entries, and Dbl(s) is the first block followed by Dbl of the rest.
  function Dbl(s: seq<int>): seq<int>
    ensures |Dbl(s)| == 2 * |s|
  {
    if |s| == 0 then [] else [s[0], s[0]] + Dbl(s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 (review of E140) · `decreases ms` on a lemma changes the GOAL LIST: the termination goal
  // of every recursive call compares ms instead of Dafny's default measure, which is the
  // parameters in order (f first). The call below passes the new floor f + ms[0], which can be
  // bigger than f, so the default measure fails; ms[1..] is a part of ms, so `decreases ms`
  // holds. Here the elevator only goes up (f and the moves are nat), so the floor is a nat.
  lemma {:induction false} R1_decreases(f: nat, ms: seq<nat>)
    ensures Ride(f, ms) == f + Sum(ms)
    decreases ms                                   // ◀ R1
  {
    if |ms| > 0 {
      R1_decreases(f + ms[0], ms[1..]);
    }
  }

  // R2 · `assert p + q == q;` (when |p| == 0) and `assert (p + q)[1..] == p[1..] + q;` change the
  // CONTEXT. A function that peels the front unfolds Sum(p + q) to (p + q)[0] + Sum((p + q)[1..]),
  // and the induction hypothesis is about Sum(p[1..] + q): the same elements, different text. The
  // verifier does not compare two sequences element by element unless an assert asks it to
  // (extensionality). In the base case p is a variable of length 0, not the literal [], so
  // p + q == q needs the same help.
  lemma {:induction false} R2_concat(p: seq<int>, q: seq<int>)
    ensures Sum(p + q) == Sum(p) + Sum(q)
  {
    if |p| == 0 {
      assert p + q == q;                           // ◀ R2
    } else {
      assert (p + q)[1..] == p[1..] + q;           // ◀ R2
      R2_concat(p[1..], q);
    }
  }

  // R3 · cutting a concatenation at a point k changes the CONTEXT. The first k elements of p + q
  // are the first k of p when k <= |p|, and p followed by the first k - |p| of q when k >= |p|.
  // Both are extensionality asserts, as in R2. After the second one, R2's lemma splits the sum.
  lemma R3_cut_early(p: seq<int>, q: seq<int>, k: nat)
    requires k <= |p|
    ensures Sum((p + q)[..k]) == Sum(p[..k])
  {
    assert (p + q)[..k] == p[..k];                 // ◀ R3
  }

  lemma R3_cut_late(p: seq<int>, q: seq<int>, k: nat)
    requires |p| <= k <= |p| + |q|
    ensures Sum((p + q)[..k]) == Sum(p) + Sum(q[..k - |p|])
  {
    assert (p + q)[..k] == p + q[..k - |p|];       // ◀ R3
    R2_concat(p, q[..k - |p|]);
  }

  // R4 · `{:fuel Ride, 4}` on a lemma changes the CONTEXT inside that lemma only: Ride unfolds
  // more levels than the two it gets by itself, so a fixed 4-move trip, cut at any k <= 4, is
  // computed with no steps. 4 is the least value that works here: with `{:fuel Ride, 3}` this
  // entry fails (measured). The value a goal needs is found by measuring, not by counting steps.
  // The attribute sits between `lemma` and the name, here on its own line. An exercise lemma's
  // header is frozen, so the attribute goes on a helper lemma of your own.
  lemma
    {:fuel Ride, 4}                                // ◀ R4
    R4_trip(f: int, t: int, k: nat)
    requires t >= 0 && k <= 4
    ensures Ride(f, [t, t, -t, -t][..k]) >= f
  {
  }

  // R5 · `assert s[..n] == [s[0]] + s[1..][..n - 1];` (1 <= n <= |s|) changes the CONTEXT: a
  // prefix of s is its first element followed by a prefix of the rest. After it, a function that
  // peels the front unfolds on s[..n] into s[0] and the same function on s[1..][..n - 1], which is
  // what an induction hypothesis on s[1..] talks about.
  lemma R5_head(s: seq<int>, n: nat)
    requires 1 <= n <= |s|
    ensures Sum(s[..n]) == s[0] + Sum(s[1..][..n - 1])
  {
    assert s[..n] == [s[0]] + s[1..][..n - 1];     // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + R4: a trip of 4 moves followed by more moves q, cut at k <= 4. R3 cuts inside the
  // trip, and the R4 lemma, called at k, gives the floor. Asserting R4's fact here instead of
  // calling it fails: this lemma has no fuel attribute (the probe).
  lemma W1_trip_then_more(f: int, t: int, q: seq<int>, k: nat)
    requires t >= 0 && k <= 4
    ensures Ride(f, ([t, t, -t, -t] + q)[..k]) >= f
  {
    assert ([t, t, -t, -t] + q)[..k] == [t, t, -t, -t][..k];   // ◀ W1
    // ? assert Ride(f, [t, t, -t, -t][..k]) >= f;
    R4_trip(f, t, k);                                          // ◀ W1
  }

  // W2 · R3 + R5, by induction: the first 2 * n entries of Dbl(s) sum to twice the first n
  // elements of s. The cut falls after the first block of 2 (R3), R5 peels the first element off
  // s[..n], and the recursive call covers the rest. Sum unfolds through the literal block of two
  // by itself, so here the sum splits at the seam with no lemma call (the probe).
  lemma {:induction false} W2_blocks(s: seq<int>, n: nat)
    requires n <= |s|
    ensures Sum(Dbl(s)[..2 * n]) == 2 * Sum(s[..n])
  {
    if n > 0 {
      var rest := Dbl(s[1..]);
      assert Dbl(s)[..2 * n] == [s[0], s[0]] + rest[..2 * n - 2];   // ◀ W2
      // ? assert Sum([s[0], s[0]] + rest[..2 * n - 2]) == 2 * s[0] + Sum(rest[..2 * n - 2]);
      assert s[..n] == [s[0]] + s[1..][..n - 1];                      // ◀ W2
      W2_blocks(s[1..], n - 1);                                       // ◀ W2
    }
  }
}
