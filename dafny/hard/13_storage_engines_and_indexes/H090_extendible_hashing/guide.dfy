/* Guide for H090 (Extendible hashing: bucket split under a directory).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/13_storage_engines_and_indexes/H090_extendible_hashing/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H090` runs every experiment and
    prints what it says. `tools/check-file <file>.dfy` on any other .dfy file (a scratch copy of
    problem.dfy for a checkpoint experiment) runs `./check --scratch`: the verifier with the
    learner's settings, no spec check.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (lockers, not buckets).
Assumed: Dafny basics (methods, lemmas, `requires`/`ensures`, datatypes, sequences and slices,
maps with `m[k]`, `m[k := v]` and `k in m`, `forall` statements with `ensures`).
*/
module H090Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A locker has a code (a bitstring) and its stuff: a map from ticket number to item number.
  // Odd(t) is the test the entries split tickets by. CardMono is the same lemma as the problem's
  // given one: a subset is no larger.
  datatype Locker = Locker(code: seq<bool>, stuff: map<int, int>)

  predicate Odd(t: int) { t % 2 == 1 }

  lemma CardMono<T>(A: set<T>, B: set<T>)
    requires A <= B
    ensures |A| <= |B|
  {
    if A != {} {
      var x :| x in A;
      CardMono(A - {x}, B - {x});
    }
  }

  // Evens(m): the even tickets of m. It is opaque (R5): outside a `reveal Evens();` only its
  // signature is known.
  opaque function Evens(m: map<int, int>): map<int, int>
  {
    map x | x in m && !Odd(x) :: m[x]
  }

  // Total(xs): the sum of xs, peeling off the last element.
  ghost function Total(xs: seq<int>): int
  {
    if |xs| == 0 then 0 else Total(xs[..|xs| - 1]) + xs[|xs| - 1]
  }

  datatype Shelf = Shelf(boxes: seq<int>)

  // ==== Part R ===============================================================================

  // R1 · a filter comprehension `map x | x in m && P(x) :: m[x]` changes the CONTEXT: x is a key
  // of the result exactly when it is a key of m that passes P, with m's value; so its keys are a
  // subset of m's. All of that is known with no step. Its size is not.
  method R1_filter(m: map<int, int>) returns (t: map<int, int>)
  {
    t := map x | x in m && Odd(x) :: m[x];
    // ? assert forall x :: x in t ==> x in m && Odd(x) && t[x] == m[x];
    // ? assert forall x :: x in m && Odd(x) ==> x in t;
    // ? assert t.Keys <= m.Keys;
    // ? assert |t| <= |m|;
  }

  // R2 · `CardMono(t.Keys, m.Keys);` changes the CONTEXT: |t.Keys| <= |m.Keys|, and the size of a
  // map is the size of its key set, so |t| <= |m|. The verifier never compares the sizes of two
  // sets by itself, even when one is a subset of the other: that takes an induction, which the
  // given lemma did once.
  lemma R2_size(m: map<int, int>)
    ensures |(map x | x in m && Odd(x) :: m[x])| <= |m|
  {
    var t := map x | x in m && Odd(x) :: m[x];
    CardMono(t.Keys, m.Keys);                              // ◀ R2
  }

  // R3 · a repointing comprehension `map t | t in d :: if C(t) then n else d[t]` changes the
  // CONTEXT: the same keys as d; the value n where C holds, d's value elsewhere. Known with no
  // step, case by case.
  method R3_repoint(owner: map<int, nat>, a: nat, n: nat) returns (e: map<int, nat>)
  {
    e := map t | t in owner :: if owner[t] == a && Odd(t) then n else owner[t];
    // ? assert e.Keys == owner.Keys;
    // ? assert forall t :: t in owner && owner[t] == a && Odd(t) ==> e[t] == n;
    // ? assert forall t :: t in owner && owner[t] != a ==> e[t] == owner[t];
    // ? assert forall t :: t in owner && owner[t] == a ==> e[t] == a;
  }

  // R4 · `p <= s` on sequences means "p is a prefix of s". It changes the CONTEXT: |p| <= |s|
  // and p[i] == s[i] below |p|, so p == s[..|p|]. Growing p by the next element of s keeps it a
  // prefix, with no step; growing it by a fixed bit needs that bit to be s's.
  method R4_prefix(p: seq<bool>, s: seq<bool>)
    requires p <= s && |p| < |s|
  {
    // ? assert |p| <= |s| && forall i :: 0 <= i < |p| ==> p[i] == s[i];
    // ? assert p == s[..|p|];
    // ? assert p + [s[|p|]] <= s;
    // ? assert p + [true] <= s;
  }

  // R5 · `opaque function F` and `reveal F();` change the CONTEXT. An opaque function's body is
  // unknown everywhere except after `reveal F();` (on that path). A caller that does not reveal
  // works only from lemmas about F, which keeps big bodies out of big proofs.
  lemma R5_reveal(m: map<int, int>, x: int)
    requires x in m && !Odd(x)
    ensures x in Evens(m)
  {
    reveal Evens();                                        // ◀ R5
  }

  // R6 · automatic induction. TotalNonneg has an empty body: its ensures mentions the recursive
  // Total on its parameter xs, so Dafny proves it by induction on xs by itself. R6_shelf cannot:
  // its parameter is a Shelf, and the sequence is only a field of it. Stating the fact about any
  // sequence, as a helper lemma, and calling it is the step.
  lemma TotalNonneg(xs: seq<int>)
    requires forall i :: 0 <= i < |xs| ==> xs[i] >= 0
    ensures Total(xs) >= 0
  {
  }

  lemma R6_shelf(sh: Shelf)
    requires forall i :: 0 <= i < |sh.boxes| ==> sh.boxes[i] >= 0
    ensures Total(sh.boxes) >= 0
  {
    TotalNonneg(sh.boxes);                                 // ◀ R6
  }

  // R7 · two maps are equal when they have the same keys and the same value at each key. A
  // `forall x ensures (x in A <==> x in B) && (x in A ==> A[x] == B[x]) { … }` statement proves
  // that for every key, and the map equality then follows with no step. Its body calls a lookup
  // lemma at x for each side: what each map holds at one key.
  lemma EvensLook(m: map<int, int>, x: int)
    ensures x in Evens(m) <==> x in m && !Odd(x)
    ensures x in Evens(m) ==> Evens(m)[x] == m[x]
  {
    reveal Evens();
  }

  lemma R7_eq(m: map<int, int>, k: int, v: int)
    requires Odd(k)
    ensures Evens(m[k := v]) == Evens(m)
  {
    // ? assert Evens(m[k := v]) == Evens(m);
    forall x ensures (x in Evens(m[k := v]) <==> x in Evens(m)) && (x in Evens(m) ==> Evens(m[k := v])[x] == Evens(m)[x]) {
      EvensLook(m, x);                                     // ◀ R7
      EvensLook(m[k := v], x);                             // ◀ R7
    }
  }

  // R8 · `var x :| P(x);` turns a known `exists x :: P(x)` (here the requires) into a name. Then
  // `m.Keys - {x}` has one key fewer than m, with no step; CardMono against it bounds a sub-map
  // that leaves x out STRICTLY below |m|.
  lemma R8_drop(m: map<int, int>)
    requires exists x :: x in m && Odd(x)
    ensures |(map y | y in m && !Odd(y) :: m[y])| < |m|
  {
    var x :| x in m && Odd(x);
    var t := map y | y in m && !Odd(y) :: m[y];
    // ? assert |m.Keys - {x}| == |m| - 1;
    CardMono(t.Keys, m.Keys - {x});                        // ◀ R8
  }

  // R9 · `if forall x | x in m :: P(x) { … } else { … }` is a test in compiled code (m is finite,
  // so it can run). It changes the CONTEXT: the quantifier is known in the then-branch, and its
  // negation in the else-branch, which the verifier also reads as an `exists`.
  method R9_test(m: map<int, int>) returns (r: bool)
  {
    if forall x | x in m :: Odd(x) {
      // ? assert forall x :: x in m ==> Odd(x);
      r := true;
    } else {
      // ? assert exists x :: x in m && !Odd(x);
      r := false;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R5 + R2 + R4: split a locker's stuff by parity into two lockers whose codes grow by
  // one bit. Halves is opaque, so the lemma reveals it, then bounds each half's size.
  opaque function Halves(lk: Locker): (Locker, Locker)
  {
    (Locker(lk.code + [false], map x | x in lk.stuff && !Odd(x) :: lk.stuff[x]),
     Locker(lk.code + [true], map x | x in lk.stuff && Odd(x) :: lk.stuff[x]))
  }

  lemma W1_halves(lk: Locker)
    ensures |Halves(lk).0.stuff| <= |lk.stuff| && |Halves(lk).1.stuff| <= |lk.stuff|
    ensures lk.code <= Halves(lk).1.code
  {
    reveal Halves();                                       // ◀ W1
    CardMono(Halves(lk).0.stuff.Keys, lk.stuff.Keys);      // ◀ W1
    CardMono(Halves(lk).1.stuff.Keys, lk.stuff.Keys);      // ◀ W1
  }

  // W2 · R9 + R8 + R5: give up when there is nothing to drop; otherwise return the opaque Evens(m)
  // and know only what a lemma says about it. The lemma names the odd ticket (R8) after a reveal.
  lemma EvensShrink(m: map<int, int>)
    requires exists x :: x in m && Odd(x)
    ensures |Evens(m)| < |m|
  {
    reveal Evens();
    var x :| x in m && Odd(x);
    CardMono(Evens(m).Keys, m.Keys - {x});                 // ◀ W2
  }

  method W2_shrink(m: map<int, int>) returns (r: map<int, int>, ok: bool)
    ensures ok ==> r == Evens(m) && |r| < |m|
    ensures !ok ==> r == m && forall x :: x in m ==> !Odd(x)
  {
    if forall x | x in m :: !Odd(x) {
      return m, false;
    }
    EvensShrink(m);                                        // ◀ W2
    return Evens(m), true;
  }
}
