/* Guide for M169 (Log before page).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/14_transactions_and_recovery/M169_wal_rule_invariant/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M169` runs every experiment and
    prints what it says. To try a SKELETON checkpoint, copy problem.dfy, edit the copy and run
    `tools/check-file <copy>` on it.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a notepad of numbers).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, sequences and slices, maps, datatypes and
datatype update `d.(f := v)`).
*/
module M169Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // s is a sequence of numbers, read from the back. LastAbove(s, b) is the last element of s that
  // is above b, or 0 if there is none. Like most recursive spec functions on sequences it peels
  // off the LAST element, so it unfolds only on a term of the form s[..|s| - 1]. It is ghost.
  ghost function LastAbove(s: seq<int>, b: int): int {
    if |s| == 0 then 0
    else if s[|s| - 1] > b then s[|s| - 1]
    else LastAbove(s[..|s| - 1], b)
  }

  // A notepad: the numbers written so far, and pins. Pin b remembers a pair (value, length): the
  // value LastAbove had on the first `length` numbers. Good(pd) says every pin is still right.
  datatype Pin = Pin(value: int, length: nat)
  datatype Pad = Pad(s: seq<int>, pins: map<int, Pin>)

  ghost predicate Good(pd: Pad) {
    forall b :: b in pd.pins ==>
      pd.pins[b].length <= |pd.s| && pd.pins[b].value == LastAbove(pd.s[..pd.pins[b].length], b)
  }

  // The notepad's steps: write a number at the end, or wipe everything.
  datatype Act = Write(x: int) | Wipe

  ghost function Do(pd: Pad, a: Act): Pad {
    match a
    case Write(x) => pd.(s := pd.s + [x])
    case Wipe => Pad([], map[])
  }

  // ==== Part R ===============================================================================

  // R1 · `assert (s + [x])[..n] == s[..n];` changes the CONTEXT. Appending x leaves the first n
  // elements alone, but the verifier sees (s + [x])[..n] and s[..n] as different terms: it knows
  // their lengths and elements, not that they are equal. The assert makes it compare them element
  // by element (extensionality); afterwards a function of one is a function of the other, and
  // `y in` one is `y in` the other. A slice of a sequence's full length is that sequence: the
  // verifier knows that by itself, for s + [x] cut to |s| (= s) and to |s| + 1 (= s + [x]).
  lemma R1_append(s: seq<int>, x: int, n: nat, b: int, y: int)
    requires n <= |s|
    ensures LastAbove((s + [x])[..n], b) == LastAbove(s[..n], b)
    ensures y in s[..n] ==> y in (s + [x])[..n]
  {
    // ? assert (s + [x])[..|s|] == s;
    // ? assert (s + [x])[..|s| + 1] == s + [x];
    // ? assert |(s + [x])[..n]| == n;
    assert (s + [x])[..n] == s[..n];   // ◀ R1
  }

  // R2 · `assert s[..f][..n] == s[..n];` changes the CONTEXT the same way, for a cut instead of an
  // append: s cut to its first f elements, then to its first n <= f, is s cut to n. Again the
  // verifier knows lengths and elements, and the assert turns that into an equation it can
  // rewrite with.
  lemma R2_cut(s: seq<int>, f: nat, n: nat, b: int)
    requires n <= f <= |s|
    ensures LastAbove(s[..f][..n], b) == LastAbove(s[..n], b)
  {
    // ? assert |s[..f][..n]| == n;
    // ? assert s[..f][..f] == s[..f];
    assert s[..f][..n] == s[..n];      // ◀ R2
  }

  // R3 · `forall b | b in m { L(b); }` changes the CONTEXT: it runs the lemma L at an arbitrary
  // key b of m, and afterwards `forall b :: b in m ==> (L's ensures at b)` is known. It is how a
  // fact about ONE key (a lemma) becomes a fact about every key, which is what a `forall` in a
  // postcondition needs. The body is a single lemma call, so no `ensures` is needed.
  lemma R3_lift(s: seq<int>, x: int, m: map<int, nat>)
    requires forall b :: b in m ==> m[b] <= |s|
    ensures forall b :: b in m ==> LastAbove((s + [x])[..m[b]], b) == LastAbove(s[..m[b]], b)
  {
    forall b | b in m { R1_append(s, x, m[b], b, 0); }   // ◀ R3
  }

  // R4 · `match a { case Write(x) => … case _ => }` in a lemma changes the GOAL LIST: one goal
  // per constructor, and in each case the constructor's fields have names and Do(pd, a) unfolds to
  // that case. A case that fails is reported at its own `case` line, so you see which step breaks
  // the invariant. `case _ =>` covers every constructor not listed; leave the steps the verifier
  // proves by itself there. Here the Write case needs a fact about the old pins (an R3 step).
  lemma R4_cases(pd: Pad, a: Act)
    requires Good(pd)
    ensures Good(Do(pd, a))
  {
    match a
    case Write(x) =>
      // ? assert a == Write(x);
      // ? assert Do(pd, a) == pd.(s := pd.s + [x]);
      // ? assert Good(pd.(s := pd.s + [x]));
      forall b | b in pd.pins { R1_append(pd.s, x, pd.pins[b].length, b, 0); }   // ◀ R4
    case _ =>
      // ? assert !a.Write?;
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R2 + R3: a step Cut(f) that keeps only the first f numbers, allowed only when f is
  // at most |s| and every pin's length is at most f (otherwise the pin would point past the end).
  // A cut is a step like any other, one more case of the match; its case lifts R2 over the pins
  // with an R3 forall statement. Wipe2 needs nothing and goes to `case _`.
  datatype Act2 = Cut(f: nat) | Wipe2

  ghost predicate Allowed(pd: Pad, a: Act2) {
    match a
    case Cut(f) => f <= |pd.s| && forall b :: b in pd.pins ==> pd.pins[b].length <= f
    case Wipe2 => true
  }

  ghost function Do2(pd: Pad, a: Act2): Pad
    requires Allowed(pd, a)
  {
    match a
    case Cut(f) => pd.(s := pd.s[..f])
    case Wipe2 => Pad([], map[])
  }

  lemma W1_cut(pd: Pad, a: Act2)
    requires Good(pd) && Allowed(pd, a)
    ensures Good(Do2(pd, a))
  {
    match a
    case Cut(f) =>
      // ? assert forall b :: b in pd.pins ==> pd.pins[b].length <= |pd.s[..f]|;
      forall b | b in pd.pins { R2_cut(pd.s, f, pd.pins[b].length, b); }   // ◀ W1
    case _ =>
  }
}
