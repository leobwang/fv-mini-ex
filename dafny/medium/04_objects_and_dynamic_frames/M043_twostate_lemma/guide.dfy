/* Guide for M043 (Two-state lemma).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/04_objects_and_dynamic_frames/M043_twostate_lemma/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M043` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no sums, no "+ 1").
Assumed: Dafny basics (methods and lemmas, `requires`/`ensures`/`modifies`, `old` in a method,
arrays, sequences and slices `a[..]`, `s[1..]`).
*/
module M043Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Evens(s) = how many elements of s are even. It peels off the FIRST element: Evens(s) is
  // defined from s[0] and Evens(s[1..]).
  function Evens(s: seq<int>): nat {
    if |s| == 0 then 0 else (if s[0] % 2 == 0 then 1 else 0) + Evens(s[1..])
  }

  // ==== Part R ===============================================================================

  // R1 · `twostate lemma` changes the CONTEXT: the lemma sees two heaps, the current one and an
  // earlier one, and `old(e)` is e evaluated in the earlier one. The lemma knows NOTHING about how
  // the two heaps are related except what its `requires` say: here only a[0] is related, so even
  // a[1] may have changed.
  twostate lemma R1_twostate(a: array<int>)
    requires a.Length > 0
    requires a[0] == old(a[0]) + 2      // ◀ R1
    ensures a[0] % 2 == old(a[0]) % 2
  {
    // ? assert a[0] > old(a[0]);
    // ? assert a.Length > 1 ==> a[1] == old(a[1]);
  }

  // R2 · `assert a[..] == old(a[..])[k := a[k]];` changes the CONTEXT. `s[k := v]` is the
  // sequence s with index k replaced by v (same length, every other index unchanged). Inside a
  // twostate lemma the verifier has element-by-element facts about the two heaps but does not
  // see that the current contents a[..] ARE the old contents with one index replaced. The assert
  // makes it compare the two sequences element by element (extensionality); afterwards any
  // function of a[..] can be rewritten as the same function of old(a[..])[k := a[k]].
  twostate lemma R2_bridge(a: array<int>, k: int)
    requires 0 <= k < a.Length
    requires forall j :: 0 <= j < a.Length && j != k ==> a[j] == old(a[j])
    ensures Evens(a[..]) == Evens(old(a[..])[k := a[k]])
  {
    // ? assert |old(a[..])[k := a[k]]| == a.Length;
    // ? assert old(a[..])[k := a[k]][k] == a[k];
    assert a[..] == old(a[..])[k := a[k]];   // ◀ R2
  }

  // R3 · a lemma that calls itself at (s[1..], i - 1) changes the CONTEXT: the call puts the
  // lemma's own ensures for the shorter sequence into the context (the induction hypothesis).
  // The tail of an updated sequence is known by itself: s[i := v][1..] == s[1..][i - 1 := v] for
  // i > 0, so Evens(s[i := v]) unfolds to the first element plus Evens(s[1..][i - 1 := v]). What
  // the verifier cannot find alone is the hypothesis about that shorter sequence.
  lemma R3_induction(s: seq<int>, i: int, v: int)
    requires 0 <= i < |s| && s[i] % 2 == v % 2
    ensures Evens(s[i := v]) == Evens(s)
  {
    if i > 0 {
      // ? assert s[i := v][1..] == s[1..][i - 1 := v];
      // ? assert Evens(s[1..][i - 1 := v]) == Evens(s[1..]);
      R3_induction(s[1..], i - 1, v);   // ◀ R3
    }
  }

  // R4 · calling a twostate lemma in a method changes the GOAL LIST: `L(a);` makes L's requires
  // goals and L's ensures known, with `old` in them meaning the METHOD's entry state (and the
  // current heap meaning the heap at the call). So call it AFTER the writes it talks about.
  // (R4_call has no ensures, so the call itself is not needed here: the experiment only shows
  // when the lemma's requires hold. W2 needs the call.)
  method R4_call(a: array<int>)
    requires a.Length > 0
    modifies a
  {
    // ? R1_twostate(a);
    a[0] := a[0] + 2;   // ◀ R4
    R1_twostate(a);
  }

  // ==== Part W ===============================================================================

  // W1 · R2 + R3: one element of a changed but kept its parity, and every other element is
  // unchanged, so a has as many even elements as before.
  //   the bridge: the current contents are the old contents with index k replaced (R2);
  //   then the sequence lemma at (old contents, k, new value) (R3).
  twostate lemma W1_same_parity(a: array<int>, k: int)
    requires 0 <= k < a.Length
    requires a[k] % 2 == old(a[k]) % 2
    requires forall j :: 0 <= j < a.Length && j != k ==> a[j] == old(a[j])
    ensures Evens(a[..]) == Evens(old(a[..]))
  {
    assert a[..] == old(a[..])[k := a[k]];   // ◀ W1
    // ? assert Evens(a[..]) == Evens(old(a[..])[k := a[k]]);
    R3_induction(old(a[..]), k, a[k]);       // ◀ W1
  }

  // W2 · R4 + W1: add 2 to one element. The method cannot count the even elements by itself (that
  // needs induction); the twostate lemma, called after the write, carries the fact across.
  method W2_add_two(a: array<int>, k: int)
    requires 0 <= k < a.Length
    modifies a
    ensures Evens(a[..]) == Evens(old(a[..]))
  {
    a[k] := a[k] + 2;
    // ? assert a[..] == old(a[..])[k := a[k]];
    W1_same_parity(a, k);   // ◀ W2
  }
}
