/* Guide for M235 (Warp-shuffle reduction: every lane holds the sum).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/19_gpu_kernels/M235_warp_shuffle_reduction/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M235` runs every experiment
    and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: the entries combined on a bookshelf's page counts and a round table of 16 guests (no Sum,
no shuffle, no lanes).
Assumed: Dafny basics (lemmas with `requires`/`ensures`, sequences and slices, recursive functions).
*/
module M235Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A bookshelf: books[i] is the number of pages of book i, and Pages(books) is the number of
  // pages on the whole shelf. Like most recursive spec functions on sequences it peels off the
  // LAST element, as the exercise's Sum does.
  function Pages(books: seq<int>): int {
    if |books| == 0 then 0 else Pages(books[..|books| - 1]) + books[|books| - 1]
  }

  // A bindery takes a shelf of 2 * k books and binds book i together with book i + k, giving a
  // shelf of k thicker books. One seq comprehension.
  ghost function Bind(a: seq<int>, k: int): seq<int>
    requires 0 <= k && |a| == 2 * k
  {
    seq(k, i requires 0 <= i < k => a[i] + a[i + k])
  }

  // A round table of SEATS guests, seat t holding a number v[t]. In a round with gap m, every
  // guest adds the number of the guest m seats to the right, all at once. Right is opaque: its
  // body is known only after `reveal Right();`, its range (the ensures) always.
  const SEATS: int := 16

  opaque function Right(t: int, m: int): int
    requires 0 <= t < SEATS && m in {1, 2, 4, 8}
    ensures 0 <= Right(t, m) < SEATS
  {
    (t + m) % SEATS
  }

  function Round(v: seq<int>, m: int): seq<int>
    requires |v| == SEATS && m in {1, 2, 4, 8}
  {
    seq(SEATS, t requires 0 <= t < SEATS => v[t] + v[Right(t, m)])
  }

  // ==== Part R ===============================================================================

  // R1 · `assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];` changes the CONTEXT. Pages(a + b)
  // unfolds by itself to Pages((a + b)[..|a + b| - 1]) plus the last book, but that prefix is a
  // different term from a + b[..|b| - 1], which is what a fact about appends talks about. The
  // assert compares the two element by element (extensionality); afterwards Pages of one is
  // Pages of the other.
  lemma R1_unfold_append(a: seq<int>, b: seq<int>)
    requires |b| > 0
    ensures Pages(a + b) == Pages(a + b[..|b| - 1]) + b[|b| - 1]
  {
    // ? assert Pages(a + b) == Pages((a + b)[..|a + b| - 1]) + b[|b| - 1];
    assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];   // ◀ R1
  }

  // R2 · `{:induction false}` plus a recursive call on shorter sequences changes the CONTEXT.
  // With the attribute, the lemma's own ensures at smaller arguments is known only where the body
  // calls it: the call is the induction hypothesis. Here: if each book is its text pages plus its
  // picture pages, the shelf is the text total plus the picture total. The call's requires on the
  // three prefixes holds by itself. Without the attribute, automatic induction makes this call
  // itself and the lemma verifies with an empty body.
  lemma {:induction false} R2_pairwise(book: seq<int>, text: seq<int>, pics: seq<int>)
    requires |book| == |text| == |pics|
    requires forall i :: 0 <= i < |book| ==> book[i] == text[i] + pics[i]
    ensures Pages(book) == Pages(text) + Pages(pics)
    decreases |book|
  {
    if |book| > 0 {
      var n := |book| - 1;
      // ? assert forall i :: 0 <= i < n ==> book[..n][i] == text[..n][i] + pics[..n][i];
      R2_pairwise(book[..n], text[..n], pics[..n]);   // ◀ R2
    }
  }

  // R3 · `assert a == a[..k] + a[k..];` changes the CONTEXT. A fact about an append
  // (Pages(x + y)) applies to a whole sequence only once it is known to BE that append. The
  // assert proves it element by element; afterwards Pages(a) and Pages(a[..k] + a[k..]) are
  // interchangeable.
  lemma R3_split(a: seq<int>, k: int)
    requires 0 <= k <= |a|
    ensures Pages(a) == Pages(a[..k] + a[k..])
  {
    // ? assert Pages(a) == Pages(a[..k]) + Pages(a[k..]);
    assert a == a[..k] + a[k..];   // ◀ R3
  }

  // R4 · a ghost function written as one seq comprehension, `seq(k, i requires 0 <= i < k => E)`,
  // changes the CONTEXT wherever it is used: its length k and each element E (at an index in
  // range) are known with no step, so it needs no ensures of its own. No step to toggle here;
  // the probes show what is known.
  lemma R4_comprehension(a: seq<int>, k: int)
    requires 0 < k && |a| == 2 * k
  {
    // ? assert |Bind(a, k)| == k;
    // ? assert Bind(a, k)[0] == a[0] + a[k];
    // ? assert Bind(a, k)[k - 1] == a[k - 1] + a[2 * k - 1];
  }

  // R5 · `reveal Right();` changes the CONTEXT: from that line on, the body of the opaque Right
  // is known, so Right(t, m) can be computed. Before it, only Right's ensures (its range) is.
  lemma R5_reveal(t: int)
    requires 0 <= t < SEATS
    ensures Right(t, 4) == (t + 4) % SEATS
  {
    // ? assert 0 <= Right(t, 4) < SEATS;
    reveal Right();   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: two shelves side by side add up. Induction on the second shelf: when it is
  // empty, a + b is a (one extensionality step); otherwise unfold the last book (R1) and call the
  // lemma on the shorter second shelf (R2).
  lemma {:induction false} W1_append(a: seq<int>, b: seq<int>)
    ensures Pages(a + b) == Pages(a) + Pages(b)
    decreases |b|
  {
    if |b| == 0 {
      assert a + b == a;   // ◀ W1
    } else {
      assert (a + b)[..|a + b| - 1] == a + b[..|b| - 1];   // ◀ W1
      W1_append(a, b[..|b| - 1]);   // ◀ W1
    }
  }

  // W2 · R2 + R3 + R4 + W1: binding keeps the page count. Bind(a, k) is pointwise the first half
  // plus the second half (R4), so R2 adds the two halves' totals; R3 sees a as the two halves
  // appended, and W1 adds them.
  lemma W2_bind(a: seq<int>, k: int)
    requires 0 <= k && |a| == 2 * k
    ensures Pages(Bind(a, k)) == Pages(a)
  {
    R2_pairwise(Bind(a, k), a[..k], a[k..]);   // ◀ W2
    // ? assert Pages(Bind(a, k)) == Pages(a[..k]) + Pages(a[k..]);
    assert a == a[..k] + a[k..];   // ◀ W2
    W1_append(a[..k], a[k..]);   // ◀ W2
  }

  // W3 · R4 + R5: one round, seat by seat. If the numbers repeat with period 2 * m (seat t holds
  // f[t % (2 * m)]), then after a round with gap m they repeat with period m, through Bind(f, m).
  // Seat t and seat t + m sit in the two halves of one period, so each adds the other's number.
  // After the reveal the verifier splits m over the set and t % (2 * m) into its halves by
  // itself. The probe shows the round's elements are known before the reveal, Right's body not.
  lemma W3_round(v: seq<int>, f: seq<int>, m: int)
    requires |v| == SEATS && m in {1, 2, 4, 8} && |f| == 2 * m
    requires forall t :: 0 <= t < SEATS ==> v[t] == f[t % (2 * m)]
    ensures forall t :: 0 <= t < SEATS ==> Round(v, m)[t] == Bind(f, m)[t % m]
  {
    // ? assert Round(v, m)[0] == v[0] + v[Right(0, m)];
    reveal Right();   // ◀ W3
  }

  // W4 · W3 + W2: two rounds, gaps 8 then 4. Name the bound shelf g8. The first W3 call gives the
  // per-seat fact the second call requires (at gap 8 the pattern f is v itself: t % 16 is t);
  // the W2 calls carry the page total through both bindings.
  lemma W4_two_rounds(v: seq<int>)
    requires |v| == SEATS
    ensures forall t :: 0 <= t < SEATS ==> Round(Round(v, 8), 4)[t] == Bind(Bind(v, 8), 4)[t % 4]
    ensures Pages(Bind(Bind(v, 8), 4)) == Pages(v)
  {
    var g8 := Bind(v, 8);
    W3_round(v, v, 8);   // ◀ W4
    W3_round(Round(v, 8), g8, 4);   // ◀ W4
    W2_bind(v, 8);   // ◀ W4
    W2_bind(g8, 4);   // ◀ W4
  }
}
