/* Guide for M255 (Bitmap agrees with block lists).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/21_file_systems/M255_block_bitmap_invariant/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M255` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no inodes, no blocks, no
bitmap of a disk).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, `forall` and `exists` in specs, maps,
datatypes, `assert`).
*/
module M255Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A cloakroom with HOOKS hooks, numbered 0 .. HOOKS - 1. A Room records which hook each coat
  // hangs on (on: a map from coat numbers to hook numbers, so a coat hangs on one hook at most)
  // and a row of lamps over the hooks (taken: taken[h] is lit when hook h has a coat).
  const HOOKS: nat := 8
  type Coat = nat
  datatype Room = Room(on: map<Coat, nat>, taken: seq<bool>)

  // Hung(r, k, h): coat k hangs on hook h. A plain predicate, so the verifier treats each
  // application Hung(r, k, h) as one term (see R3).
  predicate Hung(r: Room, k: Coat, h: nat)
  {
    k in r.on && r.on[k] == h
  }

  // Tidy(r): the lamps are right. Every coat is on a real hook, a lamp is lit exactly when SOME
  // coat hangs on its hook, and no two coats share a hook.
  ghost predicate Tidy(r: Room)
  {
    && |r.taken| == HOOKS
    && (forall k: Coat, h: nat :: Hung(r, k, h) ==> h < HOOKS)
    && (forall h: nat :: h < HOOKS ==> (r.taken[h] <==> exists k: Coat :: Hung(r, k, h)))
    && (forall k: Coat, m: Coat, h: nat :: Hung(r, k, h) && Hung(r, m, h) ==> k == m)
  }

  // Hang(r, k, h): coat k goes on hook h, and h's lamp is lit. Nothing requires k to be new or h
  // to be free: R1 and R2 do not need it.
  function Hang(r: Room, k: Coat, h: nat): Room
    requires |r.taken| == HOOKS && h < HOOKS
  {
    Room(r.on[k := h], r.taken[h := true])
  }

  // Move(r, k, h): coat k moves from its hook to hook h; its old lamp goes out, h's lamp is lit.
  // (W1 adds the requirement that h is free.)
  function Move(r: Room, k: Coat, h: nat): Room
    requires |r.taken| == HOOKS && k in r.on && r.on[k] < HOOKS && h < HOOKS
  {
    Room(r.on[k := h], r.taken[r.on[k] := false][h := true])
  }

  // ==== Part R ===============================================================================

  // R1 · a bridge `forall x, y ensures P(t, x, y) <==> … { }` changes the CONTEXT. A forall
  // statement proves its `ensures` for arbitrary x, y (here the empty body is enough: the
  // verifier unfolds Hung and the map update for one x, y), and afterwards the quantified fact is
  // known. A fact like Tidy(r) is a set of quantifiers over Hung(r, …) terms, and each is used only
  // at terms in the proof that match its trigger (the term pattern the verifier waits to see
  // before it uses the fact for those arguments, here Hung(r, …)). A goal about the new
  // room t mentions only Hung(t, …) terms, which unfold to map facts and never produce a
  // Hung(r, …) term, so Tidy(r) is never used. The bridge states the new predicate through the old
  // one; every Hung(t, m, x) then brings in Hung(r, m, x), and Tidy(r)'s quantifiers fire.
  lemma R1_bridge(r: Room, k: Coat, h: nat)
    requires Tidy(r) && h < HOOKS
    ensures forall m: Coat, x: nat :: Hung(Hang(r, k, h), m, x) ==> x < HOOKS
  {
    var t := Hang(r, k, h);
    // ? assert forall m: Coat, x: nat :: Hung(t, m, x) && m != k ==> x < HOOKS;
    forall m: Coat, x: nat ensures Hung(t, m, x) <==> (Hung(r, m, x) && m != k) || (m == k && x == h) { }  // ◀ R1
  }

  // R2 · a witness `assert P(t);` before an `exists` goal changes the CONTEXT. The verifier never
  // invents a witness: to prove `exists k :: Hung(t, k, h)` it tries only terms already in the
  // proof. Asserting Hung(t, k, h) for the coat k that is actually there puts the term in, and the
  // `exists` follows. Here: after Hang, SOME coat is on hook h.
  lemma R2_witness(r: Room, k: Coat, h: nat)
    requires |r.taken| == HOOKS && h < HOOKS
    ensures exists m: Coat :: Hung(Hang(r, k, h), m, h)
  {
    assert Hung(Hang(r, k, h), k, h);    // ◀ R2
  }

  // R3 · mentioning the second term of a two-term trigger changes the CONTEXT. Tidy's "no two
  // coats share a hook" is `forall k, m, h :: Hung(r, k, h) && Hung(r, m, h) ==> k == m`; the
  // verifier uses it only when BOTH Hung terms, with the same hook, are in the proof. Here the
  // goal brings Hung(r, m, r.on[k]); asserting Hung(r, k, r.on[k]) (true by k in r.on) brings the
  // other one, and the quantifier fires: k and m on one hook means k == m.
  lemma R3_two_terms(r: Room, k: Coat, m: Coat)
    requires Tidy(r) && k in r.on && k != m
    ensures !Hung(r, m, r.on[k])
  {
    assert Hung(r, k, r.on[k]);          // ◀ R3
  }

  // R4 · a forall statement with a range and a body, `forall x, y | R(x, y) ensures Q(x, y)
  // { step }`, changes the CONTEXT. The body proves Q for ONE arbitrary pair that satisfies R, so
  // it may use a step that mentions x and y (an R2/R3 assert); afterwards `forall x, y :: R ==> Q`
  // is known. A plain `forall` in an `ensures` has no place to put such a step. Here: coats listed
  // in a queue q, no coat twice, hang on different hooks.
  lemma R4_ranged(r: Room, q: seq<Coat>)
    requires Tidy(r)
    requires forall n: nat :: n < |q| ==> q[n] in r.on
    requires forall n: nat, p: nat :: n < p < |q| ==> q[n] != q[p]
    ensures forall n: nat, p: nat :: n < p < |q| ==> r.on[q[n]] != r.on[q[p]]
  {
    forall n: nat, p: nat | n < p < |q| ensures r.on[q[n]] != r.on[q[p]] {
      // ? assert r.on[q[n]] != r.on[q[p]];
      assert Hung(r, q[n], r.on[q[n]]) && Hung(r, q[p], r.on[q[p]]);   // ◀ R4
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3 (inside an R4 range): Move keeps the lamps right. One operation both lights a
  // lamp and puts one out, so it needs every tool at once:
  //   the bridge (R1): after the move, coat m is on hook x when it was before and m is not k, or
  //     m is k and x is the new hook;
  //   a witness (R2) for the lamp just lit;
  //   for the lamp just put out (R3 in an R4 range): every coat still hanging after the move is
  //     not on k's OLD hook, because before the move that hook held k alone.
  lemma W1_move(r: Room, k: Coat, h: nat)
    requires Tidy(r) && k in r.on && r.on[k] < HOOKS && h < HOOKS && !r.taken[h]
    ensures Tidy(Move(r, k, h))
  {
    var t := Move(r, k, h);
    forall m: Coat, x: nat ensures Hung(t, m, x) <==> (Hung(r, m, x) && m != k) || (m == k && x == h) { }  // ◀ W1
    assert Hung(t, k, h);                                                               // ◀ W1
    forall m: Coat | m in t.on && m != k ensures !Hung(r, m, r.on[k]) {
      assert Hung(r, k, r.on[k]);                                                       // ◀ W1
    }
  }
}
