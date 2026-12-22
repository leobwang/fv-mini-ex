/* Guide for M292 (Seqlock readers never accept a torn snapshot).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/20_processes_and_scheduling/M292_seqlock_reader_model/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M292` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on a property of a different shape (it relates two moments of a run).
Assumed: Dafny basics (datatypes and update syntax `d.(f := v)`, ghost predicates, lemmas,
recursive lemma calls, sequences and slices).
*/
module M292Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A packing bench. An order is a list of 3 part numbers. want is the order being packed, tray
  // the parts put in so far, book every order ever taken, box the last box shipped, and sent says
  // that something has been shipped. Three steps: Take (start a new order, with an empty tray),
  // Put (the next part of want goes into the tray) and Ship (a full tray becomes the box).
  // PNext is "some step", and PTrace(t) is a run: t[0] satisfies PInit and every two neighbours
  // are one PNext step apart. The safety property is Honest: the shipped box is an order in the
  // book. PInv is the inductive invariant.
  datatype P = P(want: seq<int>, tray: seq<int>, book: seq<seq<int>>, sent: bool, box: seq<int>)

  ghost predicate PInit(p: P)
  {
    |p.want| == 3 && p.tray == [] && p.book == [p.want] && !p.sent
  }
  ghost predicate Take(p: P, p': P)
  {
    && |p'.want| == 3
    && p' == p.(want := p'.want, tray := [], book := p.book + [p'.want])
  }
  ghost predicate Put(p: P, p': P)
  {
    |p.tray| < |p.want| && p' == p.(tray := p.tray + [p.want[|p.tray|]])
  }
  ghost predicate Ship(p: P, p': P)
  {
    |p.tray| == 3 && p' == p.(sent := true, box := p.tray, tray := [])
  }
  ghost predicate PNext(p: P, p': P) { Take(p, p') || Put(p, p') || Ship(p, p') }
  ghost predicate PTrace(t: seq<P>)
  {
    |t| > 0 && PInit(t[0]) && forall j :: 0 <= j < |t| - 1 ==> PNext(t[j], t[j + 1])
  }
  ghost predicate Honest(p: P) { p.sent ==> p.box in p.book }
  ghost predicate PInv(p: P)
  {
    && |p.want| == 3 && p.want in p.book
    && |p.tray| <= 3 && p.tray == p.want[..|p.tray|]
    && Honest(p)
  }

  // A hasty bench: ShipEarly does not look whether the tray is full.
  ghost predicate ShipEarly(p: P, p': P)
  {
    p' == p.(sent := true, box := p.tray, tray := [])
  }
  ghost predicate PTraceHasty(t: seq<P>)
  {
    && |t| > 0 && PInit(t[0])
    && forall j :: 0 <= j < |t| - 1 ==>
         (Take(t[j], t[j + 1]) || Put(t[j], t[j + 1]) || ShipEarly(t[j], t[j + 1]))
  }

  // ==== Part R ===============================================================================

  // R1 · `assert u[..n] == u;` with n == |u| changes the CONTEXT. The slice of a whole sequence is
  // that sequence, but the verifier does not see it by itself: the assert makes it compare the two
  // element by element (extensionality). Afterwards a fact about u (here: u is in the list) is
  // also a fact about u[..n].
  lemma R1_whole_slice(u: seq<int>, n: nat, list: seq<seq<int>>)
    requires |u| == n && u in list
    ensures u[..n] in list
  {
    // ? assert |u[..n]| == |u|;
    // ? assert u[..n] == u;
    assert u[..n] == u;         // ◀ R1
  }

  // R2 · `if Step(p, p') { ... }` changes the CONTEXT: inside, p' is the result of that one step.
  // PNext is a disjunction and Dafny tries each step by itself. To find the step that fails, ask
  // `assert Step(p, p') ==> PInv(p');` for each of them. Then put the missing fact (R1) under that
  // step's `if`. Here only Ship needs help: the full tray is want[..3], and the book holds want.
  lemma R2_step(p: P, p': P)
    requires PInv(p) && PNext(p, p')
    ensures PInv(p')
  {
    // ? assert Take(p, p') ==> PInv(p');
    // ? assert Put(p, p') ==> PInv(p');
    // ? assert Ship(p, p') ==> PInv(p');
    if Ship(p, p') {
      // ? assert p.tray == p.want[..3];
      assert p.want[..3] == p.want;     // ◀ R2
    }
  }

  // R3 · a bound `stamp <= ver` changes the CONTEXT of a conditional fact. A price has a version
  // number ver that goes up by one at every change. Somebody noted the price down (note) together
  // with the version of that moment (stamp). "stamp == ver ==> note == price" says the note is
  // right as long as the stamp is current. A price change keeps this fact only because it makes
  // the stamp out of date: with stamp <= ver, the new version is above stamp. Without the bound,
  // stamp could be ver + 1, and the change would make a wrong note look current.
  lemma R3_stale(ver: nat, price: int, stamp: nat, note: int, ver': nat, price': int)
    requires stamp == ver ==> note == price
    requires stamp <= ver               // ◀ R3
    requires ver' == ver + 1            // the price changes: a new version, any new price
    ensures stamp == ver' ==> note == price'
  {
    // ? assert stamp != ver';
    // ? assert note == price;
  }

  // R4 · induction along a run changes the CONTEXT twice. The recursive call on k - 1 is the
  // induction hypothesis, PInv at t[k - 1]. The step lemma R2_step carries PInv over the last step,
  // from t[k - 1] to t[k]; Dafny cannot redo its proof here, because it needs R2's assert. The
  // step lemma's `requires` are goals at the call: PInv(t[k - 1]) comes from the recursive call,
  // PNext from PTrace. At k == 0, PInit gives PInv with no step.
  lemma R4_trace(t: seq<P>, k: nat)
    requires PTrace(t) && k < |t|
    ensures PInv(t[k])
  {
    if k > 0 {
      // ? assert PNext(t[k - 1], t[k]);
      R4_trace(t, k - 1);               // ◀ R4
      R2_step(t[k - 1], t[k]);          // ◀ R4
    }
  }

  // R5 · `forall k | R(k) { L(k); }` changes the CONTEXT: L's ensures at every k in R becomes
  // known, here PInv, and so Honest, at every index. The body is a single lemma call, so the
  // statement needs no `ensures`.
  lemma R5_all(t: seq<P>)
    requires PTrace(t)
    ensures forall k :: 0 <= k < |t| ==> Honest(t[k])
  {
    forall k | 0 <= k < |t| {
      R4_trace(t, k);                   // ◀ R5
    }
  }

  // R6 · `assert Q(t);` at a concrete t changes the CONTEXT: it puts a witness of
  // `exists t :: Q(t) && ...` into the proof. Dafny never invents the run itself. With the states
  // written as literals it checks every link by itself, and it also evaluates the rest of the
  // `exists` (here: the box [7] is not in the book) on the last literal.
  lemma R6_witness()
    ensures exists t: seq<P> :: PTraceHasty(t) && !Honest(t[|t| - 1])
  {
    var p0 := P([7, 8, 9], [], [[7, 8, 9]], false, []);
    var p1 := P([7, 8, 9], [7], [[7, 8, 9]], false, []);
    var p2 := P([7, 8, 9], [], [[7, 8, 9]], true, [7]);
    // ? assert Put(p0, p1);
    // ? assert Ship(p1, p2);
    // ? assert !Honest(p2);
    // ? assert PTraceHasty([p0, p2]);
    assert PTraceHasty([p0, p1, p2]);   // ◀ R6
  }

  // ==== Part W ===============================================================================

  // W1 · R4 + R5 for a property of two moments: an order that is in the book at moment i is in the
  // book at every later moment. The induction (R4) runs on the later index k and stops at i; no
  // step lemma is needed, because one PNext step only appends to the book. The forall statement
  // (R5) collects it over every later index.
  lemma W1_stays(t: seq<P>, o: seq<int>, i: nat, k: nat)
    requires PTrace(t) && i <= k < |t| && o in t[i].book
    ensures o in t[k].book
  {
    if i < k {
      W1_stays(t, o, i, k - 1);         // ◀ W1
    }
  }

  lemma W1_all(t: seq<P>, o: seq<int>, i: nat)
    requires PTrace(t) && i < |t| && o in t[i].book
    ensures forall k :: i <= k < |t| ==> o in t[k].book
  {
    forall k | i <= k < |t| {
      W1_stays(t, o, i, k);             // ◀ W1
    }
  }
}
