/* Guide for M179 (Dynamic taint tracking is sound).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/15_security_and_sandboxing/M179_taint_straight_line/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny M179` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no registers, no taint bits).
Assumed: Dafny basics (datatypes, `match`, ghost functions, lemmas, `requires`/`ensures`,
sequences and slices), and a front-to-back fold such as M172's Replay.
*/
module M179Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A command log for an int stack, as in M172, plus Read: it pushes an outside value x.
  // Do(st, o, x) runs one command; Replay(st, ops, xs) runs ops front to back, where xs[j] is the
  // value command j pushes if it is a Read (other commands ignore it). Two runs of the same log
  // with different xs push different values, but always the same NUMBER of values.
  datatype Op = Skip | Undo | Push(v: int) | Read

  ghost function Do(st: seq<int>, o: Op, x: int): seq<int> {
    match o
    case Skip => st
    case Undo => if |st| == 0 then [] else st[..|st| - 1]
    case Push(v) => st + [v]
    case Read => st + [x]
  }

  ghost function Replay(st: seq<int>, ops: seq<Op>, xs: seq<int>): seq<int>
    requires |xs| == |ops|
    decreases |ops|
  {
    if |ops| == 0 then st else Replay(Do(st, ops[0], xs[0]), ops[1..], xs[1..])
  }

  // A printer log: o is what was printed, f is false once a bad item was printed.
  datatype Log = Log(o: seq<int>, f: bool)

  ghost function Emit(l: Log, x: int, bad: bool): Log {
    l.(o := l.o + [x], f := l.f && !bad)
  }

  // ==== Part R ===============================================================================

  // R1 · a two-run lemma proved by induction changes the CONTEXT at its recursive call: calling
  // it on the rest of the log, from the two states after one command (each run with its own
  // input), gives the lemma's ensures for the rest, which is the ensures for the whole log once
  // Replay unfolds one command. The requires must hold of the two stepped states (here: equal
  // lengths). The first parameters change in the call, so Dafny's default measure (all the
  // parameters, in order) does not decrease: the lemma needs `decreases |ops|`.
  // ({:induction false} turns off Dafny's automatic induction, which would supply the call: see
  // the probe lemma after this one.)
  lemma {:induction false} R1_LenRun(st1: seq<int>, st2: seq<int>, ops: seq<Op>, xs: seq<int>, ys: seq<int>)
    requires |st1| == |st2| && |xs| == |ops| && |ys| == |ops|
    ensures |Replay(st1, ops, xs)| == |Replay(st2, ops, ys)|
    decreases |ops|                                                         // ◀ R1
  {
    if |ops| > 0 {
      // ? assert |Do(st1, ops[0], xs[0])| == |Do(st2, ops[0], ys[0])|;
      R1_LenRun(Do(st1, ops[0], xs[0]), Do(st2, ops[0], ys[0]), ops[1..], xs[1..], ys[1..]);  // ◀ R1
    }
  }

  // ? lemma R1_Auto(st1: seq<int>, st2: seq<int>, ops: seq<Op>, xs: seq<int>, ys: seq<int>) requires |st1| == |st2| && |xs| == |ops| && |ys| == |ops| ensures |Replay(st1, ops, xs)| == |Replay(st2, ops, ys)| decreases |ops| { }

  // R2 · generalizing changes the GOAL: a statement about two runs from ONE start is not an
  // induction hypothesis for itself, because after one Read the two stacks differ (the probe),
  // so the rest of the two runs starts from two states. Prove the statement for two RELATED
  // starts (R1, related by equal length), then the one-start statement is one call with the
  // start as both states: the relation holds of (st, st) with no help.
  lemma R2_SameLen(st: seq<int>, ops: seq<Op>, xs: seq<int>, ys: seq<int>)
    requires |xs| == |ops| && |ys| == |ops|
    ensures |Replay(st, ops, xs)| == |Replay(st, ops, ys)|
  {
    if |ops| > 0 {
      // ? assert Do(st, ops[0], xs[0]) == Do(st, ops[0], ys[0]);
    }
    R1_LenRun(st, st, ops, xs, ys);   // ◀ R2
  }

  // R3 · a relation "agree wherever unmarked", `forall k :: 0 <= k < |h| && !h[k] ==> …`,
  // changes the GOAL LIST: every index in a predicate must be in range, so the predicate needs
  // the lengths (the ◀ line) before the forall. With them, a write keeps the relation with no
  // help: writing two different values marks the position (h[d := true]); writing one value to
  // both may unmark it. `s[d := v]` is s with position d replaced: s[d := v][d] == v is known,
  // and s[d := v][k] == s[k] only where k != d is known.
  // SameOff(a, b, h): a and b agree at every position that h does not mark.
  ghost predicate SameOff(a: seq<int>, b: seq<int>, h: seq<bool>)
  {
    && |a| == |h| && |b| == |h|                              // ◀ R3
    && forall k :: 0 <= k < |h| && !h[k] ==> a[k] == b[k]
  }

  lemma R3_write(a: seq<int>, b: seq<int>, h: seq<bool>, d: int, x: int, y: int)
    requires SameOff(a, b, h) && 0 <= d < |h|
    ensures SameOff(a[d := x], b[d := y], h[d := true])
    ensures SameOff(a[d := x], b[d := x], h[d := false])
    // ? ensures SameOff(a[d := x], b[d := y], h)
  {
    // ? assert a[d := x][d] == x;
    // ? assert a[d := x][0] == a[0];
  }

  // R4 · a guarded conjunct `l1.f ==> l1.o == l2.o` changes the CONTEXT: the two logs are known
  // equal only while run 1 has printed nothing bad. Once a bad item is printed the two runs may
  // print different values and the flag falls, so the guarded form survives where the plain
  // equality (the probe) cannot.
  lemma R4_emit(l1: Log, l2: Log, x: int, y: int, bad: bool)
    requires l1.f ==> l1.o == l2.o                       // ◀ R4
    requires !bad ==> x == y
    ensures Emit(l1, x, bad).f ==> Emit(l1, x, bad).o == Emit(l2, y, bad).o
    // ? ensures Emit(l1, x, bad).o == Emit(l2, y, bad).o
  {
  }

  // R5 · a datatype update `l.(o := e)` changes the CONTEXT: it is l with field o replaced by e,
  // and every other field unchanged. The verifier knows both facts by itself, so functions built
  // from updates (Emit) unfold with no help.
  lemma R5_update(l: Log, x: int)
  {
    // ? assert l.(o := l.o + [x]).o == l.o + [x];
    // ? assert l.(o := l.o + [x]).f == l.f;
    // ? assert Emit(l, x, true) == Log(l.o + [x], false);
    // ? assert l.(o := l.o + [x]) == l;
  }

  // ==== Part W ===============================================================================

  // A one-cell machine: v is the cell, hid says it holds an outside value, o is the printout,
  // f is false once a hidden value was printed. Act(b, c, x) runs one command (x is the outside
  // value an Input reads); Go(b, cs, xs) runs cs front to back.
  datatype Cmd = Load(k: int) | Input | Double | Print
  datatype Box = Box(v: int, hid: bool, o: seq<int>, f: bool)

  ghost function Act(b: Box, c: Cmd, x: int): Box {
    match c
    case Load(k) => b.(v := k, hid := false)
    case Input => b.(v := x, hid := true)
    case Double => b.(v := 2 * b.v)
    case Print => b.(o := b.o + [b.v], f := b.f && !b.hid)
  }

  ghost function Go(b: Box, cs: seq<Cmd>, xs: seq<int>): Box
    requires |xs| == |cs|
    decreases |cs|
  {
    if |cs| == 0 then b else Go(Act(b, cs[0], xs[0]), cs[1..], xs[1..])
  }

  // W1 · R1 + R2 + R4 + R5: two runs of Go from one start with any two inputs; if both end with
  // f, their printouts are equal.
  //   the relation, one conjunct per role: printouts equal while run 1 is clean (R4), and an
  //   unhidden cell holds the same value in both runs;
  //   the two-run lemma from related starts, by induction (R1);
  //   the one-start statement: one call with b as both states (R2).
  ghost predicate W1_Rel(b1: Box, b2: Box)
  {
    && (b1.f ==> b1.o == b2.o)             // ◀ W1
    && (!b1.hid ==> b1.v == b2.v)          // ◀ W1
  }

  lemma {:induction false} W1_RelRun(b1: Box, b2: Box, cs: seq<Cmd>, xs: seq<int>, ys: seq<int>)
    requires W1_Rel(b1, b2) && |xs| == |cs| && |ys| == |cs|
    ensures W1_Rel(Go(b1, cs, xs), Go(b2, cs, ys))
    decreases |cs|
  {
    if |cs| > 0 {
      W1_RelRun(Act(b1, cs[0], xs[0]), Act(b2, cs[0], ys[0]), cs[1..], xs[1..], ys[1..]);   // ◀ W1
    }
  }

  lemma W1_Sound(b: Box, cs: seq<Cmd>, xs: seq<int>, ys: seq<int>)
    requires |xs| == |cs| && |ys| == |cs|
    ensures Go(b, cs, xs).f && Go(b, cs, ys).f ==> Go(b, cs, xs).o == Go(b, cs, ys).o
  {
    // ? assert W1_Rel(b, b);
    W1_RelRun(b, b, cs, xs, ys);   // ◀ W1
  }
}
