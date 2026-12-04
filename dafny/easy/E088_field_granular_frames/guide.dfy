/* Guide for E088 (Frames that name a field).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is a
    whole clause or statement shows a broken alternative on purpose.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E088_field_granular_frames/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E088` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no nodes, no marking).
Assumed: Dafny basics, classes with `var` fields, `modifies` and `reads` naming whole objects, the
field frame of one object (``modifies p`x``, E068), `opaque` functions, and the aggregate `forall`
statement (E034), here over a set of objects: `forall l | l in ls { l.on := true; }`.
*/
module E088Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A lamp has a power rating and a switch. Low(ls) says every lamp in the set ls draws at most
  // 60 watts. Low and LowWide have the same body and differ only in their frame: Low reads one
  // field of each lamp, LowWide reads whole lamps. Both are opaque, so a caller never sees the
  // body: what it knows about Low(ls) after a write comes from the frame alone.
  class Lamp {
    var watts: int
    var on: bool
  }

  opaque ghost predicate Low(ls: set<Lamp>)
    reads ls`watts
  {
    forall l :: l in ls ==> l.watts <= 60
  }

  opaque ghost predicate LowWide(ls: set<Lamp>)
    reads ls
  {
    forall l :: l in ls ==> l.watts <= 60
  }

  // AllOnWide switches on every lamp in ls; its frame is every field of every lamp in ls.
  method AllOnWide(ls: set<Lamp>)
    modifies ls
    ensures forall l :: l in ls ==> l.on
  {
    forall l | l in ls {
      l.on := true;
    }
  }

  // ==== Part R ===============================================================================

  // R1 · ``reads ls`watts`` (a set of objects, then a backtick and one field) changes the GOAL LIST
  // of the function: its body may read the field watts of the lamps in ls, and nothing else. It
  // also changes the CONTEXT of every caller: Low(ls) keeps its value across any write that does
  // not touch the field watts of a lamp in ls. Here l may or may not be in ls; writing l.on keeps
  // Low(ls) all the same, so no `requires l !in ls` is needed. Writing l.watts may change it.
  method R1_Toggle(ls: set<Lamp>, l: Lamp)
    requires Low(ls)
    modifies l
    ensures Low(ls)
  {
    l.on := !l.on;
    // ? l.watts := 40;
  }

  // R2 · `reads ls` (whole objects) changes the CONTEXT less: LowWide(ls) keeps its value only
  // across writes to objects known to be outside ls. Writing ANY field of a lamp that may be in ls,
  // even l.on, which the body never reads, makes the verifier forget LowWide(ls).
  method R2_Toggle(ls: set<Lamp>, l: Lamp)
    requires LowWide(ls)
    requires l !in ls                        // ◀ R2
    modifies l
    ensures LowWide(ls)
  {
    l.on := !l.on;
  }

  // R3 · ``modifies ls`on`` changes the GOAL LIST of the method: it may write the field on of the
  // lamps in ls, and nothing else. Its callers learn that every other field of every object, the
  // field watts of the lamps in ls included, kept its value.
  method R3_AllOn(ls: set<Lamp>)
    modifies ls`on
    ensures forall l :: l in ls ==> l.on
  {
    forall l | l in ls {
      l.on := true;
    }
    // ? forall l | l in ls { l.watts := 0; }
  }

  // R4 · `modifies ls` (whole objects) changes a caller's CONTEXT more: after the call, every field
  // of every lamp in ls is forgotten, watts included. A fact that reads ls`watts survives only
  // when the verifier knows the two sets share no lamp (`!!`, disjoint).
  method R4_Caller(ls: set<Lamp>, ms: set<Lamp>)
    requires Low(ms)
    requires ls !! ms                        // ◀ R4
    modifies ls
    ensures Low(ms)
  {
    AllOnWide(ls);
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R3: a caller whose own frame is ``modifies ls`on`` switches on all of ls and keeps
  // Low(ms) for ANY set ms, overlapping ls or not: R3_AllOn writes no watts field, and Low reads
  // nothing else. The callee's frame must lie inside the caller's: AllOnWide's does not.
  method W1_Caller(ls: set<Lamp>, ms: set<Lamp>)
    requires Low(ms)
    modifies ls`on
    ensures Low(ms)
    ensures forall l :: l in ls ==> l.on
  {
    R3_AllOn(ls);                            // ◀ W1
    // ? assert forall l :: l in ls ==> l.watts == old(l.watts);
    // ? AllOnWide(ls);
  }
}
