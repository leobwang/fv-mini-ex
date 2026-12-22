/* Guide for E138 (Directory lookup).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet). A probe that is an
    `ensures` line asks the same about the function's body.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/easy/E138_directory_lookup/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny E138` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Assumed: functions with `ensures` (a body that is one expression); maps, `k in m` and `m[k]`;
datatypes, `d.C?` and fields `d.f`; an option type (E113).
*/
module E138Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A process table, the OS cousin of an inode table. pt: PT maps a process ID to its process:
  // Running(fds) (alive, with its file-descriptor table fds: map<int, nat> from a descriptor
  // number to the ID of the open file behind it) or Zombie(status) (exited: it has no
  // descriptor table at all). Maybe<T> is the guide's own option type: Nothing or Just(x).
  datatype Maybe<T> = Nothing | Just(x: T)
  datatype Proc = Running(fds: map<int, nat>) | Zombie(status: int)
  type PT = map<int, Proc>

  // ==== Part R ===============================================================================

  // R1 · a field of a map value, `m[k].f`, changes the GOAL: it adds TWO goals, `k in m` (for the
  // lookup) and `m[k].C?` (for the field, where C is the constructor that has f). A test
  // `A && B && C` is the guard that supplies them: each conjunct is checked knowing the ones to
  // its LEFT, so the order is "the key exists", "it has the right constructor", then whatever
  // reads the field. `d.C?` itself needs only d, and ruling out the other constructor decides it.
  lemma R1_guards(pt: PT, p: int, fd: int) {
    // ? var t := pt[p].fds;
    // ? var t := if p in pt then pt[p].fds else map[];
    // ? var t := if pt[p].Running? && p in pt then pt[p].fds else map[];
    // ? var t := if p in pt && pt[p].Running? then pt[p].fds else map[];
    // ? var b := p in pt && pt[p].Running? && fd in pt[p].fds;
    // ? assert p in pt && !pt[p].Running? ==> pt[p].Zombie?;
  }

  // R2 · an option result specified by an iff, `ensures F(..).Just? <==> c`, changes the GOAL
  // LIST: both directions are goals on both branches of the body. With the body
  // `if c then Just(e) else Nothing`, the then-branch knows c and builds a Just, the else-branch
  // knows !c and builds a Nothing, so the iff holds on each with no step. A second ensures
  // `F(..).Just? ==> F(..).x == e` reads the value only where it exists (behind the ==>), and
  // the then-branch's Just(e) gives it. `.Just?` false is the same as `== Nothing`.
  function R2_OpenFile(fds: map<int, nat>, fd: int): Maybe<nat>
    ensures R2_OpenFile(fds, fd).Just? <==> fd in fds
    ensures R2_OpenFile(fds, fd).Just? ==> R2_OpenFile(fds, fd).x == fds[fd]
    // ? ensures R2_OpenFile(fds, fd) == Nothing <==> fd !in fds
  {
    if fd in fds then Just(fds[fd]) else    // ◀ R2
    Nothing
  }

  lemma R2_values() {
    // ? assert R2_OpenFile(map[3 := 70], 3) == Just(70);
    // ? assert R2_OpenFile(map[3 := 70], 4) == Nothing;
    // ? assert R2_OpenFile(map[3 := 70], 4) == Just(0);
  }
}
