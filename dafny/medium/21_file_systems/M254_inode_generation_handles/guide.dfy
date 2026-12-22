/* Guide for M254 (Inode generations and stale handles).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/21_file_systems/M254_inode_generation_handles/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M254` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no inodes, no handles, no
generations).
Assumed: Dafny basics (classes, constructors, methods, `requires`/`ensures`, `modifies`, `old`,
`while` loops with invariants, arrays, sets, datatypes).
*/
module M254Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A deli-counter ticket roll: `next` is the number printed on the next ticket, and the ghost
  // field `Given` is the set of every number handed out so far. Each entry that needs the roll has
  // its own copy of the class, so its errors stay local.
  //
  // A gauge panel (W1): N sensors, `peak[s]` the highest reading of sensor s so far, and the ghost
  // field `Seen` every reading ever recorded, as a Reading(sensor, val).
  const N: nat := 4
  datatype Reading = Reading(sensor: nat, val: int)

  // ==== Part R ===============================================================================

  // R1 · `Given := Given + {t};` (an update of a `ghost var` field) changes the CONTEXT: afterwards
  // Given is the old set plus t, exactly like an update of an ordinary field. The verifier never
  // updates a ghost field by itself: without the line Given keeps its old value. Ghost fields cost
  // nothing at run time: a method may update them, but a compiled value (a result such as t) may
  // not be computed from them.
  class R1_Roll {
    var next: nat
    ghost var Given: set<nat>

    method Take() returns (t: nat)
      modifies this
      ensures t == old(next) && Given == old(Given) + {t}
    {
      t := next;
      next := next + 1;
      Given := Given + {t};               // ◀ R1
      // ? assert t in Given;
    }
  }

  // R2 · a class invariant `Valid()` changes the GOAL LIST of every method that has
  // `requires Valid()` and `ensures Valid()`: Valid's body is known at the start, and must be proved
  // again at every return. Here it ties the ghost set to the real counter: every ticket given out
  // is below next. That is what makes the next ticket NEW: t == next, and nothing in Given is next.
  // Without the requires, the method knows nothing about the old tickets. Without next := next + 1,
  // the new ticket t == next breaks Valid; the error points into Valid's body.
  class R2_Roll {
    var next: nat
    ghost var Given: set<nat>

    ghost predicate Valid()
      reads this
    {
      forall t: nat :: t in Given ==> t < next
    }

    method Take() returns (t: nat)
      requires Valid()                    // ◀ R2
      modifies this
      ensures Valid() && t !in old(Given) && Given == old(Given) + {t}
    {
      // ? assert next !in Given;
      t := next;
      next := next + 1;                   // ◀ R2
      Given := Given + {t};
    }
  }

  // R3 · `new bool[n](_ => false)` (an array with an initializer) changes the CONTEXT: every
  // element is known to be false. `new bool[n]` alone gives an array whose contents the verifier
  // does not know (the probe below re-allocates without the initializer).
  method R3_init(n: nat) returns (a: array<bool>)
    ensures fresh(a) && a.Length == n
    ensures forall k: nat :: k < n ==> !a[k]
  {
    a := new bool[n](_ => false);
    // ? a := new bool[n];
  }

  // R4 · `decreases e` on a loop changes the GOAL LIST: every pass must make e smaller and keep it
  // >= 0. Dafny guesses a measure only from a comparison guard (`i < n` gives n - i); for a guard
  // such as `x % 2 == 0` or `a[i]` it guesses none, and the loop is "cannot prove termination".
  method R4_halve(x0: nat) returns (x: nat)
    requires x0 > 0
    ensures x % 2 == 1
  {
    x := x0;
    while x % 2 == 0
      invariant x > 0
      decreases x                         // ◀ R4
    {
      x := x / 2;
    }
  }

  // R5 · an existential invariant `exists k: nat :: i <= k < a.Length && a[k] == x` changes the
  // GOAL LIST: it says "what we are looking for is still ahead". A loop whose guard is `a[i] != x`
  // never compares i with a.Length, so this invariant is the only thing that keeps a[i] in range:
  // a k with i <= k < a.Length makes i < a.Length. It is kept by a pass because a[i] != x there,
  // so the k it promises is past i. The `requires` gives it on entry, at i = 0.
  method R5_find(a: array<int>, x: int) returns (i: nat)
    requires exists k: nat :: k < a.Length && a[k] == x
    ensures i < a.Length && a[i] == x
  {
    i := 0;
    while a[i] != x
      invariant exists k: nat :: i <= k < a.Length && a[k] == x   // ◀ R5
      decreases a.Length - i
    {
      // ? assert i + 1 < a.Length;
      i := i + 1;
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2 + R3: the gauge panel. Valid ties every recorded reading to its sensor's peak, one
  // array cell per sensor: the reading is no higher than the peak. The constructor makes the
  // array and an empty Seen; Record raises the peak when the new value is higher, and records the
  // reading (R1). Writing peak[s] changes no other sensor's peak, so the old readings of the other
  // sensors keep their bound with no step.
  class W1_Panel {
    const peak: array<int>
    ghost var Seen: set<Reading>

    ghost predicate Valid()
      reads this, peak
    {
      peak.Length == N &&
      forall r: Reading :: r in Seen ==> r.sensor < N && r.val <= peak[r.sensor]
    }

    constructor ()
      ensures Valid() && Seen == {} && fresh(peak)
    {
      peak := new int[N](_ => 0);
      Seen := {};                                   // ◀ W1
    }

    method Record(s: nat, v: int)
      requires Valid() && s < N
      modifies this, peak
      ensures Valid() && Seen == old(Seen) + {Reading(s, v)}
    {
      if v > peak[s] { peak[s] := v; }              // ◀ W1
      Seen := Seen + {Reading(s, v)};               // ◀ W1
    }
  }

  // W2 · R4 + R5's job, searching from the RIGHT for the LAST position of x. i counts down, so the
  // measure is i itself (R4). The bound is an ordinary invariant here, and the work R5's `exists`
  // did (never run off the array) is done by the other kind of invariant, "nothing found yet": no x
  // to the right of i. It is what the second ensures needs, and it keeps i >= 0: at i = 0 with
  // a[0] != x the array would hold no x at all, which the requires rules out.
  method W2_last(a: array<int>, x: int) returns (i: int)
    requires exists k: nat :: k < a.Length && a[k] == x
    ensures 0 <= i < a.Length && a[i] == x
    ensures forall k: int :: i < k < a.Length ==> a[k] != x
  {
    i := a.Length - 1;
    while a[i] != x
      invariant 0 <= i < a.Length
      invariant forall k: int :: i < k < a.Length ==> a[k] != x    // ◀ W2
      decreases i                                                 // ◀ W2
    {
      i := i - 1;
    }
  }
}
