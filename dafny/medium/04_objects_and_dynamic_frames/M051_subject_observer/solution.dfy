// M051 | Subject and observers | 10-15 min | observer pattern, invariant over objects it does not own, loop modifies, distinctness, old in loop invariants
// GOAL
//   Observer pattern: a Subject holds an int `value` and a seq `list` of registered Observers,
//   each with a copy `cache` of the value, a counter `notified` and a back pointer `subject`.
//   Implement the constructor, Register(o) (attach o) and SetValue(v) (set value, notify every
//   observer exactly once). The ghost set Obs (the elements of list) is not owned: anyone holding
//   an observer may write it. o`cache (a field frame) is the one field cache of o.
//
// GUIDE
//   Entries R1–R6: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   Each hole below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
class Observer {
  var cache: int
  var notified: nat
  var subject: Subject?

  constructor ()
    ensures cache == 0 && notified == 0 && subject == null
  {
    cache := 0;
    notified := 0;
    subject := null;
  }
}
// END SPEC

/* SKELETON · Valid is frozen; the hole is constructor (Subject), which must establish it
  Read Valid first: the constructor and every method must leave its three conjuncts true.
  1. The value is v.
  2. No observers yet: list is empty, and so is the ghost set Obs, so the two agree.        R3
     With no observers, the no-duplicates and caching conjuncts have nothing to check.
  Checkpoints. Without step 1: one "a postcondition could not be proved on this return
  path", on value == v. Without list := []: two such errors, on Valid's
  Obs == (set o | o in list) and on its no-duplicates conjunct. Without Obs := {}: one, on
  Valid's Obs == (set o | o in list).
*/

// BEGIN SPEC
class Subject {
  var value: int
  var list: seq<Observer>
  ghost var Obs: set<Observer>

  ghost predicate Valid()
    reads this, Obs
  {
    Obs == (set o | o in list) &&
    (forall i, j :: 0 <= i < j < |list| ==> list[i] != list[j]) &&
    (forall o :: o in Obs ==> o.cache == value && o.subject == this)
  }

  constructor (v: int)
    ensures Valid() && value == v && Obs == {}
// END SPEC
  {
    value := v;
    list := [];
    Obs := {};
  }

/* SKELETON · Register
  Register may write this and two fields of o: o.cache and o.subject. Not o.notified.
  1. o joins Obs, so it must meet what Valid asks of every member: its cache is this
     subject's value, and its subject is this.                                              R1
  2. Attach o: append it to list and add it to Obs, so the two stay in step.               R3
  Steps 1 and 2 may come in any order: Valid is checked only when Register returns, not
  between statements.
  The observers already registered are not disturbed: o !in Obs, so writing o changes none
  of them (R2). o is not in list either (Obs == (set o | o in list)), so list stays
  duplicate-free. value is never assigned, so value == old(value) holds. No assert needed.  R2, R3
  Checkpoints. Without o's cache or without o's subject: one "a postcondition could not be
  proved on this return path", on Valid's forall o :: o in Obs ==> o.cache == value && …
  Without the list update, or without the Obs update: the same error, on Valid's
  Obs == (set o | o in list). Writing o.notified: "assignment might update an object not in
  the enclosing context's modifies clause".
*/

// BEGIN SPEC
  method Register(o: Observer)
    requires Valid() && o !in Obs
    modifies this, o`cache, o`subject
    ensures Valid() && value == old(value) && Obs == old(Obs) + {o}
// END SPEC
  {
    o.cache := value;
    o.subject := this;
    list := list + [o];
    Obs := Obs + {o};
  }

/* SKELETON · SetValue
  SetValue may write this and every field of every observer in Obs.
  1. Set value to v.
  2. One loop, for i := 0 to |list|, that writes v into list[i].cache and adds one to
     list[i].notified. Every list[i] is in Obs (Valid's first conjunct), so these writes are
     inside SetValue's modifies clause. No assert needed.
  3. Give the loop its own frame, `modifies Obs`: it writes only observers. Then value, list
     and Obs keep their values across the loop.                                             R4
  4. Invariants:
       done part:       every list[k] with k < i caches v and has notified one more than
                        when SetValue started (old(…) + 1)                                  R6
       untouched part:  every list[k] with k >= i still has the notified it started with.
                        It stays untouched because list has no duplicates (Valid)           R6
       back pointers:   every observer in Obs still has subject == this. The loop's frame
                        is whole observers, so without this the loop head forgets it        R5
  5. After the loop (i = |list|) the done part covers all of list, hence all of Obs: every
     observer caches v and was notified once. No assert needed.
  Checkpoints. Without step 1: two "a postcondition could not be proved on this return
  path", on Valid's forall o :: o in Obs ==> o.cache == value && … and on value == v.
  Without the back-pointer invariant: one such error, on the same conjunct of Valid.
  Without the untouched-part invariant: one "this invariant could not be proved to be
  maintained by the loop", on the done-part invariant. Without the loop's modifies clause
  (invariants kept): five errors, all in the two list invariants, because the loop head
  forgets list. In the done part: "index out of range" at both list[k] and "target object
  might be null" at both list[k]; in the untouched part: "target object might be null" at
  old(list[k].notified). The loop with no invariants (modifies Obs kept): two postcondition
  errors, on Valid's forall o :: o in Obs ==> o.cache == value && … and on the notified
  ensures.
*/

// BEGIN SPEC
  method SetValue(v: int)
    requires Valid()
    modifies this, Obs
    ensures Valid() && value == v && Obs == old(Obs)
    ensures forall o :: o in Obs ==> o.notified == old(o.notified) + 1
// END SPEC
  {
    value := v;
    for i := 0 to |list|
      modifies Obs
      invariant forall k :: 0 <= k < i ==>
                  list[k].cache == v && list[k].notified == old(list[k].notified) + 1
      // WHY: list has no duplicates, so writing list[i] leaves every later list[k] alone.
      invariant forall k :: i <= k < |list| ==> list[k].notified == old(list[k].notified)
      // WHY: the loop may write any field of an observer, subject included.
      invariant forall o :: o in Obs ==> o.subject == this
    {
      list[i].cache := v;
      list[i].notified := list[i].notified + 1;
    }
  }
}

// BEGIN SPEC
method Client()
{
  var a := new Observer();
  var c := new Observer();
  var b := new Subject(1);
  var s := new Subject(2);
  b.Register(a);
  s.Register(c);
  b.SetValue(5);
  s.SetValue(7);
  b.SetValue(6);
  assert b.Valid() && b.value == 6 && a.cache == 6 && a.notified == 2;
  assert s.Valid() && s.value == 7 && c.cache == 7 && c.notified == 1;
}
// END SPEC

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The constructor sets all three fields of the subject, the ghost one included. Register
    writes o's two fields and attaches o to both list and Obs, in any order (R1, R3). SetValue is one loop
    over list with its own modifies clause (R4) and invariants (R5, R6).
H2. SetValue's loop needs three invariants: the done part (cache == v, notified == old + 1),
    the untouched part (notified == old) and the back pointers (subject == this). Valid's
    no-duplicates conjunct is what keeps the untouched part untouched (R6); the loop's
    `modifies Obs` keeps list, value and Obs (R4).
H3. Register:  o.cache := value; o.subject := this; list := list + [o]; Obs := Obs + {o};
    SetValue, after value := v;:
      for i := 0 to |list|
        modifies Obs
        invariant forall k :: 0 <= k < i ==>
                    list[k].cache == v && list[k].notified == old(list[k].notified) + 1
        invariant forall k :: i <= k < |list| ==> list[k].notified == old(list[k].notified)
        invariant forall o :: o in Obs ==> o.subject == this
      { list[i].cache := v; list[i].notified := list[i].notified + 1; }
*/
