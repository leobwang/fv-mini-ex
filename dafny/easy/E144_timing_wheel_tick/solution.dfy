// E144 | A hashed timing wheel fires exactly the due timers and loses none | 2-3 min | datatype update, seq update, constant modulus, state invariant, timing wheel, discrete-event simulation
// GOAL
//   A hashed timing wheel (Varghese and Lauck 1987; Kafka and Netty use variants)
//   stores timers in W = 8 slots, so that a clock tick looks at ONE slot instead of every timer.
//   Time is an integer tick counter. Timer(id, due) must fire at time due. The state St holds the
//   clock now, the slots (slots[k] is a set of timers) and fired, the timers that fired at time
//   now, the latest tick. Pending(s) is the set of timers still waiting: the union of the 8 slots.
//   The invariant Inv(s): there are W slots, a timer sits in slot due % W, and it is due after now
//   but at most W ticks ahead. Write Tick(s), the state one tick later. It keeps Inv, moves the
//   clock to s.now + 1, fires exactly the pending timers due then (never early, never late), and
//   keeps every other pending timer (none is lost). Pending is a ghost function: specs may use
//   it, the body of Tick may not.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

// BEGIN SPEC
const W: int := 8

datatype Timer = Timer(id: int, due: int)
datatype St = St(now: int, slots: seq<set<Timer>>, fired: set<Timer>)

ghost predicate Inv(s: St) {
  |s.slots| == W &&
  forall k: int, t: Timer :: 0 <= k < W && t in s.slots[k] ==>
    t.due % W == k && s.now < t.due <= s.now + W
}

ghost function Pending(s: St): set<Timer>
  requires |s.slots| == W
{
  s.slots[0] + s.slots[1] + s.slots[2] + s.slots[3] +
  s.slots[4] + s.slots[5] + s.slots[6] + s.slots[7]
}
// END SPEC

/* SKELETON · Tick
  1. Find the one slot that holds the timers due at the new time. By Inv, a timer's slot is its
     due time % W, and no two different due times in the window now + 1 .. now + W share a
     slot, so everything in that slot is due exactly then. Name its index: var k := …;        R3
  2. The body is one datatype update of s that sets all three fields.                        R1
       now:    one tick later;
       fired:  the contents of slot k, read from the old state s;
       slots:  the old slots with slot k emptied, and every other slot untouched.             R2
  3. Nothing else to write: every ensures is checked from the body and Inv(s) by itself.     W1
  Checkpoints (try them on a copy with tools/check-file <copy>). Every mistake below but the
  last gives "a postcondition could not be proved on this return path"; the related location says
  which. The stub s, or now not advanced: Tick(s).now == s.now + 1. Slot k not emptied:
  Inv(Tick(s)). fired not set: the ensures about fired. The slot of the OLD time instead of the
  new one: two errors, Inv(Tick(s)) and the ensures about fired. All 8 slots emptied: the last
  ensures (timers are lost). k without % W: "index out of range".
*/

// BEGIN SPEC
function Tick(s: St): St
  requires Inv(s)
  ensures Inv(Tick(s))
  ensures Tick(s).now == s.now + 1
  ensures forall t: Timer :: t in Tick(s).fired <==> t in Pending(s) && t.due == s.now + 1
  ensures forall t: Timer :: t in Pending(Tick(s)) <==> t in Pending(s) && t.due != s.now + 1
// END SPEC
{
  var k := (s.now + 1) % W;
  s.(now := s.now + 1, fired := s.slots[k], slots := s.slots[k := {}])
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Only one slot changes. Which one holds the timers due at time s.now + 1 (R3)? Take it out as
    fired, and put an empty set in its place (R2).
H2. var k := the slot index; then one update s.(now := …, fired := …, slots := …) (R1), with a
    seq update for slots (R2). W1 has the same shape, except that it empties the bin of the day
    it starts from, not of the day it moves to.
H3. k is (s.now + 1) % W. fired is s.slots[k], and slots is s.slots[k := {}].
*/
