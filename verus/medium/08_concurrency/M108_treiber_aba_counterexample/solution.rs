// M108 | ABA: a bad interleaving as a proof | 15-20 min | spec transition system, counterexample trace, exists witness, Map and Seq literals, struct update ..s, reveal_with_fuel
// GOAL
//   A Treiber stack is a linked list that threads share without a lock. head holds the address of
//   the top node, or 0 when the stack is empty. The only write to head is a compare-and-swap:
//   CAS(head, old, new) sets head to new if head still equals old, and fails otherwise, in one
//   indivisible action. The two operations, with the actions of the model in brackets:
//       push(v): node = alloc(v);                                      [push_alloc]
//                h = head; node.next = h;                              [push_link]
//                if CAS(head, h, node) { done } else { link again }    [push_cas]
//       pop():   h = head;                                             [pop_read]
//                n = h.next;                                           [pop_next]
//                if CAS(head, h, n) { free(h); done } else { give up } [pop_cas]
//   The CAS of pop compares addresses, not nodes. If node h was popped, freed, allocated again and
//   pushed again since pop_read, head holds the same address, so the CAS succeeds, although n is
//   old. This is the ABA problem (head went from A to something else and back to A).
//   Prove that the stack is wrong: there is a run of two threads, 0 and 1, whose last state is
//   broken. A run is given as t, its states in order, and who, the thread that acts at each step.
//   valid_trace(t, who) says that t starts in an init state and that each step is one action of
//   the model. An init state holds any correct stack, not only the empty one; both threads are idle
//   and no address has been freed. The field abs is what the stack should hold, top first: a
//   successful push_cas puts its value in front, a successful pop_cas removes the first value. abs is
//   ghost: it exists only for the proof, and no action reads it to decide anything.
//   list(mem, p, s) says that following next from address p gives exactly the values s and then
//   ends at 0. Broken means that list(mem, head, abs) is false. Any run that ends like this is a
//   correct answer.
//   The model: memory is sequentially consistent (one action at a time, seen by both threads at
//   once). Named simplifications: push_link reads head and writes the thread's own node in one
//   action; a pop on an empty stack has no action; a freed address goes to the set free, its old
//   content stays readable, and push_alloc may use it again.
//
// GUIDE
//   Entries R1–R6 and W1: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct Node {
    val: int,
    next: nat,  // the address of the node below this one; 0 = none
}

// How far one thread has got. The fields are the thread's local variables.
enum Local {
    Idle,
    PushNew { node: nat },                // push: has a new node, not linked yet
    PushLinked { node: nat, seen: nat },  // push: read head == seen and wrote it to node's next
    PopSeen { h: nat },                   // pop: read head == h
    PopNext { h: nat, n: nat },           // pop: also read next of h, which was n
}

struct State {
    head: nat,             // shared: the address of the top node; 0 = the stack is empty
    mem: Map<nat, Node>,   // shared: the memory, address -> node
    free: Set<nat>,        // shared: the addresses given back by pop
    loc: Seq<Local>,       // loc[i]: where thread i is
    abs: Seq<int>,         // ghost: what the stack should hold, top first
}

// Following next from address p gives exactly the values in s and then ends at 0.
spec fn list(mem: Map<nat, Node>, p: nat, s: Seq<int>) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        p == 0
    } else {
        p != 0 && mem.dom().contains(p) && mem[p].val == s[0] && list(mem, mem[p].next, s.drop_first())
    }
}

spec fn init(s: State) -> bool {
    &&& list(s.mem, s.head, s.abs)
    &&& s.free == Set::<nat>::empty()
    &&& s.loc == seq![Local::Idle, Local::Idle]
}

// push(v), 1 of 3: get a node at an address a that is free or was never used, and fill it.
spec fn push_alloc(s: State, t: State, i: int, a: nat, v: int) -> bool {
    &&& s.loc[i] == Local::Idle
    &&& a != 0 && (s.free.contains(a) || !s.mem.dom().contains(a))
    &&& t == State {
        mem: s.mem.insert(a, Node { val: v, next: 0 }),
        free: s.free.remove(a),
        loc: s.loc.update(i, Local::PushNew { node: a }),
        ..s
    }
}

// push(v), 2 of 3: read head and write it to the new node's next.
spec fn push_link(s: State, t: State, i: int) -> bool {
    s.loc[i] matches Local::PushNew { node } && t == State {
        mem: s.mem.insert(node, Node { next: s.head, ..s.mem[node] }),
        loc: s.loc.update(i, Local::PushLinked { node, seen: s.head }),
        ..s
    }
}

// push(v), 3 of 3: CAS(head, seen, node). If it fails, link again.
spec fn push_cas(s: State, t: State, i: int) -> bool {
    s.loc[i] matches Local::PushLinked { node, seen } && if s.head == seen {
        t == State { head: node, abs: seq![s.mem[node].val] + s.abs, loc: s.loc.update(i, Local::Idle), ..s }
    } else {
        t == State { loc: s.loc.update(i, Local::PushNew { node }), ..s }
    }
}

// pop(), 1 of 3: read head.
spec fn pop_read(s: State, t: State, i: int) -> bool {
    &&& s.loc[i] == Local::Idle
    &&& s.head != 0
    &&& t == State { loc: s.loc.update(i, Local::PopSeen { h: s.head }), ..s }
}

// pop(), 2 of 3: read next of the node seen.
spec fn pop_next(s: State, t: State, i: int) -> bool {
    s.loc[i] matches Local::PopSeen { h } && t == State {
        loc: s.loc.update(i, Local::PopNext { h, n: s.mem[h].next }),
        ..s
    }
}

// pop(), 3 of 3: CAS(head, h, n). If it succeeds, node h is taken off and its address is freed.
spec fn pop_cas(s: State, t: State, i: int) -> bool {
    s.loc[i] matches Local::PopNext { h, n } && if s.head == h {
        t == State { head: n, free: s.free.insert(h), abs: s.abs.drop_first(), loc: s.loc.update(i, Local::Idle), ..s }
    } else {
        t == State { loc: s.loc.update(i, Local::Idle), ..s }
    }
}

// Thread i takes the system from s to t in one atomic action.
spec fn step(s: State, t: State, i: int) -> bool {
    &&& i == 0 || i == 1
    &&& {
        ||| exists|a: nat, v: int| push_alloc(s, t, i, a, v)
        ||| push_link(s, t, i)
        ||| push_cas(s, t, i)
        ||| pop_read(s, t, i)
        ||| pop_next(s, t, i)
        ||| pop_cas(s, t, i)
    }
}

// t is the states of a run, in order; who[k] is the thread that goes from t[k] to t[k + 1].
spec fn valid_trace(t: Seq<State>, who: Seq<int>) -> bool {
    &&& t.len() == who.len() + 1
    &&& init(t[0])
    &&& forall|k: int| 0 <= k < who.len() ==> #[trigger] step(t[k], t[k + 1], who[k])
}
// END SPEC

/* SKELETON · aba
  The proof is one concrete run. You write its states down, and Verus checks them.
  1. On paper: find the run. Stop thread 0 just before the CAS of its pop; it now holds two
     addresses, h and n. Let thread 1 finish a few operations. They must bring h back to head,
     or thread 0's CAS fails, and they must change what is below h, or n is still right.
  2. The start state s0, all of it literals. It may already hold nodes, so none has to be
     pushed first. A stack of two nodes is enough.                                              R1
  3. One state per action, each built from the one before it in the same form as the action's
     spec fn: `let s1 = State { loc: s0.loc.update(0, ..), ..s0 };`. Numbers may replace s.head,
     h, n and node; keep update, insert, drop_first and `+` as they are.                      R1, R2
  4. One assert per action, naming the action: `assert(pop_read(s0, s1, 0));`. Write each one
     right after its state, so that a wrong state is found at once (R6). Only the one for
     push_alloc is needed in the end: it names a and v, which `step` hides behind an exists.  R4, R6
  5. Fuel for list, enough to check the whole list of s0.                                       R3
  6. Assert valid_trace of the two literals seq![s0, s1, ..] and seq![0, 0, 1, ..]. That names
     the witness (the values that make an exists true) for the exists in the postcondition.
     Verus sees by itself that the last state is broken.                                    R5, W1
  Checkpoints (try them on a copy with `tools/check-file <copy>`).
  - Without the push_alloc assert: "assertion failed" on valid_trace, ✘ on step(..).
  - With assert(step(s8, s9, 1)) in its place (your numbers may differ): "assertion failed" on that
    line. The tree then shows only pop_cas, the last case of step: read nothing into it.
  - Without fuel, or with one level too few: "assertion failed" on valid_trace, ✘ on
    init(..) and list(..), with "reached fuel limit for recursion".
  - Without the valid_trace assert: "postcondition not satisfied" on the exists.
  - With loc written as a new literal, `loc: seq![Local::PopSeen { h: 1 }, Local::Idle]`:
    "assertion failed" on that state's assert, ✘ on `s1.loc == s0.loc.update(..)`.
  - With a run that stops before thread 0's CAS, or in which thread 1 only pops A and pushes it
    again while thread 0 already holds h and n: every assert verifies, and only "postcondition
    not satisfied" is left. The run is valid, but its last state is not broken: go back to step 1.
  - With an address in push_alloc that was never used: thread 1's push goes through, but
    "assertion failed" on thread 0's successful pop_cas, ✘ on `head`: its CAS fails now.
*/
// BEGIN SPEC
proof fn aba()
    ensures
        exists|t: Seq<State>, who: Seq<int>| #[trigger] valid_trace(t, who)
            && !list(t.last().mem, t.last().head, t.last().abs),
// END SPEC
{
    let mem = map![1 => Node { val: 10, next: 2 }, 2 => Node { val: 20, next: 0 }];
    let s0 = State { head: 1, mem, free: Set::empty(), loc: seq![Local::Idle, Local::Idle], abs: seq![10, 20] };

    // thread 0 starts a pop: it sees A = 1, and below it B = 2
    let s1 = State { loc: s0.loc.update(0, Local::PopSeen { h: 1 }), ..s0 };
    assert(pop_read(s0, s1, 0));
    let s2 = State { loc: s1.loc.update(0, Local::PopNext { h: 1, n: 2 }), ..s1 };
    assert(pop_next(s1, s2, 0));

    // thread 1 pops A
    let s3 = State { loc: s2.loc.update(1, Local::PopSeen { h: 1 }), ..s2 };
    assert(pop_read(s2, s3, 1));
    let s4 = State { loc: s3.loc.update(1, Local::PopNext { h: 1, n: 2 }), ..s3 };
    assert(pop_next(s3, s4, 1));
    let s5 = State { head: 2, free: s4.free.insert(1), abs: s4.abs.drop_first(), loc: s4.loc.update(1, Local::Idle), ..s4 };
    assert(pop_cas(s4, s5, 1));

    // thread 1 pops B
    let s6 = State { loc: s5.loc.update(1, Local::PopSeen { h: 2 }), ..s5 };
    assert(pop_read(s5, s6, 1));
    let s7 = State { loc: s6.loc.update(1, Local::PopNext { h: 2, n: 0 }), ..s6 };
    assert(pop_next(s6, s7, 1));
    let s8 = State { head: 0, free: s7.free.insert(2), abs: s7.abs.drop_first(), loc: s7.loc.update(1, Local::Idle), ..s7 };
    assert(pop_cas(s7, s8, 1));

    // thread 1 pushes 30, and alloc gives it address A again
    let s9 = State {
        mem: s8.mem.insert(1, Node { val: 30, next: 0 }),
        free: s8.free.remove(1),
        loc: s8.loc.update(1, Local::PushNew { node: 1 }),
        ..s8
    };
    // WHY: `step` says only that some a and v exist; the solver does not search for them
    assert(push_alloc(s8, s9, 1, 1, 30));
    let s10 = State {
        mem: s9.mem.insert(1, Node { val: 30, next: 0 }),
        loc: s9.loc.update(1, Local::PushLinked { node: 1, seen: 0 }),
        ..s9
    };
    assert(push_link(s9, s10, 1));
    let s11 = State { head: 1, abs: seq![30] + s10.abs, loc: s10.loc.update(1, Local::Idle), ..s10 };
    assert(push_cas(s10, s11, 1));

    // thread 0 goes on: head == A, so its CAS succeeds and installs the freed node B
    let s12 = State { head: 2, free: s11.free.insert(1), abs: s11.abs.drop_first(), loc: s11.loc.update(0, Local::Idle), ..s11 };
    assert(pop_cas(s11, s12, 0));

    reveal_with_fuel(list, 3);
    assert(valid_trace(
        seq![s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12],
        seq![0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0],
    ));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with A on top of B. Thread 0 reads head == A and next == B, and stops. When it goes on, it
    sets head to B. So make B a node that is no longer in the stack at that moment, while A is on
    top again. All of thread 1's work happens in between; W1 has the same shape.
H2. Thread 1 pops A, pops B, and pushes a new value; alloc gives it the freed address A. Now the
    stack is A alone. Thread 0's CAS finds head == A and sets head to B, a freed node, while the
    stack should be empty. That is 2 + 3 + 3 + 3 + 1 = 12 actions, so 13 states (R2, R6), the witness
    a == A for push_alloc (R4), fuel 3 for the two nodes of s0 (R3), and valid_trace (R5).
H3. let mem = map![1 => Node { val: 10, next: 2 }, 2 => Node { val: 20, next: 0 }];
    let s0 = State { head: 1, mem, free: Set::empty(), loc: seq![Local::Idle, Local::Idle],
        abs: seq![10, 20] };
    the CAS of thread 1's first pop:
    let s5 = State { head: 2, free: s4.free.insert(1), abs: s4.abs.drop_first(),
        loc: s4.loc.update(1, Local::Idle), ..s4 };
    the reuse of address 1:
    let s9 = State { mem: s8.mem.insert(1, Node { val: 30, next: 0 }), free: s8.free.remove(1),
        loc: s8.loc.update(1, Local::PushNew { node: 1 }), ..s8 };
    assert(push_alloc(s8, s9, 1, 1, 30));
    and at the end:
    reveal_with_fuel(list, 3);
    assert(valid_trace(seq![s0, s1, .., s12], seq![0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]));
*/
