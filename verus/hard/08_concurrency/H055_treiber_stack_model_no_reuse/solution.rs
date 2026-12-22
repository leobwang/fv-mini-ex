// H055 | Treiber stack without address reuse | 1-2 h | spec transition system with N threads, heap as a Map, recursive list predicate, learner-found inductive invariant, private and published nodes, frame lemma, linearization points, trace induction, milestones
// GOAL
//   A Treiber stack is a stack shared by N threads without a lock. It is a linked list of nodes, and
//   the only shared variable besides the nodes is head, the address of the top node (0 = no node).
//   A push, and a pop that returns a value, end with a successful CAS (compare-and-swap):
//   CAS(head, a, b) sets head to b if it is still a, in one indivisible action, and otherwise changes
//   nothing and reports failure. A pop that reads head == 0 returns None without a CAS.
//       push(v): n = new Node(v); loop { h = head; n.next = h; if CAS(head, h, n) return; }
//       pop():   loop { h = head; if h == 0 return None; n = h.next; if CAS(head, h, n) return h.val; }
//   This is a proof about a MODEL of that code, a transition system: State is one snapshot of all
//   the variables, init(s) says that s is a start state, and step(s, t, i) says that thread i takes
//   the system from s to t in one atomic action. mem is the memory (address -> node), and loc[i]
//   holds thread i's local variables and how far it has got. A new node always gets the address
//   fresh, which was never used before: NO address is reused. (With reuse, pop's CAS can succeed
//   although the n it has read is out of date. That is the ABA problem.)
//   Two fields are ghost, bookkeeping that the code does not have. abs is the stack as a sequence of
//   values, top first; it changes only at the successful CAS of a push or of a pop. bad becomes true
//   when a pop's result is not what abs says at that moment: None while abs is not empty, or a value
//   that is not the top of abs. So "bad is false" says that every operation takes effect at one
//   instant, like an operation of an ordinary sequential stack (it is linearizable).
//   safe(s): following next from head gives exactly abs (that is list), and bad is false.
//   Prove treiber_safe: the last state of every run is safe. A run (valid_trace) is a start state
//   followed by any number of steps, by any threads in any order. safe alone is not kept by every
//   step: you have to find the invariant inv (its body is a hole) that is.
//   Named simplification: pop_cas reads h.val in the same action as its CAS.
//   Memory model: sequentially consistent (one action at a time, seen by all threads at once).
//   Safety only: nothing here says that a push or a pop ever finishes.
//
// GUIDE
//   Entries R1–R7 and W1–W4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   inv and treiber_safe below each have a SKELETON: the order in which those entries are used.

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
    PushNew { node: nat, v: int },                // push(v): has a new node, not linked yet
    PushLinked { node: nat, v: int, seen: nat },  // push(v): read head == seen, wrote it to node's next
    PopSeen { h: nat },                           // pop: read head == h
    PopNext { h: nat, n: nat },                   // pop: also read next of h, which was n
    Done { ret: Option<int> },                    // pop: finished with this result
}

struct State {
    head: nat,             // shared: the address of the top node; 0 = the stack is empty
    mem: Map<nat, Node>,   // shared: the memory, address -> node
    fresh: nat,            // shared: the next address that was never used
    loc: Seq<Local>,       // loc[i]: where thread i is
    abs: Seq<int>,         // ghost: what the stack should hold, top first
    bad: bool,             // ghost: some pop has returned a wrong result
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

// N = s.loc.len() threads, all idle, and nothing allocated yet
spec fn init(s: State) -> bool {
    &&& s.head == 0 && s.mem == Map::<nat, Node>::empty() && s.fresh == 1
    &&& s.abs == Seq::<int>::empty() && !s.bad
    &&& forall|i: int| 0 <= i < s.loc.len() ==> #[trigger] s.loc[i] == Local::Idle
}

// push(v), 1 of 3: get a node at an address that was never used, and fill it.
spec fn push_alloc(s: State, t: State, i: int, v: int) -> bool {
    s.loc[i] == Local::Idle && t == State {
        mem: s.mem.insert(s.fresh, Node { val: v, next: 0 }),
        fresh: s.fresh + 1,
        loc: s.loc.update(i, Local::PushNew { node: s.fresh, v }),
        ..s
    }
}

// push(v), 2 of 3: read head and write it to the new node's next.
spec fn push_link(s: State, t: State, i: int) -> bool {
    s.loc[i] matches Local::PushNew { node, v } && t == State {
        mem: s.mem.insert(node, Node { next: s.head, ..s.mem[node] }),
        loc: s.loc.update(i, Local::PushLinked { node, v, seen: s.head }),
        ..s
    }
}

// push(v), 3 of 3: CAS(head, seen, node). If it fails, link again.
spec fn push_cas(s: State, t: State, i: int) -> bool {
    s.loc[i] matches Local::PushLinked { node, v, seen } && if s.head == seen {
        t == State { head: node, abs: seq![v] + s.abs, loc: s.loc.update(i, Local::Idle), ..s }
    } else {
        t == State { loc: s.loc.update(i, Local::PushNew { node, v }), ..s }
    }
}

// pop(), 1 of 3: read head. 0 means "empty": the pop is finished, and bad if abs is not empty.
spec fn pop_read(s: State, t: State, i: int) -> bool {
    s.loc[i] == Local::Idle && if s.head == 0 {
        t == State { bad: s.bad || s.abs.len() > 0, loc: s.loc.update(i, Local::Done { ret: None }), ..s }
    } else {
        t == State { loc: s.loc.update(i, Local::PopSeen { h: s.head }), ..s }
    }
}

// pop(), 2 of 3: read next of the node seen.
spec fn pop_next(s: State, t: State, i: int) -> bool {
    s.loc[i] matches Local::PopSeen { h } && t == State {
        loc: s.loc.update(i, Local::PopNext { h, n: s.mem[h].next }),
        ..s
    }
}

// pop(), 3 of 3: CAS(head, h, n). If it succeeds, the result is h's value, and it is bad unless
// that is the top of abs. If it fails, start again.
spec fn pop_cas(s: State, t: State, i: int) -> bool {
    s.loc[i] matches Local::PopNext { h, n } && if s.head == h {
        t == State {
            head: n,
            abs: s.abs.drop_first(),
            bad: s.bad || !(s.abs.len() > 0 && s.mem[h].val == s.abs[0]),
            loc: s.loc.update(i, Local::Done { ret: Some(s.mem[h].val) }),
            ..s
        }
    } else {
        t == State { loc: s.loc.update(i, Local::Idle), ..s }
    }
}

// The caller of pop() has its result.
spec fn pop_return(s: State, t: State, i: int) -> bool {
    s.loc[i] is Done && t == State { loc: s.loc.update(i, Local::Idle), ..s }
}

// Thread i takes the system from s to t in one atomic action.
spec fn step(s: State, t: State, i: int) -> bool {
    &&& 0 <= i < s.loc.len()
    &&& {
        ||| exists|v: int| push_alloc(s, t, i, v)
        ||| push_link(s, t, i)
        ||| push_cas(s, t, i)
        ||| pop_read(s, t, i)
        ||| pop_next(s, t, i)
        ||| pop_cas(s, t, i)
        ||| pop_return(s, t, i)
    }
}

// t is the states of a run, in order; who[k] is the thread that goes from t[k] to t[k + 1].
spec fn valid_trace(t: Seq<State>, who: Seq<int>) -> bool {
    &&& t.len() == who.len() + 1
    &&& init(t[0])
    &&& forall|k: int| 0 <= k < who.len() ==> #[trigger] step(t[k], t[k + 1], who[k])
}

spec fn safe(s: State) -> bool {
    list(s.mem, s.head, s.abs) && !s.bad
}
// END SPEC

/* SKELETON · inv
  inv is yours: the facts that keep safe true through every step. Look for them backwards from the
  claim (R1): which fact about the state BEFORE a step makes that step harmless? The key question is
  who may write a node: a pushing thread, and only the node it has not linked into the list yet. Call
  such a node private, and every other allocated node published. The solution has five groups of
  clauses; their roles are below, the formulas are yours.
    1. The claim itself.                                                                         R1
    2. Addresses: 0 is never allocated, and neither is fresh or anything above it. So a new node
       overwrites nothing.                                                                       R3
    3. Two threads never have the same private node. State it with a spec fn of ONE thread's Local
       (the address of its private node, 0 if it has none), and with the triggers s.loc[i] and
       s.loc[j]: then the verifier uses it by itself.                                        R2, W1
    4. Every node on the list is published: allocated, and no thread's private node. The spec fn
       `on` below says which addresses are on the list.                                          W1
    5. Each thread's local variables are right about the memory, one case per variant of Local. A
       pushing thread: what does its node hold? A popping thread: what must stay true of h between
       its three actions, although h may have left the list? In PopNext, what is n?              W1
  To see one action alone, copy inv_step into a scratch lemma that requires inv(s),
  0 <= i < s.loc.len() and, for example, push_cas(s, t, i) in place of step(s, t, i). (The bound on i
  is a clause of step, not of the seven actions.)
  Checkpoints (try them on a copy with tools/check-file <copy>), each with every other body from the
  solution. All but the last fail in inv_step only.
    inv = safe(s) alone: "precondition not satisfied" at the list_frame call, and "assertion failed"
    on the assert forall and on the assert inside it.
    Without "fresh is at least 1": "postcondition not satisfied" on inv(t), ✘ on the lower bound of
    group 2. (Written as a chained comparison, it is the first of the two `tmp%% < tmp%%` lines.)
    Without group 3: the same error, and "assertion failed" on the assert forall. Without group 4:
    these two, and "precondition not satisfied" at the list_frame call.
    Group 5, without "h is published" in PopSeen: "postcondition not satisfied" on inv(t), with ✘ on
    the PopNext case. Without what n is, in PopNext: that error, and "assertion failed" on the assert
    inside the assert forall. Without the node's value in PushLinked: only "postcondition not
    satisfied" on inv(t), with ✘ on safe(t).
    Without group 1: "precondition not satisfied" at the list_frame call, and "postcondition not
    satisfied" in inv_safe and in treiber_safe.
*/
// Given: a definition, not a hole (use it, change it or delete it).
// Address a is on the list: it is one of the first n addresses on the way from p.
spec fn on(mem: Map<nat, Node>, p: nat, n: nat, a: nat) -> bool
    decreases n,
{
    n > 0 && (a == p || on(mem, mem[p].next, (n - 1) as nat, a))
}

// the address of the node that only this thread knows; 0 = it has none
spec fn mine(l: Local) -> nat {
    match l {
        Local::PushNew { node, .. } => node,
        Local::PushLinked { node, .. } => node,
        _ => 0,
    }
}

// a is allocated, and no thread's private node: from now on, nobody writes it
spec fn published(s: State, a: nat) -> bool {
    &&& s.mem.dom().contains(a)
    &&& forall|j: int| 0 <= j < s.loc.len() ==> mine(#[trigger] s.loc[j]) != a
}

// what a thread's local variables say about the memory
spec fn local_ok(s: State, l: Local) -> bool {
    match l {
        Local::PushNew { node, v } => s.mem.dom().contains(node) && s.mem[node].val == v,
        Local::PushLinked { node, v, seen } => {
            &&& s.mem.dom().contains(node)
            &&& s.mem[node].val == v
            &&& s.mem[node].next == seen
        },
        Local::PopSeen { h } => published(s, h),
        Local::PopNext { h, n } => published(s, h) && s.mem[h].next == n,
        _ => true,
    }
}

spec fn inv(s: State) -> bool {
    // 1. the claim
    &&& safe(s)
    // 2. every allocated address is one of 1, …, fresh - 1
    &&& s.fresh >= 1
    &&& forall|a: nat| #[trigger] s.mem.dom().contains(a) ==> 0 < a < s.fresh
    // 3. two threads never have the same private node
    &&& forall|i: int, j: int|
        0 <= i < j < s.loc.len() && mine(#[trigger] s.loc[i]) == mine(#[trigger] s.loc[j])
            ==> mine(s.loc[i]) == 0
    // 4. every node on the list is published
    &&& forall|a: nat| #[trigger] on(s.mem, s.head, s.abs.len(), a) ==> published(s, a)
    // 5. every thread's local variables are right about the memory
    &&& forall|i: int| 0 <= i < s.loc.len() ==> local_ok(s, #[trigger] s.loc[i])
}

// MILESTONE (optional: change or delete)
// The frame lemma: a new memory m2 that still has every node on the list, unchanged, has the same
// list, and no other addresses are on it.
proof fn list_frame(m: Map<nat, Node>, m2: Map<nat, Node>, p: nat, s: Seq<int>)
    requires
        list(m, p, s),
        forall|a: nat| #[trigger] on(m, p, s.len(), a) ==> m2.dom().contains(a) && m2[a] == m[a],
    ensures
        list(m2, p, s),
        forall|a: nat| #[trigger] on(m2, p, s.len(), a) ==> on(m, p, s.len(), a),
    decreases s.len(),
{
    if s.len() > 0 {
        let q = m[p].next;
        let r = s.drop_first();
        assert(on(m, p, s.len(), p));
        assert forall|a: nat| #[trigger] on(m, q, r.len(), a) implies m2.dom().contains(a) && m2[a]
            == m[a] by {
            assert(on(m, p, s.len(), a));
        }
        list_frame(m, m2, q, r);
        assert forall|a: nat| #[trigger] on(m2, p, s.len(), a) implies on(m, p, s.len(), a) by {
            assert(a == p || on(m2, q, r.len(), a));
        }
    }
}

// MILESTONE (optional: change or delete)
// Obligation 1: every start state satisfies inv.
proof fn inv_init(s: State)
    requires
        init(s),
    ensures
        inv(s),
{
}

// MILESTONE (optional: change or delete)
// Obligation 2: every step of every thread keeps inv.
proof fn inv_step(s: State, t: State, i: int)
    requires
        inv(s),
        step(s, t, i),
    ensures
        inv(t),
{
    // WHY: no step writes a node on the list, so the old list is still there in the new memory.
    list_frame(s.mem, t.mem, s.head, s.abs);
    if t.loc[i] is PopSeen {
        assert(on(s.mem, s.head, s.abs.len(), s.head));
    }
    if s.loc[i] is PushLinked && t.loc[i] is Idle {
        assert(t.abs.drop_first() =~= s.abs);
    }
    assert forall|a: nat| #[trigger] on(t.mem, t.head, t.abs.len(), a) implies published(t, a) by {
        assert(a == t.head && s.loc[i] is PushLinked || on(t.mem, s.head, s.abs.len(), a));
    }
}

// MILESTONE (optional: change or delete)
// Obligation 3: inv implies the claim.
proof fn inv_safe(s: State)
    requires
        inv(s),
    ensures
        safe(s),
{
}

// MILESTONE (optional: change or delete)
// The induction: inv holds in every state of a run.
proof fn inv_trace(t: Seq<State>, who: Seq<int>, k: int)
    requires
        valid_trace(t, who),
        0 <= k < t.len(),
    ensures
        inv(t[k]),
    decreases k,
{
    if k > 0 {
        inv_trace(t, who, k - 1);
        assert(step(t[k - 1], t[k - 1 + 1], who[k - 1]));
        inv_step(t[k - 1], t[k], who[k - 1]);
    }
}

/* SKELETON · treiber_safe
  Prove the milestones above from the top down. treiber_safe itself is then one line.
  1. list_frame: induction on the length of s; everything under `if s.len() > 0`. The induction
     hypothesis is list_frame for the next address and s.drop_first().                           W2
       a. The hypothesis about m2 is a forall over `on(m, p, s.len(), a)`. Mention p itself.     R4
       b. The recursive call needs that hypothesis for the rest of the list: an assert forall
          before the call.                                                                       R5
       c. The second ensures: an assert forall after the call. An address on the list in m2 is p,
          or it is on the rest of the list in m2.                                                W3
  2. inv_init and inv_safe: nothing, once inv has its five groups.
  3. inv_step: the verifier splits step into its seven actions and proves most of inv(t) by itself.
     Four things are left.
       a. The old list, from s.head, is still there in t.mem: call list_frame. Its hypothesis holds
          because a step writes only a private node or a new one, and inv(s) says that neither is
          on the list.                                                                       R2, R3
       b. pop_read (t.loc[i] is PopSeen): the head it remembers must be published. Mention that the
          head is on the list.                                                                   R4
       c. push_cas that succeeds (from PushLinked to Idle): t.abs is one value in front of s.abs.
          Say what is left when the first one is dropped.                                        R6
       d. Every node on the list of t is published, an assert forall: such a node is on the old
          list (still in t.mem, by a), or it is the node that push_cas has just linked.          W3
  4. inv_trace: induction on k. k = 0 needs nothing: init and inv unfold by themselves, as in
     inv_init. For k > 0: the state before, the step between the two, then inv_step.         R7, W4
  5. treiber_safe: inv_trace for the last index. safe is a clause of inv.                        W4
  Checkpoints (try them on a copy with tools/check-file <copy>).
    Without 1a: "postcondition not satisfied" on list(m2, p, s), and "assertion failed" on the assert
    inside 1c. Without the assert inside 1b, or inside 1c: "assertion failed" on that assert forall.
    Without the recursive call: "postcondition not satisfied" on list(m2, p, s), and "assertion
    failed" on 1c. With a recursive call for p and s: "could not prove termination".
    Without 3a: "postcondition not satisfied" on inv(t), and "assertion failed" on 3d. Without 3b:
    only the first, with ✘ on the PopSeen case. With 3b not under its case: "assertion failed" on it.
    Without 3c: "postcondition not satisfied" on inv(t), with ✘ on safe(t). Without the assert inside
    3d: "assertion failed" on the assert forall. With an assert there that forgets the new node:
    "assertion failed" on that assert.
    inv_trace, without the recursive call: "precondition not satisfied" at inv_step, ✘ on inv. With
    the step between the two not mentioned: the same error, ✘ on step and on its parts (the
    bounds on i, the actions). With it mentioned as step(t[k - 1], t[k], …): "assertion failed" on
    it. treiber_safe, without its line: "postcondition not satisfied" on safe(t.last()).
*/
// BEGIN SPEC
proof fn treiber_safe(t: Seq<State>, who: Seq<int>)
    requires
        valid_trace(t, who),
    ensures
        safe(t.last()),
// END SPEC
{
    inv_trace(t, who, t.len() - 1);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A successful pop_cas sets head to an n that was read in an earlier action, and other threads may
    have taken many steps since. Why is n still right? Because none of them can have written the
    node h. So inv must say who may write which node (R1, R2), and W1 is an invariant of exactly this
    kind. The rest is about a list in a memory that changes: a frame lemma (R4, R5, W2).
H2. Three helper spec fns: mine(l), the address of l's private node or 0 (R2); published(s, a), that
    a is allocated and mine(s.loc[j]) != a for every thread j; and local_ok(s, l), a match on l.
    PushNew: the node is allocated and holds v. PushLinked: also its next is seen. PopSeen: h is
    published. PopNext: also next of h is n. This last fact is never lost, since a published node is
    never written, and at pop_cas it says that the new head is the rest of the list. Two more clauses
    of inv: every address with on(s.mem, s.head, s.abs.len(), a) is published (that is why list_frame
    applies), and no two threads have the same private node (that is why push_cas publishes a node).
H3. inv(s):  safe(s)  &&&  s.fresh >= 1
        &&&  forall|a: nat| #[trigger] s.mem.dom().contains(a) ==> 0 < a < s.fresh
        &&&  forall|i: int, j: int| 0 <= i < j < s.loc.len()
                 && mine(#[trigger] s.loc[i]) == mine(#[trigger] s.loc[j]) ==> mine(s.loc[i]) == 0
        &&&  forall|a: nat| #[trigger] on(s.mem, s.head, s.abs.len(), a) ==> published(s, a)
        &&&  forall|i: int| 0 <= i < s.loc.len() ==> local_ok(s, #[trigger] s.loc[i])
    inv_step:  list_frame(s.mem, t.mem, s.head, s.abs);
        if t.loc[i] is PopSeen { assert(on(s.mem, s.head, s.abs.len(), s.head)); }
        if s.loc[i] is PushLinked && t.loc[i] is Idle { assert(t.abs.drop_first() =~= s.abs); }
        and in the assert forall|a: nat| #[trigger] on(t.mem, t.head, t.abs.len(), a) implies
        published(t, a):
            assert(a == t.head && s.loc[i] is PushLinked || on(t.mem, s.head, s.abs.len(), a));
    inv_trace, k > 0:  inv_trace(t, who, k - 1);
        assert(step(t[k - 1], t[k - 1 + 1], who[k - 1]));  inv_step(t[k - 1], t[k], who[k - 1]);
*/
