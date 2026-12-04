// H142 | Process table: fork, exit, wait, reparent to init | 1-1.5 h | enum state in a Vec<struct>, match on an enum without exec ==, struct update syntax, &mut self ops over a learner-written invariant, invariant stronger than safety (counterexample to induction), trigger on a pointer field, lowest-index search, rewrite loop with a two-part invariant, exists flag with a witness, Result<Option<_>>, milestones
// GOAL
//   Linux's fork (copy_process) gives a new process a free pid. exit (do_exit, exit_notify) makes
//   the caller a zombie, which keeps its exit code until its parent reaps it, and hands the
//   caller's children to init (forget_original_parent). wait4(-1, &status, WNOHANG) reaps one
//   zombie child. Model (single CPU): procs is a table of NPROC = 8 slots, and a process's pid is
//   its slot index; pid 0 is init. procs[p].state is Free (no process), Running, or Zombie (exited,
//   not yet reaped); procs[p].parent is p's parent pid and procs[p].code its exit code.
//   IDLE = NPROC is init's parent: a pid outside the table that stands for Linux's idle task
//   (pid 0 there, init being pid 1). So init is nobody's child, its own included.
//   is_child(t, q, p): slot q of table t is in use and its parent is p. cur is the calling
//   process, so it is Running (a requires). The operations, frozen in their contracts:
//   new(): init Running with parent IDLE, every other slot Free (parent 0, code 0).
//   fork(cur): the child takes the LOWEST Free pid, Running with parent cur and code 0.
//     Err(EAGAIN) (11), table unchanged, when every slot is in use.
//   exit(cur, code), cur != 0 (init never exits): cur becomes a Zombie with that code, and every
//     child of cur gets parent 0.
//   wait(cur): Ok(Some((pid, code))) reaps cur's lowest-pid zombie child, whose slot becomes Free
//     (parent 0, code 0). Ok(None) when cur has children but no zombie one (WNOHANG: never
//     blocks). Err(ECHILD) (10) when cur has no child, as for init before its first fork.
//     The table is unchanged in both cases.
//   safety(): NPROC slots, init Running, and every zombie's parent is a Running process (a pid
//   < NPROC), so every zombie can still be reaped. Every operation keeps inv() and gives
//   safety(). inv() is yours (its body is a hole): safety() alone is not kept by every operation.
//   A subset of Linux: pids are lowest-free, not cyclic; no threads, subreapers, process groups
//   or SIGCHLD; wait takes any child (pid -1) with WNOHANG only. PState and Errno have no exec
//   `==`: tell their variants apart with `match`.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes). M253's entries (`&mut` with old/final and set, a loop that
//   modifies a Vec, the "every slot scanned so far is in use" search invariant) are assumed.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The invariant and the four functions below each have a SKELETON: the order in which those
//   entries are used. The MILESTONE helpers are named in them.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
#[derive(Clone, Copy)]
pub enum Errno {
    EPERM,   // 1
    EIO,     // 5
    EBADF,   // 9
    ECHILD,  // 10
    EAGAIN,  // 11
    ENOMEM,  // 12
    EFAULT,  // 14
    EBUSY,   // 16
    EEXIST,  // 17
    EINVAL,  // 22
    ENFILE,  // 23
    EMFILE,  // 24
}

pub const NPROC: usize = 8;

// init's parent: Linux's idle task, which has no slot in the table.
pub const IDLE: usize = NPROC;

#[derive(Clone, Copy)]
pub enum PState {
    Free,
    Running,
    Zombie,
}

#[derive(Clone, Copy)]
pub struct Proc {
    pub state: PState,
    pub parent: usize,
    pub code: i32,
}

pub struct ProcTable {
    pub procs: Vec<Proc>,
}

// q is a child of p in table t: slot q is in use and its parent is p.
pub open spec fn is_child(t: Seq<Proc>, q: int, p: int) -> bool {
    t[q].state != PState::Free && t[q].parent == p
}

impl ProcTable {
    // init (pid 0) is running, and every zombie has a running parent that can reap it.
    pub open spec fn safety(&self) -> bool {
        &&& self.procs.len() == NPROC
        &&& self.procs[0].state == PState::Running
        &&& forall|z: int| 0 <= z < NPROC && self.procs[z].state == PState::Zombie
            ==> #[trigger] self.procs[z].parent < NPROC
                && self.procs[self.procs[z].parent as int].state == PState::Running
    }
}
// END SPEC

impl ProcTable {
    /* SKELETON · inv
      inv is yours: a property of every table the operations can reach, strong enough that each
      operation keeps it and that it gives safety(). Find it by counterexamples to induction
      (R5): start with inv = self.safety(), fill the other bodies, and read the ✔/✘ tree of each
      failing `final(self).inv()`. A ✘ line names the part that some operation breaks, starting
      from a table your inv allows but no run of the operations reaches. Ask which operation
      breaks it, and which fact about the old table rules that table out; add the fact, and
      repeat. The solution has three conjuncts (the formulas are yours):
        1. the table has NPROC slots;
        2. init is Running;
        3. the one exit needs: what must already hold of a process that becomes a zombie. It
           replaces safety's zombie rule. It covers every pid but init's: init never exits, and
           its parent IDLE is not a slot of the table.
      Trigger conjunct 3 on the parent field, not on the state: its body reads the state of the
      slot procs[q].parent, a term that a trigger on the state would match again (a matching
      loop).
      Checkpoints (try each on a copy: `./check -v --scratch <copy>`), with every other body
      from the solution. inv = self.safety(): "postcondition not satisfied" on
      `final(self).inv()` and on `final(self).safety()`, both in exit only, with ✘ on
      `….parent < NPROC()` and `….parent).state == Running` (the tree prints final(self) as
      `mut_ref_future(old(self))`). inv = true: "postcondition not satisfied" on
      `final(self).safety()` in fork, exit and wait, and "precondition not satisfied" where
      each calls its milestone (the length) and at wait's `self.procs[i].code`. With conjunct
      3 over init too (0 <= q): "postcondition not satisfied" on new's `t.inv()` only, ✘ on
      `t.procs.view().index(q).parent < NPROC()`. With conjunct 3 triggered on
      `self.procs[q].state != PState::Free`: "Resource limit (rlimit) exceeded" on exit.
    */
    pub closed spec fn inv(&self) -> bool {
        &&& self.procs.len() == NPROC
        &&& self.procs[0].state == PState::Running
        // WHY: safety constrains only zombies' parents, but exit turns a running process into a
        // zombie that keeps its parent, so a running process's parent must be running already.
        // init (q = 0) is left out: it never exits, and its parent IDLE is not in the table.
        &&& forall|q: int| 0 < q < NPROC && self.procs[q].state != PState::Free
            ==> #[trigger] self.procs[q].parent < NPROC
                && self.procs[self.procs[q].parent as int].state == PState::Running
    }

    // MILESTONE (optional: change or delete)
    fn find_free(&self) -> (r: Option<usize>)
        requires
            self.procs.len() == NPROC,
        ensures
            match r {
                Some(i) => i < NPROC && self.procs[i as int].state == PState::Free
                    && forall|q: int| 0 <= q < i ==> #[trigger] self.procs[q].state != PState::Free,
                None => forall|q: int| 0 <= q < NPROC ==> #[trigger] self.procs[q].state != PState::Free,
            },
    {
        for i in 0..NPROC
            invariant
                self.procs.len() == NPROC,
                forall|q: int| 0 <= q < i ==> #[trigger] self.procs[q].state != PState::Free,
        {
            match self.procs[i].state {
                PState::Free => {
                    return Some(i);
                },
                _ => {},
            }
        }
        None
    }

    // MILESTONE (optional: change or delete)
    fn reparent(&mut self, cur: usize)
        requires
            old(self).procs.len() == NPROC,
        ensures
            final(self).procs.len() == NPROC,
            forall|q: int| 0 <= q < NPROC ==> #[trigger] final(self).procs[q]
                == if is_child(old(self).procs@, q, cur as int) {
                    Proc { parent: 0, ..old(self).procs[q] }
                } else {
                    old(self).procs[q]
                },
    {
        for i in 0..NPROC
            invariant
                self.procs.len() == NPROC,
                forall|q: int| 0 <= q < i ==> #[trigger] self.procs[q]
                    == if is_child(old(self).procs@, q, cur as int) {
                        Proc { parent: 0, ..old(self).procs[q] }
                    } else {
                        old(self).procs[q]
                    },
                // WHY: the slots not reached yet are still the old ones, so the test at slot i
                // reads the old slot.
                forall|q: int| i <= q < NPROC ==> #[trigger] self.procs[q] == old(self).procs[q],
        {
            let p = self.procs[i];
            if p.parent == cur {
                match p.state {
                    PState::Free => {},
                    _ => {
                        self.procs.set(i, Proc { parent: 0, ..p });
                    },
                }
            }
        }
    }

    // MILESTONE (optional: change or delete)
    fn find_zombie_child(&self, cur: usize) -> (r: (Option<usize>, bool))
        requires
            self.procs.len() == NPROC,
        ensures
            match r.0 {
                Some(i) => i < NPROC && is_child(self.procs@, i as int, cur as int)
                    && self.procs[i as int].state == PState::Zombie
                    && forall|q: int| 0 <= q < i && #[trigger] is_child(self.procs@, q, cur as int)
                        ==> self.procs[q].state != PState::Zombie,
                None => (forall|q: int| 0 <= q < NPROC && #[trigger] is_child(self.procs@, q, cur as int)
                        ==> self.procs[q].state != PState::Zombie)
                    && (r.1 <==> exists|q: int| 0 <= q < NPROC && is_child(self.procs@, q, cur as int)),
            },
    {
        let mut has_child = false;
        for i in 0..NPROC
            invariant
                self.procs.len() == NPROC,
                has_child <==> exists|q: int| 0 <= q < i && is_child(self.procs@, q, cur as int),
                forall|q: int| 0 <= q < i && #[trigger] is_child(self.procs@, q, cur as int)
                    ==> self.procs[q].state != PState::Zombie,
        {
            let p = self.procs[i];
            if p.parent == cur {
                match p.state {
                    PState::Free => {},
                    PState::Running => {
                        // WHY: the witness for the `exists` in the invariant.
                        assert(is_child(self.procs@, i as int, cur as int));
                        has_child = true;
                    },
                    PState::Zombie => {
                        return (Some(i), true);
                    },
                }
            }
        }
        (None, has_child)
    }
}

impl ProcTable {
    /* SKELETON · new
      1. Start a Vec with init's entry: push Proc { state: PState::Running, parent: IDLE, code: 0 }.
      2. One loop, for i in 1..NPROC, that pushes a free entry (Free, parent 0, code 0).
      3. Invariants, by role: how many entries there are so far; entry 0 is init's; every entry
         from 1 up to i is a free one (M037 R7's "every entry pushed so far is right").
      4. Return ProcTable { procs: v }. inv() and safety() then follow from the invariants at
         i = NPROC, if your inv holds of this table.
      Checkpoints. Without the entry-0 invariant, or without the free-entries invariant:
      "postcondition not satisfied" on t.inv() and on t.safety(). Without the count: also
      "invariant not satisfied at end of loop body" on the other two invariants.
    */
// BEGIN SPEC
    pub fn new() -> (t: ProcTable)
        ensures
            t.inv(),
            t.safety(),
            t.procs.len() == NPROC,
            t.procs[0] == (Proc { state: PState::Running, parent: IDLE, code: 0 }),
            forall|q: int| 1 <= q < NPROC ==> #[trigger] t.procs[q] == (Proc { state: PState::Free, parent: 0, code: 0 }),
// END SPEC
    {
        let mut v: Vec<Proc> = Vec::new();
        v.push(Proc { state: PState::Running, parent: IDLE, code: 0 });
        for i in 1..NPROC
            invariant
                v.len() == i,
                v[0] == (Proc { state: PState::Running, parent: IDLE, code: 0 }),
                forall|q: int| 1 <= q < i ==> v[q] == (Proc { state: PState::Free, parent: 0, code: 0 }),
        {
            v.push(Proc { state: PState::Free, parent: 0, code: 0 });
        }
        ProcTable { procs: v }
    }

    /* SKELETON · fork
      1. Milestone find_free(): the lowest Free slot, or None when every slot is in use. One
         search loop, for i in 0..NPROC, with M253's invariant "every slot scanned so far is in
         use" and the length restated. Test the slot with a match on its state (R1): Free
         returns Some(i), every other state goes on.                                         R1
      2. fork: match on self.find_free(). Some(i): set slot i to the child (Running, parent cur,
         code 0) and return Ok(i). None: return Err(Errno::EAGAIN). That inv() and safety()
         survive is your inv's work: the new process is Running and its parent cur is Running.
      Checkpoints. find_free without the scanned invariant: "postcondition not satisfied" at
      `return Some(i)` and at `None`. Without the length: "precondition not satisfied" at
      `self.procs[i]`, pointing into std_specs/vec.rs (loop isolation: the `requires` is not
      known inside the loop).
    */
// BEGIN SPEC
    pub fn fork(&mut self, cur: usize) -> (r: Result<usize, Errno>)
        requires
            old(self).inv(),
            cur < NPROC,
            old(self).procs[cur as int].state == PState::Running,
        ensures
            final(self).inv(),
            final(self).safety(),
            match r {
                Ok(pid) => pid < NPROC && old(self).procs[pid as int].state == PState::Free
                    && (forall|q: int| 0 <= q < pid ==> #[trigger] old(self).procs[q].state != PState::Free)
                    && final(self).procs@
                        == old(self).procs@.update(pid as int, Proc { state: PState::Running, parent: cur, code: 0 }),
                Err(e) => e == Errno::EAGAIN
                    && (forall|q: int| 0 <= q < NPROC ==> #[trigger] old(self).procs[q].state != PState::Free)
                    && final(self).procs@ == old(self).procs@,
            },
// END SPEC
    {
        match self.find_free() {
            Some(i) => {
                self.procs.set(i, Proc { state: PState::Running, parent: cur, code: 0 });
                Ok(i)
            },
            None => Err(Errno::EAGAIN),
        }
    }

    /* SKELETON · exit
      1. Milestone reparent(cur): every child of cur gets parent 0 and every other slot is
         unchanged, said as one forall over the slots with an `if` on is_child. One loop, for i
         in 0..NPROC: read p = self.procs[i]; if p.parent == cur and p's state is not Free (a
         match, R1), set slot i to p with parent 0 (struct update, R2).                    R1 R2
      2. Its invariants, by role (R3): the length; every slot before i is done (its formula is
         the ensures' with NPROC replaced by i); every slot from i on is still the old one.   R3
      3. exit: call self.reparent(cur). Then read slot cur again and set it to that entry with
         state Zombie and the exit code. (No run makes cur its own child, but your inv allows
         such a table, and there reparent changes cur's parent.)                              R2
      Checkpoints. reparent without the "still old" invariant: "invariant not satisfied at end
      of loop body" on the "done" invariant. Without the "done" invariant: "postcondition not
      satisfied" on reparent's forall ensures. Without the state test (a Free slot with parent
      cur is changed too): "invariant not satisfied at end of loop body" on the "done"
      invariant. exit without the reparent call: "postcondition not satisfied" on
      `final(self).inv()` and on `final(self).safety()`. Reading slot cur before the call
      instead of after it: the same two errors.
    */
// BEGIN SPEC
    pub fn exit(&mut self, cur: usize, code: i32)
        requires
            old(self).inv(),
            0 < cur < NPROC,
            old(self).procs[cur as int].state == PState::Running,
        ensures
            final(self).inv(),
            final(self).safety(),
            final(self).procs[cur as int].state == PState::Zombie,
            final(self).procs[cur as int].code == code,
            forall|q: int| 0 <= q < NPROC && q != cur
                ==> #[trigger] final(self).procs[q].state == old(self).procs[q].state
                    && final(self).procs[q].code == old(self).procs[q].code,
            forall|q: int| 0 <= q < NPROC
                ==> #[trigger] final(self).procs[q].parent
                    == if is_child(old(self).procs@, q, cur as int) { 0 } else { old(self).procs[q].parent },
// END SPEC
    {
        self.reparent(cur);
        let p = self.procs[cur];
        self.procs.set(cur, Proc { state: PState::Zombie, code, ..p });
    }

    /* SKELETON · wait
      1. Milestone find_zombie_child(cur): (Some(i), _) for cur's lowest zombie child i, or
         (None, b) when cur has no zombie child, where b says whether cur has any child at all.
         One loop, for i in 0..NPROC, with a flag has_child. Read p = self.procs[i]; if
         p.parent == cur, match on p.state (R1): Free goes on, Running sets the flag (R4),
         Zombie returns (Some(i), true).                                                   R1 R4
      2. Its invariants, by role: the length; the flag is true exactly when some slot before i
         is a child of cur (an `exists`, R4); no slot before i is a zombie child of cur.     R4
      3. wait: match on self.find_zombie_child(cur). (Some(i), _): read slot i's code, set slot
         i to a free entry (Free, parent 0, code 0) and return Ok(Some((i, code))).
         (None, true): Ok(None). (None, false): Err(Errno::ECHILD).
      Checkpoints. find_zombie_child without the witness assert of R4: "invariant not satisfied
      at end of loop body" on the flag invariant. Without the flag invariant: "postcondition not
      satisfied" at `(None, has_child)`. Without the no-zombie invariant: "postcondition not
      satisfied" at `return (Some(i), true)` and at `(None, has_child)`.
    */
// BEGIN SPEC
    pub fn wait(&mut self, cur: usize) -> (r: Result<Option<(usize, i32)>, Errno>)
        requires
            old(self).inv(),
            cur < NPROC,
            old(self).procs[cur as int].state == PState::Running,
        ensures
            final(self).inv(),
            final(self).safety(),
            match r {
                Ok(Some((pid, c))) => pid < NPROC && is_child(old(self).procs@, pid as int, cur as int)
                    && old(self).procs[pid as int].state == PState::Zombie
                    && c == old(self).procs[pid as int].code
                    && (forall|q: int| 0 <= q < pid && #[trigger] is_child(old(self).procs@, q, cur as int)
                        ==> old(self).procs[q].state != PState::Zombie)
                    && final(self).procs@
                        == old(self).procs@.update(pid as int, Proc { state: PState::Free, parent: 0, code: 0 }),
                Ok(None) => (exists|q: int| 0 <= q < NPROC && is_child(old(self).procs@, q, cur as int))
                    && (forall|q: int| 0 <= q < NPROC && #[trigger] is_child(old(self).procs@, q, cur as int)
                        ==> old(self).procs[q].state != PState::Zombie)
                    && final(self).procs@ == old(self).procs@,
                Err(e) => e == Errno::ECHILD
                    && (forall|q: int| 0 <= q < NPROC ==> !#[trigger] is_child(old(self).procs@, q, cur as int))
                    && final(self).procs@ == old(self).procs@,
            },
// END SPEC
    {
        match self.find_zombie_child(cur) {
            (Some(i), _) => {
                let c = self.procs[i].code;
                self.procs.set(i, Proc { state: PState::Free, parent: 0, code: 0 });
                Ok(Some((i, c)))
            },
            (None, true) => Ok(None),
            (None, false) => Err(Errno::ECHILD),
        }
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start with inv = self.safety() and fill every body: only exit fails, and its ✘ lines say
    what a new zombie's parent must be (R5). The milestones are a search loop (M253), a rewrite
    loop with a two-part invariant (R3) and a scan with a flag and a witness (R4), each with a
    match on the state (R1).
H2. A process that exits keeps its parent, so safety's zombie rule must already hold before
    exit, for every process in use, not only for zombies: inv = the length, init Running, and
    "every slot in use but init's has a parent < NPROC that is Running", triggered on the
    parent field (init's parent is IDLE = NPROC, so new() breaks the rule if it covers init).
    reparent's invariants: the slots before i are done, the slots from i on are old.
    find_zombie_child: has_child <==> (exists a child before i), and no zombie child before i.
H3. inv: &&& self.procs.len() == NPROC
         &&& self.procs[0].state == PState::Running
         &&& forall|q: int| 0 < q < NPROC && self.procs[q].state != PState::Free
             ==> #[trigger] self.procs[q].parent < NPROC
                 && self.procs[self.procs[q].parent as int].state == PState::Running
    reparent: invariant self.procs.len() == NPROC,
        forall|q: int| 0 <= q < i ==> #[trigger] self.procs[q] == if is_child(old(self).procs@, q, cur as int) {
            Proc { parent: 0, ..old(self).procs[q] } } else { old(self).procs[q] },
        forall|q: int| i <= q < NPROC ==> #[trigger] self.procs[q] == old(self).procs[q],
    find_zombie_child: invariant self.procs.len() == NPROC,
        has_child <==> exists|q: int| 0 <= q < i && is_child(self.procs@, q, cur as int),
        forall|q: int| 0 <= q < i && #[trigger] is_child(self.procs@, q, cur as int)
            ==> self.procs[q].state != PState::Zombie,
      and in the Running arm: assert(is_child(self.procs@, i as int, cur as int));
*/
