// H141 | Descriptor tables with shared open-file refcounts | 1-1.5 h | recursive count over Seq<Option<u32>>, broadcast lemma about Seq::update, induction bound lemma, Vec<Vec<_>> mutation, lemma over old(self) and self, refcount overflow and underflow bounds, errno precedence spec fns, lowest-free search, milestones
// GOAL
//   In Linux each process has a descriptor table (files_struct) whose slots point at open files
//   (struct file). An open file can be shared: dup2 makes a second descriptor for it in the same
//   process, and a Unix socket can pass it to another process (SCM_RIGHTS). Each open file keeps a
//   reference count (f_count) of the descriptors that point at it. close drops one reference, and
//   the file is freed when its count reaches 0. Model (single CPU): 2 processes, pid 0 and 1, each
//   with NOFILE = 8 descriptor slots, and NFILE = 8 open-file slots. fds[p][i] == Some(f) when
//   descriptor i of process p refers to open file f, and None when it is free. tab(p) is process
//   p's table as a sequence. refc[f] is file f's count, and refc[f] == 0 means file slot f is
//   unused. count(s, f) is the number of slots of table s that hold Some(f). well_formed(): 2
//   tables of NOFILE slots and NFILE counts, every file a slot names is < NFILE, and
//   refc[f] == count(tab(0), f) + count(tab(1), f) for every file f. Every operation keeps
//   well_formed() and has a frozen result. pids come from the kernel (pid < 2); descriptors come
//   from the user and may be any value. On an error nothing changes. Errno is this topic's enum
//   (EBADF 9, ENFILE 23, EMFILE 24).
//   - sys_open(pid): the lowest free descriptor of pid (else EMFILE) now points at the lowest
//     unused file (else ENFILE). EMFILE comes first: Linux allocates the descriptor first.
//   - sys_close(pid, fd): EBADF unless fd is an open descriptor of pid; else its slot is freed.
//   - sys_dup2(pid, oldfd, newfd): EBADF unless oldfd is open and newfd < NOFILE; else newfd
//     points at oldfd's file (what newfd held is closed) and the result is newfd. oldfd == newfd
//     changes nothing.
//   - send_fd(from, fd, to), from != to: EBADF unless fd is open in from; else EMFILE if every
//     slot of to is in use; else the lowest free descriptor of to points at fd's file.
//   Then prove lemma_no_dangling: in a well-formed state every file that a descriptor points at
//   has refc > 0, so no file is freed while a descriptor still points at it. A count is at most
//   16 (there are 16 slots), so a u32 count cannot overflow, but the verifier needs that bound
//   proved (lemma_count_bound). A named subset of Linux: no close-on-exec flag, no file offsets,
//   tables that never grow; Linux's open allocates a fresh struct file (here the lowest unused
//   slot); SCM_RIGHTS's send and receive are one step here, and a full receiver gets EMFILE
//   (Linux truncates the message with MSG_CTRUNC instead).
//
// GUIDE
//   Entries R1–R5 and worked combination W1: one per construct, each an experiment (toggle its
//   step, see the error it fixes). M253's entries (a lowest-free search loop, errno precedence
//   as early returns, a value read before a loop restated in its invariant) are assumed.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have a SKELETON: the order in which those entries are used. The
//   MILESTONE helpers are named in them.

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

pub const NOFILE: usize = 8;
pub const NFILE: usize = 8;

// The number of slots of table s that point at open file f.
pub open spec fn count(s: Seq<Option<u32>>, f: u32) -> nat
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { count(s.drop_last(), f) + if s.last() == Some(f) { 1nat } else { 0nat } }
}

pub open spec fn full(s: Seq<Option<u32>>) -> bool {
    forall|j: int| 0 <= j < s.len() ==> s[j] is Some
}

// Slot i is free and every slot below it is in use.
pub open spec fn lowest_free(s: Seq<Option<u32>>, i: int) -> bool {
    &&& 0 <= i < s.len()
    &&& s[i] is None
    &&& forall|j: int| 0 <= j < i ==> s[j] is Some
}

pub struct Kernel {
    pub fds: Vec<Vec<Option<u32>>>,
    pub refc: Vec<u32>,
}

impl Kernel {
    pub open spec fn tab(&self, p: int) -> Seq<Option<u32>> {
        self.fds[p]@
    }

    pub open spec fn well_formed(&self) -> bool {
        &&& self.fds.len() == 2
        &&& self.tab(0).len() == NOFILE
        &&& self.tab(1).len() == NOFILE
        &&& self.refc.len() == NFILE
        &&& forall|p: int, i: int| 0 <= p < 2 && 0 <= i < NOFILE && #[trigger] self.tab(p)[i] is Some
                ==> self.tab(p)[i]->Some_0 < NFILE
        &&& forall|f: u32| f < NFILE ==> #[trigger] self.refc[f as int] == count(self.tab(0), f) + count(self.tab(1), f)
    }

    // The error sys_open must report, or None when it succeeds.
    pub open spec fn open_err(&self, pid: int) -> Option<Errno> {
        if full(self.tab(pid)) {
            Some(Errno::EMFILE)
        } else if forall|f: int| 0 <= f < NFILE ==> self.refc[f] > 0 {
            Some(Errno::ENFILE)
        } else {
            None
        }
    }

    // The error send_fd must report, or None when it succeeds.
    pub open spec fn send_err(&self, from: int, fd: int, to: int) -> Option<Errno> {
        if !(0 <= fd < NOFILE && self.tab(from)[fd] is Some) {
            Some(Errno::EBADF)
        } else if full(self.tab(to)) {
            Some(Errno::EMFILE)
        } else {
            None
        }
    }
}
// END SPEC

// MILESTONE (optional: change or delete)
pub broadcast proof fn lemma_count_update(s: Seq<Option<u32>>, i: int, x: Option<u32>, f: u32)
    requires
        0 <= i < s.len(),
    ensures
        #[trigger] count(s.update(i, x), f) + (if s[i] == Some(f) { 1nat } else { 0nat })
            == count(s, f) + (if x == Some(f) { 1nat } else { 0nat }),
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.update(i, x).drop_last() =~= s.drop_last());
    } else {
        lemma_count_update(s.drop_last(), i, x, f);
        // WHY: count peels the last slot; the hypothesis is about s.drop_last().update(i, x).
        assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));
    }
}

// MILESTONE (optional: change or delete)
pub proof fn lemma_count_bound(s: Seq<Option<u32>>, f: u32)
    ensures
        count(s, f) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_bound(s.drop_last(), f);
    }
}

/* SKELETON · lemma_no_dangling
  Two milestones first (outside the spec regions). Both are inductions that peel the last slot,
  as count does: decreases s.len(), and the recursive call at s.drop_last() is the induction
  hypothesis.
  1. lemma_count_update(s, i, x, f): writing x into slot i lowers count(., f) by one when the old
     slot held Some(f), and raises it by one when x is Some(f). It is written without
     subtraction, each [..] an `if` giving 1nat or 0nat. It is a `broadcast proof fn` whose
     trigger is count(s.update(i, x), f): after `broadcast use lemma_count_update;` in a body,
     every such term there gets the fact without a call. Two cases: i is the last slot (one =~=
     assert), or not (the recursive call, and an =~= assert that commutes update with
     drop_last).                                                                        R1 R2
  2. lemma_count_bound(s, f): count(s, f) <= s.len(). The recursive call is the whole proof.  R3
  Then the safety lemma:
  3. broadcast use lemma_count_update; name f (the file of slot i) and s = k.tab(p), and
     mention the term count(s.update(i, None), f) in an assert. Clearing slot i lowers the count
     by one, so it was at least 1, and well_formed() says refc[f] is that count plus the other
     table's.                                                                              R2
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`). In lemma_count_update:
  without the last-slot =~= assert, "postcondition not satisfied"; without the recursive call,
  or without the other =~= assert, the same. In lemma_count_bound, without the recursive call:
  "postcondition not satisfied". In lemma_no_dangling, without the assert: "postcondition not
  satisfied". Without the broadcast use, the error depends on what the assert states. An assert
  that states the lemma's fact, such as `count(s.update(i, None), f) + 1 == count(s, f)`, gives
  "assertion failed" on that assert. A mention-only assert such as `count(s.update(i, None), f)
  >= 0` still holds (a nat is >= 0), so the error is "postcondition not satisfied" on the ensures
  instead. Both forms verify once the broadcast use is back.
*/
// BEGIN SPEC
pub proof fn lemma_no_dangling(k: &Kernel, p: int, i: int)
    requires
        k.well_formed(),
        0 <= p < 2,
        0 <= i < NOFILE,
        k.tab(p)[i] is Some,
    ensures
        k.refc[k.tab(p)[i]->Some_0 as int] > 0,
// END SPEC
{
    broadcast use lemma_count_update;
    let f = k.tab(p)[i]->Some_0;
    let s = k.tab(p);
    // WHY: the trigger term; the broadcast lemma then says count(s, f) is one more.
    assert(count(s.update(i, None), f) + 1 == count(s, f));
}

// MILESTONE (optional: change or delete)
pub proof fn lemma_wf_step(a: &Kernel, b: &Kernel, p: int, i: int, x: Option<u32>)
    requires
        a.well_formed(),
        0 <= p < 2,
        0 <= i < NOFILE,
        x matches Some(f) ==> f < NFILE,
        b.fds.len() == 2,
        b.refc.len() == NFILE,
        b.tab(p) == a.tab(p).update(i, x),
        b.tab(1 - p) == a.tab(1 - p),
        forall|f: u32| f < NFILE ==> #[trigger] b.refc[f as int] + (if a.tab(p)[i] == Some(f) { 1nat } else { 0nat })
            == a.refc[f as int] + (if x == Some(f) { 1nat } else { 0nat }),
    ensures
        b.well_formed(),
{
    broadcast use lemma_count_update;
}

// MILESTONE (optional: change or delete)
fn find_free(t: &Vec<Option<u32>>) -> (r: Option<usize>)
    requires
        t.len() == NOFILE,
    ensures
        match r {
            Some(i) => lowest_free(t@, i as int),
            None => full(t@),
        },
{
    for i in 0..NOFILE
        invariant
            t.len() == NOFILE,
            forall|j: int| 0 <= j < i ==> t@[j] is Some,
    {
        if t[i].is_none() {
            return Some(i);
        }
    }
    None
}

impl Kernel {
    /* SKELETON · sys_open
      Two more milestones first (outside the spec regions):
      1. lemma_wf_step(a, b, p, i, x): a is well formed, and b is a with slot i of process p set
         to x and every count adjusted to match: b.refc[f] + [a's slot held Some(f)] ==
         a.refc[f] + [x is Some(f)], again without subtraction. Then b is well formed. With
         lemma_count_update in scope (broadcast use) the body needs nothing more, not even a
         case split on p (0 or 1) to relate tab(p) and tab(1 - p) to tab(0) and tab(1). Every
         operation below is one such slot update, so each ends by calling lemma_wf_step with
         old(self) as a and self as b.                                                  R2 R5
      2. find_free(t): the lowest free slot of a table, or None when it is full. M253's search
         loop, with the invariant "every slot below i is in use".                       (M253)
      Then the body:
      3. fd = find_free(&self.fds[pid]); on None return Err(Errno::EMFILE), open_err's first
         case, before any file is looked at.                                            (M253)
      4. One loop over the files, for f in 0..NFILE, that returns as soon as refc[f] == 0.
         Invariants, by role (the formulas are yours): well_formed() and "self has not changed"
         (the body writes self before it returns, so the loop forgets both otherwise); pid < 2
         restated; fd is still the lowest free slot of the old table (found before the loop,
         restated); every file below f is in use.                                       (M253)
      5. At refc[f] == 0: set slot fd of process pid to Some(f as u32) (R4), set refc[f] to 1,
         call lemma_wf_step(old(self), self, ...) (R5), and return Ok(fd).
      6. After the loop every file is in use: return Err(Errno::ENFILE).
      Checkpoints (try each on a copy: `./check -v --scratch <copy>`). In lemma_wf_step,
      without the broadcast use: "postcondition not satisfied" on b.well_formed(). In the body,
      without the lemma_wf_step call: "postcondition not satisfied" on final(self).well_formed().
      Each invariant deleted in turn (the runs with a "precondition" error also print the note
      "not all errors may have been reported"):
        well_formed(): "precondition not satisfied" at self.refc[f] and at self.fds[pid];
        "self has not changed": "postcondition not satisfied" on the match clause at
          Err(Errno::ENFILE), and "precondition not satisfied" at self.fds[pid].set(..) and at
          the lemma_wf_step call (its a.well_formed());
        pid < 2: "precondition not satisfied" at self.fds[pid] and at the lemma_wf_step call;
        the lowest-free fact: "precondition not satisfied" at self.fds[pid].set(..) and at the
          lemma_wf_step call (its 0 <= i < NOFILE);
        every file below f in use: "postcondition not satisfied" on the match clause, at both
          exits.
    */
// BEGIN SPEC
    pub fn sys_open(&mut self, pid: usize) -> (r: Result<usize, Errno>)
        requires
            old(self).well_formed(),
            pid < 2,
        ensures
            final(self).well_formed(),
            match r {
                Err(e) => old(self).open_err(pid as int) == Some(e) && *final(self) == *old(self),
                Ok(fd) => {
                    &&& lowest_free(old(self).tab(pid as int), fd as int)
                    &&& final(self).tab(pid as int)[fd as int] matches Some(f)
                    &&& f < NFILE && old(self).refc[f as int] == 0
                    &&& forall|g: int| 0 <= g < f ==> old(self).refc[g] > 0
                    &&& final(self).tab(pid as int) == old(self).tab(pid as int).update(fd as int, Some(f))
                    &&& final(self).tab(1 - pid) == old(self).tab(1 - pid)
                },
            },
// END SPEC
    {
        let fd = match find_free(&self.fds[pid]) {
            Some(i) => i,
            None => return Err(Errno::EMFILE),
        };
        for f in 0..NFILE
            invariant
                self.well_formed(),
                *self == *old(self),  // WHY: the body writes self (then returns), so self is loop-modified
                pid < 2,
                lowest_free(old(self).tab(pid as int), fd as int),
                forall|g: int| 0 <= g < f ==> self.refc[g] > 0,
        {
            if self.refc[f] == 0 {
                self.fds[pid].set(fd, Some(f as u32));
                self.refc.set(f, 1);
                proof {
                    lemma_wf_step(old(self), self, pid as int, fd as int, Some(f as u32));
                }
                return Ok(fd);
            }
        }
        Err(Errno::ENFILE)
    }

    /* SKELETON · sys_close
      1. EBADF first: if fd >= NOFILE return Err(Errno::EBADF). Then match the slot
         self.fds[pid][fd]: None is EBADF too, and Some(g) names the file.               (M253)
      2. Before lowering refc[g], in a proof block: lemma_no_dangling at (pid, fd) says
         refc[g] > 0, so `c - 1` cannot underflow.                                         W1
      3. Clear the slot (set it to None), store c - 1 into refc[g] (c read beforehand), and call
         lemma_wf_step(old(self), self, pid, fd, None).                                 R4 R5
      Checkpoints. Without step 2: "possible arithmetic underflow/overflow" on `c - 1`. Without
      the lemma_wf_step call: "postcondition not satisfied" on final(self).well_formed().
    */
// BEGIN SPEC
    pub fn sys_close(&mut self, pid: usize, fd: usize) -> (r: Result<(), Errno>)
        requires
            old(self).well_formed(),
            pid < 2,
        ensures
            final(self).well_formed(),
            match r {
                Err(e) => {
                    &&& e == Errno::EBADF
                    &&& !(fd < NOFILE && old(self).tab(pid as int)[fd as int] is Some)
                    &&& *final(self) == *old(self)
                },
                Ok(_) => {
                    &&& fd < NOFILE && old(self).tab(pid as int)[fd as int] is Some
                    &&& final(self).tab(pid as int) == old(self).tab(pid as int).update(fd as int, None)
                    &&& final(self).tab(1 - pid) == old(self).tab(1 - pid)
                },
            },
// END SPEC
    {
        if fd >= NOFILE {
            return Err(Errno::EBADF);
        }
        let g = match self.fds[pid][fd] {
            Some(g) => g,
            None => return Err(Errno::EBADF),
        };
        proof {
            lemma_no_dangling(self, pid as int, fd as int);
        }
        self.fds[pid].set(fd, None);
        let c = self.refc[g as usize];
        self.refc.set(g as usize, c - 1);
        proof {
            lemma_wf_step(old(self), self, pid as int, fd as int, None);
        }
        Ok(())
    }

    /* SKELETON · sys_dup2
      1. EBADF unless oldfd < NOFILE, newfd < NOFILE and slot oldfd holds Some(f). Read f now,
         before anything changes: after newfd is closed, slot oldfd is empty when oldfd ==
         newfd.                                                                          (M253)
      2. In a proof block: lemma_count_bound on both tables at f, so refc[f] <= 16 and its
         `+ 1` cannot overflow.                                                            W1
      3. If slot newfd holds Some(g), drop one reference to g as in sys_close (lemma_no_dangling
         at newfd first).                                                                  W1
      4. Set slot newfd to Some(f), then read refc[f] again (when g == f, step 3 changed it)
         and store it plus 1.                                                              R4
      5. lemma_wf_step(old(self), self, pid, newfd, Some(f)), and return Ok(newfd). The slot
         changes once, from what newfd held to Some(f), so one call covers the close and the
         install. When oldfd == newfd it is the same file, minus 1 and plus 1: nothing
         changes.                                                                          R5
      Checkpoints. Without step 2: "possible arithmetic underflow/overflow" on `c + 1`. Without
      lemma_no_dangling in step 3: the same on `c - 1`. Without the lemma_wf_step call:
      "postcondition not satisfied" on final(self).well_formed().
    */
// BEGIN SPEC
    pub fn sys_dup2(&mut self, pid: usize, oldfd: usize, newfd: usize) -> (r: Result<usize, Errno>)
        requires
            old(self).well_formed(),
            pid < 2,
        ensures
            final(self).well_formed(),
            match r {
                Err(e) => {
                    &&& e == Errno::EBADF
                    &&& !(oldfd < NOFILE && newfd < NOFILE && old(self).tab(pid as int)[oldfd as int] is Some)
                    &&& *final(self) == *old(self)
                },
                Ok(n) => {
                    &&& n == newfd
                    &&& oldfd < NOFILE && newfd < NOFILE && old(self).tab(pid as int)[oldfd as int] is Some
                    &&& final(self).tab(pid as int) == old(self).tab(pid as int).update(newfd as int, old(self).tab(pid as int)[oldfd as int])
                    &&& final(self).tab(1 - pid) == old(self).tab(1 - pid)
                },
            },
// END SPEC
    {
        if oldfd >= NOFILE || newfd >= NOFILE {
            return Err(Errno::EBADF);
        }
        let f = match self.fds[pid][oldfd] {
            Some(f) => f,
            None => return Err(Errno::EBADF),
        };
        proof {
            lemma_count_bound(self.tab(0), f);
            lemma_count_bound(self.tab(1), f);
        }
        match self.fds[pid][newfd] {
            Some(g) => {
                proof {
                    lemma_no_dangling(self, pid as int, newfd as int);
                }
                let c = self.refc[g as usize];
                self.refc.set(g as usize, c - 1);
            },
            None => {},
        }
        self.fds[pid].set(newfd, Some(f));
        // WHY: read refc[f] after the close; when newfd held f too, it is one lower now.
        let c = self.refc[f as usize];
        self.refc.set(f as usize, c + 1);
        proof {
            lemma_wf_step(old(self), self, pid as int, newfd as int, Some(f));
        }
        Ok(newfd)
    }

    /* SKELETON · send_fd
      1. EBADF unless fd < NOFILE and slot fd of from holds Some(f).                      (M253)
      2. n = find_free(&self.fds[to]); on None return Err(Errno::EMFILE), send_err's second
         case.                                                                          (M253)
      3. In a proof block: lemma_count_bound on both tables at f, for the `+ 1`.            W1
      4. Set slot n of to to Some(f), add 1 to refc[f], call
         lemma_wf_step(old(self), self, to, n, Some(f)), and return Ok(n). The process that
         changes is `to`, and from != to makes from the other one (1 - to).             R4 R5
      Checkpoints. Without step 3: "possible arithmetic underflow/overflow" on `c + 1`. Without
      the lemma_wf_step call: "postcondition not satisfied" on final(self).well_formed().
    */
// BEGIN SPEC
    pub fn send_fd(&mut self, from: usize, fd: usize, to: usize) -> (r: Result<usize, Errno>)
        requires
            old(self).well_formed(),
            from < 2,
            to < 2,
            from != to,
        ensures
            final(self).well_formed(),
            match r {
                Err(e) => old(self).send_err(from as int, fd as int, to as int) == Some(e) && *final(self) == *old(self),
                Ok(n) => {
                    &&& old(self).send_err(from as int, fd as int, to as int) is None
                    &&& lowest_free(old(self).tab(to as int), n as int)
                    &&& final(self).tab(to as int) == old(self).tab(to as int).update(n as int, old(self).tab(from as int)[fd as int])
                    &&& final(self).tab(from as int) == old(self).tab(from as int)
                },
            },
// END SPEC
    {
        if fd >= NOFILE {
            return Err(Errno::EBADF);
        }
        let f = match self.fds[from][fd] {
            Some(f) => f,
            None => return Err(Errno::EBADF),
        };
        let n = match find_free(&self.fds[to]) {
            Some(n) => n,
            None => return Err(Errno::EMFILE),
        };
        proof {
            lemma_count_bound(self.tab(0), f);
            lemma_count_bound(self.tab(1), f);
        }
        self.fds[to].set(n, Some(f));
        let c = self.refc[f as usize];
        self.refc.set(f as usize, c + 1);
        proof {
            lemma_wf_step(old(self), self, to as int, n as int, Some(f));
        }
        Ok(n)
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Prove the count milestones first: lemma_count_update is R1's induction made a broadcast
    lemma (R2), and lemma_count_bound is R3. Every operation is one slot write plus one or two
    count changes, followed by lemma_wf_step(old(self), self, ...) (R5), exactly W1's shape.
    sys_open and send_fd search for the lowest free slot as in M253.
H2. lemma_no_dangling: with the broadcast lemma in scope, an assert that mentions
    count(s.update(i, None), f) gives count(s, f) >= 1. Before each `c - 1` call
    lemma_no_dangling; before each `c + 1` call lemma_count_bound on both tables. sys_open's
    file loop restates well_formed(), *self == *old(self), pid < 2 and fd's lowest-free fact.
    In sys_dup2 read oldfd's file before touching newfd, and read refc[f] after the close.
H3. lemma_count_update, case i < s.len() - 1:
        lemma_count_update(s.drop_last(), i, x, f);
        assert(s.update(i, x).drop_last() =~= s.drop_last().update(i, x));
    case i == s.len() - 1:  assert(s.update(i, x).drop_last() =~= s.drop_last());
    lemma_no_dangling: broadcast use lemma_count_update;
        assert(count(k.tab(p).update(i, None), f) + 1 == count(k.tab(p), f));
    lemma_wf_step: broadcast use lemma_count_update;   (nothing else)
    sys_open's loop: invariant self.well_formed(), *self == *old(self), pid < 2,
        lowest_free(old(self).tab(pid as int), fd as int),
        forall|g: int| 0 <= g < f ==> self.refc[g] > 0,
    sys_dup2 after the checks: proof { lemma_count_bound(self.tab(0), f); lemma_count_bound(self.tab(1), f); }
        if slot newfd is Some(g): proof { lemma_no_dangling(self, pid as int, newfd as int); } refc[g] -= 1;
        set slot newfd to Some(f); refc[f] += 1; proof { lemma_wf_step(old(self), self, pid as int, newfd as int, Some(f)); }
*/
