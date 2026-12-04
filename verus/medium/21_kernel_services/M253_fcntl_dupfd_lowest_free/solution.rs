// M253 | F_DUPFD: lowest free descriptor | 10-15 min | errno precedence spec fn, search loop that may set the &mut Vec it scans, all-in-use invariant at both exits, value read before a loop restated
// GOAL
//   Linux's fcntl(oldfd, F_DUPFD, minfd) makes a new descriptor for the open file that oldfd
//   refers to: the lowest-numbered free descriptor >= minfd. Model (single CPU): fds is the
//   process's descriptor table, with NOFILE = 8 slots (NOFILE plays RLIMIT_NOFILE, and the table
//   never grows). fds[i] == Some(f) when descriptor i refers to open file f (an index into the
//   system file table) and None when i is free. oldfd and minfd come from the user, so they may be
//   any value. The errors are frozen in dupfd_err, in Linux's order (fdget, then f_dupfd, then
//   alloc_fd): oldfd is not an open descriptor gives EBADF (9); else minfd >= NOFILE gives EINVAL
//   (22); else no free slot in [minfd, NOFILE) gives EMFILE (24). On an error the table is
//   unchanged. Ok(fd) means fd is the LOWEST free slot in [minfd, NOFILE), and the new table is
//   the old one with slot fd set to oldfd's entry (both descriptors refer to the same file). A
//   named subset of Linux: no close-on-exec flag (F_DUPFD_CLOEXEC) and no open-file reference
//   count (f_count), which a later hard problem adds.
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · dupfd
  1. EBADF first: if oldfd >= NOFILE, return Err(Errno::EBADF). Then match fds[oldfd]: None
     returns Err(Errno::EBADF), and Some(f) names the open file f to install.                 R1
  2. EINVAL next: if minfd >= NOFILE, return Err(Errno::EINVAL). Steps 1 and 2 return in
     dupfd_err's order. This test also gives minfd < NOFILE, which the loop needs at entry. R1 W1
  3. One loop: for i in minfd..NOFILE. Invariants:
       fds.len() == NOFILE                          restated from `requires`               E025
       fds@ == old(fds)@                            the scan itself changes nothing           R2
       oldfd < NOFILE && old(fds)[oldfd as int] == Some(f)       restated from step 1        R4
       every descriptor scanned so far, from minfd up to i, is in use (its formula: H3)   R3 W1
  4. In the body: if fds[i] is None, install the file there with fds.set(i, Some(f)) and
     return Ok(i) at once.                                                                E025
  5. After the loop no slot in [minfd, NOFILE) is free: return Err(Errno::EMFILE).           R3
  Checkpoints (try each on a copy: `./check -v --scratch <copy>`). Without fds.len() == NOFILE:
  "precondition not satisfied" at fds[i] (pointing into std_specs/vec.rs) and at fds.set
  (pointing into pervasive.rs). Without fds@ == old(fds)@: "invariant not satisfied at end of
  loop body" on the in-use invariant, and "postcondition not satisfied" on the `r is Ok` clause at
  `return Ok(i)` and on the `r is Err` clause at Err(Errno::EMFILE). Without the step 1
  invariant: "postcondition not satisfied" on the `r is Ok` clause and on the update clause, both
  at `return Ok(i)`. Without the in-use invariant: "postcondition not satisfied" on the
  lowest-free clause at `return Ok(i)` and on the `r matches Err(e)` clause at Err(Errno::EMFILE).
  Without step 2: "postcondition not satisfied" on the `r matches Err(e)` clause at
  Err(Errno::EMFILE) (tree `e is EINVAL ✘`) and "invariant not satisfied before loop" on the
  in-use invariant. With step 2 before step 1: "postcondition not satisfied" on the
  `r matches Err(e)` clause at `return Err(Errno::EINVAL)` (tree `e is EBADF ✘`). Without the
  fds.set: "postcondition not satisfied" on the update clause at `return Ok(i)`. Some of these
  runs also print the note "not all errors may have been reported".
*/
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

// The error F_DUPFD must report on table t, or None when it succeeds.
pub open spec fn dupfd_err(t: Seq<Option<u32>>, oldfd: int, minfd: int) -> Option<Errno> {
    if !(oldfd < NOFILE && t[oldfd] is Some) {
        Some(Errno::EBADF)
    } else if minfd >= NOFILE {
        Some(Errno::EINVAL)
    } else if forall|j: int| minfd <= j < NOFILE ==> t[j] is Some {
        Some(Errno::EMFILE)
    } else {
        None
    }
}

fn dupfd(fds: &mut Vec<Option<u32>>, oldfd: usize, minfd: usize) -> (r: Result<usize, Errno>)
    requires
        old(fds).len() == NOFILE,
    ensures
        r matches Err(e) ==> dupfd_err(old(fds)@, oldfd as int, minfd as int) == Some(e),
        r is Ok ==> dupfd_err(old(fds)@, oldfd as int, minfd as int) is None,
        r is Err ==> final(fds)@ == old(fds)@,
        r matches Ok(fd) ==> minfd <= fd < NOFILE && old(fds)[fd as int] is None,
        r matches Ok(fd) ==> forall|j: int| minfd <= j < fd ==> old(fds)[j] is Some,
        r matches Ok(fd) ==> final(fds)@ == old(fds)@.update(fd as int, old(fds)[oldfd as int]),
// END SPEC
{
    if oldfd >= NOFILE {
        return Err(Errno::EBADF);
    }
    let f = match fds[oldfd] {
        Some(x) => x,
        None => return Err(Errno::EBADF),
    };
    // WHY: EINVAL after EBADF (dupfd_err's order); it also makes minfd..NOFILE a non-empty range.
    if minfd >= NOFILE {
        return Err(Errno::EINVAL);
    }
    for i in minfd..NOFILE
        invariant
            fds.len() == NOFILE,
            fds@ == old(fds)@,  // WHY: fds.set in the body makes fds a loop-modified variable
            oldfd < NOFILE && old(fds)[oldfd as int] == Some(f),  // WHY: needed at `return Ok(i)`
            forall|j: int| minfd <= j < i ==> old(fds)[j] is Some,
    {
        if fds[i].is_none() {
            fds.set(i, Some(f));
            return Ok(i);
        }
    }
    Err(Errno::EMFILE)
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Return the errors in dupfd_err's order (R1), then scan from minfd as W1 does, but for the
    first FREE slot (R3's test), installing oldfd's file there with fds.set. The file is read
    before the loop (R4).
H2. Invariant: the length, the table unchanged during the scan (R2), "oldfd is open and holds
    f" (R4), and R3's "every slot scanned so far is in use", started at minfd as W1's starts at
    from. It gives the lowest-free clause at `return Ok(i)` and the EMFILE case after the loop.
H3. invariant fds.len() == NOFILE, fds@ == old(fds)@,
        oldfd < NOFILE && old(fds)[oldfd as int] == Some(f),
        forall|j: int| minfd <= j < i ==> old(fds)[j] is Some,
    body: if fds[i].is_none() { fds.set(i, Some(f)); return Ok(i); }
*/
