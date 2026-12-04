// E144 | fget rejects bad descriptors | 1-3 min | i32 -> usize cast after a sign check, Result with an Errno enum, match on Option
// GOAL
//   Linux's fget(fd) turns a file descriptor into an open file. Model: fds is the process's
//   descriptor table; fds[i] == Some(f) when descriptor i refers to open file f (an index into the
//   system file table) and None when i is free; fds.len() plays the table size max_fds. fd is the
//   i32 a user program passed, so it may be any value, negative ones included. Return Ok(f) when
//   0 <= fd < fds.len() and fds[fd] == Some(f), and Err(Errno::EBADF) otherwise. Errno is this
//   topic's error enum: the Linux names, each with its number (EBADF = 9, "bad file descriptor").
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · fget
  1. Reject a negative fd first, returning Err(Errno::EBADF). Only after this test does the
     verifier know fd >= 0, and with it that fd as usize equals fd.                          R1
  2. Cast fd to usize and reject an index at or past fds.len(), again with EBADF. This test is
     also what makes the read fds[i] legal.                                                    R3
  3. match on fds[i]: Some(f) gives Ok(f), None gives Err(Errno::EBADF). Each return proves
     only its own arm of the ensures' match.                                                R2 R3
  Checkpoints. Casting before the sign test (no step 1): "postcondition not satisfied" on the
  ensures' match, whose tree marks the `0 <= fd` part ✘ (printed `tmp%% <= tmp%%`), with the note
  "value may be out of range of the target type" at `fd as usize`. Without the length test of
  step 2: "precondition not satisfied" at fds[i], pointing into std_specs/vec.rs.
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

fn fget(fds: &Vec<Option<u32>>, fd: i32) -> (r: Result<u32, Errno>)
    ensures
        match r {
            Ok(f) => 0 <= fd < fds.len() && fds[fd as int] == Some(f),
            Err(e) => e == Errno::EBADF && !(0 <= fd < fds.len() && fds[fd as int] is Some),
        },
// END SPEC
{
    // WHY: test the sign first; Verus does not know what a negative i32 cast to usize is.
    if fd < 0 {
        return Err(Errno::EBADF);
    }
    let i = fd as usize;
    if i >= fds.len() {
        return Err(Errno::EBADF);
    }
    match fds[i] {
        Some(f) => Ok(f),
        None => Err(Errno::EBADF),
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Three ways to be a bad descriptor: negative, too large, or a free slot. Test them in that
    order, each with an early return of Err(Errno::EBADF) (R2).
H2. The sign test must come before `fd as usize`: Verus does not know what a negative i32 cast to
    usize is (R1). After the test and a length test, `match fds[i]` reads the slot (R3, W1).
H3. if fd < 0 { return Err(Errno::EBADF); }
    let i = fd as usize;
    if i >= fds.len() { return Err(Errno::EBADF); }
    match fds[i] { Some(f) => Ok(f), None => Err(Errno::EBADF) }
*/
