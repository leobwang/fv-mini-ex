// M170 | TCP options are well formed | 10-15 min | recursive spec on a suffix, subrange of a subrange =~=, whole-equals-suffix invariant, cursor jump by a data-dependent length, decreases, total parser
// GOAL
//   Decide whether the options area o of a TCP header (at most 40 bytes) is well formed, the
//   first check a receiver makes before reading any option. o is a list of options; each starts
//   with a kind byte. RFC 9293 §3.1-3.2 subset: kind 0 (End of Option List, EOL) ends the list,
//   and the bytes after it are not checked; kind 1 (No-Operation, NOP) is that one byte; every
//   other kind is followed by a length byte L that counts the whole option (kind byte and length
//   byte included). Kind 2 (Maximum Segment Size, MSS) needs L == 4, any other kind >= 3 needs
//   2 <= L, and in both cases the option must fit in the bytes that remain. A list that runs out
//   exactly at an option boundary is well formed; a kind >= 2 with no length byte after it is
//   not. wf_opts(s) states this for a Seq<u8> s: it reads the first option, which takes the first
//   k bytes of s (k = 1 for NOP, k = L otherwise), and recurses on the suffix s.subrange(k,
//   s.len()) after it. Return wf_opts(o@) exactly (o@ is o as a Seq<u8>), without panicking.
//
// GUIDE
//   Entries R1–R3 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · options_ok
  1. n = o.len(); a cursor i: usize (start 0) at the kind byte of the next option. Before the
     loop, assert that the suffix of o@ at 0 is o@ itself.                                     R2
  2. One loop: while i < n. Invariants, in words:
       n is o's length                           restated: the reads o[i], o[i + 1]          W1
       i has not passed the end                  the exit is then exactly i == n              R3
       wf_opts of all of o@ equals wf_opts of    the answer so far: the part already read     R2
         the suffix of o@ that starts at i       was fine, so the rest decides
     decreases n - i: every pass that goes round again moves i forward by at least 1.        R3
  3. In the body, one option, following wf_opts's cases in order: kind 0 answers true; kind 1
     steps 1; otherwise answer false unless a length byte exists (two bytes remain), then read
     L and answer false unless 2 <= L <= the remaining bytes (and L == 4 for kind 2). Write the
     "fits" test without adding to i.                                                        R3
  4. Before moving i, connect the suffix of the suffix (what unfolding wf_opts at i produces)
     to the suffix at the new i, with `=~=`. Then i = i + step.                               R1
  5. After the loop the suffix at i == n is empty, and wf_opts of an empty sequence is true.
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the step-1 assert:
  "invariant not satisfied before loop" on the wf_opts invariant. Without the step-4 assert:
  "invariant not satisfied at end of loop body" on the wf_opts invariant. Without the restated
  length: "precondition not met: index in bounds for this access" on both reads, and
  "postcondition not satisfied" at the `return true` exit, after the note "while loop: not all
  errors may have been reported; rerun with a higher value for --multiple-errors". Without
  `i <= n`: "postcondition not satisfied" at the final `true`. Reading L before testing that two
  bytes remain: "precondition not met: index in bounds for this access" on that read. Writing
  the fits test as `i + len > n`: "possible arithmetic underflow/overflow". Without `2 <= L`
  (testing only L > remaining): the same "while loop: not all errors may have been reported"
  note, then "decreases not satisfied at end of loop" and "invariant not satisfied at end of
  loop body". Accepting L == 1, or an MSS with L != 4: "invariant not
  satisfied at end of loop body". Rejecting when exactly two bytes remain: "postcondition not
  satisfied" at that `return false`.
*/
// BEGIN SPEC
spec fn wf_opts(s: Seq<u8>) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        true
    } else if s[0] == 0 {
        true
    } else if s[0] == 1 {
        wf_opts(s.subrange(1, s.len() as int))
    } else if s.len() < 2 {
        false
    } else if s[0] == 2 {
        s[1] == 4 && 4 <= s.len() && wf_opts(s.subrange(4, s.len() as int))
    } else {
        2 <= s[1] <= s.len() && wf_opts(s.subrange(s[1] as int, s.len() as int))
    }
}

fn options_ok(o: &[u8]) -> (r: bool)
    requires o.len() <= 40,
    ensures r == wf_opts(o@),
// END SPEC
{
    let n = o.len();
    let mut i: usize = 0;
    assert(o@.subrange(0, n as int) =~= o@);  // WHY: the invariant at i == 0 names the suffix, not o@
    while i < n
        invariant
            n == o.len(),
            i <= n,
            wf_opts(o@) == wf_opts(o@.subrange(i as int, n as int)),
        decreases n - i,
    {
        let kind = o[i];
        if kind == 0 {
            return true;
        }
        let step: usize;
        if kind == 1 {
            step = 1;
        } else {
            if n - i < 2 {
                return false;  // WHY: a kind byte with no length byte after it
            }
            let len = o[i + 1] as usize;
            if len < 2 || len > n - i {
                return false;  // WHY: len < 2 would never move i; i + len > n could overflow
            }
            if kind == 2 && len != 4 {
                return false;
            }
            step = len;
        }
        assert(o@.subrange(i as int, n as int).subrange(step as int, n - i) =~= o@.subrange(i + step, n as int));
        i = i + step;
    }
    true
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Walk the options with a cursor i, one option per pass, and keep "the whole list is well
    formed exactly when the rest from i is" as the invariant (R2, and W1 for the whole shape).
    The cursor jumps by L, a length read from the data (R3).
H2. Invariants: n == o.len() restated, i <= n, and wf_opts(o@) == wf_opts(suffix at i) (R2).
    Before the loop, `=~=` turns the suffix at 0 into o@ (R2). In the body, each reject is
    `return false` and EOL is `return true`; test n - i < 2 before reading o[i + 1], and
    len > n - i, not i + len > n (R3). Before i = i + step, `=~=` connects the suffix of the
    suffix to the suffix at i + step (R1).
H3. assert(o@.subrange(0, n as int) =~= o@);   before the loop
    invariant n == o.len(), i <= n, wf_opts(o@) == wf_opts(o@.subrange(i as int, n as int)),
    decreases n - i,
    body: kind == 0 => return true; kind == 1 => step = 1; else: if n - i < 2 { return false; }
          let len = o[i + 1] as usize; if len < 2 || len > n - i { return false; }
          if kind == 2 && len != 4 { return false; } step = len;
    then: assert(o@.subrange(i as int, n as int).subrange(step as int, n - i)
                 =~= o@.subrange(i + step, n as int));  i = i + step;
*/
