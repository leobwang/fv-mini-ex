// E068 | Your own broadcast lemma | 2-3 min | broadcast proof fn, #[trigger], broadcast group
// GOAL
//   tri(n) = 0 + 1 + ... + n is the n-th triangular number. client says: if a sequence s of
//   naturals is sorted (s[i] <= s[j] whenever i <= j), so is the sequence of their tri values.
//   client's body is frozen: its one line `broadcast use group_tri;` must supply every fact it
//   needs. Write your own broadcast lemma about tri and list it in group_tri. E031 used a vstd
//   group; this time you build the group.
//
// GUIDE
//   Entry R1 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The group below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · group_tri
  1. Above the group, a lemma: m <= n implies tri(m) <= tri(n). It needs induction on n: a
     recursive call at n - 1 when m < n, with `decreases n` (E010).
  2. Make it a broadcast lemma: write `broadcast proof fn`, and mark both tri terms of its
     ensures with #[trigger], so the trigger mentions both m and n.                          R1
  3. List the lemma's name in group_tri. client's frozen `broadcast use group_tri;` then
     knows the lemma for every pair of tri terms it meets.                                  R1
  Checkpoints. Without step 3 (the group left empty): "postcondition not satisfied" on client's
  ensures. Without the recursive call: "postcondition not satisfied" on the lemma's ensures.
  With #[trigger] on tri(m) only: "trigger does not cover variable n". Without the word
  `broadcast`: "... is not a broadcast proof fn" on the group.
*/
// BEGIN SPEC
spec fn tri(n: nat) -> nat
    decreases n,
{
    if n == 0 { 0 } else { n + tri((n - 1) as nat) }
}

proof fn client(s: Seq<nat>)
    requires
        forall|i: int, j: int| 0 <= i <= j < s.len() ==> #[trigger] s[i] <= #[trigger] s[j],
    ensures
        forall|i: int, j: int| 0 <= i <= j < s.len() ==> #[trigger] tri(s[i]) <= #[trigger] tri(s[j]),
{
    broadcast use group_tri;
}
// END SPEC

broadcast proof fn lemma_tri_mono(m: nat, n: nat)
    requires m <= n,
    ensures #[trigger] tri(m) <= #[trigger] tri(n),
    decreases n,
{
    if m < n { lemma_tri_mono(m, (n - 1) as nat); }
}

broadcast group group_tri {
    lemma_tri_mono,
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. client cannot call anything: every fact it uses must come from a broadcast lemma listed in
    group_tri (R1). Which fact about tri turns s[i] <= s[j] into tri(s[i]) <= tri(s[j])?
H2. tri is monotone: m <= n implies tri(m) <= tri(n). That needs induction on n (tri(n) is n plus
    tri(n - 1)). Declare it as a broadcast proof fn with both tri terms as triggers, and put its
    name in the group (R1).
H3. broadcast proof fn lemma_tri_mono(m: nat, n: nat)
        requires m <= n, ensures #[trigger] tri(m) <= #[trigger] tri(n), decreases n,
    Its body: when m < n, call lemma_tri_mono(m, (n - 1) as nat). Then group_tri lists
    lemma_tri_mono.
*/
