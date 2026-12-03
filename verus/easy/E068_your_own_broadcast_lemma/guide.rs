/* Guide for E068 (Your own broadcast lemma).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/easy/E068_your_own_broadcast_lemma/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus E068` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no tri, no sorted Seq).
Assumed: Verus basics (spec fn with decreases, proof fn with requires/ensures, Seq, forall with
#[trigger]), E010 (induction: a proof fn that calls itself on a smaller argument) and E031
(`broadcast use` of a vstd lemma group).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// pow3(n) = 3^n, defined from pow3(n - 1). That pow3 grows (m <= n implies pow3(m) <= pow3(n))
// needs induction: no single unfolding shows it.
pub open spec fn pow3(n: nat) -> nat
    decreases n,
{
    if n == 0 { 1 } else { 3 * pow3((n - 1) as nat) }
}

// ==== Part R ==================================================================================

// R1 · `broadcast proof fn` + `#[trigger]`, `broadcast group`, `broadcast use` change the
// CONTEXT. A broadcast proof fn is an ordinary lemma (proved, and callable) that may also be
// switched on as a quantified fact: here forall m, n. m <= n ==> pow3(m) <= pow3(n). The
// #[trigger] terms say when the fact is used: whenever the verifier meets pow3(x) and pow3(y)
// for some x, y, it instantiates m := x, n := y. A broadcast group names a list of broadcast
// lemmas, and `broadcast use group;` switches them on from that line to the end of the block.
pub broadcast proof fn r1_pow3_mono(m: nat, n: nat)
    requires
        m <= n,
    ensures
        #[trigger] pow3(m) <= #[trigger] pow3(n),
    decreases n,
{
    if m < n {
        r1_pow3_mono(m, (n - 1) as nat);
    }
}

pub broadcast group r1_group {
    r1_pow3_mono,  // ◀ R1
}

proof fn r1_use(a: nat, b: nat)
    requires
        a <= b,
    ensures
        pow3(a) <= pow3(b),
{
    // ? assert(pow3(a) <= pow3(b));
    broadcast use r1_group;  // ◀ R1
    // ? assert(pow3(a) <= pow3(b + 7));
    // ? assert(pow3(b) <= pow3(a));
}

// ==== Part W ==================================================================================

// W1 · R1 inside a forall: no lemma call names the arguments, yet the quantified postcondition
// verifies. For an arbitrary i the goal mentions pow3(s[i]) and pow3(10); that pair matches the
// triggers, so the lemma is used at m := s[i], n := 10. A plain call would need an
// `assert forall .. by { r1_pow3_mono(s[i], 10); }` around it.
proof fn w1_forall(s: Seq<nat>)
    requires
        forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] <= 10,
    ensures
        forall|i: int| 0 <= i < s.len() ==> #[trigger] pow3(s[i]) <= pow3(10),
{
    broadcast use r1_group;  // ◀ W1
}

} // verus!
