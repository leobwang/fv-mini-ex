// M175 | Removing a shadowed rule | 15-20 min | induction over Seq with drop_first, Seq::remove index shift, assert forall, instance of a recursive call's forall, helper lemma
// GOAL
//   Prove that a firewall optimizer may delete a shadowed rule. Subset: one iptables-style filter
//   chain (no RFC defines it) with first-match semantics and an explicit default action d. A rule
//   tests three header fields: the IPv4 protocol number (proto, None = any protocol), the source
//   address against an inclusive range [src_lo, src_hi], and the TCP/UDP destination port against
//   an inclusive range [dp_lo, dp_hi]. The model gives every packet a dport, also for protocols
//   that have none (ICMP), so a rule with proto None tests it on every packet; real iptables
//   accepts --dport only together with -p tcp or -p udp. eval(rules, d, p) is the action of the
//   first rule that matches packet p, or d when none does. covers(a, b) says each of a's tests
//   contains b's, so a matches every packet that b matches. If an earlier rules[i] covers
//   rules[j], rule j is never the first match: rules.remove(j) (the list without entry j) gives
//   the same action on every p.
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The lemma below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lemma_remove_shadowed
  1. An induction on i: add `decreases i,` after END SPEC. For i > 0, call the lemma itself on
     rules.drop_first() at i - 1, j - 1. Its requires hold by themselves: entry k of the tail is
     entry k + 1 of rules.                                                                     R1
  2. Still i > 0. Connect the two lists: removing entry j and then dropping the first entry is
     dropping the first entry and then removing entry j - 1. State it as an `=~=` assert.      R2
     Then prove the ensures with an `assert forall` over p. Inside it, write out the recursive
     call's fact at this p (tail without j - 1 against the tail): the call's forall does not
     fire on the term that unfolding eval produces.                                        R3, R4
  3. i == 0: an `assert forall` over p, split on whether rules[0] matches p.
       rules[0] matches p      both sides return rules[0].action (entry 0 of rules.remove(j)
                               is rules[0], since j > 0): nothing to write
       rules[0] does not       then rules[j] does not match p either (covers and matches are
                               plain spec fns: the verifier sees this), so call the helper     R3
  4. The helper, outside the spec (statement in H3): removing an entry j that does not match p
     keeps eval at p. An induction on j: the call at the tail and j - 1, and the step-2 assert.
     For j == 0 the verifier sees rules.remove(0) is the tail by itself.                       W1
  Checkpoints (try them on a copy with tools/check-file <copy>). Without `decreases i`:
  "recursive function must have a decreases clause". Without the recursive call of step 1:
  "assertion failed" on the step-2 instance assert. Without the `=~=` assert of step 2, or
  without the instance assert: "assertion failed" on that `assert forall`. Without the helper
  call: "assertion failed" on the i == 0 `assert forall`. In the helper, without its recursive
  call or without its `=~=` assert: "postcondition not satisfied" on its ensures.
*/
// BEGIN SPEC
pub enum Action {
    Accept,
    Drop,
}

pub struct Rule {
    pub proto: Option<u8>,
    pub src_lo: u32,
    pub src_hi: u32,
    pub dp_lo: u16,
    pub dp_hi: u16,
    pub action: Action,
}

pub struct Pkt {
    pub proto: u8,
    pub src: u32,
    pub dport: u16,
}

spec fn matches(r: Rule, p: Pkt) -> bool {
    (r.proto is None || r.proto == Some(p.proto))
        && r.src_lo <= p.src <= r.src_hi
        && r.dp_lo <= p.dport <= r.dp_hi
}

spec fn covers(a: Rule, b: Rule) -> bool {
    (a.proto is None || a.proto == b.proto)
        && a.src_lo <= b.src_lo && b.src_hi <= a.src_hi
        && a.dp_lo <= b.dp_lo && b.dp_hi <= a.dp_hi
}

spec fn eval(rules: Seq<Rule>, d: Action, p: Pkt) -> Action
    decreases rules.len(),
{
    if rules.len() == 0 {
        d
    } else if matches(rules[0], p) {
        rules[0].action
    } else {
        eval(rules.drop_first(), d, p)
    }
}

proof fn lemma_remove_shadowed(rules: Seq<Rule>, d: Action, i: int, j: int)
    requires
        0 <= i < j < rules.len(),
        covers(rules[i], rules[j]),
    ensures
        forall|p: Pkt| eval(rules.remove(j), d, p) == eval(rules, d, p),
// END SPEC
    decreases i,
{
    if i > 0 {
        lemma_remove_shadowed(rules.drop_first(), d, i - 1, j - 1);
        assert(rules.remove(j).drop_first() =~= rules.drop_first().remove(j - 1));
        assert forall|p: Pkt| eval(rules.remove(j), d, p) == eval(rules, d, p) by {
            // WHY: the recursive call's forall fires only on a term a line mentions; the call
            // eval(tail, d, p) that unfolding eval(rules, d, p) produces does not count.
            assert(eval(rules.drop_first().remove(j - 1), d, p) == eval(rules.drop_first(), d, p));
        }
    } else {
        assert forall|p: Pkt| eval(rules.remove(j), d, p) == eval(rules, d, p) by {
            if !matches(rules[0], p) {
                // covers(rules[0], rules[j]) gives !matches(rules[j], p): no step needed.
                lemma_remove_unmatched(rules, d, j, p);
            }
        }
    }
}

proof fn lemma_remove_unmatched(rules: Seq<Rule>, d: Action, j: int, p: Pkt)
    requires
        0 <= j < rules.len(),
        !matches(rules[j], p),
    ensures
        eval(rules.remove(j), d, p) == eval(rules, d, p),
    decreases j,
{
    if j > 0 {
        lemma_remove_unmatched(rules.drop_first(), d, j - 1, p);
        // WHY: without it, the call's fact is about rules.drop_first().remove(j - 1), and the
        // verifier does not see that this is the tail of rules.remove(j).
        assert(rules.remove(j).drop_first() =~= rules.drop_first().remove(j - 1));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Induct on i (R1). For i == 0, split on whether rules[0] matches p. When it does not, rules[j]
    does not match p either, and removing a rule that does not match p changes nothing at p: that
    is a second lemma, an induction on j shaped like W1.
H2. Main lemma: decreases i. For i > 0, the call on rules.drop_first() at (i - 1, j - 1), the R2
    assert, then an assert forall over p whose block writes the call's fact at p (R4). For i == 0,
    an assert forall over p whose block is `if !matches(rules[0], p) { helper(..) }` (R3). The
    helper: decreases j, the call on the tail at j - 1 and the R2 assert; j == 0 needs nothing.
H3. proof fn lemma_remove_unmatched(rules: Seq<Rule>, d: Action, j: int, p: Pkt)
        requires 0 <= j < rules.len(), !matches(rules[j], p),
        ensures eval(rules.remove(j), d, p) == eval(rules, d, p),
        decreases j,
    its step:  lemma_remove_unmatched(rules.drop_first(), d, j - 1, p);
               assert(rules.remove(j).drop_first() =~= rules.drop_first().remove(j - 1));
    main, i > 0, inside the assert forall:
               assert(eval(rules.drop_first().remove(j - 1), d, p) == eval(rules.drop_first(), d, p));
*/
