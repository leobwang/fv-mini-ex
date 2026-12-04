// M173 | First-match packet filter | 10-15 min | structs and enums in spec, Option wildcard, bitwise & in spec and exec, "none before i" invariant, exists witness at an early return
// GOAL
//   Evaluate an iptables-style rule chain (Linux netfilter): scan the rules in order and return the
//   action of the FIRST rule that matches packet p, or the chain's default action when none does.
//   Subset: one chain, no jumps, no connection state; a rule matches on the IP protocol number
//   (None = any protocol), the source address under a mask (p.src & src_mask == src_net), and an
//   inclusive destination-port range dport_lo ..= dport_hi. The port range is tested for every
//   protocol (None and ICMP too), so "any port" is written 0 ..= 65535. src_net is assumed to be
//   already masked (src_net == src_net & src_mask; iptables stores -s 10.0.0.5/8 as 10.0.0.0/8):
//   otherwise the rule matches no packet. matches(r, p) is that test; the ensures pins the
//   result exactly: some rule i matches, no rule before i matches, and the result is
//   rules[i].action; or no rule matches and the result is default.
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · filter
  1. One loop over the rules: for i in 0..rules.len(). Copy rule i out (`let r = rules[i];`,
     Rule is Copy).                                                                              R3
  2. One invariant, in words: no rule before position i matches p. It is the "none before"
     part of the first disjunct at an early return, and the whole second disjunct after the
     loop, where i == rules.len().                                                               R3
  3. In the body, compute matches(r, p) in exec code: the protocol test with an Option match
     (None allows every protocol) (R1); the mask test as the spec writes it, same operands in
     the same order (R2); the port range as two comparisons joined by &&.                      R1, R2
  4. When rule i matches, tell the verifier which i the `exists` is about: assert that matches
     holds at rules[i as int]. Then return r.action.                                            R4
  5. After the loop return default: the invariant at i == rules.len() says no rule matches.
  W1 in the guide is steps 1, 2 and 4 on a Vec<u32>.
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the invariant:
  "postcondition not satisfied" twice, "at this exit" (the early return) and "at the end of the
  function body". Without the R4 assert: "postcondition not satisfied" at the early return only.
  With `r.src_mask & p.src` instead of `p.src & r.src_mask`: "assertion failed" on the R4
  assert and "invariant not satisfied at end of loop body", with the note "while loop: not all
  errors may have been reported; rerun with a higher value for --multiple-errors". With
  `None => false`: "invariant not satisfied at end of loop body".
*/
// BEGIN SPEC
#[derive(Clone, Copy)]
enum Action {
    Accept,
    Drop,
}

#[derive(Clone, Copy)]
struct Rule {
    proto: Option<u8>,
    src_net: u32,
    src_mask: u32,
    dport_lo: u16,
    dport_hi: u16,
    action: Action,
}

#[derive(Clone, Copy)]
struct Pkt {
    proto: u8,
    src: u32,
    dport: u16,
}

spec fn matches(r: Rule, p: Pkt) -> bool {
    &&& (r.proto is None || r.proto == Some(p.proto))
    &&& p.src & r.src_mask == r.src_net
    &&& r.dport_lo <= p.dport <= r.dport_hi
}

fn filter(rules: &Vec<Rule>, default: Action, p: Pkt) -> (r: Action)
    ensures
        (exists|i: int|
            0 <= i < rules.len() && #[trigger] matches(rules[i], p)
                && (forall|j: int| 0 <= j < i ==> !#[trigger] matches(rules[j], p))
                && r == rules[i].action)
        || ((forall|j: int| 0 <= j < rules.len() ==> !#[trigger] matches(rules[j], p))
                && r == default),
// END SPEC
{
    for i in 0..rules.len()
        invariant
            forall|j: int| 0 <= j < i ==> !matches(rules[j], p),
    {
        let r = rules[i];
        let proto_ok = match r.proto {
            None => true,  // WHY: None is the wildcard: it allows every protocol
            Some(q) => q == p.proto,
        };
        // WHY: `p.src & r.src_mask` as in the spec; `r.src_mask & p.src` is a different term
        if proto_ok && p.src & r.src_mask == r.src_net && r.dport_lo <= p.dport && p.dport <= r.dport_hi {
            assert(matches(rules[i as int], p));  // WHY: the witness i for the exists
            return r.action;
        }
    }
    default
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Scan the rules in order and return at the first that matches (R3's loop, R4's early return;
    W1 has both); the exec test for one rule is R1's Option wildcard plus R2's mask expression.
H2. Invariant: no rule before i matches p (R3). In the matching branch, mention
    matches(rules[i as int], p) in an assert (spec indices are int), so that the verifier has
    the witness i for the exists (R4). Write the mask test as p.src & r.src_mask, in the spec's
    operand order (R2).
H3. invariant forall|j: int| 0 <= j < i ==> !matches(rules[j], p),
    and the matching branch: if <protocol test> && p.src & r.src_mask == r.src_net
        && <two port comparisons> { assert(matches(rules[i as int], p)); return r.action; }
*/
