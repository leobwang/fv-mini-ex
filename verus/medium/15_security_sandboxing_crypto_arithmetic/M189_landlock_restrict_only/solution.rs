// M189 | Landlock policies only restrict | 20 min | recursive proof fn (induction on a Seq), bit_vector lemma on u64 words, Seq subrange =~=, insert and push vs drop_last, rights bitmasks, sandboxing [R52]
// GOAL
//   Landlock (Linux sandboxing), ABI v1: 13 filesystem rights, each one bit of a u64 mask (names
//   in the spec), and LANDLOCK_RULE_PATH_BENEATH rules only. A path is a Seq of components
//   (Seq<u8> each; [] is /). is_prefix(q, p): q is p's first q.len() components, compared whole
//   (so /home/al is not a prefix of /home/alice). A Rule grants the rights in its access mask on
//   its path and everything beneath it; granted(rules, p) is the OR of access over the rules whose
//   path is a prefix of p. subset(x, y), x & !y == 0, says every right in x is in y. A Layer (one
//   ruleset) restricts only the rights in its handled mask: allowed_layer(l, p, req) says every
//   requested right that l handles is granted on p. Each landlock_restrict_self pushes one more
//   layer, and allowed(layers, p, req) says every layer allows. s.insert(i, r) is s with r put at
//   index i, s.push(l) is s with l at the end. Prove four facts: a right granted on a directory
//   is granted beneath it (granted_beneath); adding a rule to a rule list, at any index, never
//   takes a granted right away (add_rule_never_revokes); stacking a layer never grants anything
//   the stack did not already allow (stack_never_grants); adding a rule to the newest layer, the
//   only one whose ruleset can still be filled before it is enforced, never revokes anything the
//   whole stack allowed (add_rule_keeps_access). No mask is limited to bits 0-12, and a rule's
//   access need not lie inside handled: the four facts hold for every u64 mask, so no such
//   hypothesis is missing.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The four proof fns below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · granted_beneath
  0. First write a helper proof fn of your own (outside the spec regions) on three plain u64
     words a, b, c, each ensures proved by (bit_vector): a & !a == 0, and, with a & !b == 0
     on the left of ==>, both a & !(b | c) == 0 and (a | c) & !(b | c) == 0. OR-ing c into
     the bigger side keeps a subset; OR-ing it into both sides too. granted_beneath and
     add_rule_never_revokes use it; the other two do not.                                     R1
  1. No rules: both sides are 0. Call the helper at 0 so that 0 & !0 == 0 is known.           R1
  2. Otherwise, induction: the recursive call on rules.drop_last() gives the subset for the
     list without its last rule r.                                                            R2
  3. If r's path is a prefix of q, it is a prefix of p too (q is a prefix of p). The verifier
     sees that only after one assert that p's and q's first r.path.len() components agree.    R3
  4. Call the helper at the two shorter grants and r.access.                                  R1
  Checkpoints. Empty body: "postcondition not satisfied" on the ensures. The same error, and
  nothing else, without step 1, without step 2, without step 3, or without step 4.
*/
// BEGIN SPEC
// Landlock ABI v1 filesystem rights (LANDLOCK_ACCESS_FS_*), one bit each of a u64 mask:
//   EXECUTE = 1 << 0, WRITE_FILE = 1 << 1, READ_FILE = 1 << 2, READ_DIR = 1 << 3,
//   REMOVE_DIR = 1 << 4, REMOVE_FILE = 1 << 5, MAKE_CHAR = 1 << 6, MAKE_DIR = 1 << 7,
//   MAKE_REG = 1 << 8, MAKE_SOCK = 1 << 9, MAKE_FIFO = 1 << 10, MAKE_BLOCK = 1 << 11,
//   MAKE_SYM = 1 << 12.
// A LANDLOCK_RULE_PATH_BENEATH rule: the rights in `access` on `path` and everything beneath it.
struct Rule {
    path: Seq<Seq<u8>>,
    access: u64,
}

// One ruleset: it restricts the rights in `handled`, and `rules` is its allow-list.
struct Layer {
    handled: u64,
    rules: Seq<Rule>,
}

spec fn is_prefix(q: Seq<Seq<u8>>, p: Seq<Seq<u8>>) -> bool {
    q.len() <= p.len() && p.subrange(0, q.len() as int) == q
}

spec fn subset(x: u64, y: u64) -> bool {
    x & !y == 0
}

spec fn granted(rules: Seq<Rule>, p: Seq<Seq<u8>>) -> u64
    decreases rules.len(),
{
    if rules.len() == 0 {
        0
    } else if is_prefix(rules.last().path, p) {
        granted(rules.drop_last(), p) | rules.last().access
    } else {
        granted(rules.drop_last(), p)
    }
}

// a right the layer does not handle is always allowed
spec fn allowed_layer(l: Layer, p: Seq<Seq<u8>>, req: u64) -> bool {
    req & l.handled & !granted(l.rules, p) == 0
}

// the stack after one landlock_restrict_self per layer: every layer must allow
spec fn allowed(layers: Seq<Layer>, p: Seq<Seq<u8>>, req: u64) -> bool
    decreases layers.len(),
{
    if layers.len() == 0 {
        true
    } else {
        allowed(layers.drop_last(), p, req) && allowed_layer(layers.last(), p, req)
    }
}

proof fn granted_beneath(rules: Seq<Rule>, q: Seq<Seq<u8>>, p: Seq<Seq<u8>>)
    requires
        is_prefix(q, p),
    ensures
        subset(granted(rules, q), granted(rules, p)),
    decreases rules.len(),
// END SPEC
{
    if rules.len() == 0 {
        or_keeps_subset(0, 0, 0);
    } else {
        granted_beneath(rules.drop_last(), q, p);
        let r = rules.last();
        if is_prefix(r.path, q) {
            assert(p.subrange(0, r.path.len() as int) =~= q.subrange(0, r.path.len() as int));
        }
        or_keeps_subset(granted(rules.drop_last(), q), granted(rules.drop_last(), p), r.access);
    }
}

proof fn or_keeps_subset(a: u64, b: u64, c: u64)
    ensures
        a & !a == 0,
        a & !b == 0 ==> a & !(b | c) == 0,
        a & !b == 0 ==> (a | c) & !(b | c) == 0,
{
    assert(a & !a == 0) by (bit_vector);
    assert(a & !b == 0 ==> a & !(b | c) == 0) by (bit_vector);
    assert(a & !b == 0 ==> (a | c) & !(b | c) == 0) by (bit_vector);
}

/* SKELETON · add_rule_never_revokes
  Induction on rules again, with a case split on where r lands.
  1. i == rules.len(): the insert is a push, so dropping its last rule gives rules back. Say
     that with one =~= assert (R4); then the helper at (granted(rules, p), the same, r.access)
     gives g & !(g | r.access) == 0.                                                          R4, R1
  2. i < rules.len(): the recursive call on rules.drop_last() at the same i (R2). Then one =~=
     assert: dropping the last rule after the insert is the insert into the shorter list
     (R4). The last rule itself is the same on both sides, which the verifier sees by itself.
     Then the helper at the two shorter grants and that last rule's access.                   R2, R4, R1
  Checkpoints. Empty body: "postcondition not satisfied" on the ensures. The same error, and
  nothing else, without either =~= assert, without the recursive call, or without either
  helper call.
*/
// BEGIN SPEC
proof fn add_rule_never_revokes(rules: Seq<Rule>, i: int, r: Rule, p: Seq<Seq<u8>>)
    requires
        0 <= i <= rules.len(),
    ensures
        subset(granted(rules, p), granted(rules.insert(i, r), p)),
    decreases rules.len(),
// END SPEC
{
    if i == rules.len() {
        assert(rules.insert(i, r).drop_last() =~= rules);
        or_keeps_subset(granted(rules, p), granted(rules, p), r.access);
    } else {
        add_rule_never_revokes(rules.drop_last(), i, r, p);
        assert(rules.insert(i, r).drop_last() =~= rules.drop_last().insert(i, r));
        or_keeps_subset(granted(rules.drop_last(), p), granted(rules.drop_last().insert(i, r), p),
            rules.last().access);
    }
}

/* SKELETON · stack_never_grants
  1. allowed unfolds the pushed stack one level, onto its drop_last(). The verifier does not see
     that the pushed stack without its last layer is layers again: one =~= assert.            R4
  Checkpoints. Empty body: "postcondition not satisfied" on the ensures.
*/
// BEGIN SPEC
proof fn stack_never_grants(layers: Seq<Layer>, l: Layer, p: Seq<Seq<u8>>, req: u64)
    requires
        allowed(layers.push(l), p, req),
    ensures
        allowed(layers, p, req),
// END SPEC
{
    assert(layers.push(l).drop_last() =~= layers);
}

/* SKELETON · add_rule_keeps_access
  0. First write a second bit_vector helper of your own on plain u64 words a, b, c: subset is
     transitive, a & !b == 0 and b & !c == 0 give a & !c == 0. Write it as one ensures, with
     both hypotheses on the left of ==>, not in a requires.                                   R1
  1. allowed unfolds both pushed stacks onto their drop_last(). Say that each of the two is
     layers: two =~= asserts, one with l pushed, one with add_rule(l, i, r) pushed.           R4
  2. Only the last layer differs, and only in its rules: call add_rule_never_revokes on them.
  3. Call the helper of step 0 at req & l.handled, the old grant and the new grant.           R1
  Checkpoints. Empty body: "postcondition not satisfied" on the ensures. The same error, and
  nothing else, without either =~= assert, without step 2, or without step 3.
*/
// BEGIN SPEC
// the layer l with one more rule r, put at index i of its rules
spec fn add_rule(l: Layer, i: int, r: Rule) -> Layer {
    Layer { handled: l.handled, rules: l.rules.insert(i, r) }
}

proof fn add_rule_keeps_access(layers: Seq<Layer>, l: Layer, i: int, r: Rule, p: Seq<Seq<u8>>, req: u64)
    requires
        0 <= i <= l.rules.len(),
        allowed(layers.push(l), p, req),
    ensures
        allowed(layers.push(add_rule(l, i, r)), p, req),
// END SPEC
{
    assert(layers.push(l).drop_last() =~= layers);
    assert(layers.push(add_rule(l, i, r)).drop_last() =~= layers);
    add_rule_never_revokes(l.rules, i, r, p);
    subset_trans(req & l.handled, granted(l.rules, p), granted(l.rules.insert(i, r), p));
}

proof fn subset_trans(a: u64, b: u64, c: u64)
    ensures
        a & !b == 0 && b & !c == 0 ==> a & !c == 0,
{
    assert(a & !b == 0 && b & !c == 0 ==> a & !c == 0) by (bit_vector);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. All four are about folds that peel off the LAST element (granted over rules, allowed over
    layers), so the first two are inductions with a recursive call on drop_last() (R2), and the
    third only needs the pushed stack's drop_last() to be the old stack (R4). The OR and subset
    facts come from one helper on plain u64 words proved by bit_vector (R1), as in W1. The
    fourth has no induction of its own: it reuses add_rule_never_revokes on the last layer.
H2. Helper: proof fn or_keeps_subset(a: u64, b: u64, c: u64) with three ensures (a & !a == 0, and
    two implications from a & !b == 0). granted_beneath: base case helper at 0; else recursive
    call, R3's subrange =~= when the last rule's path is a prefix of q, helper call.
    add_rule_never_revokes: split on i == rules.len() (W2's split), R4's =~= in each branch.
    add_rule_keeps_access: R4's =~= at both pushed stacks, add_rule_never_revokes at l.rules, then
    a second helper, proof fn subset_trans(a: u64, b: u64, c: u64), at a = req & l.handled.
H3. ensures a & !a == 0,  a & !b == 0 ==> a & !(b | c) == 0,  a & !b == 0 ==> (a | c) & !(b | c) == 0,
    granted_beneath, step 3:
        if is_prefix(r.path, q) {
            assert(p.subrange(0, r.path.len() as int) =~= q.subrange(0, r.path.len() as int)); }
    add_rule_never_revokes:  assert(rules.insert(i, r).drop_last() =~= rules);   (i == len)
                             assert(rules.insert(i, r).drop_last() =~= rules.drop_last().insert(i, r));
    stack_never_grants:      assert(layers.push(l).drop_last() =~= layers);
    add_rule_keeps_access:   assert(layers.push(add_rule(l, i, r)).drop_last() =~= layers);  (and for l)
        subset_trans ensures a & !b == 0 && b & !c == 0 ==> a & !c == 0
*/
