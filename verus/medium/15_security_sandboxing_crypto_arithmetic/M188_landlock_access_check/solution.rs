// M188 | Landlock rule check | 15-20 min | Vec of structs, Vec<Vec<u8>> deep_view entries, component-wise prefix check, return false at a counterexample, OR fold on take, by (bit_vector) identity, bitmask subset test, sandboxing
// GOAL
//   Landlock (a Linux security module, ABI v1) lets a process sandbox itself. A ruleset handles a
//   set of filesystem rights; each LANDLOCK_RULE_PATH_BENEATH rule grants some rights on a
//   directory and everything beneath it. A set of rights is a u64 bit mask (the 13 ABI v1 rights
//   are named in the spec); `&`, `|`, `!` are bitwise and, or, not, and x is a subset of y when
//   x & !y == 0. A path p is a Vec of components, each a Vec<u8>, and p.deep_view() is its spec
//   value, a Seq<Seq<u8>>. is_prefix(q, p): q is p's first q.len() components, compared component
//   by component, so /home/al is not a prefix of /home/alice. grant_of(r, p) is r.access when r's
//   path is a prefix of p, else 0; granted(rs, p) is the OR of grant_of over every rule of rs.
//   Write is_beneath(dir, p) = is_prefix of the deep views, and landlock_allowed(handled, rules,
//   p, req), true exactly when every requested right that the ruleset handles is granted:
//   req & handled & !granted == 0. A right outside handled is always allowed, as in Landlock.
//   p and every rule path are absolute and already resolved: canonical(s) says every component
//   is normal (nonempty, not "." or "..", no b'/' or 0 byte), as in M186. Real Landlock checks
//   resolved inodes; without this a rule on /home/alice would grant /home/alice/../bob.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1, W2, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · is_beneath
  1. If dir has more components than p, return false: it cannot be a prefix. This also keeps
     every p[k] below in bounds.
  2. One loop: for k in 0..dir.len(). Invariants:
       dir.len() <= p.len()         known after step 1, but a loop forgets it              R2
       the first k components agree: forall|j: int| 0 <= j < k ==> … (deep views)          R3
         (is_prefix's forall, with the bound dir.len() replaced by k)
  3. In the body: tell the verifier that dir's deep view at k is dir[k]'s view (R1). Then
     compare dir[k] with p[k] by exec `!=`; on a mismatch return false: k is the
     counterexample to is_prefix.                                                        R1, R3
  4. After the loop return true: the invariant at k = dir.len() is is_prefix.
  Checkpoints. Without the R1 step: "postcondition not satisfied" on the ensures, at the
  `return false`. Without the restated length: "precondition not satisfied" on p[k], and
  "invariant not satisfied at end of loop body" on the agreement invariant. Without the
  agreement invariant: "postcondition not satisfied" on the ensures, at the final `true`.
*/
// BEGIN SPEC
// Landlock ABI v1 filesystem rights, one bit each of a u64 access mask:
//   EXECUTE 1 << 0, WRITE_FILE 1 << 1, READ_FILE 1 << 2, READ_DIR 1 << 3, REMOVE_DIR 1 << 4,
//   REMOVE_FILE 1 << 5, MAKE_CHAR 1 << 6, MAKE_DIR 1 << 7, MAKE_REG 1 << 8, MAKE_SOCK 1 << 9,
//   MAKE_FIFO 1 << 10, MAKE_BLOCK 1 << 11, MAKE_SYM 1 << 12. Bits 13 to 63 are unused.
// A LANDLOCK_RULE_PATH_BENEATH rule: `access` is granted on `path` and everything beneath it.
struct Rule {
    path: Vec<Vec<u8>>,
    access: u64,
}

// A path is absolute and already resolved: canonical, every component a normal name.
spec fn is_dot(c: Seq<u8>) -> bool {
    c == seq![b'.']
}

spec fn is_dotdot(c: Seq<u8>) -> bool {
    c == seq![b'.', b'.']
}

spec fn is_normal(c: Seq<u8>) -> bool {
    c.len() > 0 && !is_dot(c) && !is_dotdot(c) && !c.contains(b'/') && !c.contains(0u8)
}

spec fn canonical(s: Seq<Seq<u8>>) -> bool {
    forall|k: int| #![trigger s[k]] 0 <= k < s.len() ==> is_normal(s[k])
}

spec fn is_prefix(q: Seq<Seq<u8>>, p: Seq<Seq<u8>>) -> bool {
    q.len() <= p.len() && forall|k: int| #![trigger q[k]] 0 <= k < q.len() ==> q[k] == p[k]
}

spec fn grant_of(r: Rule, p: Seq<Seq<u8>>) -> u64 {
    if is_prefix(r.path.deep_view(), p) { r.access } else { 0 }
}

spec fn granted(rs: Seq<Rule>, p: Seq<Seq<u8>>) -> u64
    decreases rs.len(),
{
    if rs.len() == 0 { 0 } else { granted(rs.drop_last(), p) | grant_of(rs.last(), p) }
}

fn is_beneath(dir: &Vec<Vec<u8>>, p: &Vec<Vec<u8>>) -> (b: bool)
    ensures
        b == is_prefix(dir.deep_view(), p.deep_view()),
// END SPEC
{
    if dir.len() > p.len() {
        return false;
    }
    for k in 0..dir.len()
        invariant
            dir.len() <= p.len(),
            forall|j: int| 0 <= j < k ==> dir.deep_view()[j] == p.deep_view()[j],
    {
        assert(dir.deep_view()[k as int] == dir[k as int]@);
        if dir[k] != p[k] {
            return false;  // k is the counterexample to is_prefix
        }
    }
    true
}

/* SKELETON · landlock_allowed
  1. A mask acc: u64 (start 0) and one loop: for i in 0..rules.len(). Invariant: acc is
     granted over the first i rules, rules@.take(i as int).                                R4
  2. In the body: let rule = &rules[i] (R7). The take(i + 1) prefix without its last rule is
     the take(i) prefix (R4). If is_beneath(&rule.path, p), OR rule.access into acc.
     Otherwise acc stays, but the fold added `| 0`: the verifier does not know that this
     leaves acc unchanged until a bit_vector assert says so (R5).                      R4, R5, R7
  3. After the loop the first rules.len() rules are all of rules@ (R6). Return the subset
     test on acc, written exactly as the ensures writes it with granted.                     R6
  Checkpoints. Without the R4 step, or without the R5 step: "invariant not satisfied at end
  of loop body" on the acc invariant. Without the R6 step: "postcondition not satisfied" on
  the ensures.
*/
// BEGIN SPEC
fn landlock_allowed(handled: u64, rules: &Vec<Rule>, p: &Vec<Vec<u8>>, req: u64) -> (r: bool)
    requires
        canonical(p.deep_view()),
        forall|i: int| #![trigger rules@[i]] 0 <= i < rules.len() ==> canonical(rules@[i].path.deep_view()),
    ensures
        r == ((req & handled & !granted(rules@, p.deep_view())) == 0),
// END SPEC
{
    let mut acc: u64 = 0;
    for i in 0..rules.len()
        invariant
            acc == granted(rules@.take(i as int), p.deep_view()),
    {
        let rule = &rules[i];
        assert(rules@.take(i + 1).drop_last() =~= rules@.take(i as int));
        if is_beneath(&rule.path, p) {
            acc = acc | rule.access;
        } else {
            // WHY: the fold ORs in grant_of == 0 here; the default solver does not know `| 0`.
            assert(acc | 0u64 == acc) by (bit_vector);
        }
    }
    assert(rules@.take(rules.len() as int) =~= rules@);
    (req & handled & !acc) == 0
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two loops in two functions. is_beneath is W1's scan (stop at the first component that
    differs) turned into a yes/no answer, with an early length test first (R2). landlock_allowed
    is W2's fold with `|` in place of `&` and 0 in place of all-ones.
H2. is_beneath: invariants dir.len() <= p.len() (R2) and "the first k deep-view components of
    dir and p are equal" (R3); in the body R1's entry fact for dir before the comparison.
    landlock_allowed: invariant acc == granted of rules@.take(i); in the body R4's drop_last fact,
    and in the no-match branch R5's bit_vector assert for `| 0`; after the loop R6.
H3. is_beneath:  if dir.len() > p.len() { return false; }
        invariant dir.len() <= p.len(),
            forall|j: int| 0 <= j < k ==> dir.deep_view()[j] == p.deep_view()[j],
        body: assert(dir.deep_view()[k as int] == dir[k as int]@);  if dir[k] != p[k] { return false; }
    landlock_allowed:  invariant acc == granted(rules@.take(i as int), p.deep_view()),
        body: assert(rules@.take(i + 1).drop_last() =~= rules@.take(i as int));
              if is_beneath(&rule.path, p) { acc = acc | rule.access; }
              else { assert(acc | 0u64 == acc) by (bit_vector); }
        after: assert(rules@.take(rules.len() as int) =~= rules@);  (req & handled & !acc) == 0
*/
