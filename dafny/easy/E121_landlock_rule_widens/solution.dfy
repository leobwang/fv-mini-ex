// E121 | Adding a rule never removes access | 2-3 min | set comprehension, forall statement, :|, seq append index, seq prefix, sandbox [R52]
// GOAL
//   Landlock (Linux sandboxing), ABI v1, 4 of its 13 filesystem rights, path-beneath rules only.
//   A path is a resolved absolute path as its components (["usr", "bin"] is /usr/bin, [] is /).
//   Rule(parent, access) grants the rights in access on parent and on everything beneath it;
//   p <= q on sequences says p is a prefix of q. Granted(rules, path) is the set of rights some
//   rule grants on path. Prove AddRuleWidens: inside one ruleset rules form an allow-list, so a
//   new rule never takes a right away. (Only stacking another ruleset can restrict.)
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The lemma below has a SKELETON: the order in which those entries are used.

/* SKELETON · AddRuleWidens
  1. Prove the inclusion member by member: a forall statement over every right x in
     Granted(rules, path), whose ensures is that x is in Granted(rules + [r], path).          R4
  2. Inside it, x is granted by some rule of the old list. Name that rule's index i with :|,
     its predicate being the comprehension's range with x put in.                             R1, R3
  3. The same i is a witness for the new list once the verifier knows that index i of
     rules + [r] is still rules[i]: one assert.                                               R2
  Steps 1–3 on a list that grows at the front instead of the back are W1.
  Checkpoints. Empty body: one error, "a postcondition could not be proved on this return
  path", on the ensures. Without the step 3 assert: one error, "possible violation of
  postcondition of forall statement", on the forall's ensures. A :| predicate that leaves out
  the prefix test: the same error.
*/

// BEGIN SPEC
datatype Right = Execute | WriteFile | ReadFile | ReadDir

// a LANDLOCK_RULE_PATH_BENEATH rule: the rights `access` on `parent` and everything beneath it
datatype Rule = Rule(parent: seq<string>, access: set<Right>)

function Granted(rules: seq<Rule>, path: seq<string>): set<Right>
{
  set x, i | 0 <= i < |rules| && rules[i].parent <= path && x in rules[i].access :: x
}

lemma AddRuleWidens(rules: seq<Rule>, r: Rule, path: seq<string>)
  ensures Granted(rules, path) <= Granted(rules + [r], path)
// END SPEC
{
  forall x | x in Granted(rules, path) ensures x in Granted(rules + [r], path) {
    var i :| 0 <= i < |rules| && rules[i].parent <= path && x in rules[i].access;
    // WHY: x in Granted(rules + [r], path) needs a witness index; the verifier tries only
    // terms already in the proof, and (rules + [r])[i] is not one until this line.
    assert (rules + [r])[i] == rules[i];
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. x in Granted(rules, path) means some index i of rules qualifies (R1). Appending r keeps
    every old rule at its old index, but the verifier must be told that (R2).
H2. W1's shape: a forall statement over the members of Granted(rules, path) (R4), :| for the
    index (R3), one assert about (rules + [r])[i] (R2). Appending does not shift indices, so
    there is no + 1 as in W1.
H3. Inside the forall:
      var i :| 0 <= i < |rules| && rules[i].parent <= path && x in rules[i].access;
      assert (rules + [r])[i] == rules[i];
*/
