/* Guide for H038 (Bignum schoolbook multiplication).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/05_number_theory_and_arithmetic/H038_bignum_multiply/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny H038` runs every experiment and
    prints what it says.
  - `tools/check-file` accepts only files inside a problem folder. To verify a scratch copy
    anywhere else with the checker's learner flags:
    `.toolchain/dafny/dafny verify --resource-limit 10000000 --cores 2 <path>`.
  - "Verification out of resource (L)" names a method or lemma, not a line. To find the clause,
    run the scratch-copy command above with `--isolate-assertions` added: every assertion,
    invariant and ensures clause is then checked on its own and the error gets a line. The
    flag can also report a clause that verifies without it, so use it only to locate an error
    the plain run already gives.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no digits, no base, no powers).
Assumed: Dafny basics (methods, lemmas, `for` loops with invariants, sequences and slices, lemma
calls, `{:induction false}` with a recursive call) and division_is_unique (one nonlinear fact per
lemma on bare variables, called at the terms you need).
*/
module H038Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // Total(s): the sum of the entries of s. Like the exercise's Value it peels off the FIRST
  // entry: Total(s) is defined from s[0] and Total(s[1..]). It is ghost: specs, invariants and
  // asserts may use it, code may not.
  ghost function Total(s: seq<int>): int { if |s| == 0 then 0 else s[0] + Total(s[1..]) }

  // TotalPrefix: the sum of the first i + 1 entries is the sum of the first i plus entry i.
  // Total peels from the front, so this fact about the back needs an induction; it is proved
  // here, the way the exercise's GIVEN ValuePrefix is proved for Value.
  lemma {:induction false} TotalPrefix(s: seq<int>, i: nat)
    requires i < |s|
    ensures Total(s[..i + 1]) == Total(s[..i]) + s[i]
  {
    if i > 0 {
      assert s[..i + 1][1..] == s[1..][..i];
      assert s[..i][1..] == s[1..][..i - 1];
      TotalPrefix(s[1..], i - 1);
    }
  }

  // ==== Part R ===============================================================================

  // R1 · induction on the position of an update: a recursive call on the tail,
  // `R1_replace(s[1..], k - 1, v);`, changes the CONTEXT: the lemma's ensures for the tail becomes known. Replacing entry k of s (k > 0) is
  // replacing entry k - 1 of s[1..], and the verifier sees that by itself (the probe): both
  // sequences agree element by element without a step. What it does not have is the fact
  // about the tail's Total; with {:induction false} only the recursive call supplies it.
  lemma {:induction false} R1_replace(s: seq<int>, k: nat, v: int)
    requires k < |s|
    ensures Total(s[k := v]) == Total(s) - s[k] + v
  {
    if k > 0 {
      // ? assert s[k := v][1..] == s[1..][k - 1 := v];
      R1_replace(s[1..], k - 1, v);   // ◀ R1
    }
  }

  // R2 · `assert seq(n, f)[1..] == seq(n - 1, f);` changes the CONTEXT. A sequence built by
  // `seq(n, i => e)` is known entry by entry, but its tail is not known to be the shorter
  // built sequence: they are different terms until the assert makes the verifier compare them
  // element by element (extensionality). Only then does the recursive call's ensures, about
  // seq(n - 1, f), say anything about Total(seq(n, f)[1..]). Unlike R1, here the step is needed.
  lemma {:induction false} R2_const(n: nat)
    ensures Total(seq(n, _ => 3)) == 3 * n
  {
    if n > 0 {
      assert seq(n, _ => 3)[1..] == seq(n - 1, _ => 3);   // ◀ R2
      R2_const(n - 1);                                     // ◀ R2
    }
  }

  // R3 · a prefix lemma at a sequence you build, `TotalPrefix(s + [d], |s|);`, changes the
  // CONTEXT: the lemma's ensures about (s + [d])[..|s| + 1] and (s + [d])[..|s|] becomes known.
  // The verifier sees by itself that the shorter slice is s (the probe), but not that the
  // longer one is s + [d] itself; the extensionality assert closes that. So a lemma about
  // prefixes also gives "append one entry", with no separate induction.
  lemma R3_append(s: seq<int>, d: int)
    ensures Total(s + [d]) == Total(s) + d
  {
    TotalPrefix(s + [d], |s|);                  // ◀ R3
    // ? assert (s + [d])[..|s|] == s;
    assert (s + [d])[..|s| + 1] == s + [d];     // ◀ R3
  }

  // R4 · a nested loop changes the GOAL LIST: the inner loop has its own invariants, and they
  // replace everything the verifier knew about the variables the inner loop writes. So the
  // inner loop restates the facts about them that the outer loop needs (here |s| == m: without
  // it, s[j] is out of range), and its invariant must become the outer invariant at i + 1 when
  // j reaches m. Facts about variables the inner loop does not write survive by themselves.
  method R4_nested(n: nat, m: nat) returns (s: seq<int>, c: int)
    ensures |s| == m && c == n * m
  {
    s, c := seq(m, _ => 0), 0;
    for i := 0 to n
      invariant |s| == m
      invariant c == i * m
    {
      for j := 0 to m
        invariant |s| == m             // ◀ R4
        invariant c == i * m + j       // ◀ R4
      {
        s := s[j := s[j] + 1];
        c := c + 1;
      }
    }
  }

  // R5 · a regrouping lemma on bare variables, called at the big terms, changes the CONTEXT:
  // the identity holds at those terms. Some identities about products of Total(...) terms the
  // verifier proves by itself (the probe: multiplying out two sums); reordering a product of
  // four of them it does not, and runs out of resource. The same identity on bare variables
  // verifies with an empty body. One call, with the terms as arguments, then supplies it.
  lemma SwapMiddle(x: int, y: int, z: int, w: int)
    ensures (x * y) * (z * w) == (x * z) * (y * w)
  {
  }

  lemma R5_regroup(s: seq<int>, u: seq<int>, v: seq<int>, w: seq<int>)
    ensures (Total(s) * Total(u)) * (Total(v) * Total(w)) == (Total(s) * Total(v)) * (Total(u) * Total(w))
  {
    // ? assert (Total(s) + Total(u)) * (Total(v) + Total(w)) == Total(s) * Total(v) + Total(s) * Total(w) + Total(u) * Total(v) + Total(u) * Total(w);
    SwapMiddle(Total(s), Total(u), Total(v), Total(w));   // ◀ R5
  }

  // ==== Part W ===============================================================================

  // W1 · R3 + TotalPrefix in a loop: build r by appending one entry per pass, with the
  // invariant "Total(r) is twice the Total of the part of s already scanned".
  //   in the body: append (R3) for r, the prefix lemma for s, both before the assignment;
  //   after the loop: the scanned part s[..|s|] is s itself, an extensionality step.
  method W1_double(s: seq<int>) returns (r: seq<int>)
    ensures Total(r) == 2 * Total(s)
  {
    r := [];
    for i := 0 to |s|
      invariant Total(r) == 2 * Total(s[..i])
    {
      R3_append(r, 2 * s[i]);           // ◀ W1
      TotalPrefix(s, i);                // ◀ W1
      r := r + [2 * s[i]];
    }
    // ? assert Total(r) == 2 * Total(s[..|s|]);
    assert s[..|s|] == s;               // ◀ W1
  }
}
