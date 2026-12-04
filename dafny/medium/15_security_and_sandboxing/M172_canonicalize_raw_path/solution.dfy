// M172 | Canonicalize a raw path | 10-15 min | ghost spec functions, left-fold invariant, string tests, seq as a stack
// GOAL
//   A sandbox compares paths only after canonicalizing them. This is LEXICAL canonicalization,
//   sound only when no component is a symlink (if a is a link, a/../b need not be b; H104 adds
//   links). raw is a path already split on '/', so "a//b/./.." is ["a", "", "b", ".", ".."].
//   Parse reads each component as a Seg (Classify does one): "" and "." are Dot (stay), ".." is
//   Up (go to the parent; at the root it stays at the root, as POSIX "/.." is "/"), and any
//   other string n is Name(n). A directory is the list of names from the root ([] is the root).
//   Step(cur, s) does one Seg from directory cur, and Resolve(cur, p) does the Segs of p from
//   cur, front to back. Clean(c) says c is none of "", ".", "..". Write Canonicalize: in ONE
//   pass over raw, using r as a stack, return r == Resolve([], Parse(raw)); every component of r
//   is Clean (a canonical path holds nothing a resolver treats specially); and r is no longer
//   than raw. All five spec functions are ghost: specs, invariants and asserts may use them,
//   code may not, so the code tests the strings.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The method below has a SKELETON: the order in which those entries are used.

/* SKELETON · Canonicalize
  1. Start at the root, r := [], and one loop: for i := 0 to |raw|.                            R1
  2. Three invariants:
       finishing from here gives the answer: Resolve folds FRONT to back, so the invariant
       is "resolving the Segs not read yet, from r, gives the result". Take those Segs as a
       slice of the parsed sequence, Parse(raw)[i..]: Parse(raw[i..]) is the same sequence,
       but the loop then needs the R5 assert to unfold it.
         Resolve(r, <the Segs not read yet>) == Resolve([], Parse(raw))                         R1, R5
       every component on the stack is clean:   forall k :: 0 <= k < |r| ==> …                 R3
       the stack grew at most one per component read:   |r| <= …                               R4
  3. In the body, test raw[i] once per case of Classify: ".." pops (only when r is not empty),
     "" and "." do nothing, anything else is pushed.                                           R2
  4. After the loop nothing is left to read, so the first invariant is the first
     postcondition; nothing to write.                                                          R1
  Checkpoints. Steps 1-3 with the first invariant written as r == Resolve([], Parse(raw)[..i]):
  "this invariant could not be proved to be maintained by the loop" on it (Resolve of
  Parse(raw)[..i + 1] starts from the first component, so it has no link to r), and "a
  postcondition could not be proved on this return path" on the first postcondition. With
  Resolve(r, Parse(raw[i..])) in the first invariant and no R5 assert: "this invariant could not
  be proved to be maintained by the loop" on it. Without the R3 invariant: that
  postcondition error on the Clean postcondition; without the R4 invariant, on |r| <= |raw|.
  Testing only "." and "..", so that "" is pushed: "this invariant could not be proved to be
  maintained by the loop" on the R1 invariant and on the R3 invariant. Popping without the
  |r| > 0 test: "upper bound below lower bound or above length of sequence". Testing
  if Clean(c) in the code: rejected before verification, "assignment to non-ghost variable is
  not allowed in this context, because the statement is in a ghost context".
*/

// BEGIN SPEC
datatype Seg = Dot | Up | Name(n: string)

ghost function Step(cur: seq<string>, s: Seg): seq<string>
{
  match s
  case Dot => cur
  case Up => if |cur| == 0 then [] else cur[..|cur| - 1]
  case Name(n) => cur + [n]
}

ghost function Resolve(cur: seq<string>, p: seq<Seg>): seq<string>
  decreases |p|
{
  if |p| == 0 then cur else Resolve(Step(cur, p[0]), p[1..])
}

ghost function Classify(c: string): Seg
{
  if c == "" || c == "." then Dot else if c == ".." then Up else Name(c)
}

ghost function Parse(raw: seq<string>): seq<Seg>
{
  seq(|raw|, i requires 0 <= i < |raw| => Classify(raw[i]))
}

ghost predicate Clean(c: string)
{
  c != "" && c != "." && c != ".."
}

method Canonicalize(raw: seq<string>) returns (r: seq<string>)
  ensures r == Resolve([], Parse(raw))
  ensures forall k :: 0 <= k < |r| ==> Clean(r[k])
  ensures |r| <= |raw|
// END SPEC
{
  r := [];
  for i := 0 to |raw|
    invariant Resolve(r, Parse(raw)[i..]) == Resolve([], Parse(raw))
    invariant forall k :: 0 <= k < |r| ==> Clean(r[k])
    invariant |r| <= i
  {
    var c := raw[i];
    if c == ".." {
      if |r| > 0 { r := r[..|r| - 1]; }  // WHY: ".." at the root stays at the root
    } else if c != "" && c != "." {
      r := r + [c];
    }
  }
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Resolve does the FIRST Seg first, so "r is the result for Parse(raw)[..i]" cannot be kept
    by the loop. Say instead what is still to do: resolving the rest of the input from r (R1,
    W1). Slice Parse(raw), not raw, or add the R5 assert.
H2. Three invariants: the done + remaining equation (R1), every stacked component is Clean
    (R3), and |r| bounded by the loop counter (R4). In the body, one string test per case of
    Classify (R2): "..", then "" and ".", then everything else.
H3. invariant Resolve(r, Parse(raw)[i..]) == Resolve([], Parse(raw))
    invariant forall k :: 0 <= k < |r| ==> Clean(r[k])     invariant |r| <= i
    (pop with r := r[..|r| - 1], and only when |r| > 0: ".." at the root stays at the root)
*/
