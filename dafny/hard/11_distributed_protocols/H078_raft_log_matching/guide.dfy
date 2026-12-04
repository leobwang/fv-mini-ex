/* Guide for H078 (Raft-lite log matching).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/hard/11_distributed_protocols/H078_raft_log_matching/guide.dfy` verifies the file as
    it stands; `tools/guide_sync.py -v dafny H078` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no nodes, terms, leaders or
messages: a hash chain and a copy of it).
Assumed: Dafny basics (lemmas, `requires`/`ensures`, datatypes and datatype update `d.(f := v)`,
sequences and slices, maps), and from this topic: a protocol as Init, named steps and Next
(M127), splitting Next with `if exists … { var … :| … }` (M127's R3), and the induction along a
behavior (E108's InvAt).
*/
module H078Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A hash chain: every value in a chain names the part of the chain before it. Before(l, h) says
  // each value l[i] is a key of the history map h, and h maps it to l[..i], exactly what came
  // before it.
  ghost predicate Before(l: seq<int>, h: map<int, seq<int>>)
  {
    forall i :: 0 <= i < |l| ==> l[i] in h && h[l[i]] == l[..i]
  }

  // A machine with a main chain, a copy of (part of) it, and the history map. Add(x) appends a new
  // value x to the main chain and records what came before it. Sync(p, q) is a consistency check
  // and a repair: if the copy's first p values end with the same value as main's first p (or
  // p == 0), the copy keeps those p values and takes main's values p to q - 1 after them.
  datatype Chain = Chain(main: seq<int>, copy: seq<int>, hist: map<int, seq<int>>)

  ghost predicate ChainInv(c: Chain)
  {
    && Before(c.main, c.hist)
    && Before(c.copy, c.hist)
  }

  ghost predicate Add(c: Chain, c': Chain, x: int)
  {
    && x !in c.hist
    && c' == c.(main := c.main + [x], hist := c.hist[x := c.main])
  }

  ghost predicate Sync(c: Chain, c': Chain, p: nat, q: nat)
  {
    && p <= |c.copy| && p <= q <= |c.main|
    && (p == 0 || c.copy[p - 1] == c.main[p - 1])
    && c' == c.(copy := c.copy[..p] + c.main[p..q])
  }

  ghost predicate ChainNext(c: Chain, c': Chain)
  {
    || (exists x: int :: Add(c, c', x))
    || (exists p: nat, q: nat :: Sync(c, c', p, q))
  }

  // ==== Part R ===============================================================================

  // R1 · `assert t == L[..q];` changes the CONTEXT. A sequence built from pieces (a kept prefix of
  // one sequence plus a slice of another) is a new term to the verifier, and what it knows about
  // L (here Before(L, h), a forall over L's indices) does not reach the ensures about it.
  // Asserting that the built sequence IS a prefix of L makes the verifier compare them element by
  // element, and afterwards facts about L's prefixes apply to it. The probes: the first piece is
  // known, and so is the fact for L[..q]; the link between the two is the step.
  lemma R1_name_slice(a: seq<int>, L: seq<int>, p: nat, q: nat, h: map<int, seq<int>>)
    requires p <= |a| && p <= q <= |L|
    requires a[..p] == L[..p] && Before(L, h)
    ensures Before(a[..p] + L[p..q], h)
  {
    // ? assert (a[..p] + L[p..q])[..p] == L[..p];
    // ? assert Before(L[..q], h);
    assert a[..p] + L[p..q] == L[..q];   // ◀ R1
  }

  // R2 · an equation between two sequence terms changes the CONTEXT: a fact stated about one term
  // applies to the other only after the equation is known. The verifier proves a sequence
  // equation by itself when it is the goal (equal lengths, equal elements), but it does not
  // rewrite a sequence it finds inside `in`, or as the argument of a function, by an equation it
  // has not been asked about. The first probe is a prefix fact about appending at the end: known
  // with no step.
  lemma R2_rewrite(L: seq<int>, x: int, q: nat, i: nat, seen: set<seq<int>>)
    requires i <= q <= |L|
    requires L[..i] in seen
    ensures L[..q][..i] in seen
  {
    // ? assert (L + [x])[..i] == L[..i];
    // ? assert L[..q][..i] in seen;
    assert L[..q][..i] == L[..i];   // ◀ R2
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: Sync keeps ChainInv. Main does not change. The copy's new value is its kept
  // prefix plus a slice of main. The consistency check (the copy's value at p - 1 is main's) and
  // Before on both chains make the kept prefix main's own prefix: the verifier proves that when
  // asked (the probe), but it does not ask itself, so without a line it never links the new copy
  // to main. One sequence equation, asserted, is that link. The step says the whole new copy is
  // main's first q values (R1), and Before(main) then gives Before(new copy). Asserting only the
  // probe's kept-prefix equation instead also works: then the verifier joins the pieces itself.
  lemma W1_sync_keeps(c: Chain, c': Chain, p: nat, q: nat)
    requires ChainInv(c) && Sync(c, c', p, q)
    ensures ChainInv(c')
  {
    // ? assert c.copy[..p] == c.main[..p];
    assert c'.copy == c.main[..q];   // ◀ W1
  }

  // W2 · one lemma per step, called from M127's split of Next: in each branch, name the step's
  // parameters with `:|` and call that step's lemma, which adds its `ensures` there. Add needs no
  // lemma (the probe: the verifier proves it inline). Sync's proof needs W1's line, which lives in
  // W1's lemma, so the Sync branch needs the call.
  lemma W2_chain_step(c: Chain, c': Chain)
    requires ChainInv(c) && ChainNext(c, c')
    ensures ChainInv(c')
  {
    if exists x: int :: Add(c, c', x) {
      // ? assert ChainInv(c');
    } else {
      var p: nat, q: nat :| Sync(c, c', p, q);
      W1_sync_keeps(c, c', p, q);   // ◀ W2
    }
  }

  // W3 · Before on both chains gives a matching property for free: when main and the copy have
  // the same value at index i, they agree up to i. Before at i, for both chains, maps that one
  // value to both prefixes before it. No step: the probe asks it directly.
  lemma W3_chains_match(c: Chain, i: nat)
    requires ChainInv(c) && i < |c.main| && i < |c.copy| && c.main[i] == c.copy[i]
  {
    // ? assert c.main[..i + 1] == c.copy[..i + 1];
  }
}
