// M196 | One BPE merge pass | 15-20 min | recursive spec on subranges, remaining-work loop invariant, map_values + flatten, induction following the spec [R32]
// GOAL
//   Byte-pair encoding (BPE, as in GPT-style tokenizers) turns text into token ids. The vocab maps
//   each id t < vocab.len() to its bytes vocab[t], and decode(vocab, ids) concatenates the bytes
//   of every id in order. A merge rule (a, b) -> m adds the id m with vocab[m] == vocab[a] +
//   vocab[b]. One merge pass apply_merge(ids, a, b, m) scans ids left to right and replaces each
//   adjacent pair a, b by m, without overlaps: after a replacement the scan resumes after the b.
//   1. merge_pass computes apply_merge(ids@, a, b, m) in one loop.
//   2. merge_preserves_decode: a merge pass never changes the decoded bytes.
//   Model: one merge rule and one pass, one thread. A rule's rank is its position in the learned
//   merge list; an encoder (GPT-2's encoder.py, Sennrich's subword-nmt) repeatedly picks the
//   lowest-rank rule whose pair occurs in ids and runs exactly this pass for it.
//
// GUIDE
//   Entries R1–R5 and worked combinations W1, W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function and the lemma below each have a SKELETON: the order in which those entries are
//   used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
spec fn apply_merge(ids: Seq<u32>, a: u32, b: u32, m: u32) -> Seq<u32>
    decreases ids.len(),
{
    if ids.len() >= 2 && ids[0] == a && ids[1] == b {
        seq![m] + apply_merge(ids.subrange(2, ids.len() as int), a, b, m)
    } else if ids.len() >= 1 {
        seq![ids[0]] + apply_merge(ids.subrange(1, ids.len() as int), a, b, m)
    } else {
        Seq::empty()
    }
}

spec fn decode(vocab: Seq<Seq<u8>>, ids: Seq<u32>) -> Seq<u8> {
    ids.map_values(|t: u32| vocab[t as int]).flatten()
}
// END SPEC

/* SKELETON · merge_pass
  1. Before the loop: n = ids.len(), an empty result Vec r, a position i = 0. Then one `=~=`
     assert that ids@.subrange(0, n) is ids@, so the loop invariant holds at i = 0.        R3, W1
  2. A `while i < n` loop with `decreases n - i` (i moves by 1 or 2, so not a `for`).
     Invariants:
       i <= n                     after the loop, together with !(i < n), this gives i == n   R1
       n == ids.len()             loop isolation: without it ids[i] is not known in range     R1
       the remaining-work invariant: what r holds, followed by the merge pass of the
       unscanned suffix ids@.subrange(i, n), is the merge pass of all of ids. Work out its
       formula from W1's.                                                                    W1
  3. Body: test for the pair with the bounds test first,
       i + 1 < n && ids[i] == a && ids[i + 1] == b                                           R1
     then push m and step by 2, or push ids[i] and step by 1. Each branch needs one `=~=`
     assert that unfolds apply_merge at the suffix by the step it takes: the suffix with its
     first k entries dropped is ids@.subrange(i + k, n) (k = 2 in the pair branch).    R2, W1
  4. After the loop the suffix is empty and the invariant is the postcondition: nothing to add.
  Checkpoints. Without the step-1 assert: "invariant not satisfied before loop" on the
  remaining-work invariant. Without either step-3 assert: "invariant not satisfied at end of
  loop body" on the same invariant. Without i <= n: "postcondition not satisfied". Without
  n == ids.len(): "precondition not satisfied" on ids[i] and on ids[i + 1] in the pair test.
*/
// BEGIN SPEC
fn merge_pass(ids: &Vec<u32>, a: u32, b: u32, m: u32) -> (r: Vec<u32>)
    ensures
        r@ == apply_merge(ids@, a, b, m),
// END SPEC
{
    let n = ids.len();
    let mut r: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    assert(ids@.subrange(0, n as int) =~= ids@);
    while i < n
        invariant
            i <= n,
            n == ids.len(),
            r@ + apply_merge(ids@.subrange(i as int, n as int), a, b, m) == apply_merge(ids@, a, b, m),
        decreases n - i,
    {
        // WHY: the bounds test goes first; `&&` checks ids[i + 1] only when i + 1 < n.
        if i + 1 < n && ids[i] == a && ids[i + 1] == b {
            // WHY: apply_merge unfolds on the suffix only once its 2-entry tail is named.
            assert(ids@.subrange(i as int, n as int).subrange(2, n - i) =~= ids@.subrange(i + 2, n as int));
            r.push(m);
            i = i + 2;
        } else {
            assert(ids@.subrange(i as int, n as int).subrange(1, n - i) =~= ids@.subrange(i + 1, n as int));
            r.push(ids[i]);
            i = i + 1;
        }
    }
    r
}

// flatten peels off the first inner Seq, so decoding seq![x] + s starts with vocab[x].
proof fn decode_cons(vocab: Seq<Seq<u8>>, x: u32, s: Seq<u32>)
    ensures
        decode(vocab, seq![x] + s) == vocab[x as int] + decode(vocab, s),
{
    // WHY: map_values of a concatenation is not unfolded by itself; =~= compares entry by entry.
    assert((seq![x] + s).map_values(|t: u32| vocab[t as int]).drop_first() =~= s.map_values(|t: u32| vocab[t as int]));
}

/* SKELETON · merge_preserves_decode
  1. Above the lemma, write a helper (it is yours, outside the spec):
       proof fn decode_cons(vocab: Seq<Seq<u8>>, x: u32, s: Seq<u32>)
           ensures decode(vocab, seq![x] + s) == vocab[x as int] + decode(vocab, s),
     flatten peels off the FIRST inner Seq, so one `=~=` assert on the mapped Seq with its
     first entry dropped proves it.                                                          R4
  2. Follow apply_merge's three cases with the same `if` / `else if` / (empty) split.    R5, W2
       pair case     rest = ids.subrange(2, ids.len()). Call the lemma on rest (the
                     induction hypothesis). The output is seq![m] + (pass on rest): one
                     decode_cons call. For the input, assert with `=~=` that ids is a, then
                     b, then rest, nested so that each decode_cons call peels one entry (a
                     flat seq![a, b] + rest does not match), then one call per front entry.
                     vocab[m] == vocab[a] + vocab[b] and the regrouping of `+` are automatic.
       single case   the same with rest = ids.subrange(1, ids.len()): one call on rest, one
                     decode_cons for the output, ids == seq![ids[0]] + rest, one decode_cons.
       empty         both sides are empty: nothing.
  Checkpoints. Without the recursive call, any decode_cons call, or either `=~=` rewrite of
  ids: "postcondition not satisfied" on the ensures. Without the helper's `=~=` assert: the
  helper's own "postcondition not satisfied".
*/
// BEGIN SPEC
proof fn merge_preserves_decode(vocab: Seq<Seq<u8>>, ids: Seq<u32>, a: u32, b: u32, m: u32)
    requires
        a < vocab.len(),
        b < vocab.len(),
        m < vocab.len(),
        forall|i: int| 0 <= i < ids.len() ==> ids[i] < vocab.len(),
        vocab[m as int] == vocab[a as int] + vocab[b as int],
    ensures
        decode(vocab, apply_merge(ids, a, b, m)) == decode(vocab, ids),
    decreases ids.len(),
// END SPEC
{
    if ids.len() >= 2 && ids[0] == a && ids[1] == b {
        let rest = ids.subrange(2, ids.len() as int);
        merge_preserves_decode(vocab, rest, a, b, m);
        decode_cons(vocab, m, apply_merge(rest, a, b, m));
        // WHY: decode_cons speaks about seq![x] + s, so ids must first be written in that shape.
        assert(ids =~= seq![a] + (seq![b] + rest));
        decode_cons(vocab, a, seq![b] + rest);
        decode_cons(vocab, b, rest);
    } else if ids.len() >= 1 {
        let rest = ids.subrange(1, ids.len() as int);
        merge_preserves_decode(vocab, rest, a, b, m);
        decode_cons(vocab, ids[0], apply_merge(rest, a, b, m));
        assert(ids =~= seq![ids[0]] + rest);
        decode_cons(vocab, ids[0], rest);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Both parts follow apply_merge's recursion, which peels entries off the FRONT. merge_pass is
    W1 with a second branch that steps by 2; merge_preserves_decode is W2 with decode_cons (R4)
    in place of the guide's twice_cons, and a second case that peels two entries.
H2. merge_pass: a `while` loop over i with i <= n and n == ids.len() (R1), and the invariant
    "r, then the pass over what is left, is the pass over everything" (W1). Before the loop
    assert ids@.subrange(0, n) =~= ids@ (R3); in each branch unfold the suffix by 1 or 2 (R2).
    merge_preserves_decode: induction on ids.len() (R5), the recursive call on rest, and
    decode_cons on both sides (R4) once ids is written as front entries + rest with `=~=`.
H3. merge_pass:
      invariant i <= n, n == ids.len(),
          r@ + apply_merge(ids@.subrange(i as int, n as int), a, b, m) == apply_merge(ids@, a, b, m),
      pair branch:   assert(ids@.subrange(i as int, n as int).subrange(2, n - i) =~= ids@.subrange(i + 2, n as int));
      single branch: assert(ids@.subrange(i as int, n as int).subrange(1, n - i) =~= ids@.subrange(i + 1, n as int));
    decode_cons body:
      assert((seq![x] + s).map_values(|t: u32| vocab[t as int]).drop_first() =~= s.map_values(|t: u32| vocab[t as int]));
    merge_preserves_decode, pair case:
      merge_preserves_decode(vocab, rest, a, b, m);
      decode_cons(vocab, m, apply_merge(rest, a, b, m));
      assert(ids =~= seq![a] + (seq![b] + rest));
      decode_cons(vocab, a, seq![b] + rest);
      decode_cons(vocab, b, rest);
*/
