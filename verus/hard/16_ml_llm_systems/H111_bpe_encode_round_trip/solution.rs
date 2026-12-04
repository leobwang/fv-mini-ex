// H111 | BPE encode round trip | 1-1.5 h | Vec<Vec<u8>> deep_view, clone + extend_from_slice, prefix well-formedness invariant, fold spec over a count, induction on the rank, map_values + flatten, range invariant
// GOAL
//   Byte-level BPE (byte-pair encoding, the GPT-2 / Llama 3 tokenizer family) turns bytes s into
//   ids. The ranked merge list merges (merges[r] == (a_r, b_r), rank r) defines the vocab
//   table vocab: ids 0..255 are the single bytes, vocab[c] == [c], and rule r adds the id
//   256 + r with vocab[256 + r] == vocab[a_r] + vocab[b_r]. wf_merges: at most 4096 rules, and
//   each rule's two parts already exist (a_r, b_r < 256 + r). wf_vocab(merges, vocab): vocab
//   is exactly that table. decode(vocab, ids) concatenates vocab[t] for the ids t in order.
//   apply_merge(ids, a, b, m) is one left-to-right pass that replaces each adjacent a, b by m
//   without overlaps. byte_ids(s) is s with each byte widened to an id. encode_k(merges, s, k)
//   starts from byte_ids(s) and applies rules 0..k-1 in rank order, one pass each;
//   encode_spec(merges, s) applies them all.
//   1. build_vocab builds the vocab table (a Vec<Vec<u8>>, seen through deep_view()).
//   2. encode computes encode_spec(merges, s) exactly.
//   3. round_trip: under wf_vocab, every encoded id is < vocab.len() and decoding gives s back.
//   merge_pass, decode_cons and merge_preserves_decode are given, verified (M196's solution).
//   Model: rules applied in rank order, one pass each. With this id scheme and no pair listed
//   twice, that gives the same ids as the min-rank loop of GPT-2's encoder (merge every
//   occurrence of the lowest-ranked adjacent pair, repeat); no pre-tokenization regex and no
//   special tokens; one thread.
//
// GUIDE
//   Entries R1–R6 and worked combination W1: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The three functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
// ---- ids, passes, the encoder ---------------------------------------------------------------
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

spec fn byte_ids(s: Seq<u8>) -> Seq<u32> {
    s.map_values(|c: u8| c as u32)
}

// The ids after the first k rules (ranks 0 .. k-1), one left-to-right pass each.
spec fn encode_k(merges: Seq<(u32, u32)>, s: Seq<u8>, k: nat) -> Seq<u32>
    decreases k,
{
    if k == 0 {
        byte_ids(s)
    } else {
        let r = k - 1;
        apply_merge(encode_k(merges, s, (k - 1) as nat), merges[r].0, merges[r].1, (256 + r) as u32)
    }
}

spec fn encode_spec(merges: Seq<(u32, u32)>, s: Seq<u8>) -> Seq<u32> {
    encode_k(merges, s, merges.len())
}

// ---- the vocab table --------------------------------------------------------------------------
spec fn wf_merges(merges: Seq<(u32, u32)>) -> bool {
    &&& merges.len() <= 4096
    &&& forall|r: int| #![trigger merges[r]] 0 <= r < merges.len()
            ==> merges[r].0 < 256 + r && merges[r].1 < 256 + r
}

spec fn wf_vocab(merges: Seq<(u32, u32)>, vocab: Seq<Seq<u8>>) -> bool {
    &&& wf_merges(merges)
    &&& vocab.len() == 256 + merges.len()
    &&& forall|c: int| #![trigger vocab[c]] 0 <= c < 256 ==> vocab[c] == seq![c as u8]
    &&& forall|r: int| #![trigger merges[r]] 0 <= r < merges.len()
            ==> vocab[256 + r] == vocab[merges[r].0 as int] + vocab[merges[r].1 as int]
}
// END SPEC

// ---- given, verified (the one-merge-pass medium M196): you only call these ------------------
// BEGIN SPEC
fn merge_pass(ids: &Vec<u32>, a: u32, b: u32, m: u32) -> (r: Vec<u32>)
    ensures
        r@ == apply_merge(ids@, a, b, m),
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
        if i + 1 < n && ids[i] == a && ids[i + 1] == b {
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

proof fn decode_cons(vocab: Seq<Seq<u8>>, x: u32, s: Seq<u32>)
    ensures
        decode(vocab, seq![x] + s) == vocab[x as int] + decode(vocab, s),
{
    assert((seq![x] + s).map_values(|t: u32| vocab[t as int]).drop_first() =~= s.map_values(|t: u32| vocab[t as int]));
}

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
{
    if ids.len() >= 2 && ids[0] == a && ids[1] == b {
        let rest = ids.subrange(2, ids.len() as int);
        merge_preserves_decode(vocab, rest, a, b, m);
        decode_cons(vocab, m, apply_merge(rest, a, b, m));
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
// END SPEC

/* SKELETON · build_vocab
  1. The 256 byte entries: vocab = Vec::new(), then `for c in 0..256usize` that pushes a new
     Vec<u8> holding the one byte c as u8. Invariants: vocab.len() == c, and every entry k < c
     of vocab.deep_view() is seq![k as u8]. Body: `let ghost before = vocab.deep_view();`, the
     inner =~= (the new Vec's deep_view() is [c]) before the push, the outer =~= after it.     R1
  2. The rules: `for r in 0..merges.len()`. Invariants:
       wf_merges(merges@)       restated from `requires` (loop isolation): it puts a and b
                                below vocab.len(), so vocab[a] and vocab[b] are in range      R3
       the role: what vocab holds so far is exactly the table of the rules seen so far, a
       prefix of merges. Work out the formula from R3's invariant and the ensures.            R3
     Body: let (a, b) = merges[r]; t = vocab[a] cloned and extended by vocab[b] (R2); then, with
     before = vocab.deep_view() taken first, the inner =~= (t's deep_view() is before[a] +
     before[b]), the push, and the outer =~=.                                              R1, R2
  3. After the loop: the prefix of merges@ of length merges.len() is merges@ (=~=).           R3
  Checkpoints. Without either inner =~=: "assertion failed" on the outer =~= after it.
  Without either outer =~=: "invariant not satisfied at end of loop body" on that loop's
  entries invariant (byte loop) or table invariant (rules loop). Without vocab.len() == c: "invariant not satisfied at end of loop body"
  on the entries invariant and "invariant not satisfied before loop" on the rules loop's
  table invariant. Without the restated wf_merges: "precondition not satisfied" on
  vocab[a as usize] and on vocab[b as usize]. Without the step-3 =~=: "postcondition not
  satisfied" on the ensures, with ✘ on the rules clause (`vocab.deep_view().index(256 + r) ==
  …`).
*/
// BEGIN SPEC
fn build_vocab(merges: &Vec<(u32, u32)>) -> (vocab: Vec<Vec<u8>>)
    requires
        wf_merges(merges@),
    ensures
        wf_vocab(merges@, vocab.deep_view()),
// END SPEC
{
    let mut vocab: Vec<Vec<u8>> = Vec::new();
    for c in 0..256usize
        invariant
            vocab.len() == c,
            forall|k: int| 0 <= k < c ==> vocab.deep_view()[k] == seq![k as u8],
    {
        let ghost before = vocab.deep_view();
        let mut t: Vec<u8> = Vec::new();
        t.push(c as u8);
        // WHY: an entry of deep_view() is the Vec's own deep_view(), built entry by entry; it is
        // t@ (here [c]) only after =~=.
        assert(t.deep_view() =~= seq![c as u8]);
        vocab.push(t);
        assert(vocab.deep_view() =~= before.push(seq![c as u8]));
    }
    for r in 0..merges.len()
        invariant
            wf_merges(merges@),
            // WHY: the table so far is the table of the rules seen so far (a prefix of merges).
            wf_vocab(merges@.subrange(0, r as int), vocab.deep_view()),
    {
        let ghost before = vocab.deep_view();
        let (a, b) = merges[r];
        let mut t = vocab[a as usize].clone();
        t.extend_from_slice(vocab[b as usize].as_slice());
        assert(t.deep_view() =~= before[a as int] + before[b as int]);
        vocab.push(t);
        assert(vocab.deep_view() =~= before.push(before[a as int] + before[b as int]));
    }
    // WHY: the invariant speaks about the prefix of length n; the ensures about merges@ itself.
    assert(merges@.subrange(0, merges.len() as int) =~= merges@);
    vocab
}

// MILESTONE (optional: change or delete)
// The starting ids: every byte of s widened to a u32.
fn to_byte_ids(s: &Vec<u8>) -> (ids: Vec<u32>)
    ensures
        ids@ == byte_ids(s@),
{
    let mut ids: Vec<u32> = Vec::new();
    for i in 0..s.len()
        invariant
            ids.len() == i,
            forall|k: int| 0 <= k < i ==> ids[k] == s[k] as u32,
    {
        ids.push(s[i] as u32);
    }
    ids
}

/* SKELETON · encode
  Milestone to_byte_ids first: `for i in 0..s.len()` pushing s[i] as u32, with the invariants
  ids.len() == i and "every id pushed so far is s[k] as u32". Its ensures compares two Seqs
  with `==`, which the verifier proves entry by entry by itself: no step after the loop.
  1. ids = to_byte_ids(s): the ids after 0 rules.
  2. `for r in 0..merges.len()`. Invariants:
       merges.len() <= 4096     restated (loop isolation), for the exec 256 + r              R4
       ids is the encoding after the first r rules (encode_k at r)                           R4
  3. Body: let (a, b) = merges[r]; ids = merge_pass(&ids, a, b, (256 + r) as u32). At r ==
     merges.len() the invariant is the ensures (encode_spec is encode_k at merges.len()).
  Checkpoints. Without the restated bound: "possible arithmetic underflow/overflow" on
  `256 + r`, with ✘ `256 + r < 4294967296` and ✘ `256 + r < 18446744073709551616` (usize at
  32 and 64 bits). Without the encode_k invariant: "postcondition not satisfied". In
  to_byte_ids, without ids.len() == i: "postcondition not satisfied" and "invariant not
  satisfied at end of loop body" on the entries invariant; without the entries invariant:
  "postcondition not satisfied".
*/
// BEGIN SPEC
fn encode(merges: &Vec<(u32, u32)>, s: &Vec<u8>) -> (ids: Vec<u32>)
    requires
        merges.len() <= 4096,
    ensures
        ids@ == encode_spec(merges@, s@),
// END SPEC
{
    let mut ids = to_byte_ids(s);
    for r in 0..merges.len()
        invariant
            // WHY: loop isolation; without it 256 + r may overflow usize (checked at 32 and 64 bits).
            merges.len() <= 4096,
            ids@ == encode_k(merges@, s@, r as nat),
    {
        let (a, b) = merges[r];
        ids = merge_pass(&ids, a, b, (256 + r) as u32);
    }
    ids
}

// MILESTONE (optional: change or delete)
// The bytes decode to themselves: byte ids are the first 256 entries of the table.
proof fn lemma_bytes_decode(vocab: Seq<Seq<u8>>, s: Seq<u8>)
    requires
        vocab.len() >= 256,
        forall|c: int| #![trigger vocab[c]] 0 <= c < 256 ==> vocab[c] == seq![c as u8],
    ensures
        decode(vocab, byte_ids(s)) == s,
    decreases s.len(),
{
    if s.len() >= 1 {
        let rest = s.subrange(1, s.len() as int);
        lemma_bytes_decode(vocab, rest);
        // WHY: decode_cons speaks about seq![x] + t; byte_ids(s) gets that shape only by =~=.
        assert(byte_ids(s) =~= seq![s[0] as u32] + byte_ids(rest));
        decode_cons(vocab, s[0] as u32, byte_ids(rest));
    }
}

// MILESTONE (optional: change or delete)
// A pass that introduces m keeps every id <= m when every input id is < m.
proof fn lemma_merge_keeps_range(ids: Seq<u32>, a: u32, b: u32, m: u32)
    requires
        forall|i: int| 0 <= i < ids.len() ==> ids[i] < m,
    ensures
        forall|i: int| 0 <= i < apply_merge(ids, a, b, m).len() ==> apply_merge(ids, a, b, m)[i] <= m,
    decreases ids.len(),
{
    if ids.len() >= 2 && ids[0] == a && ids[1] == b {
        let rest = ids.subrange(2, ids.len() as int);
        lemma_merge_keeps_range(rest, a, b, m);
        // WHY: name the unfolded shape, so the entries of the concatenation reach the call's forall.
        assert(apply_merge(ids, a, b, m) == seq![m] + apply_merge(rest, a, b, m));
    } else if ids.len() >= 1 {
        let rest = ids.subrange(1, ids.len() as int);
        lemma_merge_keeps_range(rest, a, b, m);
        assert(apply_merge(ids, a, b, m) == seq![ids[0]] + apply_merge(rest, a, b, m));
    }
}

// MILESTONE (optional: change or delete)
// The round trip after the first k rules: ids below 256 + k, and decoding gives s.
proof fn lemma_round_trip_k(merges: Seq<(u32, u32)>, vocab: Seq<Seq<u8>>, s: Seq<u8>, k: nat)
    requires
        wf_vocab(merges, vocab),
        k <= merges.len(),
    ensures
        forall|i: int| 0 <= i < encode_k(merges, s, k).len() ==> encode_k(merges, s, k)[i] < 256 + k,
        decode(vocab, encode_k(merges, s, k)) == s,
    decreases k,
{
    if k == 0 {
        lemma_bytes_decode(vocab, s);
    } else {
        let r = k - 1;
        let prev = encode_k(merges, s, (k - 1) as nat);
        lemma_round_trip_k(merges, vocab, s, (k - 1) as nat);
        lemma_merge_keeps_range(prev, merges[r].0, merges[r].1, (256 + r) as u32);
        merge_preserves_decode(vocab, prev, merges[r].0, merges[r].1, (256 + r) as u32);
    }
}

/* SKELETON · round_trip
  The work is in the three milestones above; round_trip itself is one call.
  1. lemma_bytes_decode: induction on s. For a nonempty s, with rest = s.subrange(1, s.len()):
     the call on rest, one =~= that writes byte_ids(s) as the id of s[0] followed by
     byte_ids(rest) (R5), then decode_cons on that shape. vocab[c] == [c] comes from the
     requires; the empty s needs nothing.                                                    R5
  2. lemma_merge_keeps_range: apply_merge's three cases, as in merge_preserves_decode. In each
     nonempty case: the call on the same rest, and one assert that names apply_merge(ids, a,
     b, m)'s unfolded shape in that case (R6).                                               R6
  3. lemma_round_trip_k: induction on the count k (W1). k == 0 is lemma_bytes_decode. For
     k > 0, with r = k - 1 and prev = encode_k(merges, s, (k - 1) as nat): the call at k - 1
     (prev's ids are below 256 + r and decode to s), then lemma_merge_keeps_range and
     merge_preserves_decode on prev, with rule r's two parts and the new id (256 + r) as u32.
     wf_vocab gives their requires.                                                          W1
  4. round_trip: lemma_round_trip_k at k = merges.len().                                     W1
  Checkpoints. round_trip with an empty body: "postcondition not satisfied" on both ensures.
  In lemma_round_trip_k: without the call at k - 1, "precondition not satisfied" at the two
  calls after it; without lemma_merge_keeps_range, "postcondition not satisfied" on the range
  ensures (✘ `encode_k(…).index(i) < clip(nat, 256 + old(k))`); without
  merge_preserves_decode or lemma_bytes_decode, the same on the decode ensures. In
  lemma_bytes_decode, without the call, the =~= or decode_cons: "postcondition not satisfied".
  In lemma_merge_keeps_range, without a call or a shape assert: "postcondition not satisfied"
  on its ensures.
*/
// BEGIN SPEC
proof fn round_trip(merges: Seq<(u32, u32)>, vocab: Seq<Seq<u8>>, s: Seq<u8>)
    requires
        wf_vocab(merges, vocab),
    ensures
        forall|i: int| 0 <= i < encode_spec(merges, s).len() ==> encode_spec(merges, s)[i] < vocab.len(),
        decode(vocab, encode_spec(merges, s)) == s,
// END SPEC
{
    lemma_round_trip_k(merges, vocab, s, merges.len());
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. build_vocab is R1 and R2 inside R3's prefix loop, after a first loop for the 256 bytes.
    encode is R4 with merge_pass in place of swap_pass. The round trip is W1 carrying two facts
    at once: the ids stay below 256 + k (a lemma like R6's) and they decode to s (the given
    merge_preserves_decode), started at k == 0 by the bytes lemma (R5).
H2. build_vocab, rules loop: invariant wf_merges(merges@) and wf_vocab of the first r rules
    with vocab.deep_view(); in the body a ghost copy of the deep view, clone + extend, the
    inner and outer =~= (R1); after the loop the =~= that turns the prefix into merges@ (R3).
    encode: invariant merges.len() <= 4096, ids@ == encode_k(merges@, s@, r as nat).
    lemma_round_trip_k: decreases k; for k > 0 the call at k - 1, then
    lemma_merge_keeps_range and merge_preserves_decode on encode_k(merges, s, (k - 1) as nat).
H3. build_vocab, rules loop:
      invariant wf_merges(merges@), wf_vocab(merges@.subrange(0, r as int), vocab.deep_view()),
      body:  let ghost before = vocab.deep_view();  let (a, b) = merges[r];
             let mut t = vocab[a as usize].clone();  t.extend_from_slice(vocab[b as usize].as_slice());
             assert(t.deep_view() =~= before[a as int] + before[b as int]);  vocab.push(t);
             assert(vocab.deep_view() =~= before.push(before[a as int] + before[b as int]));
      after: assert(merges@.subrange(0, merges.len() as int) =~= merges@);
    byte loop body: t = [c as u8]; assert(t.deep_view() =~= seq![c as u8]); push;
      assert(vocab.deep_view() =~= before.push(seq![c as u8]));
    lemma_bytes_decode:  assert(byte_ids(s) =~= seq![s[0] as u32] + byte_ids(rest));
      decode_cons(vocab, s[0] as u32, byte_ids(rest));
    lemma_merge_keeps_range, pair case:  lemma_merge_keeps_range(rest, a, b, m);
      assert(apply_merge(ids, a, b, m) == seq![m] + apply_merge(rest, a, b, m));
    lemma_round_trip_k, k > 0:  lemma_round_trip_k(merges, vocab, s, (k - 1) as nat);
      lemma_merge_keeps_range(prev, merges[r].0, merges[r].1, (256 + r) as u32);
      merge_preserves_decode(vocab, prev, merges[r].0, merges[r].1, (256 + r) as u32);
*/
