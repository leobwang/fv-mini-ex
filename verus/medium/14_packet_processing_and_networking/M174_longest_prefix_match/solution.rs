// M174 | Longest-prefix match | 15-20 min | lemma_u32_shr_is_div and pow2, len == 0 case, Option<usize> loop state, argmax with tie-break
// GOAL
//   Look up an IPv4 address a (a u32) in a routing table, as a router does (RFC 1812 §5.2.4.3,
//   CIDR prefixes as in RFC 4632). A Route is a prefix net/len plus a next hop: net is a u32,
//   len (0 ..= 32) is the prefix length, and hop is the next-hop id. pow2(k) is 2^k, so dividing
//   by pow2(32 - len) drops the low 32 - len bits. pmatch(a, net, len): the top len bits of a and
//   net agree (len == 0, the default route, matches every address). hits(t, a, j): j is an index of
//   t and route j matches a. Return the index of a matching route with the largest len, and among
//   those the smallest index, or None when no route matches. Subset: one IPv4 table and one lookup;
//   no metrics or administrative distance, no next-hop resolution, and net's bits below len are
//   not required to be zero (pmatch ignores them).
//
// GUIDE
//   Entries R1–R4 and worked combination W1, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · lpm
  1. One scan of the table: an index i: usize from 0, and best: Option<usize>, the longest match
     found so far (start None). while i < table.len(), decreases table.len() - i.            R3
  2. Invariants, one fact per line (the clauses themselves are in H2 and H3):
       every route's len is at most 32          restated from `requires`: the exec 32 - len    W1
       when best is Some(b): b < i, and b hits  the candidate is real (b < i also bounds the
                                                read table[b])                                R3
       when best is Some(b): no hit before i    the "longest" postcondition, up to i           R4
         has a longer len than b
       when best is Some(b): a hit before i     the tie-break postcondition, up to i           R4
         with the same len is not before b
       when best is None: no route before i     the None postcondition, up to i                R3
         hits
  3. In the body: does route i match a? A len == 0 route always matches, and must be handled
     first: the shift amount 32 - len would be 32 (R2). Otherwise shift a and net right by
     k = 32 - len and compare, after vstd::bits::lemma_u32_shr_is_div on both values, which
     turns exec `>>` into the spec's division by pow2 (R1).                                  R2 R1
  4. On a match, take i when best is None, or when route i is strictly longer than route b; on
     a tie keep the earlier b.                                                                 R4
  5. After the loop i >= table.len(), so the "before i" invariants are the postconditions.
  Checkpoints (try them on a copy with `tools/check-file <copy>`). Without the len == 0 case:
  "precondition not satisfied" on both lemma calls. Without the lemma calls: "invariant not
  satisfied at end of loop body" on the "b < i, and b hits" invariant and on the None invariant.
  Without the restated len bound: "possible arithmetic underflow/overflow" on 32 - len. Without
  the tie-break invariant: "postcondition not satisfied" on the tie-break clause. With >= in
  place of > in step 4: "invariant not satisfied at end of loop body" on the tie-break invariant.
  Without the None invariant: "postcondition not satisfied" on the None clause, and "invariant
  not satisfied at end of loop body" on the two R4 invariants. The three checkpoints with two
  or more failures in the loop (no len == 0 case, no lemma calls, no None invariant) also print
  the note "while loop: not all errors may have been reported; rerun with a higher value for
  --multiple-errors". The cap hides real failures: the shift (a >> k) without the len == 0 case,
  and the "no longer len" invariant without the lemma calls.
*/
// BEGIN SPEC
#[derive(Clone, Copy)]
pub struct Route {
    pub net: u32,
    pub len: u8,
    pub hop: u16,
}

spec fn pmatch(a: u32, n: u32, l: u8) -> bool {
    l == 0 || a as nat / vstd::arithmetic::power2::pow2((32 - l) as nat)
        == n as nat / vstd::arithmetic::power2::pow2((32 - l) as nat)
}

spec fn hits(t: Seq<Route>, a: u32, j: int) -> bool {
    0 <= j < t.len() && pmatch(a, t[j].net, t[j].len)
}

fn lpm(table: &Vec<Route>, a: u32) -> (r: Option<usize>)
    requires
        forall|j: int| 0 <= j < table.len() ==> table[j].len <= 32,
    ensures
        r matches Some(i) ==> hits(table@, a, i as int),
        r matches Some(i) ==> forall|j: int| hits(table@, a, j) ==> table[j].len <= table[i as int].len,
        r matches Some(i) ==> forall|j: int|
            hits(table@, a, j) && table[j].len == table[i as int].len ==> i <= j,
        r is None ==> forall|j: int| !hits(table@, a, j),
// END SPEC
{
    let mut best: Option<usize> = None;
    let mut i: usize = 0;
    while i < table.len()
        invariant
            // WHY: loop isolation hides the `requires`; without it `32 - t.len` may underflow.
            forall|j: int| 0 <= j < table.len() ==> table[j].len <= 32,
            best matches Some(b) ==> b < i && hits(table@, a, b as int),
            best matches Some(b) ==> forall|j: int| j < i && hits(table@, a, j) ==> table[j].len <= table[b as int].len,
            best matches Some(b) ==> forall|j: int| j < i && hits(table@, a, j) && table[j].len == table[b as int].len ==> b <= j,
            best is None ==> forall|j: int| j < i ==> !hits(table@, a, j),
        decreases table.len() - i,
    {
        let t = table[i];
        // WHY: a /0 route matches everything, and its shift amount would be 32 (not allowed).
        let hit = if t.len == 0 {
            true
        } else {
            let k: u32 = 32 - t.len as u32;
            proof {
                // WHY: exec `>>` means nothing to the solver; the lemma equates it with / pow2(k).
                vstd::bits::lemma_u32_shr_is_div(a, k);
                vstd::bits::lemma_u32_shr_is_div(t.net, k);
            }
            (a >> k) == (t.net >> k)
        };
        if hit {
            match best {
                None => {
                    best = Some(i);
                },
                Some(b) => {
                    // WHY: strictly longer only; `>=` would move a tie to the later index.
                    if t.len > table[b].len {
                        best = Some(i);
                    }
                },
            }
        }
        i = i + 1;
    }
    best
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. A scan with an Option<usize> state (R3) that keeps the best match like an argmax with ties to
    the smaller index (R4); W1 is the same scan with "up" as the filter and free slots as the key.
    The new part is the match test: a len == 0 case first (R2), then two shifts bridged to the
    spec's division by the lemma (R1).
H2. Invariant: the len bound restated (W1); for best matches Some(b): b < i and hits(table@, a, b),
    every hit j < i has len <= b's len, every hit j < i with b's len has b <= j (R4); for
    best is None: no j < i hits. Update best only on a strictly longer len.
H3. invariant forall|j: int| 0 <= j < table.len() ==> table[j].len <= 32,
        best matches Some(b) ==> b < i && hits(table@, a, b as int),
        best matches Some(b) ==> forall|j: int| j < i && hits(table@, a, j) ==> table[j].len <= table[b as int].len,
        best matches Some(b) ==> forall|j: int| j < i && hits(table@, a, j) && table[j].len == table[b as int].len ==> b <= j,
        best is None ==> forall|j: int| j < i ==> !hits(table@, a, j),
    match test: let t = table[i];
        let hit = if t.len == 0 { true } else {
            let k: u32 = 32 - t.len as u32;
            proof { vstd::bits::lemma_u32_shr_is_div(a, k); vstd::bits::lemma_u32_shr_is_div(t.net, k); }
            (a >> k) == (t.net >> k)
        };
*/
