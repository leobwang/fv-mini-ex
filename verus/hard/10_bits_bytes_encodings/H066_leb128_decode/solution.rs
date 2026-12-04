// H066 | LEB128 decode, canonical | 1-2 h | frozen LEB128 spec, soundness and completeness, invariant over candidate answers, assert forall with lemma calls, bit_vector accumulator, induction on Seq [R31]
// GOAL
//   leb(x) is canonical unsigned LEB128, as in M127: x in 7-bit groups, least significant group
//   first; every byte but the last is its group plus 0x80 (bit 7, the continuation bit; bit 0 is
//   the least significant), and the last byte is the top group, < 128. t.is_prefix_of(s) (vstd)
//   means t.len() <= s.len() and s begins with t. Decode the u64 at the front of an arbitrary
//   byte slice s: return Some((x, n)) only if s begins with leb(x) and n is its length (sound),
//   and return exactly that whenever s begins with leb(x) for some u64 x (complete). So truncated
//   input, a trailing zero group ([0x80, 0x00]: Go's binary.Uvarint accepts it, this spec does
//   not) and values above 2^64 - 1 all give None. Check values (given, proved):
//   leb(300) == [0xAC, 0x02], leb(2^64 - 1).len() == 10.
//
// GUIDE
//   Entries R1–R8 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · leb128_decode
  1. The code, Go's binary.Uvarint plus a canonical check. State: acc: u64 = 0 (the value so far),
     i: usize = 0 (bytes read), shift: u64 = 0 (always 7 * i). One `loop` with `decreases 9 - i`.
     Each pass:
       i >= s.len()              return None (truncated: the input ended before a last byte)
       b = s[i]; i == 9, b > 1   return None (a 10th byte must be the last and hold only bit 63)
       d = (b & 0x7F) as u64     the 7-bit group;  next = acc | (d << shift)
       b & 0x80 == 0             the last byte: i > 0 && b == 0 → None (trailing zero group),
                                 otherwise return Some((next, i + 1))
       otherwise                 acc = next; i += 1; shift += 7
  2. After `let d`, one bit_vector assert with five facts joined by &&, the formula written with
     `acc | (d << shift)` inline (no separate next):                                            R1 R2
       d is b % 128;  b & 0x80 == 0 exactly when b < 128;  acc | (d << shift) is the number
       acc + d * (1u64 << shift);  and, when shift <= 56, it is < (1u64 << shift) * 128 and
       1u64 << (shift + 7) is (1u64 << shift) * 128.
     Its requires:
       hypothesis                  why                                                    entry
       d == (b & 0x7F) as u64      the `let` of d                                         R1
       acc < 1u64 << shift         acc's bits lie below bit `shift`, so `|` adds          R1
       shift <= 56 || b <= 1       d << shift loses no bits (shift is 63 only at i == 9,
                                   where the check above left b <= 1)                     R1
     Exactly 3 requires. Types in spec code: `-`, `+` and `*` become int, while `<<`, `>>`, `&`,
     `|` stay u64, so `acc + d * (1u64 << shift)` is an int sum and nothing in it can overflow.
     Before the loop, `1u64 << 0u64 == 1` by bit_vector starts the place value.                 R2
  3. Invariants, by role (loop isolation: restate everything):
       counters        i <= 9 and shift == 7 * i
       place value     pow128(i) is 1u64 << shift                                             R2
       bound           acc < 1u64 << shift (the bit-vector assert's second requires)          R1
       ghost value     acc is val of the first i bytes (the helper val below)                 W2
       continuation    every byte before i is >= 128
       candidates      every u64 x with leb(x) a prefix of s has more than i bytes: the
                       answer, if any, is still ahead. Trigger on leb(x as nat).is_prefix_of(s@) R7
  4. After `let next`, in a proof block: the milestone lemma_val_push on the first i bytes and b,
     and one `=~=` that turns `(first i bytes).push(b)` into the first i + 1 bytes. Now next is
     val of the first i + 1 bytes. Prove lemma_val_push by induction (W1 is it in base 16).  R3 R4 R5 W1
  5. Every exit says something about every candidate x: an `assert forall|x: u64|
     #[trigger] leb(x as nat).is_prefix_of(s@) implies … by { … }` with milestones called at x.  R6
       truncated              nothing to add: the candidates invariant already rules all out
       i == 9, b > 1          implies false: pow128(9) == 2^63 by (compute), lemma_leb_top(x, 9)   R8
       trailing zero group    implies false: lemma_leb_shape(x)
       Some((next, i + 1))    sound: lemma_leb_val on the first i + 1 bytes; complete: implies
                              x == next && leb(x).len() == i + 1, by lemma_leb_shape(x) and
                              lemma_val_leb(x)
       going round again      implies i + 1 < leb(x).len(), by lemma_leb_shape(x)
     Optional, in the three blocks that use lemma_leb_shape: name byte i of the candidate,
     assert(leb(x as nat)[i as int] == b) (R7). The finished proof verifies without it, but it
     keeps the exits independent: without it, deleting lemma_leb_top also fails the Some exit's
     assert forall, and deleting lemma_leb_val also fails those of the trailing-zero and Some
     exits.                                                                                    R7
  6. The milestones below, each by induction (a recursive call on x / 128 or t.drop_first(), as
     in M127): shape (bytes before the last are >= 128, the last is < 128 and not 0 unless
     alone), top (below 2 * 128^k: at most k + 1 bytes, and byte k is <= 1), val_leb (val undoes
     leb) and leb_val (leb undoes val on a canonical byte string). val_leb lines up
     leb(x).drop_first() with leb(x / 128) by `=~=`; both base cases need R5's two mentions.  R3 R5
  Checkpoints. Without the bit_vector assert: "invariant not satisfied at end of loop body" on the
  place value, among others. Without any one of its 3 requires: "bitvector assertion not
  satisfied". Without the assert before the loop: "invariant not satisfied before loop" on the
  place value and on `acc < 1u64 << shift`. Without `i <= 9`: "requires not satisfied" on
  `shift <= 56 || b <= 1` and "possible bit shift underflow/overflow" on `d << shift`. Without
  the lemma_val_push call: "invariant not satisfied at end of loop body" on the ghost value, and
  "assertion failed" at the Some exit's `implies x == next && …` (next is no longer val of the
  bytes read). Without the candidates invariant: "postcondition not satisfied" on the
  completeness ensures, and "assertion failed" at the i == 9 exit (lemma_leb_top speaks of byte
  9 only when the candidate has more than 9 bytes). Without the block of the last row (going
  round again): "invariant not satisfied at end of loop body" on the candidates invariant.
  Without the lemma_leb_top call: "assertion failed" in that exit. Without the compute fact:
  "precondition not satisfied" on lemma_leb_top. Without the lemma_leb_val call: "postcondition
  not satisfied" on the soundness ensures.
*/
// BEGIN SPEC
spec fn leb(x: nat) -> Seq<u8>
    decreases x,
{
    if x < 128 {
        seq![x as u8]
    } else {
        seq![(x % 128 + 128) as u8] + leb(x / 128)
    }
}

proof fn leb_check_value()
    ensures
        leb(300) == seq![0xACu8, 0x02u8],
        leb(0xFFFF_FFFF_FFFF_FFFF).len() == 10,
{
    assert(leb(300) == seq![0xACu8, 0x02u8]) by (compute);
    assert(leb(0xFFFF_FFFF_FFFF_FFFF).len() == 10) by (compute);
}

fn leb128_decode(s: &[u8]) -> (r: Option<(u64, usize)>)
    ensures
        r matches Some((x, n)) ==> n == leb(x as nat).len() && leb(x as nat).is_prefix_of(s@),
        forall|x: u64| #[trigger] leb(x as nat).is_prefix_of(s@)
            ==> r == Some((x, leb(x as nat).len() as usize)),
// END SPEC
{
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    let mut shift: u64 = 0;
    assert(1u64 << 0u64 == 1) by (bit_vector);
    loop
        invariant
            i <= 9,
            shift == 7 * i,
            pow128(i as nat) == 1u64 << shift,
            acc < 1u64 << shift,
            acc == val(s@.subrange(0, i as int)),
            forall|j: int| 0 <= j < i ==> s@[j] >= 128,
            forall|x: u64| #[trigger] leb(x as nat).is_prefix_of(s@) ==> i < leb(x as nat).len(),
        decreases 9 - i,
    {
        if i >= s.len() {
            return None;
        }
        let b = s[i];
        if i == 9 && b > 1 {
            proof {
                assert(pow128(9) == 0x8000_0000_0000_0000) by (compute);
                assert forall|x: u64| #[trigger] leb(x as nat).is_prefix_of(s@) implies false by {
                    lemma_leb_top(x as nat, 9);
                }
            }
            return None;
        }
        let d = (b & 0x7F) as u64;
        // WHY: & | << mean nothing to the ordinary solver, and the bit-vector solver sees only
        // these requires; the last one is what keeps d << shift from losing bits at i == 9.
        assert(d == b % 128 && ((b & 0x80 == 0) == (b < 128))
            && (acc | (d << shift)) == acc + d * (1u64 << shift)
            && (shift <= 56 ==> (acc | (d << shift)) < (1u64 << shift) * 128)
            && (shift <= 56 ==> 1u64 << (shift + 7) == (1u64 << shift) * 128)) by (bit_vector)
            requires
                d == (b & 0x7F) as u64,
                acc < 1u64 << shift,
                shift <= 56 || b <= 1,
        ;
        let next = acc | (d << shift);
        proof {
            lemma_val_push(s@.subrange(0, i as int), b);
            assert(s@.subrange(0, i as int).push(b) =~= s@.subrange(0, i + 1));
        }
        if b & 0x80 == 0 {
            if i > 0 && b == 0 {
                proof {
                    assert forall|x: u64| #[trigger] leb(x as nat).is_prefix_of(s@) implies false by {
                        lemma_leb_shape(x as nat);
                        assert(leb(x as nat)[i as int] == b);
                    }
                }
                return None;
            }
            proof {
                lemma_leb_val(s@.subrange(0, i + 1));
                assert forall|x: u64| #[trigger] leb(x as nat).is_prefix_of(s@) implies
                    x == next && leb(x as nat).len() == i + 1 by {
                    lemma_leb_shape(x as nat);
                    // WHY: optional (the proof verifies without it); naming byte i of the candidate
                    // keeps this exit from depending on the others' lemma calls.
                    assert(leb(x as nat)[i as int] == b);
                    lemma_val_leb(x as nat);
                }
            }
            return Some((next, i + 1));
        }
        proof {
            assert forall|x: u64| #[trigger] leb(x as nat).is_prefix_of(s@) implies
                i + 1 < leb(x as nat).len() by {
                lemma_leb_shape(x as nat);
                assert(leb(x as nat)[i as int] == b);
            }
        }
        acc = next;
        i = i + 1;
        shift = shift + 7;
    }
}

// Helpers for the milestones (optional: change or delete). pow128(k) is 128^k. val(t) reads a
// byte string back as a number: its 7-bit groups are the bytes of t taken % 128, least
// significant first (the continuation bits are dropped). val peels off the FIRST byte.
spec fn pow128(k: nat) -> nat
    decreases k,
{
    if k == 0 { 1 } else { 128 * pow128((k - 1) as nat) }
}

spec fn val(t: Seq<u8>) -> nat
    decreases t.len(),
{
    if t.len() == 0 { 0 } else { (t[0] % 128) as nat + 128 * val(t.drop_first()) }
}

// MILESTONE (optional: change or delete)
// Appending byte b at position t.len() adds its group times 128^(t.len()).
proof fn lemma_val_push(t: Seq<u8>, b: u8)
    ensures
        val(t.push(b)) == val(t) + (b % 128) as nat * pow128(t.len()),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(t.push(b).drop_first() =~= t);
        assert((b % 128) as nat * pow128(0) == (b % 128) as nat) by (nonlinear_arith);
    } else {
        assert(t.push(b).drop_first() =~= t.drop_first().push(b));
        lemma_val_push(t.drop_first(), b);
        let n = t.len();
        // WHY: nonlinear_arith knows pow128's definition but not t.len() >= 1, so the unfolding
        // goes in its requires.
        assert(128 * ((b % 128) as nat * pow128((n - 1) as nat)) == (b % 128) as nat * pow128(n))
            by (nonlinear_arith) requires pow128(n) == 128 * pow128((n - 1) as nat);
    }
}

// MILESTONE (optional: change or delete)
// The shape of a canonical encoding.
proof fn lemma_leb_shape(x: nat)
    ensures
        leb(x).len() >= 1,
        forall|j: int| 0 <= j < leb(x).len() - 1 ==> #[trigger] leb(x)[j] >= 128,
        leb(x).last() < 128,
        leb(x).len() >= 2 ==> leb(x).last() != 0,
    decreases x,
{
    if x >= 128 {
        lemma_leb_shape(x / 128);
    }
}

// MILESTONE (optional: change or delete)
// Below 2 * 128^k: at most k + 1 bytes, and a (k + 1)-th byte is 0 or 1. With k == 9 and
// 2 * 128^9 == 2^64 this is the u64 limit.
proof fn lemma_leb_top(x: nat, k: nat)
    requires
        x < 2 * pow128(k),
    ensures
        leb(x).len() <= k + 1,
        leb(x).len() == k + 1 ==> leb(x)[k as int] <= 1,
    decreases k,
{
    if x >= 128 {
        lemma_leb_top(x / 128, (k - 1) as nat);
    }
}

// MILESTONE (optional: change or delete)
// val undoes leb.
proof fn lemma_val_leb(x: nat)
    ensures
        val(leb(x)) == x,
    decreases x,
{
    if x >= 128 {
        assert(leb(x).drop_first() =~= leb(x / 128));
        lemma_val_leb(x / 128);
    } else {
        assert(leb(x).drop_first() =~= Seq::<u8>::empty());
        assert(val(Seq::<u8>::empty()) == 0);
    }
}

// MILESTONE (optional: change or delete)
// leb undoes val on a canonical byte string: continuation bytes, then a last byte that is not 0
// unless it is alone.
proof fn lemma_leb_val(t: Seq<u8>)
    requires
        t.len() >= 1,
        forall|j: int| 0 <= j < t.len() - 1 ==> t[j] >= 128,
        t.last() < 128,
        t.len() >= 2 ==> t.last() != 0,
    ensures
        leb(val(t)) == t,
    decreases t.len(),
{
    if t.len() == 1 {
        assert(t.drop_first() =~= Seq::<u8>::empty());
        assert(val(Seq::<u8>::empty()) == 0);
        assert(t =~= seq![t[0]]);
    } else {
        lemma_leb_val(t.drop_first());
        assert(seq![t[0]] + t.drop_first() =~= t);
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Soundness is one fact at the Some exit: the bytes read are a canonical string, and leb of its
    val is the string itself. Completeness is about every u64 x whose encoding is a prefix of s:
    keep an invariant that all of them are longer than i (R7), and at each exit say what that
    leaves (R6: none, or exactly next). The arithmetic is one bit_vector assert per pass (R1, R2)
    and a ghost value acc == val(first i bytes) carried by a push lemma (W1, W2).
H2. Invariants: i <= 9, shift == 7 * i, pow128(i as nat) == 1u64 << shift, acc < 1u64 << shift,
    acc == val(s@.subrange(0, i as int)), forall|j: int| 0 <= j < i ==> s@[j] >= 128, and the
    candidates invariant. Exits: assert forall over x: u64 with lemma_leb_top(x, 9) (after
    pow128(9) by compute) at the i == 9 exit, lemma_leb_shape(x) at the trailing-zero exit and on
    the way round, lemma_leb_shape(x) + lemma_val_leb(x) at the Some exit, plus
    lemma_leb_val(s@.subrange(0, i + 1)). Milestones: lemma_val_push is W1; lemma_leb_shape and
    lemma_leb_top are just the recursive call on x / 128 (and k - 1);
    lemma_val_leb and lemma_leb_val recurse on x / 128 and t.drop_first(), with R5's two
    mentions in their base cases.
H3. The candidates invariant and the per-pass assert (after `let d`):
      forall|x: u64| #[trigger] leb(x as nat).is_prefix_of(s@) ==> i < leb(x as nat).len(),
      assert(d == b % 128 && ((b & 0x80 == 0) == (b < 128))
          && (acc | (d << shift)) == acc + d * (1u64 << shift)
          && (shift <= 56 ==> (acc | (d << shift)) < (1u64 << shift) * 128)
          && (shift <= 56 ==> 1u64 << (shift + 7) == (1u64 << shift) * 128)) by (bit_vector)
          requires d == (b & 0x7F) as u64, acc < 1u64 << shift, shift <= 56 || b <= 1, ;
    The Some exit: lemma_leb_val(s@.subrange(0, i + 1)); then assert forall|x: u64|
      #[trigger] leb(x as nat).is_prefix_of(s@) implies x == next && leb(x as nat).len() == i + 1
      by { lemma_leb_shape(x as nat); lemma_val_leb(x as nat); }
*/
