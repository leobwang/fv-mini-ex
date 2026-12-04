/* Guide for H097 (IPv4 fragmentation and reassembly).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment. Verus checks saved files: keep the
  "Watch Verus" task running (or press Cmd+Shift+B) and errors show in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/) and save:
    the error that the step fixes appears. cheatsheet.md lists, for every step, the error you
    should see.
  - A line starting `// ? ` is a probe: uncomment it and save. A probe `assert(F);` asks "do you know
    F here?" (it verifies: yes; it fails: not yet). Other probes are broken alternatives that show
    an error on purpose.
  - When a postcondition or overflow check fails, the ✔/✘ tree under the error (--expand-errors)
    shows which part the verifier could not prove.
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file verus/hard/14_packet_processing_and_networking/H097_ipv4_fragmentation_round_trip/guide.rs`
    verifies the file as it stands; `tools/guide_sync.py -v verus H097` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (records with a tag and a body).
Assumed: Verus basics (fn, requires/ensures, while and for loops with invariants, u8/u32/usize,
Vec and v@, Seq, spec fn, proof fn, Option, structs).
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// total(s) = s[0] + s[1] + ... Like Seq::flatten, it peels off the FIRST element.
pub open spec fn total(s: Seq<int>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { s[0] + total(s.drop_first()) }
}

// A record: a tag and a body of bytes.
pub struct Rec {
    pub tag: u32,
    pub body: Vec<u8>,
}

// The bodies of a sequence of records, one Seq<u8> per record.
pub open spec fn bodies(s: Seq<Rec>) -> Seq<Seq<u8>> {
    s.map_values(|x: Rec| x.body@)
}

// glue(s, t): the bodies joined, when the tags count up t, t + 1, ...; None at a wrong tag.
pub open spec fn glue(s: Seq<Rec>, t: int) -> Option<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(Seq::empty())
    } else if s[0].tag != t {
        None
    } else {
        match glue(s.drop_first(), t + 1) {
            Some(u) => Some(s[0].body@ + u),
            None => None,
        }
    }
}

// ==== Part R ==================================================================================

// R1 · `d.extend_from_slice(&s[a..b])` changes the CONTEXT: afterwards d@ is the old d@ followed
// by s@.subrange(a, b), entry by entry. From a new Vec that is Seq::empty() + s@.subrange(a, b),
// a different term from s@.subrange(a, b): a later =~= that must reach d@ names d@ itself.
// The sub-slice `&s[a..b]` first adds the goal a <= b <= s.len(). No import is needed.
fn r1_extend(s: &Vec<u8>) -> (d: Vec<u8>)
    requires
        s.len() == 4,
    ensures
        d@ == s@.subrange(1, 3) + s@.subrange(0, 1),
{
    let mut d: Vec<u8> = Vec::new();
    d.extend_from_slice(&s[1..3]);  // ◀ R1
    d.extend_from_slice(&s[0..1]);
    // ? d.extend_from_slice(&s[3..5]);
    d
}

// R2 · a library lemma called as a method, `xs.lemma_flatten_push(x);`, changes the CONTEXT:
// afterwards xs.push(x).flatten() == xs.flatten() + x is known. xs.flatten() joins the inner
// sequences in order; by itself the verifier knows only its first unfolding.
proof fn r2_flatten_push(xs: Seq<Seq<int>>, x: Seq<int>)
    ensures
        xs.push(x).flatten().len() == xs.flatten().len() + x.len(),
{
    // ? assert(xs.push(x).flatten() =~= xs.flatten() + x);
    xs.lemma_flatten_push(x);  // ◀ R2
}

// R3 · `assert(t =~= u);` changes the CONTEXT: t == u becomes known, so a spec fn applied to t
// and to u gives the same value. Without it, total(t) and total(u) are unrelated terms: a Seq
// equality inside a spec fn argument is not compared element by element. An `==` written directly
// in an assert is (the probe).
proof fn r3_rewrite(s: Seq<int>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        total(s.take(k) + s.subrange(k, s.len() as int)) == total(s),
{
    // ? assert(s.take(k) + s.subrange(k, s.len() as int) == s);
    assert(s.take(k) + s.subrange(k, s.len() as int) =~= s);  // ◀ R3
}

// R4 · a recursive spec fn unfolds ONE level where it is mentioned. flatten of a one-element xs
// unfolds to xs[0] + xs.drop_first().flatten(), and that second flatten stays folded until a
// line mentions it.
proof fn r4_singleton(xs: Seq<Seq<int>>)
    requires
        xs.len() == 1,
    ensures
        xs.flatten() == xs[0],
{
    assert(xs.drop_first().flatten() =~= Seq::<int>::empty());  // ◀ R4
}

// R5 · `assert forall|i| R(i) implies P(i) by { … }` changes the CONTEXT: it proves P(i) for an
// arbitrary i with R(i), inside the block. Here the block's =~= says that a prefix of
// s.push(x) that stops before x is a prefix of s.
proof fn r5_prefixes(s: Seq<int>, x: int)
    ensures
        forall|i: int| 0 <= i <= s.len() ==> #[trigger] total(s.push(x).take(i)) == total(s.take(i)),
{
    assert forall|i: int| 0 <= i <= s.len() implies #[trigger] total(s.push(x).take(i)) == total(
        s.take(i),
    ) by {
        assert(s.push(x).take(i) =~= s.take(i));  // ◀ R5
    }
}

// R6 · a recursive call on j + 1, in a proof fn with `decreases s.len() - j`, changes the
// CONTEXT: it is the induction hypothesis for the suffix that starts one later. The =~= then
// says that the suffix from j without its first entry IS the suffix from j + 1.
proof fn r6_suffix(s: Seq<int>, j: int)
    requires
        0 <= j <= s.len(),
        forall|i: int| 0 <= i < s.len() ==> s[i] >= 0,
    ensures
        total(s.subrange(j, s.len() as int)) >= 0,
    decreases s.len() - j,
{
    if j < s.len() {
        r6_suffix(s, j + 1);  // ◀ R6
        assert(s.subrange(j, s.len() as int).drop_first() =~= s.subrange(j + 1, s.len() as int));  // ◀ R6
        // ? r6_suffix(s, j);
    }
}

// R7 · a linear invariant `pos == 4 * c` ties a small counter c to a position pos, changing the
// GOAL LIST: the counter's `+ 1` is safe because pos's bound carries over to c. The guard
// `n - pos > 4` needs `pos < n`, or it may underflow.
fn r7_counter(n: usize) -> (c: u8)
    requires
        1 <= n <= 1000,
    ensures
        4 * c < n,
{
    let mut pos: usize = 0;
    let mut c: u8 = 0;
    while n - pos > 4
        invariant
            n <= 1000,
            pos < n,  // ◀ R7
            pos == 4 * c,  // ◀ R7
        decreases n - pos,
    {
        pos = pos + 4;
        c = c + 1;
    }
    c
}

// ==== Part W ==================================================================================

// W1 · R2 + R3: pushing a record makes the joined bodies grow by its body. bodies(s.push(x)) is
// first rewritten as bodies(s).push(x.body@) (R3), then the library lemma applies (R2).
proof fn w1_push_rec(s: Seq<Rec>, x: Rec)
    ensures
        bodies(s.push(x)).flatten() == bodies(s).flatten() + x.body@,
{
    assert(bodies(s.push(x)) =~= bodies(s).push(x.body@));  // ◀ W1
    bodies(s).lemma_flatten_push(x.body@);  // ◀ W1
}

// W2 · R1 + R3: glue with a loop. The invariant says "glue of everything is the output so far
// followed by glue of the rest", with the rest s@.subrange(i, n) started at tag i. One =~= before
// the loop starts it (the rest is all of s); one in the body moves the rest on by one record.
fn w2_glue(s: &Vec<Rec>) -> (r: Option<Vec<u8>>)
    ensures
        match glue(s@, 0) {
            Some(g) => r matches Some(v) && v@ == g,
            None => r is None,
        },
{
    let n = s.len();
    let mut out: Vec<u8> = Vec::new();
    assert(s@.subrange(0, n as int) =~= s@);  // ◀ W2
    for i in 0..n
        invariant
            n == s.len(),
            glue(s@, 0) == match glue(s@.subrange(i as int, n as int), i as int) {
                Some(u) => Some(out@ + u),
                None => None,
            },
    {
        assert(s@.subrange(i as int, n as int).drop_first() =~= s@.subrange(i + 1, n as int));  // ◀ W2
        if s[i].tag as usize != i {
            return None;
        }
        out.extend_from_slice(s[i].body.as_slice());
    }
    Some(out)
}

} // verus!
