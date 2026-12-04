/* Guide for H031 (Composable binary codecs).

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
  - From a terminal: `tools/check-file verus/hard/05_traits_generics_closures_iterators/H031_codec_composition/guide.rs` verifies the file as it
    stands; `tools/guide_sync.py -v verus H031` runs every experiment and prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (no Codec, no Pair, no u16).
Assumed: Verus basics (fn, requires/ensures, Vec and v@, Seq, spec fn, proof fn, match on
Option), and M061/M062: a trait with spec fns and method contracts, impl Trait for S, a generic
fn over T: Trait, old/final of a &mut parameter.
*/
use vstd::prelude::*;

verus! {

// ---- the guide's own objects ---------------------------------------------------------------
// A Glyph is a value drawn as a fixed number of bytes. width() is that number: a static spec fn
// (no self), written G::width(). ink(x) is the bytes of x, and first(s), also static, is the glyph
// that the bytes s start with, or None. The laws are proof fns that every impl proves: ink has
// width() bytes (law_width), first reads a glyph back from its ink followed by any bytes t
// (law_first), and first needs at least width() bytes (law_short). draw appends the ink to out;
// read runs first on v from position i and returns the glyph and the position after it.
trait Glyph: Sized {
    spec fn width() -> nat;

    spec fn ink(self) -> Seq<u8>;

    spec fn first(s: Seq<u8>) -> Option<Self>;

    proof fn law_width(x: Self)
        ensures
            x.ink().len() == Self::width(),
    ;

    proof fn law_first(x: Self, t: Seq<u8>)
        ensures
            Self::first(x.ink() + t) == Some(x),
    ;

    proof fn law_short(s: Seq<u8>)
        ensures
            Self::first(s) is Some ==> Self::width() <= s.len(),
    ;

    fn draw(&self, out: &mut Vec<u8>)
        ensures
            final(out)@ == old(out)@ + self.ink(),
    ;

    fn read(v: &Vec<u8>, i: usize) -> (r: Option<(Self, usize)>)
        requires
            i <= v.len(),
        ensures
            match Self::first(v@.subrange(i as int, v.len() as int)) {
                None => r is None,
                Some(g) => r == Some((g, (i + Self::width()) as usize)),
            },
    ;
}

// A bool is a 1-byte glyph: 1 for true, 0 for false; any other byte reads as None. Inside this
// impl the spec fns have bodies, so the verifier proves the three laws with empty bodies.
impl Glyph for bool {
    spec fn width() -> nat {
        1
    }

    spec fn ink(self) -> Seq<u8> {
        seq![if self { 1u8 } else { 0u8 }]
    }

    spec fn first(s: Seq<u8>) -> Option<bool> {
        if s.len() >= 1 && s[0] <= 1 {
            Some(s[0] == 1)
        } else {
            None
        }
    }

    proof fn law_width(x: bool) {
    }

    proof fn law_first(x: bool, t: Seq<u8>) {
    }

    proof fn law_short(s: Seq<u8>) {
    }

    fn draw(&self, out: &mut Vec<u8>) {
        if *self {
            out.push(1);
        } else {
            out.push(0);
        }
    }

    fn read(v: &Vec<u8>, i: usize) -> (r: Option<(bool, usize)>) {
        if i < v.len() && v[i] <= 1 {
            Some((v[i] == 1, i + 1))
        } else {
            None
        }
    }
}

// ==== Part R ==================================================================================

// R1 · a STATIC spec fn of a trait (no self), written G::first(s), changes the CONTEXT only where
// the type is known. For bool, its body is known (here and inside bool's impl, where it lets the
// laws verify with empty bodies). In code generic over G it is only a name: nothing about
// G::first is known except what G's laws say once you call them (R4).
proof fn r1_bool_vs_generic<G: Glyph>() {
    // ? assert(<bool as Glyph>::first(seq![1u8, 7u8]) == Some(true));
    // ? assert(G::first(Seq::<u8>::empty()) is None);
}

// R2 · a room test on a position changes the GOAL LIST: `i + 2 <= v.len()` is exec arithmetic, so
// `i + 2` gets an overflow goal, and i <= v.len() does not rule out i + 2 > usize::MAX. Subtract
// instead: v.len() - i cannot underflow, since i <= v.len(). (R3 is Twin's law_width, in Part W.)
fn r2_two_left(v: &Vec<u8>, i: usize) -> (b: bool)
    requires
        i <= v.len(),
    ensures
        b == (i + 2 <= v.len()),
{
    // ? let bad = i + 2 <= v.len();
    v.len() - i >= 2
}

// R4 · calling a trait's proof fn (a LAW) as a lemma, G::law_first(x, t), changes the CONTEXT: its
// ensures becomes known for those arguments, and only for them. In generic code it is the only
// source of facts about G's spec fns.
proof fn r4_read_back<G: Glyph>(x: G, t: Seq<u8>)
    ensures
        G::first(x.ink() + t) == Some(x),
        x.ink().len() == G::width(),
{
    G::law_first(x, t);  // ◀ R4
    G::law_width(x);  // ◀ R4
}

// R5 · `assert(a + b + c =~= a + (b + c));` changes the CONTEXT. A law about G::first(x.ink() + t)
// says nothing about G::first applied to a sequence written another way, even an equal one: the
// verifier compares the arguments of an unknown spec fn as terms, not element by element. After
// the =~= the two arguments are known equal, so G::first gives the same result on both. (`+` on
// Seqs groups to the left: x.ink() + y + t is (x.ink() + y) + t.) One rewrite needs no =~=:
// vstd's default lemma Seq::add_empty_right says s + Seq::empty() == s, so a law about
// G::first(x.ink() + Seq::empty()) already speaks of G::first(x.ink()) (second probe).
proof fn r5_regroup<G: Glyph>(x: G, y: Seq<u8>, t: Seq<u8>)
    ensures
        G::first(x.ink() + y + t) == Some(x),
{
    // ? assert(G::first(x.ink() + y + t) == G::first(x.ink() + (y + t)));
    // ? assert(G::first(x.ink() + Seq::empty()) == G::first(x.ink()));
    assert(x.ink() + y + t =~= x.ink() + (y + t));  // ◀ R5
    G::law_first(x, y + t);
}

// R6 · `assert((p + q).subrange(p.len() as int, (p + q).len() as int) =~= q);` changes the CONTEXT:
// the bytes after a prefix p are what followed it. Needed when that subrange sits inside an unknown
// spec fn such as G::first (R5).
proof fn r6_skip<G: Glyph>(p: Seq<u8>, x: G, t: Seq<u8>)
    ensures
        G::first((p + x.ink() + t).subrange(p.len() as int, (p + x.ink() + t).len() as int)) == Some(
            x,
        ),
{
    G::law_first(x, t);
    assert((p + x.ink() + t).subrange(p.len() as int, (p + x.ink() + t).len() as int) =~= x.ink() + t);  // ◀ R6
}

// R7 · `match e { None => {}, Some(g) => { … } }` in a proof fn changes the CONTEXT in each arm: in
// the Some arm, e == Some(g) is known and g has a name, so a law can be called on it. The ensures
// `e matches Some(g) ==> P(g)` is the same case split, written in spec code.
proof fn r7_ink_of_first<G: Glyph>(s: Seq<u8>)
    ensures
        G::first(s) matches Some(g) ==> g.ink().len() == G::width(),
{
    match G::first(s) {
        None => {},
        Some(g) => {
            G::law_width(g);  // ◀ R7
        },
    }
}

// R8 · a call x.draw(out) on a `&mut Vec` out-parameter changes the CONTEXT: afterwards out@ is
// what draw's ensures says, in terms of out@ before the call. Two calls chain. The ensures below
// groups the bytes the other way from what the calls give; an == between Seqs written in an
// ensures or assert is proved element by element, so no =~= is needed. (`let ghost o = out@;`
// names out@ at entry, for asserts in the body.)
fn r8_draw_two<G: Glyph>(x: &G, y: &G, out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + (x.ink() + y.ink()),
{
    let ghost o = out@;
    x.draw(out);
    // ? assert(out@ == o + x.ink());
    y.draw(out);  // ◀ R8
    // ? assert(out@ == o + (x.ink() + y.ink()));
}

// R9 · a law called in a `proof { }` block of an exec fn changes the CONTEXT for the exec code
// after it. read's ensures gives the next position j only as (i + G::width()) as usize: a cast,
// equal to i + G::width() only when that fits. law_short on the bytes from i says it does
// (G::width() <= v.len() - i when a glyph is there), so j <= v.len(), the requires of the next read.
fn r9_second<G: Glyph>(v: &Vec<u8>, i: usize) -> (r: Option<G>)
    requires
        i <= v.len(),
{
    proof { G::law_short(v@.subrange(i as int, v.len() as int)); }  // ◀ R9
    match G::read(v, i) {
        None => None,
        Some((_, j)) => {
            // ? assert(j == i + G::width());
            match G::read(v, j) {
                None => None,
                Some((g, _)) => Some(g),
            }
        },
    }
}

// R10 · `assert(s.subrange(i, j).subrange(k, j - i) =~= s.subrange(i + k, j));` changes the CONTEXT:
// a subrange of a subrange is one subrange of s, at the summed offset. The lengths agree by
// themselves; the =~= makes the verifier compare the elements.
proof fn r10_shift<G: Glyph>(s: Seq<u8>, i: int, j: int, k: int)
    requires
        0 <= i <= j <= s.len(),
        0 <= k <= j - i,
    ensures
        G::first(s.subrange(i, j).subrange(k, j - i)) == G::first(s.subrange(i + k, j)),
{
    // ? assert(s.subrange(i, j).subrange(k, j - i).len() == s.subrange(i + k, j).len());
    assert(s.subrange(i, j).subrange(k, j - i) =~= s.subrange(i + k, j));  // ◀ R10
}

// ==== Part W ==================================================================================
// Twin<G> is two glyphs of the same kind, side by side: a BLANKET impl, written once for every G
// that is a Glyph. Its ink is l's ink then r's; first reads l from s, then r from s after
// G::width() bytes. Its law_width is entry R3, its law_first W1 and its read W2.
struct Twin<G> {
    l: G,
    r: G,
}

impl<G: Glyph> Glyph for Twin<G> {
    spec fn width() -> nat {
        2 * G::width()
    }

    spec fn ink(self) -> Seq<u8> {
        self.l.ink() + self.r.ink()
    }

    spec fn first(s: Seq<u8>) -> Option<Twin<G>> {
        match G::first(s) {
            None => None,
            Some(l) => match G::first(s.subrange(G::width() as int, s.len() as int)) {
                None => None,
                Some(r) => Some(Twin { l, r }),
            },
        }
    }

    // R3 · `impl<G: Glyph> Glyph for Twin<G>` changes the GOAL LIST: each law of Twin is proved once
    // for every G. Inside it G is unknown, as in R1's generic fn: Twin's spec fn bodies are known,
    // but they are built from G's, so each proof calls G's laws (R4) on Twin's parts.
    proof fn law_width(x: Twin<G>) {
        G::law_width(x.l);  // ◀ R3
        G::law_width(x.r);  // ◀ R3
    }

    // W1 · R5 + R4 + R6: Twin's law_first. Regroup the bytes so G's law applies to l (R5, R4);
    // G::width() is l's ink length (R4); the bytes after it are r's ink + t (R6); G's law on r.
    proof fn law_first(x: Twin<G>, t: Seq<u8>) {
        assert(x.l.ink() + x.r.ink() + t =~= x.l.ink() + (x.r.ink() + t));  // ◀ W1
        G::law_first(x.l, x.r.ink() + t);  // ◀ W1
        G::law_width(x.l);  // ◀ W1
        let s = x.ink() + t;
        assert(s.subrange(G::width() as int, s.len() as int) =~= x.r.ink() + t);  // ◀ W1
        G::law_first(x.r, t);  // ◀ W1
    }

    proof fn law_short(s: Seq<u8>) {
        G::law_short(s);
        G::law_short(s.subrange(G::width() as int, s.len() as int));
    }

    fn draw(&self, out: &mut Vec<u8>) {
        self.l.draw(out);
        self.r.draw(out);
    }

    // W2 · R9 + R10: Twin's read. law_short first, so the position j that the first read returns
    // is i + G::width() and a valid start (R9); then the bytes from j are the bytes from i with
    // G::width() skipped (R10), which is where Twin's first reads r.
    fn read(v: &Vec<u8>, i: usize) -> (r: Option<(Twin<G>, usize)>) {
        let ghost s = v@.subrange(i as int, v.len() as int);
        proof { G::law_short(s); }  // ◀ W2
        match G::read(v, i) {
            None => None,
            Some((l, j)) => {
                assert(s.subrange(G::width() as int, s.len() as int) =~= v@.subrange(j as int, v.len() as int));  // ◀ W2
                match G::read(v, j) {
                    None => None,
                    Some((r, k)) => Some((Twin { l, r }, k)),
                }
            },
        }
    }
}

} // verus!
