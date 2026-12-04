// M052 | Mutating a type-invariant struct | 15-20 min | #[verifier::type_invariant] mutation rules, std::mem::swap, take out and put back, whole-struct swap and rebuild, Vec::set, Vec::push, vec!, loop over a local Vec, Seq view, mod privacy
// GOAL
//   `mod mixer` holds a Mixer, a mixing desk: its private field levels: Vec<u8> holds one volume
//   level per channel. Its view m@ is levels@, the Seq<u8> of levels (channel i is m@[i]), and its
//   frozen type invariant inv says that every level is at most 100. cap100(x) is x capped at 100:
//   for x >= 0 (every call passes one), x if x < 100, else 100, as a u8. For a Seq s,
//   s.update(i, v) is s with entry i replaced by v, and s.push(v) is s with v appended. Implement
//   new(n): n channels at level 0; set_level(i, x): channel i becomes cap100(x); add_channel(x): a
//   new last channel at cap100(x); boost_all(d): every channel k becomes cap100(old level k + d).
//   new builds a Mixer literal. The three &mut methods cannot update levels in place (Verus
//   refuses both cell writes and &mut method calls such as push on the field), so each takes the
//   Vec (or the whole Mixer) out of self, changes the local and puts it back. level() and the
//   client below the module are given and frozen; the client verifies from the contracts alone.
//
// GUIDE
//   Entries R1–R4: one per construct, each an experiment (toggle its step, see the error it fixes).
//   W1 combines R1 and R2 with a capped u16 sum.
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each method below has a SKELETON: the order in which those entries (and W1) are used.

use vstd::prelude::*;

verus! {

/* SKELETON · new
  1. A Vec of n zeros: `vec![0u8; n]` has length n and every entry 0.
  2. Wrap it in the literal Mixer { levels: … }. A literal adds the goal inv of its fields (E090):
     here every entry is 0, which is <= 100.
  Checkpoints (measured on the solution). The stub's empty Mixer: "postcondition not satisfied"
  on `m@.len() == n` (✘ m.view().len() == old(n)) and on the zeros clause. With
  vec![200u8; n]: "constructed value may fail to meet its declared type invariant" on the literal.
*/
// BEGIN SPEC
mod mixer {
    use vstd::prelude::*;

    pub open spec fn cap100(x: int) -> u8 {
        if x < 100 { x as u8 } else { 100 }
    }

    pub struct Mixer {
        levels: Vec<u8>,
    }

    impl View for Mixer {
        type V = Seq<u8>;

        closed spec fn view(&self) -> Seq<u8> {
            self.levels@
        }
    }

    impl Mixer {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool {
            forall|i: int| 0 <= i < self.levels.len() ==> self.levels[i] <= 100
        }

        // Given: read one level.
        pub fn level(&self, i: usize) -> (r: u8)
            requires
                i < self@.len(),
            ensures
                r == self@[i as int],
        {
            self.levels[i]
        }

        pub fn new(n: usize) -> (m: Mixer)
            ensures
                m@.len() == n,
                forall|k: int| 0 <= k < n ==> m@[k] == 0,
// END SPEC
        {
            Mixer { levels: vec![0u8; n] }
        }

        /* SKELETON · set_level
          1. Ask for inv of self, a `&mut` reference: `proof { use_type_invariant(&*self); }`
             (E089). Its facts are about the old levels, which step 2 hands to the local.     (R2)
          2. Take levels out into a local Vec with std::mem::swap.                               R1
          3. The capped value c: x if x < 100, else 100 (both fit in u8, no widening).
          4. Vec::set on the local, which carries no invariant.                                 R1
          5. Put the local back with a field assignment: inv is checked here, once, for the
             whole Vec.                                                                          R2
          Checkpoints. Without step 1: "value may fail to meet its declared type invariant after
          assignment" on the put-back (the untouched levels are not known to be <= 100). With
          `self.levels[i] = c;` in place of steps 2, 4 and 5: "value may fail to meet its declared
          type invariant after mutation (type invariant is checked at end of call to
          `vstd::std_specs::vec::vec_index_mut`)". With `self.levels.set(i, c);`: "this function
          call takes a &mut ref of a field of a datatype with a user-defined type invariant; thus,
          this function should be marked no_unwind", and Verus stops before verifying. Without
          step 3 (set(i, x)): the put-back error of step 1. Without step 5: "postcondition not
          satisfied". With use_type_invariant(self) instead of step 1's form: "this type is not a
          datatype".
        */
// BEGIN SPEC
        pub fn set_level(&mut self, i: usize, x: u8)
            requires
                i < old(self)@.len(),
            ensures
                final(self)@ == old(self)@.update(i as int, cap100(x as int)),
// END SPEC
        {
            proof { use_type_invariant(&*self); }
            let mut levels: Vec<u8> = Vec::new();
            std::mem::swap(&mut self.levels, &mut levels);
            let c = if x < 100 { x } else { 100 };
            levels.set(i, c);
            // WHY: inv is checked here for every level; the untouched ones are <= 100 only
            // because use_type_invariant said so before the swap.
            self.levels = levels;
        }

        /* SKELETON · add_channel
          This time take the whole Mixer out instead of one field (R3); set_level's form also works.
          1. Ask for inv of self: `proof { use_type_invariant(&*self); }`.                   (R2)
          2. Swap self with a valid placeholder `Mixer { levels: Vec::new() }`, then take the
             placeholder's partner apart: `let Mixer { mut levels } = tmp;`.                    R3
          3. The capped value c, as in set_level; Vec::push it on the local.                    R1
          4. Rebuild: `*self = Mixer { levels };`. A literal, so inv is checked here, once.      R3
          Checkpoints. Without step 1, without the cap (push(x)), or with step 1 moved after the
          swap (it then talks about the empty placeholder): "constructed value may fail to meet
          its declared type invariant" on the rebuild. Without step 4: "postcondition not
          satisfied". With `self.levels.push(c);` on the field: the no_unwind error, and Verus
          stops.
        */
// BEGIN SPEC
        pub fn add_channel(&mut self, x: u8)
            ensures
                final(self)@ == old(self)@.push(cap100(x as int)),
// END SPEC
        {
            proof { use_type_invariant(&*self); }
            let mut tmp = Mixer { levels: Vec::new() };
            std::mem::swap(self, &mut tmp);
            let Mixer { mut levels } = tmp;
            let c = if x < 100 { x } else { 100 };
            levels.push(c);
            *self = Mixer { levels };
        }

        /* SKELETON · boost_all
          1. Take levels out into a local Vec (R1). No use_type_invariant is needed this time:
             every level is rewritten with a capped value before the put-back, so the old bounds
             never matter (adding the line does no harm).
          2. A while loop over the local, j from 0, with `decreases levels.len() - j`. Three
             invariant lines (R4):
               the length is unchanged                     levels.len() == old(self)@.len()
               every level before j is boosted             forall k < j: levels[k] == cap100(…)
               every level from j on is untouched          forall j <= k < len: levels[k] == …
             The swap made the local's view equal to old(self)@, so old(self)@[k] names the old
             level k.                                                                          R4
          3. Body: the new level is levels[j] + d computed in u16, capped at 100, narrowed with
             `as u8`; Vec::set it; then j = j + 1.                                              W1
          4. Put the local back (R2): every level is now a cap100 value.                         R2
          Verus prints a note "automatically chose triggers ... low confidence" for the forall
          lines here and in the ensures: a note, not an error.
          Checkpoints. Without the untouched-suffix line: "invariant not satisfied at end of loop
          body" on the boosted-prefix line. Without the length line: "postcondition not satisfied"
          on both ensures clauses (✘ on the .len() equality). Without the boosted-prefix line:
          "postcondition not satisfied" on the forall clause, plus the put-back error "value may
          fail to meet its declared type invariant after assignment". Without the widening
          (levels[j] + d in u8): "possible arithmetic underflow/overflow" (✘ tmp% + d < 256).
        */
// BEGIN SPEC
        pub fn boost_all(&mut self, d: u8)
            ensures
                final(self)@.len() == old(self)@.len(),
                forall|k: int| 0 <= k < old(self)@.len() ==> final(self)@[k] == cap100(old(self)@[k] + d),
// END SPEC
        {
            let mut levels: Vec<u8> = Vec::new();
            std::mem::swap(&mut self.levels, &mut levels);
            let mut j: usize = 0;
            while j < levels.len()
                invariant
                    levels.len() == old(self)@.len(),
                    forall|k: int| 0 <= k < j ==> levels[k] == cap100(old(self)@[k] + d),
                    forall|k: int| j <= k < levels.len() ==> levels[k] == old(self)@[k],
                decreases levels.len() - j,
            {
                let s = levels[j] as u16 + d as u16;
                let c = if s < 100 { s as u8 } else { 100 };
                levels.set(j, c);
                j = j + 1;
            }
            self.levels = levels;
        }
    }
}

// Given: a client outside the module. It cannot see levels, the view's body or inv; it verifies
// from the ensures of new, set_level, add_channel, boost_all and level alone.
// BEGIN SPEC
use mixer::Mixer;

fn client() {
    let mut m = Mixer::new(2);
    m.set_level(0, 250);
    m.add_channel(30);
    m.boost_all(80);
    let a = m.level(0);
    let b = m.level(1);
    let c = m.level(2);
    assert(a == 100 && b == 80 && c == 100);
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Neither `self.levels[i] = c` nor `self.levels.set(i, c)` gets through (R1's probes). Move the
    Vec out of the struct, work on the local, and put it back (R1, R2), or move the whole struct
    out and rebuild it (R3), as the guide's Cartons do.
H2. set_level: use_type_invariant(&*self), std::mem::swap(&mut self.levels, &mut levels), set the
    capped value on the local, then self.levels = levels. add_channel: use_type_invariant(&*self),
    std::mem::swap(self, &mut tmp), let Mixer { mut levels } = tmp, push the capped value, then
    *self = Mixer { levels }. boost_all:
    the same take-out and put-back around a while loop whose invariant keeps the length, the
    boosted prefix and the untouched suffix (R4); compute the sum in u16 (W1).
H3. let c = if x < 100 { x } else { 100 };
    boost_all invariant:
        levels.len() == old(self)@.len(),
        forall|k: int| 0 <= k < j ==> levels[k] == cap100(old(self)@[k] + d),
        forall|k: int| j <= k < levels.len() ==> levels[k] == old(self)@[k],
    body: let s = levels[j] as u16 + d as u16; then set levels[j] to s capped at 100, as u8.
*/
