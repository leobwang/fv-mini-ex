// M051 | Wall clock behind a module | 5-10 min | #[verifier::type_invariant], use_type_invariant, mod privacy, impl View, nat view, field assignment
// GOAL
//   `mod clock` holds a Clock with private u8 fields h (hours) and m (minutes). Its view c@ is
//   60 * h + m, the minutes since midnight (a nat). Write the body of inv (stub: false), the
//   #[verifier::type_invariant] spec fn that Verus checks wherever a Clock is built or changed, so
//   that every Clock is a time of day, 00:00 to 23:59, as the given is_time_of_day states. Implement
//   minutes(), with r == self@ and r < 1440 (a day has 24 * 60 = 1440 minutes), and advance(k) for
//   k < 1440, with final@ == (old@ + k) % 1440 (% is the remainder: the clock wraps past midnight).
//   midnight(), is_time_of_day() and the client below the module are given and frozen; the client
//   verifies from the contracts alone.
//
// GUIDE
//   Entries R1–R5: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The invariant and each method below have a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

/* SKELETON · inv
  1. inv is a property of every Clock: one `&&&` line per field, each a bound that a time of day
     obeys (R1). It must hold for midnight's literal Clock { h: 0, m: 0 }, and it must give the
     field bounds that the given is_time_of_day ensures (both frozen below). The view alone would
     not do: 60 * h + m < 1440 also allows h = 0, m = 150, which is no time of day.
  Checkpoints (measured with the solution's methods). With the stub's false: "constructed value
  may fail to meet its declared type invariant" on midnight's literal, and nothing else (false
  makes every use_type_invariant line give anything). With only one of the two bounds:
  "postcondition not satisfied" twice, on is_time_of_day's clause for the missing bound and on
  minutes' `r < 1440`.
*/
// BEGIN SPEC
mod clock {
    use vstd::prelude::*;

    pub struct Clock {
        h: u8,
        m: u8,
    }

    impl View for Clock {
        type V = nat;

        closed spec fn view(&self) -> nat {
            (60 * self.h + self.m) as nat
        }
    }

    impl Clock {
        #[verifier::type_invariant]
        spec fn inv(self) -> bool
// END SPEC
        {
            &&& self.h < 24
            &&& self.m < 60
        }

        /* SKELETON · minutes
          Given (frozen, nothing to write): midnight, a literal whose fields are 0, and
          is_time_of_day, whose body asks for the invariant of self.
          1. Ask for the invariant of self: the same proof line (R2). Inside `mod clock` the closed
             view's body is known, so the goal is r == 60 * self.h + self.m, and with inv,
             r < 1440.
          2. Compute 60 * h + m in u16: widen each u8 field with `as u16` before the arithmetic,
             as R2 does with its inch field.
          Checkpoints. Without step 1: "postcondition not satisfied" on `r < 1440`. Without the
          widening, (60 * self.h + self.m) as u16: "possible arithmetic underflow/overflow" on
          the u8 arithmetic.
        */
// BEGIN SPEC
        pub fn midnight() -> (c: Clock)
            ensures c@ == 0,
        {
            Clock { h: 0, m: 0 }
        }

        // Given: the goal of inv, stated on the fields. It verifies once inv gives both bounds.
        fn is_time_of_day(&self)
            ensures
                self.h < 24,
                self.m < 60,
        {
            proof {
                use_type_invariant(self);
            }
        }

        pub fn minutes(&self) -> (r: u16)
            ensures
                r == self@,
                r < 1440,
// END SPEC
        {
            proof { use_type_invariant(self); }
            60 * (self.h as u16) + self.m as u16
        }

        /* SKELETON · advance
          1. Ask for the invariant of self, a `&mut` reference here (R4).
          2. The new time in minutes: the old one plus k, then % 1440 to wrap past midnight, all
             in u16 (23 * 60 + 59 + 1439 < 65536).                                           R4, W1
          3. Split it into hours t / 60 and minutes t % 60, each narrowed to u8 with `as u8`.    W1
          4. Assign the two fields (R5). Each assignment re-checks inv for the whole Clock, the
             other field still holding its old value.
          Checkpoints. Without step 1: "value may fail to meet its declared type invariant after
          assignment" on the first field assignment, with ✘ on the other field's bound (its old
          value is not known to be valid). Without the % 1440: the same error, with ✘ on
          the hours bound. With use_type_invariant(self) instead of R4's form: "this type is not
          a datatype".
        */
// BEGIN SPEC
        pub fn advance(&mut self, k: u16)
            requires k < 1440,
            ensures final(self)@ == (old(self)@ + k) % 1440,
// END SPEC
        {
            proof { use_type_invariant(&*self); }
            let t = (60 * (self.h as u16) + self.m as u16 + k) % 1440;
            // WHY: each assignment re-checks inv, so the other field's old bound must be known.
            self.h = (t / 60) as u8;
            self.m = (t % 60) as u8;
        }
    }
}

// Given: a client outside the module. It cannot see the fields, the view's body or inv; it
// verifies from the ensures of midnight, advance and minutes alone (R3).
// BEGIN SPEC
use clock::Clock;

fn client() {
    let mut c = Clock::midnight();
    c.advance(1000);
    c.advance(440);
    let r = c.minutes();
    assert(r == 0);
}
// END SPEC

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Which bounds do the hour and the minute of a time of day obey (R1)? minutes and advance both
    need them for self, and Verus hands them over only when asked (R2, R4).
H2. inv: one `&&&` line per field. minutes: use_type_invariant(self), then 60 * h + m computed in
    u16 (R2). advance: use_type_invariant(&*self) (R4), the wrapped total t in u16, then split it
    and assign both fields as W1 does; each assignment re-checks inv (R5).
H3. inv: &&& self.h < 24 &&& self.m < 60
    advance: let t = (60 * (self.h as u16) + self.m as u16 + k) % 1440; then the hours field gets
    t / 60 and the minutes field t % 60, both as u8.
*/
