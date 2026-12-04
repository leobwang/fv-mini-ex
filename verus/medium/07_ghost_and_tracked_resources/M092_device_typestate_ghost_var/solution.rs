// M092 | Device bring-up typestate with a ghost variable | 10-15 min | GhostVarAuth/GhostVar in an exec struct, Tracked<&mut GhostVar> parameters, update through borrow_mut, agree through borrow, typestate
// GOAL
//   A model of NVMe controller bring-up, reduced to two registers: AQA (Admin Queue Attributes;
//   here any nonzero value means "admin queues set up") and CC.EN (the enable bit of Controller
//   Configuration). Not modelled: the admin queue base addresses (ASQ/ACQ) and the wait for
//   CSTS.RDY after CC.EN is set. The device goes Reset -> Configured -> Enabled (DevState), and
//   back to Reset from any state. Ctrl holds the registers, a ghost log cmds of the admin
//   commands sent, and auth, the authority half of a vstd ghost variable. The driver holds the
//   other half, a GhostVar<DevState> token tok. The two halves have the same id (a Loc) and hold
//   the same value: tok@ is auth@@ (auth@ is the GhostVarAuth inside the Tracked field, auth@@
//   its value). wf() (frozen) says the registers encode that value. Implement new_ctrl (a Reset
//   controller and its token), configure (Reset -> Configured, writes AQA), enable (Configured
//   -> Enabled, sets CC.EN), reset (any state -> Reset, clears both registers) and submit_admin,
//   whose precondition is only that the token says Enabled: with no runtime check, it must
//   still prove that the registers were enabled.
//
// GUIDE
//   Entries R1–R3 and W1–W2: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   Each function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;
use vstd::resource::ghost_var::{GhostVarAuth, GhostVar};

verus! {

// BEGIN SPEC
enum DevState {
    Reset,
    Configured,
    Enabled,
}

struct Ctrl {
    aqa: u32,
    cc_en: bool,
    cmds: Ghost<Seq<u32>>,
    auth: Tracked<GhostVarAuth<DevState>>,
}

impl Ctrl {
    spec fn wf(&self) -> bool {
        match self.auth@@ {
            DevState::Reset => self.aqa == 0 && !self.cc_en,
            DevState::Configured => self.aqa != 0 && !self.cc_en,
            DevState::Enabled => self.aqa != 0 && self.cc_en,
        }
    }
}
// END SPEC

/* SKELETON · new_ctrl
  id() and @ of the two halves are closed vstd spec fns: what you know about them comes only
  from the ensures of GhostVarAuth's proof fns (new, update, agree). Here nothing exists yet:
  new_ctrl makes both halves and owns them until it returns.
  1. Make the pair with one `let tracked` of GhostVarAuth::<DevState>::new(..), taking the
     tuple apart in the pattern. Both halves get the value you pass and the same id.              R1
  2. Build the Ctrl literal with registers that encode that value, an empty ghost log and the
     authority wrapped as Tracked(..); return it with the token wrapped as Tracked(..).           R1
  Checkpoints (measured on the solution). The stub, whose token comes from a second pair:
  "postcondition not satisfied" on `r.1@.id() == r.0.auth@.id()` (two calls of new give ids the
  verifier knows nothing about). With the value DevState::Enabled and Reset registers:
  "postcondition not satisfied" on `r.0.wf()` and on `r.1@@ == DevState::Reset`. With a plain
  `let (auth, tok) = …` (no `tracked`): "cannot call function `…::new` with mode proof".
*/
// BEGIN SPEC
fn new_ctrl() -> (r: (Ctrl, Tracked<GhostVar<DevState>>))
    ensures
        r.0.wf(),
        r.1@.id() == r.0.auth@.id(),
        r.1@@ == DevState::Reset,
        r.0.cmds@ == Seq::<u32>::empty(),
// END SPEC
{
    let tracked (auth, tok) = GhostVarAuth::<DevState>::new(DevState::Reset);
    (Ctrl { aqa: 0, cc_en: false, cmds: Ghost(Seq::empty()), auth: Tracked(auth) }, Tracked(tok))
}

/* SKELETON · configure
  The authority sits in the Tracked field c.auth, behind &mut c: it cannot be moved out, only
  borrowed. The token tok is already a `&mut GhostVar` (from the Tracked(tok) pattern): pass it
  on as it is. Only update changes the shared value, and it needs both halves.
  1. In a `proof { }` block, update the value to Configured through the field: borrow the
     authority with .borrow_mut() and call update with tok. Its requires is the id equality
     you are given; its ensures keep both ids.                                                    R2
  2. Write AQA, so that the registers encode Configured again (W1 does both steps).               W1
  Checkpoints (measured on the solution). Without the update: "postcondition not satisfied" on
  `final(c).wf()` and on `final(tok)@ == DevState::Configured`. Without the AQA write: the same
  error on `final(c).wf()` and on `final(c).aqa == aqa`. With the update as a plain statement
  (no `proof { }`): "cannot call function `…::update` with mode proof". With `c.auth@.update(..)`:
  "cannot take mutable borrow of ghost-mode place" (`@` gives a spec copy). With
  `let Tracked(a) = c.auth;`: E0507 "cannot move out of `c.auth` which is behind a mutable
  reference"; its help line ("consider borrowing here": `&c.auth`) is E0507 again, "cannot move
  out of a shared reference". With `update(&mut tok, ..)`: E0596 "cannot borrow `tok` as
  mutable" (tok is already a mutable borrow).
*/
// BEGIN SPEC
fn configure(c: &mut Ctrl, Tracked(tok): Tracked<&mut GhostVar<DevState>>, aqa: u32)
    requires
        old(c).wf(),
        old(tok).id() == old(c).auth@.id(),
        old(tok)@ == DevState::Reset,
        aqa != 0,
    ensures
        final(c).wf(),
        final(c).auth@.id() == old(c).auth@.id(),
        final(tok).id() == old(tok).id(),
        final(tok)@ == DevState::Configured,
        final(c).aqa == aqa,
        final(c).cmds@ == old(c).cmds@,
// END SPEC
{
    proof { c.auth.borrow_mut().update(tok, DevState::Configured); }
    c.aqa = aqa;
}

/* SKELETON · enable
  The same setting as configure. The requires say nothing about AQA, and AQA must not change,
  yet wf() at Enabled needs it nonzero: update's ensures also say what the two halves held
  before the call, and with old(c).wf() that gives the old AQA.
  1. In a `proof { }` block, update the value to Enabled through c.auth.borrow_mut().             R2
  2. Set CC.EN. Nothing else: AQA is already right.                                               W1
  Checkpoints (measured on the solution). Without the update: "postcondition not satisfied" on
  `final(c).wf()` and on `final(tok)@ == DevState::Enabled`. Without setting CC.EN: the same
  error on `final(c).wf()` only.
*/
// BEGIN SPEC
fn enable(c: &mut Ctrl, Tracked(tok): Tracked<&mut GhostVar<DevState>>)
    requires
        old(c).wf(),
        old(tok).id() == old(c).auth@.id(),
        old(tok)@ == DevState::Configured,
    ensures
        final(c).wf(),
        final(c).auth@.id() == old(c).auth@.id(),
        final(tok).id() == old(tok).id(),
        final(tok)@ == DevState::Enabled,
        final(c).aqa == old(c).aqa,
        final(c).cmds@ == old(c).cmds@,
// END SPEC
{
    // WHY: update's ensures also give old(c).auth@@ == Configured, so old(c).wf() gives aqa != 0.
    proof { c.auth.borrow_mut().update(tok, DevState::Enabled); }
    c.cc_en = true;
}

/* SKELETON · reset
  The same setting as configure, but the requires say nothing about the token's value: the
  device may be in any state. update does not need to know it (its only requires is the id
  equality), and wf() at Reset fixes both registers whatever they held before.
  1. In a `proof { }` block, update the value to Reset through c.auth.borrow_mut().               R2
  2. Clear both registers: AQA to 0 and CC.EN off.                                                W1
  Checkpoints (measured on the solution). Without the update: "postcondition not satisfied" on
  `final(c).wf()` and on `final(tok)@ == DevState::Reset`. Without the AQA write: the same error
  on `final(c).wf()` and on `final(c).aqa == 0`, with ✘ on `(mut_ref_future(old(c))).aqa == 0`
  in the Reset branch of wf(). Without clearing CC.EN: the same on `final(c).wf()` and on
  `!final(c).cc_en`. An extra agree before the update is harmless but not needed.
*/
// BEGIN SPEC
fn reset(c: &mut Ctrl, Tracked(tok): Tracked<&mut GhostVar<DevState>>)
    requires
        old(c).wf(),
        old(tok).id() == old(c).auth@.id(),
    ensures
        final(c).wf(),
        final(c).auth@.id() == old(c).auth@.id(),
        final(tok).id() == old(tok).id(),
        final(tok)@ == DevState::Reset,
        final(c).aqa == 0,
        !final(c).cc_en,
        final(c).cmds@ == old(c).cmds@,
// END SPEC
{
    proof { c.auth.borrow_mut().update(tok, DevState::Reset); }
    c.aqa = 0;
    c.cc_en = false;
}

/* SKELETON · submit_admin
  tok is only a shared borrow here (`&GhostVar`): it can be read and compared, not updated.
  Nothing ties tok@ to c.auth@@ until you ask: the requires say what the token holds, wf() talks
  about the authority, and the first ensures is about the registers.
  1. In a `proof { }` block, make the authority agree with the token: borrow it out of the field
     with .borrow() (a shared borrow is enough) and call agree with tok. Then old(c).wf() turns
     "Enabled" into facts about the registers.                                               R3 → W2
  2. Append cmd to the ghost log: assign c.cmds a new Ghost(..) value (last Cheatsheet row).
  Checkpoints (measured on the solution). Without the agree: "postcondition not satisfied" on
  `old(c).cc_en && old(c).aqa != 0`, with ✘ on `(mut_ref_current(old(c))).cc_en`. Testing the
  registers at run time instead (`if c.cc_en && c.aqa != 0 { … }`): the same error, and the log
  clause fails too, on the path where the test is false. With `c.auth@.agree(tok)`: "expression
  has mode spec, expected mode proof". Without the log update: "postcondition not satisfied" on
  `final(c).cmds@ == old(c).cmds@.push(cmd)`.
*/
// BEGIN SPEC
fn submit_admin(c: &mut Ctrl, Tracked(tok): Tracked<&GhostVar<DevState>>, cmd: u32)
    requires
        old(c).wf(),
        tok.id() == old(c).auth@.id(),
        tok@ == DevState::Enabled,
    ensures
        old(c).cc_en && old(c).aqa != 0,
        final(c).wf(),
        final(c).auth@.id() == old(c).auth@.id(),
        final(c).aqa == old(c).aqa,
        final(c).cc_en == old(c).cc_en,
        final(c).cmds@ == old(c).cmds@.push(cmd),
// END SPEC
{
    // WHY: without agree, the token's Enabled says nothing about c.auth@@, hence the registers.
    proof { c.auth.borrow().agree(tok); }
    c.cmds = Ghost(c.cmds@.push(cmd));
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The token and c.auth are two halves of one ghost variable. Making one is R1; changing its
    value needs both halves (update, R2), but not its old value; reading what one half says
    about the other is agree (R3). wf() then turns the authority's value into facts about the
    registers.
H2. new_ctrl: ONE call of new gives both halves. configure, enable and reset: update through
    c.auth.borrow_mut() inside proof { }, then write the registers that the new state's wf()
    case needs (W1); reset writes both. submit_admin: agree through c.auth.borrow() inside
    proof { } (R3), then extend the log.
H3. new_ctrl:     let tracked (auth, tok) = GhostVarAuth::<DevState>::new(DevState::Reset);
    configure:    proof { c.auth.borrow_mut().update(tok, DevState::Configured); }
    submit_admin: proof { c.auth.borrow().agree(tok); }
*/
