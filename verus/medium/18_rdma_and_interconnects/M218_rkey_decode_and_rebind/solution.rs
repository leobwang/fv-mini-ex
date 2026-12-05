// M218 | R_Key decode and stale-key rejection | 15-20 min | >> and & bridged to / and % by (bit_vector), bit_vector with requires, narrowing casts, u8 wrapping_add with a ghost nat generation, struct well-formedness kept by &mut self, Ghost field update, Vec::set of a struct, overflow-safe bounds
// GOAL
//   Model: InfiniBand Architecture Vol 1, RC (reliable connected) transport only; this problem is
//   the responder's check of an RDMA WRITE (the requester writes straight into the responder's
//   memory) against a table of memory regions (MRs: registered byte ranges), and the
//   re-registration of one slot. Every WRITE carries an R_Key (remote key): a u32 laid out like an
//   mlx5 memory key, (index << 8) | key byte, a 24-bit slot index above an 8-bit key byte, so
//   index_of(rkey) = rkey / 256 and key_of(rkey) = rkey % 256. MrTable holds the slots mrs and, as
//   ghost state, gens[i]: how many times slot i has been bound. The frozen wf says, with >> and &
//   as a driver reads it, that slot i's stored R_Key has index i and key byte gens[i] % 256. An
//   R_Key is current when its index is a slot and its key byte is that slot's gens % 256.
//   check returns Ok exactly when rkey is current, and its slot's MR allows remote writes and
//   holds [addr, addr + n) ([a, b) = bytes a to b - 1); otherwise RemoteAccessError (the NAK, a
//   negative acknowledgement that refuses the WRITE).
//   rebind gives slot idx a new range and permission, adds 1 to gens[idx], and must store an R_Key
//   that keeps wf. Stale-key rejection: the R_Key the slot stored before, which a requester may
//   still hold, is not current afterwards. That is proved for one rebind only. The key byte has
//   8 bits, so 256 rebinds bring an old key byte back; no longer window is claimed here.
//
// GUIDE
//   Entries R1–R6 and worked combinations W1–W2: one per construct, each an experiment (toggle
//   its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The two functions below have SKELETONs: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// BEGIN SPEC
struct Mr {
    base: u64,
    len: u64,
    rkey: u32,
    remote_write: bool,
}

enum Status {
    Ok,
    RemoteAccessError,
}

spec fn index_of(rkey: u32) -> int {
    rkey as int / 256
}

spec fn key_of(rkey: u32) -> int {
    rkey as int % 256
}

struct MrTable {
    mrs: Vec<Mr>,
    gens: Ghost<Seq<nat>>,
}
// END SPEC

impl MrTable {
// BEGIN SPEC
    spec fn wf(&self) -> bool {
        &&& self.mrs.len() <= 0x100_0000
        &&& self.gens@.len() == self.mrs.len()
        &&& forall|i: int| 0 <= i < self.mrs.len() ==>
                (#[trigger] self.mrs[i]).rkey >> 8 == i && self.mrs[i].rkey & 0xFF == self.gens@[i] % 256
    }

    spec fn current(&self, rkey: u32) -> bool {
        index_of(rkey) < self.mrs.len() && key_of(rkey) == self.gens@[index_of(rkey)] % 256
    }
// END SPEC

    /* SKELETON · check
      1. Decode as the NIC does: i = (rkey >> 8) as usize, and the key byte rkey & 0xFF. The
         ordinary solver does not know what >> and & compute, while the spec reads rkey with
         / 256 and % 256. One bit_vector assert says the shift and the mask are exactly those.
         (Decoding with rkey / 256 and rkey % 256 also verifies here, without the assert;
         rebind is where the bridge cannot be avoided.)                                       R1
      2. If i is not a slot (i >= self.mrs.len()), return RemoteAccessError. Otherwise read
         mr = &self.mrs[i]. (u32 as usize always fits, so this cast needs nothing.)
      3. Return RemoteAccessError if the key bytes differ, the permission is off, or
         [addr, addr + n) is not inside the MR. Compare the key bytes as mr.rkey & 0xFF against
         rkey & 0xFF: wf says the first is gens[i] % 256. Write the range test so no exec + or -
         can overflow: addr < mr.base first, then n > mr.len, then compare addr - mr.base with
         mr.len - n.                                                                         R2
      4. Otherwise return Ok.
      Checkpoints. Without step 1's assert: "postcondition not satisfied" on the <==> clause.
      Range test written as addr + n > mr.base + mr.len: "possible arithmetic
      underflow/overflow" on addr + n and on mr.base + mr.len. Key bytes compared as
      mr.rkey % 256 against rkey % 256: "postcondition not satisfied" on the <==> clause,
      because wf states the stored byte with &, not %. (In all three the note "not all errors
      may have been reported" is harmless.)
    */
// BEGIN SPEC
    fn check(&self, rkey: u32, addr: u64, n: u64) -> (st: Status)
        requires
            self.wf(),
            n > 0,
        ensures
            st is Ok <==> (self.current(rkey) && {
                let mr = self.mrs[index_of(rkey)];
                mr.remote_write && mr.base <= addr && addr + n <= mr.base + mr.len
            }),
// END SPEC
    {
        let i = (rkey >> 8) as usize;
        proof {
            // WHY: >> and & mean nothing to the ordinary solver, and the spec reads rkey with / and %.
            assert(rkey >> 8 == rkey / 256 && rkey & 0xFF == rkey % 256) by (bit_vector);
        }
        if i >= self.mrs.len() {
            return Status::RemoteAccessError;
        }
        let mr = &self.mrs[i];
        // WHY: & 0xFF on both sides: wf states the stored key byte with &, as gens[i] % 256.
        if mr.rkey & 0xFF != rkey & 0xFF || !mr.remote_write || addr < mr.base || n > mr.len
            || addr - mr.base > mr.len - n {
            return Status::RemoteAccessError;
        }
        Status::Ok
    }

    /* SKELETON · rebind
      1. Read the old R_Key, k0 = self.mrs[idx].rkey, and state R1's bridge for k0. The last
         ensures applies current (written with / and %) to this key, and wf describes it only
         with >> and &, so here the bridge is needed whatever the exec code looks like.        R1
      2. The old key byte as a u8: k = (k0 & 0xFF) as u8. This narrowing cast is exact with no
         further bit fact: wf says the byte is gens[idx] % 256, which is below 256.            R3
      3. The next key byte: k.wrapping_add(1), that is (k + 1) % 256, which the verifier then
         knows is (gens[idx] + 1) % 256.                                                      R4
      4. The new R_Key: a = idx as u32 (exact: wf bounds the table by 2^24 slots), then
         r = (a << 8) | (k2 as u32). One bit_vector assert gives r >> 8 == a and r & 0xFF == k2.
         It sees only its own requires, so they must bound a and say what r is.            R5 W1
      5. Store the new Mr with self.mrs.set, then give gens a new Ghost value: the old gens with
         entry idx plus 1. The other slots keep their entries, so wf's forall holds there by
         itself.                                                                           R6 W2
      Checkpoints. Without step 1's assert: "postcondition not satisfied" on the
      !final(self).current(..) clause. Without step 4's assert: "postcondition not satisfied"
      on final(self).wf(). Step 4's assert without a < 0x100_0000, or without
      r == (a << 8) | (k2 as u32), in its requires: "bitvector assertion not satisfied". Step 4's
      assert without by (bit_vector): "assertion failed". k + 1 instead of wrapping_add:
      "possible arithmetic underflow/overflow" on k + 1. Without the gens update: "postcondition
      not satisfied" on final(self).wf() and on the final(self).gens@ clause (the note "not all
      errors may have been reported" is harmless).
    */
// BEGIN SPEC
    fn rebind(&mut self, idx: usize, base: u64, len: u64, remote_write: bool)
        requires
            old(self).wf(),
            idx < old(self).mrs.len(),
        ensures
            final(self).wf(),
            final(self).mrs.len() == old(self).mrs.len(),
            final(self).gens@ == old(self).gens@.update(idx as int, old(self).gens@[idx as int] + 1),
            final(self).mrs[idx as int].base == base,
            final(self).mrs[idx as int].len == len,
            final(self).mrs[idx as int].remote_write == remote_write,
            forall|j: int| 0 <= j < old(self).mrs.len() && j != idx ==> final(self).mrs[j] == old(self).mrs[j],
            !final(self).current(old(self).mrs[idx as int].rkey),
// END SPEC
    {
        let k0 = self.mrs[idx].rkey;
        proof {
            // WHY: the last ensures reads k0 with / and % (current); wf gives it only with >> and &.
            assert(k0 >> 8 == k0 / 256 && k0 & 0xFF == k0 % 256) by (bit_vector);
        }
        // WHY: exact without a further bit fact: wf says this byte is gens[idx] % 256 < 256.
        let k = (k0 & 0xFF) as u8;
        // WHY: k + 1 overflows at 255; wrapping_add is (k + 1) % 256 == (gens[idx] + 1) % 256.
        let k2 = k.wrapping_add(1);
        let a = idx as u32;
        let r = (a << 8) | (k2 as u32);
        proof {
            // WHY: the bit-vector solver sees only these requires: the bound on a and what r is.
            assert(r >> 8 == a && r & 0xFF == k2) by (bit_vector)
                requires a < 0x100_0000, r == (a << 8) | (k2 as u32);
        }
        self.mrs.set(idx, Mr { base, len, rkey: r, remote_write });
        self.gens = Ghost(self.gens@.update(idx as int, self.gens@[idx as int] + 1));
    }
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. check: decode the R_Key with >> and &, and tell the verifier what they compute (R1); then
    test the slot, the key byte, the permission and the range, returning the error first (R2).
    rebind: bridge the old R_Key the same way (R1), take its key byte (R3), step it mod 256 (R4),
    pack it under the slot index (R5, as W1), store the entry and bump the ghost generation (R6,
    as W2).
H2. check: one bit_vector assert that rkey >> 8 is rkey / 256 and rkey & 0xFF is rkey % 256.
    Compare key bytes with & 0xFF on both sides, so wf's form meets the decoded one.
    rebind: the same assert for k0 = the old R_Key; k = (k0 & 0xFF) as u8,
    k2 = k.wrapping_add(1), r = ((idx as u32) << 8) | (k2 as u32); a bit_vector assert whose
    requires bound idx below 2^24 and state r; then set and the Ghost.
H3. assert(rkey >> 8 == rkey / 256 && rkey & 0xFF == rkey % 256) by (bit_vector);
    if mr.rkey & 0xFF != rkey & 0xFF || !mr.remote_write || addr < mr.base || n > mr.len
        || addr - mr.base > mr.len - n { return Status::RemoteAccessError; }
    let k0 = self.mrs[idx].rkey;
    assert(k0 >> 8 == k0 / 256 && k0 & 0xFF == k0 % 256) by (bit_vector);
    let a = idx as u32;  let r = (a << 8) | (k2 as u32);
    assert(r >> 8 == a && r & 0xFF == k2) by (bit_vector)
        requires a < 0x100_0000, r == (a << 8) | (k2 as u32);
    self.mrs.set(idx, Mr { base, len, rkey: r, remote_write });
    self.gens = Ghost(self.gens@.update(idx as int, self.gens@[idx as int] + 1));
*/
