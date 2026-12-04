// H144 | ELF loader: copy segments and zero bss | 1-2 h | vec![0u8; n] and Vec::set, recursive last-segment spec over a Seq of structs, prefix unfolding with =~=, induction over a prefix length, two-zone frame invariant with old() on &mut, restated bounds for u64 index arithmetic, assert forall with a lemma call, milestones
// GOAL
//   Linux's load_elf_binary loads each PT_LOAD (loadable segment) program header of a program:
//   the segment's file part comes from the ELF file, and the rest of its memory range (the bss)
//   is zero. Model: PT_LOAD headers only, so there is no p_type field; an ELF64 program header
//   ph[i] keeps five fields: p_offset (where the segment's bytes start in the file), p_vaddr
//   (its first address), p_filesz (how many bytes come from the file), p_memsz (its size in
//   memory) and p_flags (PF_X = 1, PF_W = 2, PF_R = 4). The file is the Vec<u8> file. Segment
//   p's memory range is [p_vaddr, p_vaddr + p_memsz) (in_mem); its first p_filesz bytes are
//   the file part (in_file), and the rest is bss. round_down(x) and round_up(x) round to a
//   multiple of the page size 4096. valid(ph, file_len) is M260's header check (ELF PT_LOAD
//   header checks), restated here over file_len: int with the page rounding inlined: per
//   segment, 0 < p_memsz, p_filesz <= p_memsz, p_offset + p_filesz <= file_len, p_vaddr +
//   p_memsz <= TASK_SIZE = 0x7fff_ffff_f000 (x86-64 TASK_SIZE_MAX), p_vaddr % 4096 == p_offset
//   % 4096, and not both PF_W and PF_X; for i < j, round_up(end of segment i) <=
//   round_down(p_vaddr of segment j) (ascending, no shared page). valid is this track's
//   stricter check: Linux itself loads W+X segments and maps consecutive segments without a
//   shared-page test. The image is a flat buffer of the user addresses [0, IMG_LEN), IMG_LEN =
//   65536, and every segment fits in it (fits_image). image_byte(ph, file, a) is the frozen
//   meaning of the image at address a: the LAST segment whose memory range holds a decides,
//   with its file byte file[p_offset + (a - p_vaddr)] in the file part and 0 in the bss; no
//   segment: 0. load(ph, file) returns the image, mem[a] == image_byte at every a < IMG_LEN. A
//   named subset of Linux: the headers are assumed to pass valid (requires), segments are
//   copied byte by byte into one buffer instead of being mapped page by page, and there is no
//   brk, interpreter or relocation. Exec arithmetic must not overflow u64.
//
// GUIDE
//   Entries R1–R7 and worked combinations W1–W2, each an experiment (toggle its step, see the
//   error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used, milestones
//   included. Try a checkpoint on a copy, checked with `./check -v --scratch <copy>`.

use vstd::prelude::*;

verus! {

/* SKELETON · load
  Given (frozen): the model above. The three milestones below load (optional: change or
  delete) split the proof: copy_segment, lemma_prefix_step, lemma_bss_zero. Work bottom-up.
  1. copy_segment (milestone): one for loop over j in 0..p.p_filesz that sets mem[p_vaddr + j]
     to file[p_offset + j]. Its invariant restates both bounds of the requires, so the two
     u64 sums cannot overflow and both indices are legal (R2); keeps mem's length; and holds a
     two-zone frame: the bytes copied so far are the file bytes, every other byte is still
     old(mem)'s (R3, W1).                                                               R1 R2 R3
  2. lemma_prefix_step (milestone): image_byte on a prefix one segment longer, unfolded at its
     last segment (R4).                                                                     R4
  3. lemma_bss_zero (milestone): an address in segment i's memory range lies in no earlier
     segment (valid's page-rounded order gives that with no step, R6), so the image of the
     first i segments is 0 there. Induction on i itself breaks: at i - 1 the address is not in
     segment i - 1. Prove a helper by induction over its own prefix length (R5) and call it.
                                                                                         R5 R6
  4. load: start from vec![0u8; IMG_LEN as usize], so every gap and bss byte is already 0
     (R1). One for loop over the segments: let p = ph[i]; copy_segment(&mut mem, file, p).
     Invariant: the two requires restated (copy_segment and lemma_bss_zero need them), mem's
     length, and the key clause: at every address, mem is the image of the segments applied so
     far. After the copy, a proof { } block re-proves the key clause one segment further: an
     assert forall over the addresses (R7) that calls lemma_prefix_step and, at a bss byte of
     p, lemma_bss_zero (W2).                                                               R1 R7
  5. After the loop the prefix of all segments is ph@ itself: one =~= (M037).
  Checkpoints. Without the restated valid(..) in load's invariant: "precondition not
  satisfied" at copy_segment and at lemma_bss_zero. Without the restated fits_image clause:
  "precondition not satisfied" at copy_segment (the p_vaddr + p_filesz <= IMG_LEN clause).
  Without mem's length in load's invariant: "postcondition not satisfied" on the length clause
  and "precondition not satisfied" at copy_segment. Without the lemma_prefix_step call, or
  without the lemma_bss_zero call: "assertion failed" on the assert forall. Calling
  lemma_bss_zero at every address (no bss test): "precondition not satisfied" on its in_mem
  clause. Without step 5: "postcondition not satisfied" on the image clause. In copy_segment,
  without the restated p_vaddr bound: "possible arithmetic underflow/overflow" on
  `p.p_vaddr + j` and "precondition not satisfied" at mem.set; without mem's length:
  "invariant not satisfied at end of loop body" on the frame, "postcondition not satisfied" on
  the length clause and "precondition not satisfied" at mem.set. lemma_bss_zero by induction
  on i (`decreases i`, calling itself at i - 1): "precondition not satisfied" on its in_mem
  clause.
*/
// BEGIN SPEC
pub const TASK_SIZE: u64 = 0x0000_7fff_ffff_f000;  // x86-64 TASK_SIZE_MAX = 2^47 - 4096

pub const IMG_LEN: u64 = 65536;

pub const PF_X: u32 = 1;

pub const PF_W: u32 = 2;

pub const PF_R: u32 = 4;

#[derive(Clone, Copy)]
pub struct Phdr {
    pub p_offset: u64,
    pub p_vaddr: u64,
    pub p_filesz: u64,
    pub p_memsz: u64,
    pub p_flags: u32,
}

pub open spec fn round_down(x: int) -> int {
    (x / 4096) * 4096
}

pub open spec fn round_up(x: int) -> int {
    ((x + 4095) / 4096) * 4096
}

pub open spec fn seg_ok(p: Phdr, file_len: int) -> bool {
    &&& 0 < p.p_memsz
    &&& p.p_filesz <= p.p_memsz
    &&& p.p_offset + p.p_filesz <= file_len
    &&& p.p_vaddr + p.p_memsz <= TASK_SIZE
    &&& p.p_vaddr % 4096 == p.p_offset % 4096
    &&& !((p.p_flags & PF_W) != 0 && (p.p_flags & PF_X) != 0)
}

pub open spec fn valid(ph: Seq<Phdr>, file_len: int) -> bool {
    &&& forall|i: int| 0 <= i < ph.len() ==> seg_ok(#[trigger] ph[i], file_len)
    &&& forall|i: int, j: int| #![trigger ph[i], ph[j]]
            0 <= i < j < ph.len() ==> round_up(ph[i].p_vaddr + ph[i].p_memsz) <= round_down(ph[j].p_vaddr as int)
}

// segment p lies inside the image [0, IMG_LEN)
pub open spec fn fits_image(p: Phdr) -> bool {
    p.p_vaddr + p.p_memsz <= IMG_LEN
}

// a is in the file part of segment p: [p_vaddr, p_vaddr + p_filesz)
pub open spec fn in_file(p: Phdr, a: int) -> bool {
    p.p_vaddr <= a < p.p_vaddr + p.p_filesz
}

// a is in the memory range of segment p: [p_vaddr, p_vaddr + p_memsz), file part then bss
pub open spec fn in_mem(p: Phdr, a: int) -> bool {
    p.p_vaddr <= a < p.p_vaddr + p.p_memsz
}

// the image byte at address a: the last segment whose memory range holds a decides
pub open spec fn image_byte(ph: Seq<Phdr>, file: Seq<u8>, a: int) -> u8
    decreases ph.len(),
{
    if ph.len() == 0 {
        0
    } else {
        let p = ph.last();
        if in_mem(p, a) {
            if in_file(p, a) { file[p.p_offset + (a - p.p_vaddr)] } else { 0 }
        } else {
            image_byte(ph.drop_last(), file, a)
        }
    }
}

fn load(ph: &Vec<Phdr>, file: &Vec<u8>) -> (mem: Vec<u8>)
    requires
        valid(ph@, file.len() as int),
        forall|i: int| 0 <= i < ph.len() ==> fits_image(#[trigger] ph[i]),
    ensures
        mem.len() == IMG_LEN,
        forall|a: int| 0 <= a < IMG_LEN ==> #[trigger] mem[a] == image_byte(ph@, file@, a),
// END SPEC
{
    // WHY: a zeroed start makes every gap and bss byte right already; only file parts are copied
    let mut mem: Vec<u8> = vec![0u8; IMG_LEN as usize];
    for i in 0..ph.len()
        invariant
            valid(ph@, file.len() as int),
            forall|k: int| 0 <= k < ph.len() ==> fits_image(#[trigger] ph[k]),
            mem.len() == IMG_LEN,
            forall|a: int| 0 <= a < IMG_LEN ==> #[trigger] mem[a] == image_byte(ph@.subrange(0, i as int), file@, a),
    {
        let p = ph[i];
        copy_segment(&mut mem, file, p);
        proof {
            assert forall|a: int| 0 <= a < IMG_LEN implies #[trigger] mem[a] == image_byte(ph@.subrange(0, i + 1), file@, a) by {
                lemma_prefix_step(ph@, file@, i as int, a);
                if in_mem(p, a) && !in_file(p, a) {
                    lemma_bss_zero(ph@, file@, i as int, a);
                }
            }
        }
    }
    assert(ph@.subrange(0, ph.len() as int) =~= ph@);
    mem
}

// MILESTONE (optional: change or delete)
// Copy the file part of segment p into mem; every other byte keeps its old value.
fn copy_segment(mem: &mut Vec<u8>, file: &Vec<u8>, p: Phdr)
    requires
        old(mem).len() == IMG_LEN,
        p.p_vaddr + p.p_filesz <= IMG_LEN,
        p.p_offset + p.p_filesz <= file.len(),
    ensures
        final(mem).len() == IMG_LEN,
        forall|a: int| 0 <= a < IMG_LEN ==> #[trigger] final(mem)[a] == if in_file(p, a) {
            file@[p.p_offset + (a - p.p_vaddr)]
        } else {
            old(mem)[a]
        },
{
    for j in 0..p.p_filesz
        invariant
            p.p_vaddr + p.p_filesz <= IMG_LEN,  // WHY: loop isolation; `p.p_vaddr + j` needs it
            p.p_offset + p.p_filesz <= file.len(),
            mem.len() == IMG_LEN,
            forall|a: int| 0 <= a < IMG_LEN ==> #[trigger] mem[a] == if p.p_vaddr <= a < p.p_vaddr + j {
                file@[p.p_offset + (a - p.p_vaddr)]
            } else {
                old(mem)[a]
            },
    {
        mem.set((p.p_vaddr + j) as usize, file[(p.p_offset + j) as usize]);
    }
}

// MILESTONE (optional: change or delete)
// The image of the first i + 1 segments, unfolded at segment i.
proof fn lemma_prefix_step(ph: Seq<Phdr>, file: Seq<u8>, i: int, a: int)
    requires
        0 <= i < ph.len(),
    ensures
        image_byte(ph.subrange(0, i + 1), file, a) == if in_mem(ph[i], a) {
            if in_file(ph[i], a) { file[ph[i].p_offset + (a - ph[i].p_vaddr)] } else { 0 }
        } else {
            image_byte(ph.subrange(0, i), file, a)
        },
{
    assert(ph.subrange(0, i + 1).drop_last() =~= ph.subrange(0, i));
}

// A helper for lemma_bss_zero: no segment among the first m holds a, so their image is 0 at a.
// WHY: the induction runs over m, its own parameter; lemma_bss_zero's i cannot step down.
proof fn lemma_uncovered(s: Seq<Phdr>, file: Seq<u8>, m: int, a: int)
    requires
        0 <= m <= s.len(),
        forall|k: int| 0 <= k < m ==> !in_mem(#[trigger] s[k], a),
    ensures
        image_byte(s.subrange(0, m), file, a) == 0,
    decreases m,
{
    if m > 0 {
        assert(s.subrange(0, m).drop_last() =~= s.subrange(0, m - 1));
        lemma_uncovered(s, file, m - 1, a);
    }
}

// MILESTONE (optional: change or delete)
// A byte of segment i's memory range is 0 in the image of the segments before it.
proof fn lemma_bss_zero(ph: Seq<Phdr>, file: Seq<u8>, i: int, a: int)
    requires
        valid(ph, file.len() as int),
        0 <= i < ph.len(),
        in_mem(ph[i], a),
    ensures
        image_byte(ph.subrange(0, i), file, a) == 0,
{
    lemma_uncovered(ph, file, i, a);
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Start from a zeroed image (R1) and copy only the file parts: bss and gaps are then 0 by
    themselves. The outer loop's key invariant says mem is the image of the first i segments
    at every address; each pass is W2's argument, plus the bss case.
H2. copy_segment is W1 on the image (R2's restated bounds, R3's two-zone frame).
    lemma_prefix_step is R4. lemma_bss_zero: induction on i fails, because the address is in
    segment i and not in segment i - 1. Prove a helper by induction on a prefix length m whose
    requires is "no segment among the first m holds a" (R5), and call it at m = i: that
    requires holds with no step (R6).
H3. Outer invariant: valid(ph@, file.len() as int), the fits_image forall, mem.len() == IMG_LEN,
        forall|a: int| 0 <= a < IMG_LEN ==> #[trigger] mem[a] == image_byte(ph@.subrange(0, i as int), file@, a),
    Helper: proof fn lemma_uncovered(s: Seq<Phdr>, file: Seq<u8>, m: int, a: int)
        requires 0 <= m <= s.len(), forall|k: int| 0 <= k < m ==> !in_mem(#[trigger] s[k], a),
        ensures image_byte(s.subrange(0, m), file, a) == 0, decreases m,
    Proof block after copy_segment:
        assert forall|a: int| 0 <= a < IMG_LEN implies #[trigger] mem[a] == image_byte(ph@.subrange(0, i + 1), file@, a) by {
            lemma_prefix_step(ph@, file@, i as int, a);
            if in_mem(p, a) && !in_file(p, a) { lemma_bss_zero(ph@, file@, i as int, a); }
        }
*/
