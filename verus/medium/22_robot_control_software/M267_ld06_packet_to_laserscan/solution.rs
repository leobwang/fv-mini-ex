// M267 | LD06 LiDAR packet into LaserScan bins | 15-20 min | little-endian u16 fields in a slice, circular angle difference, nonlinear product bound, in-place Vec fold against a per-bin recursive spec
// GOAL
//   Parse one data packet of the LDROBOT LD06, a spinning 2-D laser range finder, and merge its 12
//   distance readings into a 360-bin scan, after the ROS 2 driver ldlidar_stl_ros2. A packet b has
//   47 bytes, and its 16-bit fields are little-endian (low byte first):
//     [0] = 0x54, [1] = 0x2C     header             [42..44) end angle, of point 11
//     [2..4)   motor speed                          [44..46) timestamp
//     [4..6)   start angle, of point 0              [46]     CRC8 checksum
//     [6..42)  points 0 to 11, 3 bytes each: distance in mm (16 bits), then intensity (8 bits)
//   Angles are in units of 0.01 degree, so a full turn is 36000 and valid angles are below that.
//   The points are evenly spaced from start to end in the direction of growing angle, and may cross
//   the seam from 35999 to 0. Example: start 35900 and end 100 span 200 units (2 degrees); point 5
//   is at 35990 (bin 359) and point 6 at 36009, that is 9 (bin 0).
//   scan is the ranges array of a sensor_msgs/LaserScan: scan[k] is the nearest distance seen so far
//   in the 1-degree bin k (angles 100 * k up to 100 * k + 99), and 0xFFFF means no return. The
//   caller fills it with 0xFFFF and then adds the packets of one revolution.
//   Subset modeled: speed, intensity, timestamp and checksum are not read. Distances stay integers in
//   mm (the driver converts them to float meters). Only the final angle of a point is rounded down, to
//   0.01 degree; the driver first truncates the step between two points to 0.01 degree, then uses
//   floats. The 360 bins are fixed and run in the sensor's own direction (clockwise); the driver sizes
//   the scan by the number of points and by default mirrors it. Here a distance of 0 is invalid
//   whatever the intensity; the driver also wants intensity 0.
//   add_packet returns whether it accepted the packet (packet_ok: long enough, right header, valid
//   angles). If so, every bin k holds the minimum of its old value and the distances of the points
//   in bin k, where distance 0 means "invalid" and is skipped. If not, scan is unchanged. The bytes
//   come from a serial port, so nothing is assumed about them.
//
// GUIDE
//   Entries R1–R7: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.rs        run the experiments; save to re-verify ("Watch Verus" task)
//   The function below has a SKELETON: the order in which those entries are used.

use vstd::prelude::*;

verus! {

// The little-endian 16-bit number at byte offset off.
fn read16(b: &[u8], off: usize) -> (r: u16)
    requires
        off + 1 < b.len(),
    ensures
        r == le16(b@, off as int),
{
    b[off] as u16 + 256 * (b[off + 1] as u16)
}

/* SKELETON · add_packet
  1. Write a helper fn above the spec that reads the 16-bit field at a byte offset: its requires
     put both bytes in the slice, its ensures tie the result to le16.                         R2
  2. Reject a bad packet with early returns, before anything touches scan: the length test comes
     first, then the two header bytes, then the two angles.                               R1, R2
  3. The unsigned circular difference from start to end, in a type with room for the sum.     R3
  4. One loop over the 12 points. Invariants:
       scan[k] == … for every bin k     each bin is right for the points merged so far        R7
       scan.len() == …                  a loop that writes scan forgets even its length       R6
       the facts from before the loop that the body uses: work out which ones                 R5
  5. In the body: read the point's distance, compute its angle as in point_angle, then its bin.
     One product here has two variable factors, so bound it first.                            R4
     Overwrite the bin only when the spec says the new distance wins.                         R6
     Nothing else to prove: Verus unfolds bin_min by one point per pass by itself.            R7
  Checkpoints.
  - Header bytes tested before the length: "precondition not met: index in bounds for this access"
    on both reads. Helper without its ensures: "postcondition not satisfied" on `ok <==> …`, and
    invariant errors in the loop.
  - `end - start` for the difference: "possible arithmetic underflow/overflow", with
    `0 <= end - start ✘` in the tree. The same error if the angles stay u16 and 36000 is added.
  - Without the bound on the product: "possible arithmetic underflow/overflow" on the angle's line.
    The tree marks the product: `… < 4294967296 ✘` in u32.
  - Without the last `% 36000`: "precondition not satisfied" where scan is read and written.
  - Without the invariant on the length of scan: the same, and "postcondition not satisfied" on
    `final(scan).len() == 360`.
  - Without the invariant on the bins: "postcondition not satisfied" on the `ok ==> forall …` clause.
  - A pre-loop fact missing from the invariants: an error at the line of the body that relied on
    it, or only "invariant not satisfied at end of loop body" on the bins, whose spec computes the
    same values from the bytes.
  - Distance 0 not skipped, or the bin overwritten without a comparison: "invariant not satisfied at
    end of loop body" on the bins.
  (Try a checkpoint on a copy of this file: tools/check-file <copy>.)
*/
// BEGIN SPEC
// The little-endian 16-bit number at byte offset off of the packet b.
spec fn le16(b: Seq<u8>, off: int) -> int {
    b[off] + 256 * b[off + 1]
}

// The packets that are accepted. Offset 4 holds the start angle, offset 42 the end angle.
spec fn packet_ok(b: Seq<u8>) -> bool {
    &&& b.len() >= 47
    &&& b[0] == 0x54
    &&& b[1] == 0x2C
    &&& le16(b, 4) < 36000
    &&& le16(b, 42) < 36000
}

// The angle of point i, in 0.01 degree: 12 points, evenly spaced from start to end, going up and
// across the 360-degree seam when end < start.
spec fn point_angle(start: int, end: int, i: int) -> int {
    (start + (end - start + 36000) % 36000 * i / 11) % 36000
}

// Point i of the packet: its distance in mm (0 = invalid) and its 1-degree bin.
spec fn dist(b: Seq<u8>, i: int) -> int {
    le16(b, 6 + 3 * i)
}

spec fn bin(b: Seq<u8>, i: int) -> int {
    point_angle(le16(b, 4), le16(b, 42), i) / 100
}

// The value of bin k after the first n points, when it held init before the packet.
spec fn bin_min(b: Seq<u8>, init: int, k: int, n: int) -> int
    decreases n,
{
    if n <= 0 {
        init
    } else {
        let m = bin_min(b, init, k, n - 1);
        let d = dist(b, n - 1);
        if d > 0 && bin(b, n - 1) == k && d < m { d } else { m }
    }
}

fn add_packet(b: &[u8], scan: &mut Vec<u16>) -> (ok: bool)
    requires
        old(scan).len() == 360,
    ensures
        ok <==> packet_ok(b@),
        final(scan).len() == 360,
        ok ==> forall|k: int| 0 <= k < 360 ==> final(scan)[k] == bin_min(b@, old(scan)[k] as int, k, 12),
        !ok ==> final(scan)@ == old(scan)@,
// END SPEC
{
    if b.len() < 47 || b[0] != 0x54 || b[1] != 0x2C {
        return false;
    }
    let start = read16(b, 4) as u32;
    let end = read16(b, 42) as u32;
    if start >= 36000 || end >= 36000 {
        return false;
    }
    let span = (end + 36000 - start) % 36000;
    for i in 0..12u32
        invariant
            b.len() >= 47,
            start == le16(b@, 4),
            end == le16(b@, 42),
            span == (end - start + 36000) % 36000,
            scan.len() == 360,
            forall|k: int| 0 <= k < 360 ==> scan[k] == bin_min(b@, old(scan)[k] as int, k, i as int),
    {
        let d = read16(b, 6 + 3 * i as usize);
        assert(span * i < 36000 * 12) by (nonlinear_arith)
            requires
                span < 36000,
                i < 12,
        ;
        let k = ((start + span * i / 11) % 36000 / 100) as usize;
        if d > 0 && d < scan[k] {
            scan[k] = d;
        }
    }
    true
}

} // verus!

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. Two halves. Before the loop: read and check the header fields (R1, R2) and compute the circular
    difference once (R3). In the loop: one point per pass, and at most one write to scan (R7's loop,
    with "keep the smaller" in place of "overwrite").
H2. The bins invariant is the postcondition with the number of points merged so far in place of 12;
    old(scan) stays (R7). Restate every pre-loop fact the body uses (R5): the packet's length, what
    each angle is in terms of le16, and what the difference is. The product difference * i needs
    both upper bounds in its nonlinear_arith assert (R4).
H3. let span = (end + 36000 - start) % 36000;            // all u32
    invariant start == le16(b@, 4), span == (end - start + 36000) % 36000 (and the same for end),
        forall|k: int| 0 <= k < 360 ==> scan[k] == bin_min(b@, old(scan)[k] as int, k, i as int),
    body: assert(span * i < 36000 * 12) by (nonlinear_arith) requires span < 36000, i < 12;
*/
