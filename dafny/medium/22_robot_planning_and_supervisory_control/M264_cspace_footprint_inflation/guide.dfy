/* Guide for M264 (Configuration space of a square robot).

HOW TO USE THIS FILE
  The file verifies. Every entry is a small experiment you run in the editor: Dafny re-verifies as
  you type, and errors show as squiggles and in the Problems panel.
  - A line ending in `// ◀ Rk` is the step that entry teaches. Comment it out (Cmd+/): the error
    that the step fixes appears. Uncomment it: the error goes away. cheatsheet.md lists, for every
    step, the error you should see.
  - A line starting `// ? ` is a probe: uncomment it to ask the verifier "do you know this here?".
    It verifies: the fact is known at that point. It fails: it is not (yet).
  - Run one experiment at a time: a passing `assert` becomes a known fact for the lines after it.
  - From a terminal: `tools/check-file dafny/medium/22_robot_planning_and_supervisory_control/M264_cspace_footprint_inflation/guide.dfy`
    verifies the file as it stands; `tools/guide_sync.py -v dafny M264` runs every experiment and
    prints what it says.
Part R: one entry per construct the exercise needs, on the guide's own objects.
Part W: entries combined, on objects that are not the exercise's (a thermal image and pixels, not
an occupancy grid, cells and footprints).
Assumed: Dafny basics (methods, `requires`/`ensures`, datatypes, `for` loops with invariants,
`forall` in specs), and reading an `array2` (M263).
*/
module M264Guide {

  // ---- the guide's own objects -------------------------------------------------------------
  // A thermal image img: array2<int> (img.Length0 rows by img.Length1 columns of readings) and
  // pixels Px(u, v) (row u, column v, any integers).
  // Cool(img, q, t): pixel q lies inside the image and its reading is below t. It is a ghost
  // predicate that reads the array img: specs, invariants and asserts may use it, code may not,
  // so the code below reads img itself.
  // AllCool(img, t): every pixel of the image is Cool, a `forall` over Cool.
  datatype Px = Px(u: int, v: int)

  ghost predicate Cool(img: array2<int>, q: Px, t: int)
    reads img
  {
    0 <= q.u < img.Length0 && 0 <= q.v < img.Length1 && img[q.u, q.v] < t
  }

  ghost predicate AllCool(img: array2<int>, t: int)
    reads img
  {
    forall a, b :: 0 <= a < img.Length0 && 0 <= b < img.Length1 ==> Cool(img, Px(a, b), t)
  }

  // ==== Part R ===============================================================================

  // R1 · two nested `for` loops over a rectangle change the GOAL LIST: each loop has its own
  // invariant. The outer one covers the whole rows before a; the inner one covers row a up to
  // column b. When the inner loop ends (b = m.Length1) its invariant is all of row a, and with the
  // outer invariant that is the outer invariant at a + 1. The inner loop assigns nothing but b,
  // so the outer invariant is still known inside it without being restated.
  method R1_rect(m: array2<int>, cap: int) returns (ok: bool)
    ensures ok ==> forall a, b :: 0 <= a < m.Length0 && 0 <= b < m.Length1 ==> m[a, b] <= cap
  {
    for a := 0 to m.Length0
      invariant forall a', b :: 0 <= a' < a && 0 <= b < m.Length1 ==> m[a', b] <= cap   // ◀ R1
    {
      for b := 0 to m.Length1
        invariant forall b' :: 0 <= b' < b ==> m[a, b'] <= cap                            // ◀ R1
      {
        if m[a, b] > cap { return false; }
      }
      // ? assert forall b' :: 0 <= b' < m.Length1 ==> m[a, b'] <= cap;
      // ? assert forall a', b :: 0 <= a' < a + 1 && 0 <= b < m.Length1 ==> m[a', b] <= cap;
    }
    return true;
  }

  // R2 · `assert !Cool(img, Px(u, v), t);` changes the CONTEXT: it names the pixel that breaks a
  // `forall`. To prove "not every pixel is Cool" the verifier needs one pixel that is not, and it
  // tries only terms already in the proof. img[u, v] >= t is known, but the term
  // Cool(img, Px(u, v), t) is not there until you write it; the assert puts it in.
  lemma R2_witness(img: array2<int>, u: int, v: int, t: int)
    requires 0 <= u < img.Length0 && 0 <= v < img.Length1 && img[u, v] >= t
    ensures !AllCool(img, t)
  {
    // ? assert img[u, v] >= t;
    assert !Cool(img, Px(u, v), t);   // ◀ R2
  }

  // R3 · `g := new bool[m, n]` changes the CONTEXT: afterwards g.Length0 == m, g.Length1 == n,
  // and fresh(g), so g differs from every array the method was given. A method may write the
  // cells of an array it allocated without a `modifies` clause.
  method R3_new(m: nat, n: nat, prev: array2<bool>) returns (g: array2<bool>)
    ensures fresh(g) && g.Length0 == m && g.Length1 == n
  {
    g := new bool[m, n];
    // ? assert g.Length0 == m && g.Length1 == n;
    // ? assert g != prev;
  }

  // R4 · an inner loop that WRITES an array changes the CONTEXT at its head: the verifier forgets
  // every cell of that array, including the rows the outer invariant was about. Restating the
  // outer invariant as an inner invariant carries it through the inner loop.
  method R4_restate(m: nat, n: nat) returns (g: array2<int>)
    ensures g.Length0 == m && g.Length1 == n
    ensures forall a, b :: 0 <= a < m && 0 <= b < n ==> g[a, b] == a + b
  {
    g := new int[m, n];
    for a := 0 to m
      invariant forall a', b :: 0 <= a' < a && 0 <= b < n ==> g[a', b] == a' + b
    {
      for b := 0 to n
        invariant forall a', b' :: 0 <= a' < a && 0 <= b' < n ==> g[a', b'] == a' + b'   // ◀ R4
        invariant forall b' :: 0 <= b' < b ==> g[a, b'] == a + b'
      {
        g[a, b] := a + b;
      }
    }
  }

  // ==== Part W ===============================================================================

  // W1 · R1 + R2: is every pixel of the image Cool? Both directions of the `<==>`.
  //   invariants: the rows before a are Cool, and row a up to column b (R1);
  //   in the body: a hot pixel is the witness; name it, then return false (R2);
  //   after the loops: the outer invariant at a = img.Length0 is AllCool's body.
  method W1_allCool(img: array2<int>, t: int) returns (ok: bool)
    ensures ok <==> AllCool(img, t)
  {
    for a := 0 to img.Length0
      invariant forall a', b :: 0 <= a' < a && 0 <= b < img.Length1 ==> Cool(img, Px(a', b), t)
    {
      for b := 0 to img.Length1
        invariant forall b' :: 0 <= b' < b ==> Cool(img, Px(a, b'), t)     // ◀ W1
      {
        if img[a, b] >= t {
          assert !Cool(img, Px(a, b), t);                                   // ◀ W1
          return false;
        }
      }
    }
    return true;
  }

  // W2 · R3 + R4: a fresh hot-pixel map, hot[a, b] exactly when pixel (a, b) is not Cool.
  //   allocate hot with the image's size (R3);
  //   outer invariant: the rows before a are right; inner: restate it (R4), and row a up to b;
  //   writing hot never changes Cool(img, …): hot is fresh, so hot != img.
  method W2_hotMap(img: array2<int>, t: int) returns (hot: array2<bool>)
    ensures fresh(hot) && hot.Length0 == img.Length0 && hot.Length1 == img.Length1
    ensures forall a, b :: 0 <= a < hot.Length0 && 0 <= b < hot.Length1 ==>
              (hot[a, b] <==> !Cool(img, Px(a, b), t))
  {
    hot := new bool[img.Length0, img.Length1];
    for a := 0 to hot.Length0
      invariant forall a', b :: 0 <= a' < a && 0 <= b < hot.Length1 ==> (hot[a', b] <==> !Cool(img, Px(a', b), t))   // ◀ W2
    {
      for b := 0 to hot.Length1
        invariant forall a', b' :: 0 <= a' < a && 0 <= b' < hot.Length1 ==> (hot[a', b'] <==> !Cool(img, Px(a', b'), t))
        invariant forall b' :: 0 <= b' < b ==> (hot[a, b'] <==> !Cool(img, Px(a, b'), t))   // ◀ W2
      {
        hot[a, b] := img[a, b] >= t;
        // ? assert Cool(img, Px(a, b), t) == old(Cool(img, Px(a, b), t));
      }
    }
  }
}
