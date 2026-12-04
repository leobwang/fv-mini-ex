// E113 | Read through a memtable | 2-3 min | map lookup, datatype, match expression, Option, tombstone, storage engines
// GOAL
//   A key-value store (keys and values are int) keeps its newest writes in memory, in the
//   memtable mem: map<int, Entry>, and older data on disk, in disk: map<int, int>. An Entry is
//   Put(v) (the key was last written with value v) or Del (the key was deleted: a tombstone).
//   The memtable is newer, so for a key it holds, it shadows the disk; a Del hides the disk's
//   value. Option<T> is None (no value) or Some(value). Write Read(mem, disk, k): the key's
//   current value, Some(v), or None when it is deleted or was never written. The four ensures,
//   one per case, pin Read completely.
//
// GUIDE
//   Entries R1–R3: one per construct, each an experiment (toggle its step, see the error it fixes).
//     cheatsheet.md   read
//     guide.dfy       run the experiments; Dafny re-verifies as you type
//   The function below has a SKELETON: the order in which those entries are used.

/* SKELETON · Read
  1. Ask the newest layer first: test k in mem. mem[k] is legal only behind that test.     R1, R3
  2. k in mem: one match on mem[k], a case per constructor. Put(v) gives Some(v); Del gives
     None and stops there: a tombstone means "deleted", not "look on disk".              R2, W1
  3. k not in mem: only now ask the disk, Some(disk[k]) behind the test k in disk, and
     None otherwise.                                                                     R1, R3
  Checkpoints. The stub None: two errors "a postcondition could not be proved on this return
  path" at None, related locations the Put ensures and the disk ensures. Testing k in disk
  first: the same error at the disk branch, for the Put and the Del ensures. Del falling
  through to the disk: the same error at that branch, for the Del ensures. match mem[k]
  without the test k in mem: "element might not be in domain" at mem[k].
*/

// BEGIN SPEC
datatype Option<T> = None | Some(value: T)
datatype Entry = Put(v: int) | Del

function Read(mem: map<int, Entry>, disk: map<int, int>, k: int): Option<int>
  ensures k in mem && mem[k].Put? ==> Read(mem, disk, k) == Some(mem[k].v)
  ensures k in mem && mem[k].Del? ==> Read(mem, disk, k) == None
  ensures k !in mem && k in disk ==> Read(mem, disk, k) == Some(disk[k])
  ensures k !in mem && k !in disk ==> Read(mem, disk, k) == None
// END SPEC
{
  if k in mem then
    match mem[k]
    case Put(v) => Some(v)
    case Del => None    // WHY: a tombstone ends the read; asking disk would resurrect the old value
  else if k in disk then Some(disk[k])
  else None
}

/* ─────────────────────────── HINTS (spoilers below) ───────────────────────────
H1. The placeholder None is already right for a tombstone and for a key that is nowhere. A Put
    in mem and a key only on disk need their own branches (R3: which test comes first?).
H2. if k in mem then (match mem[k], as in W1) else (the disk, as R3's second test). The Del
    case returns None at once: the newer tombstone beats any older disk value.
H3. if k in mem then match mem[k] case Put(v) => Some(v) case Del => None
    else if k in disk then Some(disk[k]) else None
*/
