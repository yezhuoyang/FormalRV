/-
  FormalRV.System.RecordBands
  ───────────────────────────
  **THE SYNDROME VOLUME, WRITTEN INTO THE LISTING INSTEAD OF RECONSTRUCTED FROM IT.**

  `SysOp.writes`/`reads` exist because of a measured failure, recorded in `System/SysProg.lean`:

  > every statement the checker made about what a decoder ingests had to be RECONSTRUCTED from
  > machine parameters (`rounds x patches x checks_per_round`), and a reconstruction reports the
  > model's number whatever the program does — measurably so: the VM's syndrome figure was
  > invariant to an 8x swing in decode volume.  A quantity the listing does not state cannot be
  > verified, only assumed.

  The fields were added and then **nothing ever populated them**: every shipped `.sysprog` declared
  no band at all, so `QParamSpecSys` reported `decodeBits = 0` beside `bandsDeclared = 0` and the
  decoder's input size was, once again, whatever the reader chose to recompute.

  This module populates them.

  ## ⚠ "But `bandWidth` IS the reconstruction formula"

  Yes — and that is the point, so it is worth being exact about what changes.  The formula is
  evaluated **once, by the emitter, at the parameter point the listing is compiled for**, and its
  result is written into the artifact as a number.  From then on the listing STATES its decode
  volume: a reader checks the stated number, a wrong program yields a wrong band, and the two can
  DISAGREE.  That is precisely what could not happen while the quantity lived only in the checker,
  where program and answer moved together and an 8× swing changed nothing.

  ★ It also makes the system layer agree with the `.qec` layer on a number both already commit to:
  `DJ.qec` writes `extract T0[0][0] rounds=27 -> c[0,39312)` for the same event this module
  annotates `s[0:39312]`.  `39312 = 27 · 728 · 2`.

  ## Flat unconditional input only

  `annotate` threads a record cursor along the instruction order, which is well defined exactly
  when the instruction order is.  Inside a `forRange` the bands of trip `i` must stride by the
  body's own width — a per-trip stride, the same problem the `.prog` layer meets in
  `measLookupAdd` — and inventing one here would be a guess.  So a program containing a loop is
  returned UNCHANGED and `annotatable` answers `false`, rather than being silently mis-banded.
  Runtime guards are also returned unchanged: flattening a guarded body would discard its
  condition. The `annotatable` predicate requires both zero loops and no guards; callers must
  check that precondition instead of assuming it from an example corpus.
-/
import FormalRV.System.PPMListing

namespace FormalRV.System.RecordBands

open FormalRV.System.SysProg FormalRV.QEC.Parametric

/-! ## §1. The width of one decode.

⚠ `d` rounds of extraction over `k` patches, each patch contributing `d² − 1` checks per round.
For the rotated surface code at `d = 27` that is `27 · 728 = 19,656` bits per patch — and a
two-patch merge is `39,312`, which is the number `DJ.qec` already writes. -/

/-- Checks on one rotated-surface patch at distance `d`. -/
def patchChecks (d : Nat) : Nat := d * d - 1

/-- **THE SYNDROME BITS ONE `d`-ROUND EXTRACTION OVER `k` PATCHES PRODUCES.** -/
def bandWidth (d k : Nat) : Nat := d * (patchChecks d * k)

/-! ## §2. Flattening.

⚠ THIS IS A SECOND WORKLIST FLATTENER AND THE DUPLICATION IS DELIBERATE.  `QParamSys.Parser.opsOf`
does the same job, but `QParamSys` imports `QParamQEC`, and `System/` must not depend on either —
that is the layering the closure checks exist to keep.  Kept to five lines for that reason. -/

/-- Loops anywhere in the program.

⚠ A WORKLIST, NOT `annotatable (seq a b) = annotatable a && annotatable b`.  That structural
version recurses once per instruction and overflowed the emitter's stack on `GE2021` — with a
9,000-frame trace and no indication which of the two dozen walks over a listing was at fault.  On
this rail EVERY walk is worklist-based; there is no exception worth making. -/
def loopCount (p : SysProg) : Nat := go [p] 0
where
  go (stack : List SysProg) (n : Nat) : Nat :=
    match stack with
    | [] => n
    | .skip :: rest => go rest n
    | .op _ :: rest => go rest n
    | .seq a b :: rest => go (a :: b :: rest) n
    | .forRange _ _ _ _ b :: rest => go (b :: rest) (n + 1)
    | .guard _ b :: rest => go (b :: rest) n
    -- ⚠ A CALL IS NOT A LOOP, so it does not bump the count — but it CAN HIDE ONE, because a
    --   gadget body this node does not carry may loop.  `annotatable` therefore answers `true`
    --   for a listing whose loops all sit inside gadgets, and `annotate` would then guess a band
    --   stride it refuses to guess for a written loop.  Resolve before annotating.
    | .call _ _ _ :: rest => go rest n
  termination_by (stack.map SysProg.nodes).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- Detect runtime guards before an annotation pass that only handles flat instructions. -/
def hasGuard (p : SysProg) : Bool := go [p]
where
  go (stack : List SysProg) : Bool :=
    match stack with
    | [] => false
    | .guard _ _ :: _ => true
    | .skip :: rest | .op _ :: rest | .call _ _ _ :: rest => go rest
    | .seq a b :: rest => go (a :: b :: rest)
    | .forRange _ _ _ _ b :: rest => go (b :: rest)
  termination_by (stack.map SysProg.nodes).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- Does this program contain a loop?  ⚠ The precondition of `annotate`. -/
def annotatable (p : SysProg) : Bool := loopCount p == 0 && !hasGuard p

/-! ## §3. ★★ THE ANNOTATION.

A merge WRITES the syndrome band its extraction produces; the decode that follows READS the same
band.  The pairing is FIFO within the listing: `emitLayerFull` emits a layer's merges and then its
decodes, so the `i`-th decode consumes the `i`-th merge's band. -/

/-- One pass over the instruction list, threading the record cursor and a queue of bands awaiting
their decode.  ⚠ `foldl`, so it is a tail recursion at any listing size. -/
def annotateOps (d : Nat) (ops : List SysOp) : List SysOp :=
  let step : (List SysOp × Nat × List (Nat × Nat)) → SysOp → (List SysOp × Nat × List (Nat × Nat)) :=
    fun (acc, cur, pending) o =>
      match o.kind with
      | .measure _ =>
        let w := bandWidth d o.qubits.length
        ({ o with writes := [⟨.lit cur, .lit (cur + w - 1), .syndrome⟩] } :: acc, cur + w, pending ++ [(cur, w)])
      | .decodeSyndrome _ | .decodeSyndromeInput _ _ =>
        match pending with
        -- ⚠ A decode with no merge to consume is left UNANNOTATED rather than given a fabricated
        --   band.  It would mean the listing decodes syndrome nothing produced.
        | [] => (o :: acc, cur, [])
        | (b, w) :: rest => ({ o with reads := [⟨.lit b, .lit (b + w - 1), .syndrome⟩] } :: acc, cur, rest)
      | _ => (o :: acc, cur, pending)
  let (out, _, _) := ops.foldl step ([], 0, [])
  out.reverse

/-- Rebuild a right-nested spine.  ⚠ `foldl` from the end, not head recursion: a listing is one
`seq` node per instruction and `GE2021` has 9,728 of them. -/
def spineOf (l : List SysProg) : SysProg :=
  match l.reverse with
  | []           => .skip
  | last :: rest => rest.foldl (fun acc p => .seq p acc) last

/-- Flatten a loop-free program to its instructions, tail-recursively. -/
def opsOf (p : SysProg) : List SysOp := go [p] []
where
  go (stack : List SysProg) (acc : List SysOp) : List SysOp :=
    match stack with
    | [] => acc.reverse
    | .skip :: rest => go rest acc
    | .op o :: rest => go rest (o :: acc)
    | .seq a b :: rest => go (a :: b :: rest) acc
    | .forRange _ _ _ _ b :: rest => go (b :: rest) acc
    | .guard _ b :: rest => go (b :: rest) acc
    | .call _ _ _ :: rest => go rest acc
  termination_by (stack.map SysProg.nodes).sum
  decreasing_by all_goals (simp [SysProg.nodes]; try omega)

/-- **THE ARTIFACT-SIDE TRANSFORMATION.**  Every merge declares the syndrome band it produces and
every decode declares the band it ingests.

⚠ RETURNS ITS INPUT UNCHANGED on a program containing a loop — see the header.  Check
`annotatable` if you need to know which happened; a silently unbanded listing and a silently
mis-banded one are both worse than a refusal you can see. -/
def annotate (d : Nat) (p : SysProg) : SysProg :=
  if annotatable p then spineOf ((annotateOps d (opsOf p)).map SysProg.op) else p

/-! ## §4. Pins. -/

private def m (n : Nat) (qs : List Nat) : SysOp :=
  { kind := .measure 0, qubits := qs.map (fun q => Site.patchAt (.lit q)),
    startAt := ⟨.lit n, .us⟩ }
private def dec (n : Nat) (qs : List Nat) : SysOp :=
  { kind := .decodeSyndrome (.lit 27), qubits := qs.map (fun q => Site.patchAt (.lit q)),
    startAt := ⟨.lit n, .us⟩ }

/-! ★ THE NUMBER THE `.qec` LAYER ALREADY COMMITS TO.  `DJ.qec` writes
`extract T0[0][0] rounds=27 -> c[0,39312)` for a two-patch merge at `d = 27`. -/
#guard patchChecks 27 == 728
#guard bandWidth 27 2 == 39312
#guard bandWidth 27 1 == 19656

/-- Bands as plain numbers, so the pins below need no `BEq RecordBand`. -/
private def bands (bs : List RecordBand) : List (Nat × Nat) :=
  bs.map (fun b => (b.base.eval (fun (_ : String) => 0), b.lenOf (fun _ => 0)))

private def nth (l : List SysOp) (n : Nat) : Option SysOp := (l.drop n).head?

private def pair : List SysOp := annotateOps 27 [m 0 [0, 13], dec 27 [0, 13]]
private def four : List SysOp := annotateOps 27 [m 0 [0, 13], dec 27 [0, 13], m 54 [1], dec 81 [1]]

/-! ★ A merge writes its band; the decode after it reads THE SAME band. -/
#guard (pair.map (fun o => (o.writes.length, o.reads.length))) == [(1, 0), (0, 1)]
#guard ((nth pair 0).map (fun o => bands o.writes)) == some [(0, 39312)]
#guard ((nth pair 1).map (fun o => bands o.reads))  == some [(0, 39312)]

/-! ★ THE CURSOR ADVANCES — the second merge does NOT reuse the first's range.  Without this every
band would read `s[0:…]` and the total would be one band's width however long the program. -/
#guard ((nth four 2).map (fun o => bands o.writes)) == some [(39312, 19656)]
#guard ((nth four 3).map (fun o => bands o.reads))  == some [(39312, 19656)]

/-! ⚠ AND THE WIDTH FOLLOWS THE PATCH COUNT, so a one-patch read and a two-patch merge cannot be
confused — which is the whole content of "the listing states its decode volume". -/
#guard (bandWidth 27 1) != (bandWidth 27 2)

/-! ⚠ A DECODE WITH NO MERGE IS LEFT UNANNOTATED, not handed a fabricated band. -/
#guard ((nth (annotateOps 27 [dec 0 [0]]) 0).map (fun o => bands o.reads)) == some []

/-! ⚠ A LOOPING PROGRAM IS RETURNED UNCHANGED, and `annotatable` says so. -/
#guard annotatable (.forRange "i" (.lit 0) (.lit 4) ⟨.lit 27, .us⟩ (.op (m 0 [0]))) == false
#guard annotatable (.seq (.op (m 0 [0])) (.op (dec 27 [0]))) == true

end FormalRV.System.RecordBands
