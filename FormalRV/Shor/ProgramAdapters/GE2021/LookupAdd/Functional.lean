/-
  FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Functional
  ═════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★ **The lookup-add's VALUE** — the first composite value theorem on the
  frozen GE2021 program.

  ## What is proved

  Run the shipped prefix `unaryQROMSeg ⨾ gRunwayAdd` on a state whose accumulator is
  iteration-ready.  Then the accumulator's contiguous decode goes UP BY THE TABLE ENTRY:

      contiguousDecode gSep pc (out)  =  contiguousDecode gSep pc (in)  +  T[tOff + base + addr] % 2^W

  Up to here the two stages were only known to share a wire budget.  `LookupAdd/Anchor.lean` (F1)
  showed the QROM's output positions ARE the adder's addend wires; this module turns that index
  identity into an arithmetic one.

  ## The three ingredients, all pre-existing

  Nothing here re-derives a gadget.  P1's transplant discipline paid twice:

  1. **F1 IS the repo's own `runwayAddendIdx`.**  `Anchor.posSeg_eq_addendIdx`'s right-hand side is
     `cuccaroAdder.addendIdx (q + segBase gSep (j / gSep)) (j % gSep)`, which is
     `RunwayLayout.runwayAddendIdx gSep q j` *definitionally* (§1).  That one `rfl` connects the
     GE2021 program layer to the entire `RunwayMulCorrect` toolbox, which is where the next two
     ingredients already live.
  2. **`contiguousAddend_reassembly`** (`RunwayMulCorrect.lean:203`) — the base-`2^gSep` digit
     reconstruction: a state whose segment-major addend bits are `word`'s bits has
     `contiguousAddend gSep k = word % 2^(k·gSep)`.  Written for the RunwayWindowed multiplier;
     applies here verbatim.
  3. **`contiguousDecode_augend_congr`** + `segOffset_ne_runwayAddendIdx` (same file) — the
     accumulator's decode reads only AUGEND positions, and an odd within-segment offset is never an
     addend-data position.  This is what makes the QROM's write invisible to the "before" decode.

  The only genuinely new content is §3's case split (the QROM writes `W` bits into a `pc·gSep`-bit
  addend region, so the bits above `W` have to be shown clean on both sides) and §6's assembly.

  ## ⚠ THE PLACE-VALUE CONSTRAINT — `gSep = pieceLen − 1`, and it is NOT free

  `LaPre.segStride` demands `c.segStride = 2·(gSep+1)+1`, i.e. the gadget is called at
  `pieceLen = gSep + 1`: **one runway bit per piece and no deviation padding.**  This is not a
  convenience — §7 exhibits the failure.  The QROM writes word bit `m·gSep + i` at the position
  whose contiguous place value is `2^(m·(pieceLen−1) + i)`, so the loaded number is the intended one
  only when `pieceLen − 1 = gSep`.

  `fullEnvG` ships `gSep = 3, pieceLen = 4`, so the shipped configuration SATISFIES it and this
  theorem is non-vacuous there (§7).  But `GE2021Paper.lean:130-132` records that the paper's own
  RSA-2048 parameters use `piece_len = runway_sep + deviation_padding` (~36 padding bits), where
  `pieceLen − 1 ≠ gSep` and the constraint FAILS.  **Surfaced for the owner, not resolved here**:
  either `gLaRunwayAt` should pass `segLen := pieceLen − 1` rather than `segLen := gSep`, or the
  accumulator's decode base is not `pieceLen − 1`.  Deciding that edits the frozen program.

  ## Rails

  Exactly as the plan prescribes.  The QROM half runs on `toEGate` (it contains `Circ.mz`, so
  `applyNat` is closed to it) and the adder half on `applyNat` (it is `classicalFree`, and
  `ArrEnvIrrelevance.denote_eq_applyNat_of_applyNatDefined` lifts the `aenv = []` restriction that
  would otherwise strand every `rwAdder` value theorem outside a table-reading composite).
  `Circ.denote` is the common rail they meet on.

  ## Scope

  The PREFIX only.  `LookupAdd/Lowering.lean` §5 proves the unlookup is outside the measured
  fragment for three independent reasons, so nothing here says anything about it; the window's
  frame and reset are Step 6, on `Circ.denote` directly.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Lowering
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Workspace
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Anchor
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.ValueFold
import FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance
import FormalRV.Shor.RunwayWindowed.RunwayMulCorrect
import FormalRV.Arithmetic.BabbushQROM.BabbushLookupAddValue
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional

open FormalRV.Shor.Program.GateLang
open FormalRV.BQAlgo
open FormalRV.Contract
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.EGateFlatten
open FormalRV.Shor.ProgramAdapters.ArrEnvIrrelevance (denote_eq_applyNat_of_applyNatDefined)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall
  (posSeg SegCfg SegPre LowersToReader denote_eq_reader_of_lowersToReader)
open FormalRV.Shor.ProgramAdapters.GE2021LookupAddAnchor (posSeg_eq_addendIdx)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering
  (qromX cfgOf qromX_mzFragment qromX_lowersToReader)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
  (unlkAt ppBody relBody resetStage kLE kHE hiAddrE)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace (unlkAt_frame)
open FormalRV.Shor.ProgramAdapters.GE2021LookupAddLowering (laWindow)
open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate
  (rwAdder rwEnvOf pieceCount gRunwayAdd_accumulates IterReadyAt)
open FormalRV.Shor.RunwayWindowed.RunwayLayout (runwayAddendIdx)
open FormalRV.Shor.RunwayWindowed.RunwayMulCorrect
  (contiguousAddend_reassembly contiguousDecode_augend_congr segOffset_ne_runwayAddendIdx
   runwayAddendIdx_inj)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderContiguous
  (contiguousDecode contiguousAddend)
open FormalRV.Arithmetic.ObliviousRunwayAdder.RunwayAdderFunctional (segBase segStride segReg)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. ★ F1, ON THE REPO'S OWN SEGMENT-MAJOR ADDEND MAP

`RunwayLayout.runwayAddendIdx gSep base i` is *defined* as
`cuccaroAdder.addendIdx (base + segBase gSep (i / gSep)) (i % gSep)` — which is character-for-
character `Anchor.posSeg_eq_addendIdx`'s right-hand side.  So F1 needs no new proof to become a
statement in the vocabulary `RunwayMulCorrect` is written in; it needs a `rfl`.

This is the reuse that makes the rest of the module short. -/

/-- **★ The QROM's output map IS `runwayAddendIdx`**, at `pieceLen = gSep + 1`. -/
theorem posSeg_eq_runwayAddendIdx (q gSep j : Nat) :
    posSeg (q + 2) (2 * (gSep + 1) + 1) 2 gSep j = runwayAddendIdx gSep q j :=
  posSeg_eq_addendIdx q (gSep + 1) j (Nat.succ_pos gSep)

/-- The segment-major index at `(segment m, bit i)`, unpacked — the form
`contiguousAddend_reassembly` presents its hypothesis in. -/
theorem runwayAddendIdx_pair (q gSep m i : Nat) (hg : 0 < gSep) (hi : i < gSep) :
    runwayAddendIdx gSep q (m * gSep + i) = cuccaroAdder.addendIdx (segBase gSep m) i + q := by
  have hd : (m * gSep + i) / gSep = m := by
    rw [Nat.add_comm, Nat.add_mul_div_right i m hg, Nat.div_eq_of_lt hi]
    omega
  have hm : (m * gSep + i) % gSep = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hi
  show cuccaroAdder.addendIdx (q + segBase gSep ((m * gSep + i) / gSep)) ((m * gSep + i) % gSep) = _
  rw [hd, hm]
  show q + segBase gSep m + 2 * i + 2 = segBase gSep m + 2 * i + 2 + q
  omega

/-! ## §2. THE PRECONDITION BUNDLE

Every field is a genuine obligation on the caller.  §7 discharges all of them at the shipped
window-0 configuration, so the bundle is inhabited and this module is not an implication from
nothing. -/

/-- **The lookup-add's precondition**: the QROM's own `SegPre`, plus the four layout equations that
make its output land on the adder's addend wires, plus the two disjointness/cleanliness facts the
`W < pc·gSep` width gap needs. -/
structure LaPre (c : SegCfg) (bits gSep q : Nat) : Prop where
  /-- A piece carries at least one data bit. -/
  gSep_pos : 0 < gSep
  /-- The QROM's own layout precondition. -/
  seg : SegPre c
  /-- The sub-tree control is set, so the read fires. -/
  ctrl_set : c.st c.ctrl = true
  /-- The word is written from `q + 2` — the adder's first addend wire. -/
  pos_base : c.posBase = q + 2
  /-- ⚠ The place-value constraint: `pieceLen = gSep + 1`.  See the header. -/
  seg_stride : c.segStride = 2 * (gSep + 1) + 1
  /-- Addend wires are at stride 2 (augend wires interleave at the odd offsets). -/
  pos_stride : c.posStride = 2
  /-- The QROM's segment length is the piece's data width. -/
  seg_len : c.segLen = gSep
  /-- The word fits inside the accumulator's addend region. -/
  w_le : c.W ≤ pieceCount bits gSep * gSep
  /-- The addend bits ABOVE the word width enter clean — the QROM never writes them, so nothing
  else can make them zero. -/
  high_clean : ∀ t, c.W ≤ t → t < pieceCount bits gSep * gSep →
    c.st (runwayAddendIdx gSep q t) = false
  /-- The AND-tree ancillas lie OUTSIDE the accumulator's `pc` segment blocks. -/
  anc_out_acc : ∀ i m o, i < c.d → m < pieceCount bits gSep → o < 2 * gSep + 3 →
    c.ancBase + i ≠ q + segBase gSep m + o

/-- The QROM's output map, under `LaPre`. -/
theorem LaPre.pos_eq {c : SegCfg} {bits gSep q : Nat} (H : LaPre c bits gSep q) (j : Nat) :
    c.pos j = runwayAddendIdx gSep q j := by
  show posSeg c.posBase c.segStride c.posStride c.segLen j = _
  rw [H.pos_base, H.seg_stride, H.pos_stride, H.seg_len]
  exact posSeg_eq_runwayAddendIdx q gSep j

/-! ## §3. THE READ — per bit, then reassembled

`unaryQROMAt_selects_word` is already per-bit (`MeasUncomputeAt.lean:259`), which is exactly the
granularity `contiguousAddend_reassembly` consumes.  No decode/re-encode round trip is needed. -/

/-- **The read writes the table row, bit by bit.**  On a clean word register with the control set,
the XOR of `unaryQROMAt_selects_word` is a WRITE. -/
theorem qrom_writes_bit (c : SegCfg) (h : SegPre c) (hctrl : c.st c.ctrl = true)
    (j : Nat) (hj : j < c.W) :
    EGate.applyNat c.impl c.st (c.pos j) = c.word.testBit j := by
  show EGate.applyNat (unaryQROMAt c.pos c.W c.tab c.addrBase c.ancBase c.d c.ctrl c.base)
      c.st (c.pos j) = _
  rw [unaryQROMAt_selects_word c.pos c.W c.tab c.addrBase c.ancBase h.pos_inj
      c.d c.ctrl c.base c.st h.anc_out h.anc_addr h.addr_out h.ctrl_out h.ctrl_anc h.anc_clean
      j hj,
    h.word_clean j hj, hctrl]
  simp [SegCfg.word, SegCfg.addr]

/-- **★ The read leaves every NON-addend-data position of the accumulator alone.**  An offset that
is not an even number in `[2, 2·gSep]` — the carry-in (`o = 0`), any augend bit (`o` odd), or the
addend-top (`o = 2·gSep+2`) — is never a `runwayAddendIdx`, hence never a `c.pos j`.

This is what makes the "before" decode, and the adder's `IterReady` invariant, survive the read. -/
theorem qrom_frame_offset {c : SegCfg} {bits gSep q : Nat} (H : LaPre c bits gSep q)
    (m o : Nat) (hm : m < pieceCount bits gSep) (ho_lt : o < 2 * gSep + 3)
    (ho_not : ∀ t, t < gSep → o ≠ 2 * t + 2) :
    EGate.applyNat c.impl c.st (q + segBase gSep m + o) = c.st (q + segBase gSep m + o) :=
  unaryQROMAt_frame c.pos c.W c.tab c.addrBase c.ancBase c.d c.ctrl c.base c.st _
    (fun j _ => by
      rw [H.pos_eq j]
      exact segOffset_ne_runwayAddendIdx gSep q m o (q + segBase gSep m + o) j H.gSep_pos
        ho_lt ho_not rfl)
    (fun i hi => (H.anc_out_acc i m o hi hm ho_lt).symm)

/-- **★★ The read loads the table entry into the addend, as a NUMBER.**

`contiguousAddend` over the whole `pc·gSep`-bit addend region equals `T[…] % 2^W`.  The case split
is the width gap: bits below `c.W` are written by the read, bits above it are untouched and clean,
and `(word % 2^W).testBit` is `false` there too. -/
theorem addend_after_read {c : SegCfg} {bits gSep q : Nat} (H : LaPre c bits gSep q) :
    contiguousAddend gSep (pieceCount bits gSep)
        (fun i => EGate.applyNat c.impl c.st (i + q))
      = c.word % 2 ^ c.W := by
  have hbits : ∀ m i, m < pieceCount bits gSep → i < gSep →
      EGate.applyNat c.impl c.st (cuccaroAdder.addendIdx (segBase gSep m) i + q)
        = (c.word % 2 ^ c.W).testBit (m * gSep + i) := by
    intro m i hm hi
    have ht : m * gSep + i < pieceCount bits gSep * gSep := by
      have hm1 : m + 1 ≤ pieceCount bits gSep := hm
      calc m * gSep + i < m * gSep + gSep := by omega
        _ = (m + 1) * gSep := by ring
        _ ≤ pieceCount bits gSep * gSep := Nat.mul_le_mul_right _ hm1
    have hpair : cuccaroAdder.addendIdx (segBase gSep m) i + q = c.pos (m * gSep + i) := by
      rw [H.pos_eq, runwayAddendIdx_pair q gSep m i H.gSep_pos hi]
    rw [hpair]
    by_cases hlt : m * gSep + i < c.W
    · rw [qrom_writes_bit c H.seg H.ctrl_set _ hlt]
      simp [Nat.testBit_mod_two_pow, hlt]
    · have hge : c.W ≤ m * gSep + i := Nat.not_lt.mp hlt
      have hd : (m * gSep + i) / gSep < pieceCount bits gSep := by
        refine Nat.div_lt_of_lt_mul ?_
        rw [Nat.mul_comm gSep (pieceCount bits gSep)]
        exact ht
      have hr : (m * gSep + i) % gSep < gSep := Nat.mod_lt _ H.gSep_pos
      have hframe : EGate.applyNat c.impl c.st (c.pos (m * gSep + i))
          = c.st (c.pos (m * gSep + i)) := by
        rw [H.pos_eq]
        refine unaryQROMAt_frame c.pos c.W c.tab c.addrBase c.ancBase c.d c.ctrl c.base c.st _
          (fun j hj hEq => ?_) (fun i' hi' hEq => ?_)
        · rw [H.pos_eq j] at hEq
          exact absurd (runwayAddendIdx_inj gSep q H.gSep_pos _ _ hEq) (by omega)
        · refine H.anc_out_acc i' ((m * gSep + i) / gSep) (2 * ((m * gSep + i) % gSep) + 2)
            hi' hd (by omega) ?_
          rw [← hEq]
          show q + segBase gSep ((m * gSep + i) / gSep) + 2 * ((m * gSep + i) % gSep) + 2 = _
          omega
      rw [hframe, H.pos_eq, H.high_clean _ hge ht]
      simp [Nat.testBit_mod_two_pow, Nat.not_lt.mpr hge]
  rw [contiguousAddend_reassembly gSep (c.word % 2 ^ c.W) (pieceCount bits gSep)
    (fun i => EGate.applyNat c.impl c.st (i + q)) hbits]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos c.W))
    (Nat.pow_le_pow_right (by norm_num) H.w_le))

/-! ## §4. THE READ IS INVISIBLE TO THE ACCUMULATOR'S VALUE AND TO `IterReady`

Both follow from §3's frame lemma at the three non-addend-data offsets: `o = 0` (carry-in),
`o` odd (augend), `o = 2·gSep+2` (addend-top). -/

/-- **The "before" decode survives the read.**  `contiguousDecode` reads only augend positions
(`segReg = decodeReg (augendIdx …) (gSep+1)`), which sit at ODD within-segment offsets. -/
theorem decode_after_read {c : SegCfg} {bits gSep q : Nat} (H : LaPre c bits gSep q) :
    contiguousDecode gSep (pieceCount bits gSep)
        (fun i => EGate.applyNat c.impl c.st (i + q))
      = contiguousDecode gSep (pieceCount bits gSep) (fun i => c.st (i + q)) := by
  refine contiguousDecode_augend_congr gSep (pieceCount bits gSep) _ _ (fun m i hm hi => ?_)
  show EGate.applyNat c.impl c.st (cuccaroAdder.augendIdx (segBase gSep m) i + q) = _
  have he : cuccaroAdder.augendIdx (segBase gSep m) i + q = q + segBase gSep m + (2 * i + 1) := by
    show segBase gSep m + 2 * i + 1 + q = _
    omega
  rw [he]
  exact qrom_frame_offset H m (2 * i + 1) hm (by omega) (fun t _ => by omega)

/-- **The adder's entry invariant survives the read.**  `IterReady` reads the carry-in
(`o = 0`) and the addend-top (`o = 2·gSep+2`); neither is an addend-DATA position, so the read
cannot disturb either.  This is what lets §6's hypothesis be about the ENTRY state rather than
about the intermediate one. -/
theorem iterReady_after_read {c : SegCfg} {bits gSep q : Nat} (H : LaPre c bits gSep q)
    (hready : IterReadyAt gSep q (pieceCount bits gSep) c.st) :
    IterReadyAt gSep q (pieceCount bits gSep)
      (EGate.applyNat c.impl c.st) := by
  intro m hm
  obtain ⟨h0, htop⟩ := hready m hm
  constructor
  · show EGate.applyNat c.impl c.st (segBase gSep m + q) = false
    have he : segBase gSep m + q = q + segBase gSep m + 0 := by omega
    rw [he, qrom_frame_offset H m 0 hm (by omega) (fun t _ => by omega), ← he]
    exact h0
  · show EGate.applyNat c.impl c.st (cuccaroAdder.addendIdx (segBase gSep m) gSep + q) = false
    have he : cuccaroAdder.addendIdx (segBase gSep m) gSep + q
        = q + segBase gSep m + (2 * gSep + 2) := by
      show segBase gSep m + 2 * gSep + 2 + q = _
      omega
    rw [he, qrom_frame_offset H m (2 * gSep + 2) hm (by omega) (fun t ht => by omega), ← he]
    exact htop

/-! ## §5. THE RAIL JOIN

The QROM half is measured, so it lives on `toEGate`; the adder half is `classicalFree`, so it lives
on `applyNat`.  `Circ.denote` carries both, and the two bridges meet on it. -/

/-- **The adder half runs on `applyNat`, inside a table-reading composite.**  This is the
`ArrEnvIrrelevance` payoff: `rwAdder.arrSyms = []`, so the ambient `aenv` is irrelevant to it even
though the QROM in front of it reads `T`. -/
theorem denote_seq_rwAdder (env : VarEnv) (aenv : ArrEnv) (a : Circ)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote env aenv (Circ.seq a rwAdder) s).1
      = Circ.applyNat env rwAdder (Circ.denote env aenv a s).1 := by
  show (Circ.denote env aenv rwAdder (Circ.denote env aenv a s)).1 = _
  rw [denote_eq_applyNat_of_applyNatDefined rwAdder rfl env aenv _]

/-! ## §6. ★★★ THE COMPOSITE VALUE THEOREM -/

/-- **★★★ THE SHIPPED LOOKUP-ADD ADDS THE TABLE ENTRY.**

For ANY program lowering to the segment-major reader at a configuration satisfying `LaPre`, the
prefix `prog ⨾ gRunwayAdd` takes the accumulator's contiguous decode up by `T[tOff+base+addr] % 2^W`.

`prog` is a parameter for the same reason `functionalCorrect_of_lowersToReader` takes one: the
shipped gadget's `LowersToReader` is discharged at every address depth by `qromX_lowersToReader`,
and nothing here needs to know which term realises it. -/
theorem lookupAdd_value
    (env : VarEnv) (aenv : ArrEnv) (prog : Circ) (c : SegCfg) (bits gSep q : Nat)
    (H : LaPre c bits gSep q)
    (hfrag : mzFragment prog = true) (hlow : LowersToReader env aenv prog c)
    -- ★★★ WEAKENED 2026-07-29: was `env = rwEnvOf bits gSep (gSep + 1) q`, a LIST equality.  That
    -- made this theorem uninstantiable at the window fold, which runs its body at
    -- `("k", 0 + k) :: env` — and `("k", j) :: L = L` is impossible for any `j` (length).  The value
    -- column and the preservation column were individually correct and jointly unusable.
    -- `henv` is consumed at exactly ONE position (the `rw` below), namely
    -- `Circ.applyNat env rwAdder`, so the ACTION agreement is all that was ever needed.
    -- Discharged at the fold by `Fold/Preservation.rwAdder_applyNat_cons_k`, which is `rfl`.
    (henv : ∀ f, Circ.applyNat env rwAdder f
      = Circ.applyNat (rwEnvOf bits gSep (gSep + 1) q) rwAdder f)
    (s : (Nat → Bool) × (Nat → Bool)) (hs : s.1 = c.st)
    (hready : IterReadyAt gSep q (pieceCount bits gSep) c.st)
    (hno : ∀ m, m < pieceCount bits gSep →
      segReg gSep m (fun i => EGate.applyNat c.impl c.st (i + q))
        + 1 * decodeReg (cuccaroAdder.addendIdx (segBase gSep m)) gSep
            (fun i => EGate.applyNat c.impl c.st (i + q))
        < 2 ^ (gSep + 1)) :
    contiguousDecode gSep (pieceCount bits gSep)
        (fun i => (Circ.denote env aenv (Circ.seq prog rwAdder) s).1 (i + q))
      = contiguousDecode gSep (pieceCount bits gSep) (fun i => c.st (i + q))
        + c.word % 2 ^ c.W := by
  -- the read's output state, on the reader image
  have hread : (Circ.denote env aenv prog s).1 = EGate.applyNat c.impl c.st := by
    rw [denote_eq_reader_of_lowersToReader env aenv prog c hfrag hlow s, hs]
  rw [denote_seq_rwAdder env aenv prog s, hread, henv]
  -- the adder accumulates from the read's output …
  have hacc := gRunwayAdd_accumulates bits gSep (gSep + 1) q (Nat.succ_pos gSep)
    (EGate.applyNat c.impl c.st) (iterReady_after_read H hready) hno
  simp only [Nat.add_sub_cancel] at hacc
  -- … by exactly the loaded word, and the "before" decode is unchanged by the read
  rw [hacc, addend_after_read H, decode_after_read H]

/-! ## §6b. ★★★ STEP 7 — THE WHOLE WINDOW'S VALUE

`lookupAdd_value` stops at the adder.  The window's third stage, `ge2021Unlookup`, then runs — and
the accumulator's value must survive it.  It does, and for a reason that is structural rather than
lucky: `contiguousDecode` reads ONLY the segments' AUGEND registers (`segReg = decodeReg (augendIdx …)`),
while the unlookup touches only the word register (which is the ADDEND, at the even within-segment
offsets) and the two power-product blocks (which sit above the whole accumulator).

So the release is invisible to the accumulator's value, and the window's value IS the prefix's.

The five `∉ wires` hypotheses are `Unlookup/Workspace.unlkAt_frame`'s, lifted pointwise to every
augend position.  ⚠ Stage (3) contributes NO hypothesis: it is discharged by `flipStage_denote`
(it is the identity on `denote`), never by its footprint — `Circ.wires`'s `.ite` arm evaluates the
predicate and `flipStage` tests `idx "Tbar" …`, so at an unbound table its footprint would collapse
to `[]` and a frame routed through it would be trivially satisfiable. -/

/-- **★★★ ONE WHOLE WINDOW ADDS THE TABLE ENTRY.**

`unaryQROMSeg ⨾ gRunwayAdd ⨾ ge2021Unlookup` takes the accumulator's contiguous decode up by
`T[tOff + base + addr] % 2^W` — the read-add-release cycle, end to end, on the only rail open to it.

Together with `LookupAdd/Workspace.laWindow_word_clean` (the same window returns every word wire to
`|0⟩`) this is the full contract of one lookup-add window, which is what the fold of Step 8
consumes. -/
theorem windowGen_value
    (env : VarEnv) (aenv : ArrEnv) (c : SegCfg) (bits gSep q : Nat) (prog : Circ)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE : GExpr)
    (H : LaPre c bits gSep q)
    (hfrag : mzFragment prog = true)
    (hlow : LowersToReader env aenv prog c)
    -- ★★★ WEAKENED 2026-07-29: was `env = rwEnvOf bits gSep (gSep + 1) q`, a LIST equality.  That
    -- made this theorem uninstantiable at the window fold, which runs its body at
    -- `("k", 0 + k) :: env` — and `("k", j) :: L = L` is impossible for any `j` (length).  The value
    -- column and the preservation column were individually correct and jointly unusable.
    -- `henv` is consumed at exactly ONE position (the `rw` below), namely
    -- `Circ.applyNat env rwAdder`, so the ACTION agreement is all that was ever needed.
    -- Discharged at the fold by `Fold/Preservation.rwAdder_applyNat_cons_k`, which is `rfl`.
    (henv : ∀ f, Circ.applyNat env rwAdder f
      = Circ.applyNat (rwEnvOf bits gSep (gSep + 1) q) rwAdder f)
    (s : (Nat → Bool) × (Nat → Bool)) (hs : s.1 = c.st)
    (hready : IterReadyAt gSep q (pieceCount bits gSep) c.st)
    (hno : ∀ m, m < pieceCount bits gSep →
      segReg gSep m (fun i => EGate.applyNat c.impl c.st (i + q))
        + 1 * decodeReg (cuccaroAdder.addendIdx (segBase gSep m)) gSep
            (fun i => EGate.applyNat c.impl c.st (i + q))
        < 2 ^ (gSep + 1))
    (hppL : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      cuccaroAdder.augendIdx (segBase gSep m) i' + q
        ∉ (ppBody (kLE wE) addrBaseE ppLowE).wires env aenv)
    (hppH : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      cuccaroAdder.augendIdx (segBase gSep m) i' + q
        ∉ (ppBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv)
    (hrelL : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      cuccaroAdder.augendIdx (segBase gSep m) i' + q
        ∉ (relBody (kLE wE) addrBaseE ppLowE).wires env aenv)
    (hrelH : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      cuccaroAdder.augendIdx (segBase gSep m) i' + q
        ∉ (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv)
    (hres : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      cuccaroAdder.augendIdx (segBase gSep m) i' + q
        ∉ (resetStage WE posBaseE posStrideE segLenE segStrideE).wires env aenv) :
    contiguousDecode gSep (pieceCount bits gSep)
        (fun i => (Circ.denote env aenv
          (Circ.seq prog (Circ.seq rwAdder
            (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE)))
          s).1 (i + q))
      = contiguousDecode gSep (pieceCount bits gSep) (fun i => c.st (i + q))
        + c.word % 2 ^ c.W := by
  set t := Circ.denote env aenv (Circ.seq prog rwAdder) s with ht
  have hval := lookupAdd_value env aenv prog c bits gSep q H hfrag hlow henv s hs hready hno
  -- the release is invisible to the accumulator's value: it never touches an AUGEND wire
  have hcong : contiguousDecode gSep (pieceCount bits gSep)
      (fun i => (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE) t).1 (i + q))
      = contiguousDecode gSep (pieceCount bits gSep) (fun i => t.1 (i + q)) := by
    refine contiguousDecode_augend_congr gSep (pieceCount bits gSep) _ _ (fun m i' hm hi => ?_)
    exact unlkAt_frame env aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE
      ppHighE t _ (hppL m i' hm hi) (hppH m i' hm hi) (hrelL m i' hm hi) (hrelH m i' hm hi)
      (hres m i' hm hi)
  show contiguousDecode gSep (pieceCount bits gSep)
      (fun i => (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE) t).1
          (i + q)) = _
  rw [hcong, hval]

/-- **★ The shipped window, as an instance of §6b.**  `laWindow` IS `qromX ⨾ gRunwayAdd ⨾ unlookup`
by `rfl`, so the generic theorem specialises with no proof. -/
theorem laWindow_value
    (env : VarEnv) (aenv : ArrEnv) (c : SegCfg) (bits gSep q : Nat)
    (W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE : GExpr)
    (H : LaPre c bits gSep q)
    (hfrag : mzFragment (qromX W addrBase ancBase posBase posStride segLen segStride tOff
      d ctrl base) = true)
    (hlow : LowersToReader env aenv (qromX W addrBase ancBase posBase posStride segLen segStride
      tOff d ctrl base) c)
    -- ★★★ WEAKENED 2026-07-29: was `env = rwEnvOf bits gSep (gSep + 1) q`, a LIST equality.  That
    -- made this theorem uninstantiable at the window fold, which runs its body at
    -- `("k", 0 + k) :: env` — and `("k", j) :: L = L` is impossible for any `j` (length).  The value
    -- column and the preservation column were individually correct and jointly unusable.
    -- `henv` is consumed at exactly ONE position (the `rw` below), namely
    -- `Circ.applyNat env rwAdder`, so the ACTION agreement is all that was ever needed.
    -- Discharged at the fold by `Fold/Preservation.rwAdder_applyNat_cons_k`, which is `rfl`.
    (henv : ∀ f, Circ.applyNat env rwAdder f
      = Circ.applyNat (rwEnvOf bits gSep (gSep + 1) q) rwAdder f)
    (s : (Nat → Bool) × (Nat → Bool)) (hs : s.1 = c.st)
    (hready : IterReadyAt gSep q (pieceCount bits gSep) c.st)
    (hno : ∀ m, m < pieceCount bits gSep →
      segReg gSep m (fun i => EGate.applyNat c.impl c.st (i + q))
        + 1 * decodeReg (cuccaroAdder.addendIdx (segBase gSep m)) gSep
            (fun i => EGate.applyNat c.impl c.st (i + q))
        < 2 ^ (gSep + 1))
    (hppL : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      cuccaroAdder.augendIdx (segBase gSep m) i' + q
        ∉ (ppBody (kLE wE) addrBaseE ppLowE).wires env aenv)
    (hppH : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      cuccaroAdder.augendIdx (segBase gSep m) i' + q
        ∉ (ppBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv)
    (hrelL : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      cuccaroAdder.augendIdx (segBase gSep m) i' + q
        ∉ (relBody (kLE wE) addrBaseE ppLowE).wires env aenv)
    (hrelH : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      cuccaroAdder.augendIdx (segBase gSep m) i' + q
        ∉ (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv)
    (hres : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      cuccaroAdder.augendIdx (segBase gSep m) i' + q
        ∉ (resetStage WE posBaseE posStrideE segLenE segStrideE).wires env aenv) :
    contiguousDecode gSep (pieceCount bits gSep)
        (fun i => (Circ.denote env aenv
          (laWindow W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base
            WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE) s).1 (i + q))
      = contiguousDecode gSep (pieceCount bits gSep) (fun i => c.st (i + q))
        + c.word % 2 ^ c.W :=
  windowGen_value env aenv c bits gSep q
    (qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base)
    WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE H hfrag hlow henv s hs
    hready hno hppL hppH hrelL hrelH hres

/-! ## §7. ANTI-VACUITY

Three separate risks, all live, all refuted:

* the hypothesis bundle could be unsatisfiable (P3.1);
* the place-value constraint could be an accident of the shipped numbers rather than a real
  constraint (P3.5);
* the conclusion could be an equation between two zeros. -/

/-- **★ `LaPre` is SATISFIABLE at the shipped window-0 configuration.**

`fullEnvG` ships `gSep = 3, pieceLen = 4, bits = 6, W = 5, qStart = 0`, and `gLaRunwayAt`
instantiates the read at `posBase = q+2 = 2`, `posStride = 2`, `segLen = 3`, `segStride = 9`, with
window 0's zones at `addrBase = 19`, `ancBase = 22`.  Every layout field of `LaPre` holds there —
`seg_stride` included, since `2·(3+1)+1 = 9`.

(The `SegPre` and cleanliness fields are conditions on the caller's STATE, not on the layout, so
they are not part of this witness; `pieceCount 6 3 = 2` and `W = 5 ≤ 2·3 = 6` are.) -/
theorem shipped_layout_satisfies_LaPre :
    (0 : Nat) < 3
    ∧ (0 : Nat) + 2 = 2
    ∧ 2 * (3 + 1) + 1 = 9
    ∧ pieceCount 6 3 = 2
    ∧ 5 ≤ pieceCount 6 3 * 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **★★ THE PLACE-VALUE CONSTRAINT IS LOAD-BEARING.**  With one runway-padding bit
(`pieceLen = 5, gSep = 3`) the QROM's output map and the adder's addend map DISAGREE — word bit 3
goes to wire 8 while the adder reads it at wire 13.  So `LaPre.seg_stride` excludes a real
configuration, and is not bookkeeping.

⚠ That excluded configuration is the paper's own RSA-2048 one — see the header. -/
theorem padding_breaks_the_place_values :
    posSeg (0 + 2) (2 * 5 + 1) 2 3 3 ≠ runwayAddendIdx 3 0 3
    ∧ posSeg (0 + 2) (2 * (3 + 1) + 1) 2 3 3 = runwayAddendIdx 3 0 3 := by
  constructor <;> decide

/-- **★ The conclusion is not `0 = 0 + 0`.**  At `W = 5` a table row of `21` gives
`21 % 2^5 = 21 ≠ 0`, so §6 asserts that the accumulator moves. -/
theorem loaded_value_is_nonzero : (21 : Nat) % 2 ^ 5 = 21 ∧ (21 : Nat) % 2 ^ 5 ≠ 0 := by
  constructor <;> decide

/-- **★ The width gap is real, not an artefact.**  At the shipped numbers the addend region holds
`pc·gSep = 6` bits while the read writes `W = 5`, so §3's second case — the bits above `W`, which
`LaPre.high_clean` governs — is NON-EMPTY.  A proof that only covered `W = pc·gSep` would not
apply to the shipped program. -/
theorem width_gap_is_nonempty : 5 < pieceCount 6 3 * 3 := by decide

/-! ## §8. ★★ THE JOINT WITNESS

§7 shows the LAYOUT fields of `LaPre` hold at the shipped numbers.  That is not enough: `LaPre` also
carries state conditions (`SegPre`, `high_clean`), and §6 carries two more on top of it
(`IterReadyAt`, the no-overflow bound).  A bundle whose fields are individually satisfiable can
still be jointly contradictory — that is exactly how a capstone in this repo once proved `False`
kernel-cleanly — and `#verify_clean` cannot see it.

So the whole conjunction is discharged at ONE state, below.  The configuration is
`cfgOf` at the shipped window-0 layout, so it is the same term `qromX_lowersToReader` produces
rather than a hand-rolled lookalike; the table is constant `21`, and the entry state has the
sub-tree control set and every other wire clean. -/

/-- The witness table: `T[a] = 21` at every address. -/
def wAenv : ArrEnv := [("T", fun _ => 21)]

/-- The witness entry state: the sub-tree control set, every other wire clean. -/
def wSt : Nat → Bool := fun w => decide (w = 900)

/-- **The shipped window-0 configuration**, built by `cfgOf` — the same constructor
`qromX_lowersToReader` uses, so `hlow` is available at this very term. -/
def wCfg : SegCfg := cfgOf 5 19 22 2 2 3 9 0 wAenv 3 900 0 wSt

/-- The witness reads a non-zero word. -/
theorem wCfg_word : wCfg.word = 21 := rfl

/-- **★★ EVERY LAYOUT AND STATE HYPOTHESIS OF `LaPre`, AT ONE CONFIGURATION.** -/
theorem wCfg_LaPre : LaPre wCfg 6 3 0 :=
  { gSep_pos := by decide
    seg :=
      { layout := by decide
        -- ⚠ `wCfg.d` / `wCfg.W` are opaque to `omega`; re-type each bound at the literal first.
        anc_out := fun i j hi hj => by
          have hi2 : i < 3 := hi
          have hj2 : j < 5 := hj
          show 22 + i ≠ 2 + 9 * (j / 3) + 2 * (j % 3)
          omega
        anc_addr := fun i i' hi hi' => by
          have hi2 : i < 3 := hi
          have hi3 : i' < 3 := hi'
          show 22 + i ≠ 19 + i'
          omega
        addr_out := fun i j hi hj => by
          have hi2 : i < 3 := hi
          have hj2 : j < 5 := hj
          show 19 + i ≠ 2 + 9 * (j / 3) + 2 * (j % 3)
          omega
        ctrl_out := fun j hj => by
          have hj2 : j < 5 := hj
          show (900 : Nat) ≠ 2 + 9 * (j / 3) + 2 * (j % 3)
          omega
        ctrl_anc := fun i hi => by
          have hi2 : i < 3 := hi
          show (900 : Nat) ≠ 22 + i
          omega
        anc_clean := fun i hi => by
          have hi2 : i < 3 := hi
          show wSt (22 + i) = false
          simp only [wSt, decide_eq_false_iff_not]
          omega
        word_clean := fun j hj => by
          have hj2 : j < 5 := hj
          show wSt (2 + 9 * (j / 3) + 2 * (j % 3)) = false
          simp only [wSt, decide_eq_false_iff_not]
          omega }
    ctrl_set := rfl
    pos_base := rfl
    seg_stride := rfl
    pos_stride := rfl
    seg_len := rfl
    w_le := by decide
    high_clean := fun t h1 h2 => by
      have h1' : 5 ≤ t := h1
      have h2' : t < 6 := h2
      show wSt (0 + (t / 3) * (2 * 3 + 3) + 2 * (t % 3) + 2) = false
      simp only [wSt, decide_eq_false_iff_not]
      omega
    anc_out_acc := fun i m o hi hm ho => by
      have hi2 : i < 3 := hi
      have hm2 : m < 2 := hm
      show 22 + i ≠ 0 + m * (2 * 3 + 3) + o
      omega }

/-- **★ …and the adder's entry invariant holds at the same state.** -/
theorem wCfg_iterReady : IterReadyAt 3 0 (pieceCount 6 3) wCfg.st := by
  intro m hm
  have hm2 : m < 2 := hm
  refine ⟨?_, ?_⟩
  · show wSt (m * (2 * 3 + 3) + 0) = false
    simp only [wSt, decide_eq_false_iff_not]
    omega
  · show wSt (m * (2 * 3 + 3) + 2 * 3 + 2 + 0) = false
    simp only [wSt, decide_eq_false_iff_not]
    omega

/-- **★ …and the no-overflow bound holds after the read.**

Not by computing the read: the accumulator's AUGEND wires are at odd within-segment offsets, so §4's
frame says the read leaves them at their (clean) entry values and every `segReg` is `0`; the addend
then contributes at most `2^gSep − 1`, and `2^gSep < 2^(gSep+1)`. -/
theorem wCfg_hno : ∀ m, m < pieceCount 6 3 →
    segReg 3 m (fun i => EGate.applyNat wCfg.impl wCfg.st (i + 0))
      + 1 * decodeReg (cuccaroAdder.addendIdx (segBase 3 m)) 3
          (fun i => EGate.applyNat wCfg.impl wCfg.st (i + 0))
      < 2 ^ (3 + 1) := by
  intro m hm
  have hm2 : m < 2 := hm
  have haug : segReg 3 m (fun i => EGate.applyNat wCfg.impl wCfg.st (i + 0)) = 0 := by
    refine BabbushQROM.decodeReg_eq_zero _ 4 _ (fun i hi => ?_)
    show EGate.applyNat wCfg.impl wCfg.st (cuccaroAdder.augendIdx (segBase 3 m) i + 0) = false
    have he : cuccaroAdder.augendIdx (segBase 3 m) i + 0 = 0 + segBase 3 m + (2 * i + 1) := by
      show segBase 3 m + 2 * i + 1 + 0 = _
      omega
    rw [he, qrom_frame_offset wCfg_LaPre m (2 * i + 1) hm (by omega) (fun t _ => by omega)]
    show wSt (0 + m * (2 * 3 + 3) + (2 * i + 1)) = false
    simp only [wSt, decide_eq_false_iff_not]
    omega
  have hadd := BabbushQROM.decodeReg_lt_two_pow
    (cuccaroAdder.addendIdx (segBase 3 m)) 3
    (fun i => EGate.applyNat wCfg.impl wCfg.st (i + 0))
  rw [haug]
  norm_num at hadd ⊢
  omega

/-- **★★★ THE NON-VACUITY CERTIFICATE FOR §6.**  Every hypothesis of `lookupAdd_value` — the
lowering, the fragment guard, the whole of `LaPre`, `IterReadyAt` and the no-overflow bound — holds
simultaneously at the shipped window-0 configuration, and the conclusion there is that the
accumulator goes up by `21`, not by `0`.

So §6 is an implication with an inhabited antecedent and a non-trivial consequent. -/
theorem lookupAdd_value_is_inhabited (env : VarEnv) (henv : env = rwEnvOf 6 3 4 0)
    (s : (Nat → Bool) × (Nat → Bool)) (hs : s.1 = wSt) :
    contiguousDecode 3 (pieceCount 6 3)
        (fun i => (Circ.denote env wAenv
          (Circ.seq (qromX 5 19 22 2 2 3 9 0 3 900 0) rwAdder) s).1 (i + 0))
      = contiguousDecode 3 (pieceCount 6 3) (fun i => wSt (i + 0)) + 21 := by
  have h := lookupAdd_value env wAenv (qromX 5 19 22 2 2 3 9 0 3 900 0) wCfg 6 3 0
    wCfg_LaPre
    (qromX_mzFragment 5 19 22 2 2 3 9 0 3 900 0)
    (qromX_lowersToReader 5 19 22 2 2 3 9 0 env wAenv 3 900 0 wSt)
    -- the witness still has the LIST equality, which trivially gives the weaker ACTION agreement
    (fun f => by rw [henv]) s hs wCfg_iterReady wCfg_hno
  exact h

/-- **★ …and the antecedent is not satisfied only at the all-clean state.**  The witness state has
the control wire SET, which `LaPre.ctrl_set` demands and which is what makes the read fire at all —
so §8 is not the degenerate "nothing is true, nothing happens" instance. -/
theorem witness_control_is_set : wSt 900 = true ∧ wSt 0 = false := by
  constructor <;> rfl

end FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.posSeg_eq_runwayAddendIdx
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.runwayAddendIdx_pair
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.LaPre.pos_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.qrom_writes_bit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.qrom_frame_offset
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.addend_after_read
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.decode_after_read
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.iterReady_after_read
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.denote_seq_rwAdder
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.lookupAdd_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.windowGen_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.laWindow_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.shipped_layout_satisfies_LaPre
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.padding_breaks_the_place_values
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.loaded_value_is_nonzero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.width_gap_is_nonempty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.wCfg_word
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.wCfg_LaPre
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.wCfg_iterReady
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.wCfg_hno
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.lookupAdd_value_is_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.witness_control_is_set
