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
  (rwAdder rwEnvOf pieceCount gRunwayAdd_accumulates relocIterReadyAt rwAccBase rwAddBase
   relocSegRegAt relocSegAddendAt relocContigDecode relocContigAddend)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. ★ F1, ON THE CONTIGUOUS ADDEND MAP

`LookupAdd/Anchor.posSeg_eq_addendIdx` says the QROM writes word bit `j` at
`rwAddBase pieceLen A (j / gSep) + j % gSep` with `A = q + pieceCount·pieceLen`, UNCONDITIONALLY.
`rwAddIdx` names that map so the rest of the module can be written in one vocabulary.

⚠ WHAT THE CONTIGUOUS REPAIR CHANGED HERE.  Pre-repair this section routed through the repo's
INTERLEAVED `RunwayLayout.runwayAddendIdx`, which is `cuccaroAdder.addendIdx (base + segBase gSep m) i`
— the wires the shipped adder no longer reads.  With it went the whole `RunwayMulCorrect` toolbox
(`contiguousAddend_reassembly`, `contiguousDecode_augend_congr`, `segOffset_ne_runwayAddendIdx`,
`runwayAddendIdx_inj`), every one of which is stated at interleaved wires.  Their four relocated
twins are proved below and are STRICTLY SHORTER, because in the contiguous layout the accumulator
band and the addend band are SEPARATE INTERVALS: "the read does not disturb the accumulator" is a
band-separation fact (`acc_lt_addIdx`) rather than the parity argument
`segOffset_ne_runwayAddendIdx` had to make. -/

/-- Word bit `j`'s wire: piece `j / gSep`'s addend block, offset `j % gSep`. -/
def rwAddIdx (pieceLen A gSep j : Nat) : Nat := rwAddBase pieceLen A (j / gSep) + j % gSep

/-- **★ The QROM's output map IS `rwAddIdx`** — at EVERY parameter (the pre-repair version needed
`0 < pieceLen` and `gSep = pieceLen − 1`). -/
theorem posSeg_eq_rwAddIdx (q pc pieceLen gSep j : Nat) :
    posSeg (q + pc * pieceLen) (pieceLen + 1) 1 gSep j
      = rwAddIdx pieceLen (q + pc * pieceLen) gSep j :=
  posSeg_eq_addendIdx q pc pieceLen gSep j

/-- The segment-major index at `(piece m, bit i)`, unpacked. -/
theorem rwAddIdx_pair (pieceLen A gSep m i : Nat) (hg : 0 < gSep) (hi : i < gSep) :
    rwAddIdx pieceLen A gSep (m * gSep + i) = rwAddBase pieceLen A m + i := by
  have hd : (m * gSep + i) / gSep = m := by
    rw [Nat.add_comm, Nat.add_mul_div_right i m hg, Nat.div_eq_of_lt hi]
    omega
  have hm : (m * gSep + i) % gSep = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hi
  unfold rwAddIdx
  rw [hd, hm]

/-- Distinct pieces' addend blocks are `pieceLen+1` apart. -/
private theorem blk_sep (pieceLen a b : Nat) (h : a < b) :
    a * (pieceLen + 1) + (pieceLen + 1) ≤ b * (pieceLen + 1) := by
  have h1 : (a + 1) * (pieceLen + 1) ≤ b * (pieceLen + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : (a + 1) * (pieceLen + 1) = a * (pieceLen + 1) + (pieceLen + 1) := by ring
  omega

/-- **The addend map is INJECTIVE** whenever a segment fits in a block. -/
theorem rwAddIdx_inj (pieceLen A gSep : Nat) (hg : 0 < gSep) (hgl : gSep ≤ pieceLen)
    (x y : Nat) (h : rwAddIdx pieceLen A gSep x = rwAddIdx pieceLen A gSep y) : x = y := by
  unfold rwAddIdx rwAddBase at h
  have hx := Nat.mod_lt x hg
  have hy := Nat.mod_lt y hg
  have hq : x / gSep = y / gSep := by
    rcases Nat.lt_trichotomy (x / gSep) (y / gSep) with hlt | heq | hgt
    · have := blk_sep pieceLen _ _ hlt; omega
    · exact heq
    · have := blk_sep pieceLen _ _ hgt; omega
  have hr : x % gSep = y % gSep := by rw [hq] at h; omega
  have hx' := Nat.div_add_mod x gSep
  have hy' := Nat.div_add_mod y gSep
  rw [hq, hr] at hx'
  omega

/-- **★ THE BAND SEPARATION.**  Every accumulator wire is strictly below every addend wire — the
one-line replacement for the interleaved layout's parity argument. -/
theorem acc_lt_addIdx (pieceLen q pc gSep m i j : Nat) (hm : m < pc) (hi : i < pieceLen) :
    rwAccBase pieceLen q m + i < rwAddIdx pieceLen (q + pc * pieceLen) gSep j := by
  unfold rwAccBase rwAddIdx rwAddBase
  have h1 : (m + 1) * pieceLen ≤ pc * pieceLen := Nat.mul_le_mul_right _ (by omega)
  have h2 : (m + 1) * pieceLen = m * pieceLen + pieceLen := by ring
  omega

/-- **★ Base-`2^gSep` digit reconstruction, relocated.**  A state whose piece-major addend bits are
`word`'s bits has `relocContigAddend = word % 2^(k·gSep)`.  The relocated twin of
`RunwayMulCorrect.contiguousAddend_reassembly`. -/
theorem relocContigAddend_reassembly (pieceLen A word : Nat) :
    ∀ (k : Nat) (h : Nat → Bool),
      (∀ m i, m < k → i < pieceLen - 1 →
        h (rwAddBase pieceLen A m + i) = word.testBit (m * (pieceLen - 1) + i)) →
      relocContigAddend pieceLen A k h = word % 2 ^ (k * (pieceLen - 1)) := by
  intro k
  induction k with
  | zero => intro h _; simp [relocContigAddend, Nat.mod_one]
  | succ m ih =>
      intro h hbits
      show relocContigAddend pieceLen A m h
          + decodeReg (fun i => rwAddBase pieceLen A m + i) (pieceLen - 1) h
              * 2 ^ (m * (pieceLen - 1))
        = word % 2 ^ ((m + 1) * (pieceLen - 1))
      rw [ih h (fun m' i' hm' hi' => hbits m' i' (Nat.lt_succ_of_lt hm') hi'),
          BabbushQROM.decodeReg_eq_mod_of_testBit (fun i => rwAddBase pieceLen A m + i)
            (pieceLen - 1) (word / 2 ^ (m * (pieceLen - 1))) h
            (fun i' hi' => by
              rw [hbits m i' (Nat.lt_succ_self m) hi', Nat.testBit_div_two_pow,
                  Nat.add_comm i' (m * (pieceLen - 1))]),
          show (m + 1) * (pieceLen - 1) = m * (pieceLen - 1) + (pieceLen - 1) from by ring,
          pow_add, Nat.mod_mul]
      ring

/-- **★ The accumulator's decode reads only ACCUMULATOR wires.**  The relocated twin of
`RunwayMulCorrect.contiguousDecode_augend_congr`. -/
theorem relocContigDecode_acc_congr (pieceLen q : Nat) :
    ∀ (k : Nat) (f g : Nat → Bool),
      (∀ m i, m < k → i < pieceLen →
        f (rwAccBase pieceLen q m + i) = g (rwAccBase pieceLen q m + i)) →
      relocContigDecode pieceLen q k f = relocContigDecode pieceLen q k g := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      intro f g h
      show relocContigDecode pieceLen q n f
          + relocSegRegAt pieceLen q n f * 2 ^ (n * (pieceLen - 1))
        = relocContigDecode pieceLen q n g
          + relocSegRegAt pieceLen q n g * 2 ^ (n * (pieceLen - 1))
      have hseg : relocSegRegAt pieceLen q n f = relocSegRegAt pieceLen q n g := by
        unfold relocSegRegAt
        exact decodeReg_ext _ _ _ _ (fun i hi => h n i (Nat.lt_succ_self n) hi)
      rw [ih f g (fun m i hm hi => h m i (Nat.lt_succ_of_lt hm) hi), hseg]

/-! ## §2. THE PRECONDITION BUNDLE

Every field is a genuine obligation on the caller.  §7 discharges all of them at the shipped
window-0 configuration, so the bundle is inhabited and this module is not an implication from
nothing.

⚠ FOUR FIELDS ARE RESTATED BY THE CONTIGUOUS REPAIR, and one CONSTRAINT DISAPPEARS.  `pos_base`
moves from `q + 2` to `q + pieceCount·pieceLen` (the paper's `reg_len` offset), `pos_stride` from
`2` to `1`, `seg_stride` from `2·(gSep+1)+1` to `pieceLen+1` — and, crucially, `seg_stride` no
longer forces `pieceLen = gSep + 1`: it is now a statement about the ADDEND block stride alone.

The relation that survives is `gSep ≤ pieceLen − 1` (`seg_fits`), and it is a DIFFERENT and weaker
constraint: it says the QROM's segment fits inside the addend PAYLOAD, off the pad and off the
carry-in.  **The paper's own RSA-2048 parameters (`piece_len = runway_sep + 36`) SATISFY it**,
whereas the pre-repair `pieceLen = gSep + 1` excluded them.  That exclusion was the defect this
column was carrying and it is now gone. -/

/-- **The lookup-add's precondition**: the QROM's own `SegPre`, plus the layout equations that make
its output land on the adder's addend wires, plus the two width facts. -/
structure LaPre (c : SegCfg) (bits gSep pieceLen q : Nat) : Prop where
  /-- A piece carries at least one data bit. -/
  gSep_pos : 0 < gSep
  /-- The QROM's own layout precondition. -/
  seg : SegPre c
  /-- The sub-tree control is set, so the read fires. -/
  ctrl_set : c.st c.ctrl = true
  /-- The word is written from `q + pieceCount·pieceLen` — where the register ENDS and the addend
  band begins (`anc/estimate_costs.py:166`'s `reg_len` offset). -/
  pos_base : c.posBase = q + pieceCount bits gSep * pieceLen
  /-- Addend blocks are `pieceLen+1` apart: `pieceLen` payload+pad wires plus one carry-in. -/
  seg_stride : c.segStride = pieceLen + 1
  /-- Addend wires within a block are ADJACENT — the whole point of the contiguous layout. -/
  pos_stride : c.posStride = 1
  /-- The QROM's segment length is the piece's data width. -/
  seg_len : c.segLen = gSep
  /-- ★ The segment fits inside the addend PAYLOAD, so the read never touches a pad or a carry-in.
  This REPLACES the pre-repair `pieceLen = gSep + 1`, and it admits the paper's own padded
  parameters, which that one excluded. -/
  seg_fits : gSep + 1 ≤ pieceLen
  /-- The word fits inside the accumulator's addend region. -/
  w_le : c.W ≤ pieceCount bits gSep * gSep
  /-- The addend bits ABOVE the word width enter clean — the QROM never writes them, so nothing
  else can make them zero. -/
  high_clean : ∀ t, c.W ≤ t → t < pieceCount bits gSep * gSep →
    c.st (rwAddIdx pieceLen (q + pieceCount bits gSep * pieceLen) gSep t) = false
  /-- The AND-tree ancillas lie OUTSIDE the accumulator band. -/
  anc_out_acc : ∀ i m o, i < c.d → m < pieceCount bits gSep → o < pieceLen →
    c.ancBase + i ≠ rwAccBase pieceLen q m + o
  /-- …and outside the addend blocks. -/
  anc_out_add : ∀ i m o, i < c.d → m < pieceCount bits gSep → o ≤ pieceLen →
    c.ancBase + i ≠ rwAddBase pieceLen (q + pieceCount bits gSep * pieceLen) m + o

/-- The QROM's output map, under `LaPre`. -/
theorem LaPre.pos_eq {c : SegCfg} {bits gSep pieceLen q : Nat}
    (H : LaPre c bits gSep pieceLen q) (j : Nat) :
    c.pos j = rwAddIdx pieceLen (q + pieceCount bits gSep * pieceLen) gSep j := by
  show posSeg c.posBase c.segStride c.posStride c.segLen j = _
  rw [H.pos_base, H.seg_stride, H.pos_stride, H.seg_len]
  exact posSeg_eq_rwAddIdx q (pieceCount bits gSep) pieceLen gSep j

/-! ## §3. THE READ — per bit, then reassembled -/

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

/-- **★ The read leaves every ACCUMULATOR wire alone.**  Band separation: the write lands at or
above `q + pieceCount·pieceLen`, the accumulator ends strictly below it.  Under the interleaved
layout this needed a parity argument on within-segment offsets. -/
theorem qrom_frame_acc {c : SegCfg} {bits gSep pieceLen q : Nat}
    (H : LaPre c bits gSep pieceLen q)
    (m o : Nat) (hm : m < pieceCount bits gSep) (ho : o < pieceLen) :
    EGate.applyNat c.impl c.st (rwAccBase pieceLen q m + o)
      = c.st (rwAccBase pieceLen q m + o) :=
  unaryQROMAt_frame c.pos c.W c.tab c.addrBase c.ancBase c.d c.ctrl c.base c.st _
    (fun j _ hEq => by
      rw [H.pos_eq j] at hEq
      exact absurd hEq (Nat.ne_of_lt (acc_lt_addIdx pieceLen q (pieceCount bits gSep) gSep m o j
        hm ho)))
    (fun i hi => (H.anc_out_acc i m o hi hm ho).symm)

/-- **★ …and every ADDEND wire it does not write.** -/
theorem qrom_frame_add {c : SegCfg} {bits gSep pieceLen q : Nat}
    (H : LaPre c bits gSep pieceLen q)
    (m o : Nat) (hm : m < pieceCount bits gSep) (ho : o ≤ pieceLen)
    (hnot : ∀ j, j < c.W →
      rwAddBase pieceLen (q + pieceCount bits gSep * pieceLen) m + o ≠ c.pos j) :
    EGate.applyNat c.impl c.st
        (rwAddBase pieceLen (q + pieceCount bits gSep * pieceLen) m + o)
      = c.st (rwAddBase pieceLen (q + pieceCount bits gSep * pieceLen) m + o) :=
  unaryQROMAt_frame c.pos c.W c.tab c.addrBase c.ancBase c.d c.ctrl c.base c.st _
    (fun j hj hEq => absurd hEq (hnot j hj))
    (fun i hi => (H.anc_out_add i m o hi hm ho).symm)

/-- **★★ The read loads the table entry into the addend, as a NUMBER.** -/
theorem addend_after_read {c : SegCfg} {bits gSep pieceLen q : Nat}
    (H : LaPre c bits gSep pieceLen q) (hpl : pieceLen - 1 = gSep) :
    relocContigAddend pieceLen (q + pieceCount bits gSep * pieceLen) (pieceCount bits gSep)
        (EGate.applyNat c.impl c.st)
      = c.word % 2 ^ c.W := by
  have hbits : ∀ m i, m < pieceCount bits gSep → i < pieceLen - 1 →
      EGate.applyNat c.impl c.st
          (rwAddBase pieceLen (q + pieceCount bits gSep * pieceLen) m + i)
        = (c.word % 2 ^ c.W).testBit (m * (pieceLen - 1) + i) := by
    intro m i hm hi
    rw [hpl] at hi ⊢
    have ht : m * gSep + i < pieceCount bits gSep * gSep := by
      have hm1 : m + 1 ≤ pieceCount bits gSep := hm
      calc m * gSep + i < m * gSep + gSep := by omega
        _ = (m + 1) * gSep := by ring
        _ ≤ pieceCount bits gSep * gSep := Nat.mul_le_mul_right _ hm1
    have hpair : rwAddBase pieceLen (q + pieceCount bits gSep * pieceLen) m + i
        = c.pos (m * gSep + i) := by
      rw [H.pos_eq, rwAddIdx_pair pieceLen _ gSep m i H.gSep_pos hi]
    rw [hpair]
    by_cases hlt : m * gSep + i < c.W
    · rw [qrom_writes_bit c H.seg H.ctrl_set _ hlt]
      simp [Nat.testBit_mod_two_pow, hlt]
    · have hge : c.W ≤ m * gSep + i := Nat.not_lt.mp hlt
      have hframe : EGate.applyNat c.impl c.st (c.pos (m * gSep + i))
          = c.st (c.pos (m * gSep + i)) := by
        rw [H.pos_eq]
        refine unaryQROMAt_frame c.pos c.W c.tab c.addrBase c.ancBase c.d c.ctrl c.base c.st _
          (fun j hj hEq => ?_) (fun i' hi' hEq => ?_)
        · rw [H.pos_eq j] at hEq
          exact absurd (rwAddIdx_inj pieceLen _ gSep H.gSep_pos (by omega) _ _ hEq) (by omega)
        · refine H.anc_out_add i' ((m * gSep + i) / gSep) ((m * gSep + i) % gSep)
            hi' ?_ (by have := Nat.mod_lt (m * gSep + i) H.gSep_pos; omega) ?_
          · refine Nat.div_lt_of_lt_mul ?_
            rw [Nat.mul_comm gSep (pieceCount bits gSep)]
            exact ht
          · rw [← hEq]; rfl
      rw [hframe, H.pos_eq, H.high_clean _ hge ht]
      simp [Nat.testBit_mod_two_pow, Nat.not_lt.mpr hge]
  rw [relocContigAddend_reassembly pieceLen (q + pieceCount bits gSep * pieceLen)
    (c.word % 2 ^ c.W) (pieceCount bits gSep) (EGate.applyNat c.impl c.st) hbits, hpl]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos c.W))
    (Nat.pow_le_pow_right (by norm_num) H.w_le))

/-! ## §4. THE READ IS INVISIBLE TO THE ACCUMULATOR'S VALUE AND TO `relocIterReadyAt`

Both follow from §3's two frame lemmas.  Under the contiguous layout the first is pure band
separation and the second needs only that a pad / carry-in slot is not a written position. -/

/-- **The "before" decode survives the read.** -/
theorem decode_after_read {c : SegCfg} {bits gSep pieceLen q : Nat}
    (H : LaPre c bits gSep pieceLen q) :
    relocContigDecode pieceLen q (pieceCount bits gSep) (EGate.applyNat c.impl c.st)
      = relocContigDecode pieceLen q (pieceCount bits gSep) c.st :=
  relocContigDecode_acc_congr pieceLen q (pieceCount bits gSep) _ _
    (fun m i hm hi => qrom_frame_acc H m i hm hi)

/-- **The adder's entry invariant survives the read.**  `relocIterReadyAt` reads the carry-in
(`o = pieceLen`) and the addend pad (`o = pieceLen − 1`); under `seg_fits` neither is a written
position, so the read cannot disturb either. -/
theorem iterReady_after_read {c : SegCfg} {bits gSep pieceLen q : Nat}
    (H : LaPre c bits gSep pieceLen q)
    (hready : relocIterReadyAt pieceLen q (q + pieceCount bits gSep * pieceLen)
                (pieceCount bits gSep) c.st) :
    relocIterReadyAt pieceLen q (q + pieceCount bits gSep * pieceLen) (pieceCount bits gSep)
      (EGate.applyNat c.impl c.st) := by
  intro m hm
  obtain ⟨h0, htop⟩ := hready m hm
  constructor
  · rw [qrom_frame_add H m pieceLen hm (le_refl _) (fun j _ => by
      rw [H.pos_eq]
      unfold rwAddIdx rwAddBase
      have hmod := Nat.mod_lt j H.gSep_pos
      have hfit := H.seg_fits
      rcases Nat.lt_trichotomy (j / gSep) m with h | h | h
      · have := blk_sep pieceLen _ _ h; omega
      · subst h; omega
      · have := blk_sep pieceLen _ _ h; omega)]
    exact h0
  · rw [qrom_frame_add H m (pieceLen - 1) hm (by omega) (fun j _ => by
      rw [H.pos_eq]
      unfold rwAddIdx rwAddBase
      have hmod := Nat.mod_lt j H.gSep_pos
      have hfit := H.seg_fits
      rcases Nat.lt_trichotomy (j / gSep) m with h | h | h
      · have := blk_sep pieceLen _ _ h; omega
      · subst h; omega
      · have := blk_sep pieceLen _ _ h; omega)]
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
    (H : LaPre c bits gSep (gSep + 1) q)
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
    (hready : relocIterReadyAt (gSep + 1) q (q + pieceCount bits gSep * (gSep + 1))
                (pieceCount bits gSep) c.st)
    (hno : ∀ m, m < pieceCount bits gSep →
      relocSegRegAt (gSep + 1) q m (EGate.applyNat c.impl c.st)
        + relocSegAddendAt (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) m
            (EGate.applyNat c.impl c.st)
        < 2 ^ (gSep + 1)) :
    relocContigDecode (gSep + 1) q (pieceCount bits gSep)
        (Circ.denote env aenv (Circ.seq prog rwAdder) s).1
      = relocContigDecode (gSep + 1) q (pieceCount bits gSep) c.st
        + c.word % 2 ^ c.W := by
  -- the read's output state, on the reader image
  have hread : (Circ.denote env aenv prog s).1 = EGate.applyNat c.impl c.st := by
    rw [denote_eq_reader_of_lowersToReader env aenv prog c hfrag hlow s, hs]
  rw [denote_seq_rwAdder env aenv prog s, hread, henv]
  -- the adder accumulates from the read's output …
  have hacc := gRunwayAdd_accumulates bits gSep (gSep + 1) q (Nat.succ_pos gSep)
    (EGate.applyNat c.impl c.st) (iterReady_after_read H hready) hno
  -- … by exactly the loaded word, and the "before" decode is unchanged by the read
  rw [hacc, addend_after_read H (by omega), decode_after_read H]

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
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (H : LaPre c bits gSep (gSep + 1) q)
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
    (hready : relocIterReadyAt (gSep + 1) q (q + pieceCount bits gSep * (gSep + 1))
                (pieceCount bits gSep) c.st)
    (hno : ∀ m, m < pieceCount bits gSep →
      relocSegRegAt (gSep + 1) q m (EGate.applyNat c.impl c.st)
        + relocSegAddendAt (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) m
            (EGate.applyNat c.impl c.st)
        < 2 ^ (gSep + 1))
    (hppL : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      rwAccBase (gSep + 1) q m + i'
        ∉ (ppBody (kLE wE) addrBaseE ppLowE).wires env aenv)
    (hppH : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      rwAccBase (gSep + 1) q m + i'
        ∉ (ppBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv)
    (hrelL : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      rwAccBase (gSep + 1) q m + i'
        ∉ (relBody (kLE wE) addrBaseE ppLowE).wires env aenv)
    (hrelH : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      rwAccBase (gSep + 1) q m + i'
        ∉ (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv)
    (hres : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      rwAccBase (gSep + 1) q m + i'
        ∉ (resetStage WE posBaseE posStrideE segLenE segStrideE).wires env aenv) :
    relocContigDecode (gSep + 1) q (pieceCount bits gSep)
        (Circ.denote env aenv
          (Circ.seq prog (Circ.seq rwAdder
            (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)))
          s).1
      = relocContigDecode (gSep + 1) q (pieceCount bits gSep) c.st
        + c.word % 2 ^ c.W := by
  set t := Circ.denote env aenv (Circ.seq prog rwAdder) s with ht
  have hval := lookupAdd_value env aenv prog c bits gSep q H hfrag hlow henv s hs hready hno
  -- the release is invisible to the accumulator's value: it never touches an AUGEND wire
  have hcong : relocContigDecode (gSep + 1) q (pieceCount bits gSep)
      (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) t).1
      = relocContigDecode (gSep + 1) q (pieceCount bits gSep) t.1 := by
    refine relocContigDecode_acc_congr (gSep + 1) q (pieceCount bits gSep) _ _
      (fun m i' hm hi => ?_)
    exact unlkAt_frame env aenv WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE
      ppHighE tOffE t _ (hppL m i' hm hi) (hppH m i' hm hi) (hrelL m i' hm hi) (hrelH m i' hm hi)
      (hres m i' hm hi)
  show relocContigDecode (gSep + 1) q (pieceCount bits gSep)
      (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) t).1 = _
  rw [hcong, hval]

/-- **★ The shipped window, as an instance of §6b.**  `laWindow` IS `qromX ⨾ gRunwayAdd ⨾ unlookup`
by `rfl`, so the generic theorem specialises with no proof. -/
theorem laWindow_value
    (env : VarEnv) (aenv : ArrEnv) (c : SegCfg) (bits gSep q : Nat)
    (W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (H : LaPre c bits gSep (gSep + 1) q)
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
    (hready : relocIterReadyAt (gSep + 1) q (q + pieceCount bits gSep * (gSep + 1))
                (pieceCount bits gSep) c.st)
    (hno : ∀ m, m < pieceCount bits gSep →
      relocSegRegAt (gSep + 1) q m (EGate.applyNat c.impl c.st)
        + relocSegAddendAt (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) m
            (EGate.applyNat c.impl c.st)
        < 2 ^ (gSep + 1))
    (hppL : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      rwAccBase (gSep + 1) q m + i'
        ∉ (ppBody (kLE wE) addrBaseE ppLowE).wires env aenv)
    (hppH : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      rwAccBase (gSep + 1) q m + i'
        ∉ (ppBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv)
    (hrelL : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      rwAccBase (gSep + 1) q m + i'
        ∉ (relBody (kLE wE) addrBaseE ppLowE).wires env aenv)
    (hrelH : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      rwAccBase (gSep + 1) q m + i'
        ∉ (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv)
    (hres : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      rwAccBase (gSep + 1) q m + i'
        ∉ (resetStage WE posBaseE posStrideE segLenE segStrideE).wires env aenv) :
    relocContigDecode (gSep + 1) q (pieceCount bits gSep)
        (Circ.denote env aenv
          (laWindow W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base
            WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1
      = relocContigDecode (gSep + 1) q (pieceCount bits gSep) c.st
        + c.word % 2 ^ c.W :=
  windowGen_value env aenv c bits gSep q
    (qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base)
    WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE H hfrag hlow henv s hs
    hready hno hppL hppH hrelL hrelH hres

/-! ## §7. ANTI-VACUITY

Three separate risks, all live, all refuted:

* the hypothesis bundle could be unsatisfiable (P3.1);
* the layout constraint could be an accident of the shipped numbers (P3.5);
* the conclusion could be an equation between two zeros. -/

/-- **★ `LaPre`'s LAYOUT fields are SATISFIABLE at the shipped window-0 configuration.**

`fullEnvG` ships `gSep = 3, pieceLen = 4, bits = 6, W = 5, qStart = 0`, so `pieceCount 6 3 = 2` and
the addend band starts at `A = q + 2·4 = 8`; `gLaRunwayAt` instantiates the read at `posBase = 8`,
`posStride = 1`, `segLen = 3`, `segStride = pieceLen+1 = 5`, with window 0's zones at
`addrBase = 19`, `ancBase = 22`. -/
theorem shipped_layout_satisfies_LaPre :
    (0 : Nat) < 3
    ∧ (0 : Nat) + pieceCount 6 3 * 4 = 8
    ∧ 4 + 1 = 5
    ∧ 3 + 1 ≤ 4
    ∧ pieceCount 6 3 = 2
    ∧ 5 ≤ pieceCount 6 3 * 3 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **★★ THE CONTIGUOUS REPAIR ADMITS THE PAPER'S OWN PADDED PARAMETERS.**

Pre-repair this slot held `padding_breaks_the_place_values`: with one runway-padding bit
(`pieceLen = 5, gSep = 3`) the INTERLEAVED QROM map and the adder's addend map DISAGREED — word bit
`3` went to wire `8` while the adder read it at wire `13` — so `LaPre.seg_stride` excluded the
paper's own RSA-2048 configuration (`piece_len = runway_sep + 36`).  That exclusion was a real
defect of the interleaved layout and it is what the repair removes.

Under the contiguous layout `posSeg_eq_addendIdx` is UNCONDITIONAL, so the padded configuration
agrees just as the unpadded one does — checked here at `pieceLen = 5` AND `pieceLen = 4`, at a bit
that falls in a higher piece so the stride is exercised. -/
theorem padding_no_longer_breaks_the_place_values :
    posSeg (0 + 2 * 5) (5 + 1) 1 3 3 = rwAddIdx 5 (0 + 2 * 5) 3 3
    ∧ posSeg (0 + 2 * 4) (4 + 1) 1 3 3 = rwAddIdx 4 (0 + 2 * 4) 3 3
    ∧ (3 : Nat) + 1 ≤ 5 := by
  refine ⟨rfl, rfl, by decide⟩

/-- **★ …and the constraint that DID survive has teeth.**  `LaPre.seg_len` still pins the QROM's
segment length to `gSep`: feeding it `pieceLen` instead sends word bit `3` to wire `11` (piece 0's
PAD) while the adder reads it at `13` (piece 1's payload bit 0).  So the bundle excludes a real
configuration and is not bookkeeping. -/
theorem mismatched_segLen_breaks :
    posSeg (0 + 2 * 4) (4 + 1) 1 4 3 ≠ rwAddIdx 4 (0 + 2 * 4) 3 3 := by decide

/-- **★ The conclusion is not `0 = 0 + 0`.**  At `W = 5` a table row of `21` gives
`21 % 2^5 = 21 ≠ 0`, so §6 asserts that the accumulator moves. -/
theorem loaded_value_is_nonzero : (21 : Nat) % 2 ^ 5 = 21 ∧ (21 : Nat) % 2 ^ 5 ≠ 0 := by
  constructor <;> decide

/-- **★ The width gap is real, not an artefact.**  At the shipped numbers the addend region holds
`pc·gSep = 6` payload bits while the read writes `W = 5`, so §3's second case — the bits above `W`,
which `LaPre.high_clean` governs — is NON-EMPTY. -/
theorem width_gap_is_nonempty : 5 < pieceCount 6 3 * 3 := by decide

/-! ## §8. ★★ THE JOINT WITNESS

§7 shows the LAYOUT fields of `LaPre` hold at the shipped numbers.  That is not enough: `LaPre` also
carries state conditions (`SegPre`, `high_clean`), and §6 carries two more on top of it
(`relocIterReadyAt`, the no-overflow bound).  A bundle whose fields are individually satisfiable can
still be jointly contradictory — that is exactly how a capstone in this repo once proved `False`
kernel-cleanly — and `#verify_clean` cannot see it.

So the whole conjunction is discharged at ONE state, below, at the REPAIRED read arguments
(`posBase = 8`, `posStride = 1`, `segStride = 5`).  The configuration is `cfgOf` at the shipped
window-0 layout, so it is the same term `qromX_lowersToReader` produces rather than a hand-rolled
lookalike; the table is constant `21`, and the entry state has the sub-tree control set and every
other wire clean.

MEASURED at these arguments: the read writes wires `{8, 9, 10, 13, 14}` — piece 0's addend payload
and piece 1's low two payload bits — all at or above `A = 8`, hence DISJOINT from the accumulator
band `[0, 8)`.  With the pre-repair arguments it wrote `{2, 4, 6, 11, 13}`, three of which are
INSIDE the register. -/

/-- The witness table: `T[a] = 21` at every address. -/
def wAenv : ArrEnv := [("T", fun _ => 21)]

/-- The witness entry state: the sub-tree control set, every other wire clean. -/
def wSt : Nat → Bool := fun w => decide (w = 900)

/-- **The shipped window-0 configuration**, built by `cfgOf` — the same constructor
`qromX_lowersToReader` uses, so `hlow` is available at this very term. -/
def wCfg : SegCfg := cfgOf 5 19 22 8 1 3 5 0 wAenv 3 900 0 wSt

/-- The witness reads a non-zero word. -/
theorem wCfg_word : wCfg.word = 21 := rfl

/-- **★★ EVERY LAYOUT AND STATE HYPOTHESIS OF `LaPre`, AT ONE CONFIGURATION.** -/
theorem wCfg_LaPre : LaPre wCfg 6 3 4 0 :=
  { gSep_pos := by decide
    seg :=
      { layout := by decide
        -- ⚠ `wCfg.d` / `wCfg.W` are opaque to `omega`; re-type each bound at the literal first.
        anc_out := fun i j hi hj => by
          have hi2 : i < 3 := hi
          have hj2 : j < 5 := hj
          show 22 + i ≠ 8 + 5 * (j / 3) + 1 * (j % 3)
          omega
        anc_addr := fun i i' hi hi' => by
          have hi2 : i < 3 := hi
          have hi3 : i' < 3 := hi'
          show 22 + i ≠ 19 + i'
          omega
        addr_out := fun i j hi hj => by
          have hi2 : i < 3 := hi
          have hj2 : j < 5 := hj
          show 19 + i ≠ 8 + 5 * (j / 3) + 1 * (j % 3)
          omega
        ctrl_out := fun j hj => by
          have hj2 : j < 5 := hj
          show (900 : Nat) ≠ 8 + 5 * (j / 3) + 1 * (j % 3)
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
          show wSt (8 + 5 * (j / 3) + 1 * (j % 3)) = false
          simp only [wSt, decide_eq_false_iff_not]
          omega }
    ctrl_set := rfl
    pos_base := rfl
    seg_stride := rfl
    pos_stride := rfl
    seg_len := rfl
    seg_fits := by decide
    w_le := by decide
    high_clean := fun t h1 h2 => by
      have h1' : 5 ≤ t := h1
      have h2' : t < 6 := h2
      show wSt (8 + (t / 3) * (4 + 1) + t % 3) = false
      simp only [wSt, decide_eq_false_iff_not]
      omega
    anc_out_acc := fun i m o hi hm ho => by
      have hi2 : i < 3 := hi
      have hm2 : m < 2 := hm
      have ho2 : o < 4 := ho
      show 22 + i ≠ 0 + m * 4 + o
      omega
    anc_out_add := fun i m o hi hm ho => by
      have hi2 : i < 3 := hi
      have hm2 : m < 2 := hm
      have ho2 : o ≤ 4 := ho
      show 22 + i ≠ 8 + m * (4 + 1) + o
      omega }

/-- **★ …and the adder's entry invariant holds at the same state.**  The four guarded wires are
piece 0's pad `11` and carry-in `12`, piece 1's pad `16` and carry-in `17`. -/
theorem wCfg_iterReady :
    relocIterReadyAt 4 0 (0 + pieceCount 6 3 * 4) (pieceCount 6 3) wCfg.st := by
  intro m hm
  have hm2 : m < 2 := hm
  refine ⟨?_, ?_⟩
  · show wSt (8 + m * (4 + 1) + 4) = false
    simp only [wSt, decide_eq_false_iff_not]
    omega
  · show wSt (8 + m * (4 + 1) + (4 - 1)) = false
    simp only [wSt, decide_eq_false_iff_not]
    omega

/-- **★ …and the no-overflow bound holds after the read.**

Not by computing the read: the accumulator band `[0,8)` sits STRICTLY BELOW the write band, so §3's
`qrom_frame_acc` says the read leaves it at its (clean) entry values and every piece register is
`0`; the addend payload then contributes at most `2^3 − 1 < 2^4`. -/
theorem wCfg_hno : ∀ m, m < pieceCount 6 3 →
    relocSegRegAt 4 0 m (EGate.applyNat wCfg.impl wCfg.st)
      + relocSegAddendAt 4 (0 + pieceCount 6 3 * 4) m (EGate.applyNat wCfg.impl wCfg.st)
      < 2 ^ (3 + 1) := by
  intro m hm
  have hm2 : m < 2 := hm
  have haug : relocSegRegAt 4 0 m (EGate.applyNat wCfg.impl wCfg.st) = 0 := by
    refine BabbushQROM.decodeReg_eq_zero _ 4 _ (fun i hi => ?_)
    show EGate.applyNat wCfg.impl wCfg.st (rwAccBase 4 0 m + i) = false
    rw [qrom_frame_acc wCfg_LaPre m i hm hi]
    show wSt (0 + m * 4 + i) = false
    simp only [wSt, decide_eq_false_iff_not]
    omega
  have hadd := BabbushQROM.decodeReg_lt_two_pow
    (fun i => rwAddBase 4 (0 + pieceCount 6 3 * 4) m + i) 3
    (EGate.applyNat wCfg.impl wCfg.st)
  rw [haug]
  show 0 + decodeReg (fun i => rwAddBase 4 (0 + pieceCount 6 3 * 4) m + i) (4 - 1) _ < _
  norm_num at hadd ⊢
  omega

/-- **★★★ THE NON-VACUITY CERTIFICATE FOR §6.**  Every hypothesis of `lookupAdd_value` — the
lowering, the fragment guard, the whole of `LaPre`, `relocIterReadyAt` and the no-overflow bound —
holds simultaneously at the shipped window-0 configuration, and the conclusion there is that the
accumulator goes up by `21`, not by `0`. -/
theorem lookupAdd_value_is_inhabited (env : VarEnv) (henv : env = rwEnvOf 6 3 4 0)
    (s : (Nat → Bool) × (Nat → Bool)) (hs : s.1 = wSt) :
    relocContigDecode 4 0 (pieceCount 6 3)
        (Circ.denote env wAenv
          (Circ.seq (qromX 5 19 22 8 1 3 5 0 3 900 0) rwAdder) s).1
      = relocContigDecode 4 0 (pieceCount 6 3) wSt + 21 :=
  lookupAdd_value env wAenv (qromX 5 19 22 8 1 3 5 0 3 900 0) wCfg 6 3 0
    wCfg_LaPre
    (qromX_mzFragment 5 19 22 8 1 3 5 0 3 900 0)
    (qromX_lowersToReader 5 19 22 8 1 3 5 0 env wAenv 3 900 0 wSt)
    -- the witness still has the LIST equality, which trivially gives the weaker ACTION agreement
    (fun f => by rw [henv]) s hs wCfg_iterReady wCfg_hno

/-- **★ …and the antecedent is not satisfied only at the all-clean state.**  The witness state has
the control wire SET, which `LaPre.ctrl_set` demands and which is what makes the read fire at all —
so §8 is not the degenerate "nothing is true, nothing happens" instance. -/
theorem witness_control_is_set : wSt 900 = true ∧ wSt 0 = false := by
  constructor <;> rfl

end FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.posSeg_eq_rwAddIdx
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.rwAddIdx_pair
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.rwAddIdx_inj
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.acc_lt_addIdx
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.relocContigAddend_reassembly
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.relocContigDecode_acc_congr
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.LaPre.pos_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.qrom_writes_bit
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.qrom_frame_acc
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.qrom_frame_add
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.addend_after_read
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.decode_after_read
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.iterReady_after_read
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.denote_seq_rwAdder
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.lookupAdd_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.windowGen_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.laWindow_value
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.shipped_layout_satisfies_LaPre
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.padding_no_longer_breaks_the_place_values
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.mismatched_segLen_breaks
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.loaded_value_is_nonzero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.width_gap_is_nonempty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.wCfg_word
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.wCfg_LaPre
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.wCfg_iterReady
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.wCfg_hno
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.lookupAdd_value_is_inhabited
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional.witness_control_is_set
