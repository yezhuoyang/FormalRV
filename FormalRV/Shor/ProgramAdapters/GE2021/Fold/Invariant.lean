/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.Invariant
  ═══════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★ **The window fold's invariant, as an OBLIGATION BUNDLE** — and the
  write-set facts that discharge its frame half.

  ## The design rule this module is written to

  > **Bundle a gadget's preconditions as a `structure` with ONE FIELD PER OBLIGATION — each
  > individually named, individually dischargeable, and documented with WHY it is load-bearing.**

  `SegPre`, `LaPre` and `PPArgsOK` already follow it; `WindowInv` below is the fold's version.  The
  rule is not cosmetic, and this file is the evidence: an adversarial pass over an earlier, INLINE
  formulation of the same content could name `ctrl_set`, `anc_clean`, `high_clean` and `hno` as FOUR
  DISTINCT residuals with four separate supplier questions, precisely because they were already
  separate fields elsewhere.  The parts that were inlined instead — `hstate : ∀ t n, t.1 = (cf n).st`
  — hid an unsatisfiable hypothesis that `#verify_clean` cannot see.

  ## Why an invariant at all, rather than a frame

  `Fold/Functional.mulAddFold_accumulates_inv` needs its per-window increment to be a function of the
  WINDOW INDEX alone.  The increment is `T[tOff + base + addr]`, and `addr` is read out of the STATE
  (`SegCfg.addr`, `QROM/Config.lean:77`).  So the fold must carry, as an invariant, everything that
  makes the read produce the same number at window `n` no matter which windows ran before it:

  * the addresses still hold their PRE-LOADED values (`addr_pinned`),
  * the sub-tree control is still high (`ctrl_high`) — a low control makes the read write NOTHING
    (`read_bit_ctrl_low`), so the window would contribute 0 rather than its table entry,

  plus the conditions each window's own value theorem asks of its entry state (`anc_clean`,
  `word_clean`, `high_clean`, `iter_ready`, `no_overflow`).

  ## What §2 supplies, and what it does not

  §2 proves the WRITE SET of every window stage, which is what `denote_frame_qubit_of_writeWires`
  consumes.  It is the piece that only became expressible on 2026-07-29: `Circ.wires` cannot tell a
  CCX CONTROL from its TARGET, and an address register is read as a control and never driven — so a
  `wires`-keyed frame provably cannot see the difference, while `Circ.writeWires` can.

  ⚠ `no_overflow` is NOT a frame fact and §2 says nothing about it.  It is also, as currently
  stated, DEGENERATE — see its own docstring.  Do not cite it until it is re-sited on the EGate rail.

  ## ⚠ CORRECTION 2026-07-29 — the write-set frame is ONE-SIDED

  §2's `writeWires` bound is a HALF-SPACE.  It frames every wire BELOW the running window's
  power-product zone, which is the accumulator, the word register, and every EARLIER window's
  blocks — but `addr_pinned` quantifies over ALL windows, and the shipped layout gives each window
  its own address block at `addrBase + 12k`, all simultaneously live.  Later windows sit ABOVE.
  `no_single_bound_covers_addr_pinned` (§4) records the failing instance; the upward direction comes
  from `Unlookup/WorkspaceAt.unlkAt_frame_above`, which uses `ppSet`'s two-sided `Circ.wires` bound.
  Neither observable dominates the other: `writeWires` separates control from target, `ppSet` is
  bounded above.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.LoweringE
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.WorkspaceAt
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.WriteSet
import FormalRV.Shor.ProgramAdapters.GE2021.Runway.Workspace
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant

open FormalRV.Shor.Program.GateLang
open FormalRV.BQAlgo
open FormalRV.Contract.CircIR
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (posSeg)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering (bitIdxE posE)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWriteSet (pp_stages_notMem_writeWires)
open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate
  (relocIterReadyAt rwAddBase pieceCount relocSegRegAt relocSegAddendAt)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. ★★★ THE BUNDLE

Nine fields, nine obligations.  Each is stated at ONE state, so each can be FAILED independently,
and a field with no supplier is a named gap rather than something buried in a conjunction.

⚠ **They are NOT all independently DISCHARGEABLE.**  The claim was first withdrawn on the strength of
`iterReady_after_read`'s `LaPre` hypothesis; that reason was WRONG and is itself withdrawn — an audit
read the proof body and found it touches only `LaPre`'s LAYOUT fields (`gSep_pos`, `pos_base`,
`seg_stride`, `pos_stride`, `seg_len`, `anc_out_acc`), never `ctrl_set`/`high_clean`/`anc_clean`/
`word_clean`.  The non-∀-state-ness was inferred from the hypothesis TYPE, not the proof, and
`Fold/Preservation.qromXE_preserves_IterReadyAt` now supplies the same conclusion ∀-state as a frame.
`iter_ready` IS independently dischargeable.

The withdrawal stands for a DIFFERENT and real reason: `Fold/Preservation.rwAdder_preserves_high_clean`
needs `IterReadyAt` of the entry state, so **`high_clean` genuinely consumes `iter_ready`**.  Naming
the fields separately is still what makes each gap visible; "independently statable" is the property
that survives unconditionally. -/

/-- **★★★ The window fold's invariant.**

`addrVal n i` is window `n`'s pre-loaded address bit `i`: the invariant PINS the address content to
a fixed family, which is exactly what makes the per-window increment a function of `n` alone. -/
structure WindowInv (W d numWin pcg : Nat) (gSep q accTop ppTop : Nat)
    (ctrl : Nat) (pos : Nat → Nat) (addrBase ancBase : Nat → Nat)
    (addrVal : Nat → Nat → Bool) (t : (Nat → Bool) × (Nat → Bool)) : Prop where
  /-- **The sub-tree control is HIGH.**  Load-bearing, not hygiene: the read's output is
  `st ctrl && word.testBit j` (`unaryQROMAt_selects_word`, `Shor/MeasUncomputeAt.lean:259`), so at a
  low control the window writes NOTHING and contributes `0` instead of its table entry — which would
  force `word ≡ 0` on the whole fold.  `SegPre` constrains only the control's DISJOINTNESS, never its
  value, which is why this is a separate obligation and not part of `SegPre`. -/
  ctrl_high : t.1 ctrl = true
  /-- ⚠ **WHERE the control wire IS.**  Added 2026-07-29, after an audit found that NOTHING in the
  repo states it: `SegPre` (`QROM/Config.lean:94-110`) has only `ctrl_out`/`ctrl_anc`, which are
  `≠` facts; `LaPre`'s only control field is the VALUE `ctrl_set` (`LookupAdd/Functional.lean:152`);
  and this structure previously took `ctrl : Nat` unconstrained.

  Without a POSITION, `ctrl_high` has no preservation supplier at all — every frame in the chain is
  keyed on where the wire sits, and none is satisfiable for an unknown `Nat`.  The field was
  invisible precisely because `ctrl_high` looked self-contained: a value obligation whose
  PRESERVATION is a layout obligation.

  ⚠ **CORRECTED 2026-07-29, same session.**  This was first written `ctrl < addrBase 0`, which is
  FALSE at the shipped program: every `ctrl` binding in `GE2021Paper.lean` is `900`, `5000` or
  `9000` (`:1141`, `:596`, `:649`), against `addrBase 0 = 19`.  The control sits far ABOVE the
  window blocks, not below them — so the applicable frame is `unlkAt_frame_above`, not
  `unlkAt_frame_at`, and the field must offer both directions.  An adversarial pass caught it; the
  original would have made the bundle uninhabitable at every real configuration while remaining
  perfectly `#verify_clean`.

  At the shipped numbers the right disjunct holds with room to spare: `ppTop = 31 ≤ 900`. -/
  ctrl_off_pp : ctrl < addrBase 0 ∨ ppTop ≤ ctrl
  /-- The control is off the accumulator, so the adder frames past it.  `accTop` is the accumulator's
  exclusive top; `rwAdder_frame` (`Runway/Workspace.lean:153-156`) states it as
  `q + pieceCount bits gSep * (2 * pieceLen + 1)`, in parameters this structure deliberately does not
  carry — hence the abstract bound, supplied at instantiation. -/
  ctrl_off_acc : ctrl < q ∨ accTop ≤ ctrl
  /-- **Every window's address still holds its pre-loaded value.**  This is what makes the increment
  a function of the window index alone: `SegCfg.addr` reads the address register out of the state,
  so without this the fold's sum is not a fixed number.  The `gLaRwAt` family never loads its
  addresses (`GE2021Paper.lean:260-266`), so they are read as AND-tree controls and never driven —
  §2 turns that into a frame. -/
  addr_pinned : ∀ n i, n < numWin → i < d → t.1 (addrBase n + i) = addrVal n i
  /-- **Every window's AND-tree ancillas are clean.**  `SegPre.anc_clean` for window `n`, hoisted to
  the fold: window `n` needs it on ENTRY, and windows before it must not have dirtied it.  A window
  clears its OWN ancillas (`unaryQROMAt_anc_cleared`); this field is what carries the other windows'
  across. -/
  anc_clean : ∀ n i, n < numWin → i < d → t.1 (ancBase n + i) = false
  /-- **The shared output register is clean.**  `SegPre.word_clean`.  Unlike the fields above this
  one is DESTROYED and RE-ESTABLISHED inside every window — the read writes the word, the adder
  consumes it, the release returns it — so it is the one field whose preservation is a value
  theorem (`laWindow_word_clean_at`) rather than a frame. -/
  word_clean : ∀ j, j < W → t.1 (pos j) = false
  /-- **The addend bits ABOVE the word width are clean.**  `LaPre.high_clean`.  The read writes only
  `W` bits into a `pcg`-bit addend region, so the rest must be zero for the reassembly to give
  `word % 2^W`.  Nothing WRITES them — the read stops at `W`, the Cuccaro adder restores its addend,
  and the release clears only the `W` word positions — so this is a frame obligation, not a
  re-establishment one.

  ⚠ **Do not read the middle leg as a frame.**  `rwAdder_frame` cannot supply it: its hypothesis
  `p < q ∨ accTop ≤ p` is provably FALSE at every `runwayAddendIdx gSep q x`, since
  `runwayAddendIdx_lt` places those INSIDE the accumulator interval.  The adder does not frame its
  addend, it RESTORES it — a value theorem.

  ✅ That value theorem is now transported to the program rail: `rwAdder_fixes_addend_bit`
  (`Runway/Workspace.lean`, imported by this file), from the base-0 `Gate`-rail
  `runwayAddK_fixes_addend_bit` via `runwayAddKAt_downshift` + `gRunwayAdd_represents`.

  ✅ AND THE INDEX JUNCTION IS NOW CLOSED BY THE CONTIGUOUS REPAIR.  This field used to be keyed on
  the INTERLEAVED `runwayAddendIdx gSep q x = addendIdx (q + segBase gSep (x/gSep)) (x%gSep)`, while
  the transport was on `addendIdx (segBase (gS pieceLen) m) i' + q` — they agreed only at the
  shipped `pieceLen = gSep + 1` and needed a `q`-commutation plus a `pieceLen - 1` rewrite.  Under
  the repair BOTH are `rwAddBase pieceLen A m + i`, on the nose, and
  `LookupAdd/Anchor.posSeg_eq_addendIdx` proves the QROM writes exactly there — unconditionally.

  ⚠ THE SPELLING `pieceLen = gSep + 1` IS NOT A NEW ASSUMPTION.  The pre-repair field carried it
  implicitly through `segStride gSep = 2·gSep + 3 = 2·(gSep+1) + 1`; here it is on the page.  It is
  the paper's `piece_len = gsep + gpad` at `gpad = 1` (`anc/estimate_costs.py:165`). -/
  high_clean : ∀ x, W ≤ x → x < pcg →
    t.1 (rwAddBase (gSep + 1) (q + (pcg / gSep) * (gSep + 1)) (x / gSep) + x % gSep) = false
  /-- **The accumulator is iteration-ready.**  What `gRunwayAdd_accumulates` asks of its entry state;
  `relocRunwayAddAt_preserves_IterReadyAt` re-establishes it.

  ⚠ RESTATED BY THE CONTIGUOUS REPAIR: the guarded wires are the addend block's carry-in
  `A + m·(pieceLen+1) + pieceLen` and pad `A + m·(pieceLen+1) + (pieceLen-1)`, with
  `A = q + pieceCount·pieceLen`, not the interleaved `segBase gSep m + q` pair. -/
  iter_ready :
    relocIterReadyAt (gSep + 1) q (q + (pcg / gSep) * (gSep + 1)) (pcg / gSep) t.1
  /-- ⚠⚠ **No piece overflows — AND THIS FIELD IS STATED AT THE WRONG STATE.  DO NOT CITE IT YET.**

  Intent: the carry-runway deviation bound.  It is the one field that is NOT a footprint fact — it
  bounds the RUNNING ACCUMULATOR VALUE, which grows as windows accumulate, so no frame can supply
  it, and it is a named field so that the numeric residual stays visible.

  ⚠⚠ **RE-KEYED BY THE CONTIGUOUS RELAYOUT — AND IT WAS THE FIELD THE RELAYOUT MISSED.**
  `high_clean` and `iter_ready` above were both moved onto `rwAddBase`/`relocIterReadyAt`; this
  field was left reading `RunwayAdderFunctional.segReg gSep m (fun i => t.1 (i + q))` and
  `decodeReg (cuccaroAdder.addendIdx (segBase gSep m)) gSep (fun i => t.1 (i + q))` — the
  INTERLEAVED wires `q + m·(2·gSep+3) + i` (`KSegment.lean:34-37,49-50`).  The contiguous program
  puts piece `m`'s accumulator at `q + m·(gSep+1) + i` and its addend at
  `A + m·(gSep+2) + i`, `A = q + (pcg/gSep)·(gSep+1)` — so as it stood the field constrained wires
  the shipped circuit never touches, and `Preservation.no_overflow_is_implied` (whose conclusion is
  in `relocSegRegAt`/`relocSegAddendAt`) could not discharge it at all.  Same duplicated-layout
  failure mode as the QROM live configuration and `shipPosStride`.

  Standing defect, found by audit 2026-07-29 and NOT closed by the relayout:

  * it reads the accumulator at the ENTRY state `t.1`, while EVERY consumer needs it at
    `fun i => EGate.applyNat c.impl c.st i` — `gRunwayAdd_accumulates`
    (`Runway/ValueFold.lean:131-135`) and `windowE_value_at` (`Fold/FunctionalAt.lean:101-105`);
  * and at `t.1` the bound is DEGENERATE: `relocSegRegAt … (gSep+1)`
    (`Runway/ValueGate.lean:91-92`) is a `(gSep+1)`-bit `decodeReg`, so `decodeReg_lt_two_pow`
    bounds the first summand unconditionally, and the second is `0` under `word_clean` +
    `high_clean`.  `Preservation.no_overflow_is_implied` now PROVES that degeneracy rather than
    asserting it.

  So this field is satisfied for free at any instantiation anyone would build, i.e. it asserts
  nothing.  `#verify_clean` cannot see that.  The non-degenerate bound is re-sited as
  `Preservation.PostReadNoOverflow`, at the post-read state where it actually bites. -/
  no_overflow : ∀ m, m < pcg / gSep →
    relocSegRegAt (gSep + 1) q m t.1
      + relocSegAddendAt (gSep + 1) (q + (pcg / gSep) * (gSep + 1)) m t.1
      < 2 ^ (gSep + 1)

/-! ## §2. ★★★ THE WRITE SETS — what each window stage actually DRIVES

`denote_frame_qubit_of_writeWires` (2026-07-29) consumes exactly these.  The point of using
`Circ.writeWires` rather than `Circ.wires` is visible here: every one of these gadgets READS the
address register, so a `wires`-keyed statement would be false. -/

/-- **★★★ The segmented QROM drives only its ancillas and the word.**

In particular it drives NO address wire — it reads them as CCX controls.  This is the fact
`Circ.wires` provably cannot express, and it is why `denote_frame_qubit_of_writeWires` had to exist
before this module could. -/
theorem qromXE_writeWires (W posBase posStride segLen segStride : Nat)
    (addrBaseE ancBaseE tOffE : GExpr) (env : VarEnv) (aenv : ArrEnv) (p : Nat)
    (hja : "j" ∉ ancBaseE.freeVars [])
    (hpos : ∀ j, j < W → p ≠ posSeg posBase segStride posStride segLen j) :
    ∀ (dd : Nat) (ctrlE : GExpr) (base : Nat),
      (∀ i, i < dd → p ≠ (ancBaseE.eval env aenv) + i) →
      p ∉ (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE
            dd ctrlE base).writeWires env aenv := by
  intro dd
  induction dd with
  | zero =>
      intro ctrlE base _ hmem
      -- the leaf drives only the word positions
      obtain ⟨k, hk, hk2⟩ :=
        (mem_writeWires_forRange env aenv "j" (.lit 0) (.lit W)
          (Circ.ite (GPred.testBit (.idx "T" (.add tOffE (.lit base))) (bitIdxE W))
            (Circ.CX ctrlE (posE posBase posStride segLen segStride (bitIdxE W)))
            Circ.skip) p).mp hmem
      simp only [eval_lit, Nat.sub_zero] at hk
      have hbody : (Circ.ite (GPred.testBit (.idx "T" (.add tOffE (.lit base))) (bitIdxE W))
            (Circ.CX ctrlE (posE posBase posStride segLen segStride (bitIdxE W)))
            Circ.skip).writeWires (("j", (GExpr.lit 0).eval env aenv + k) :: env) aenv
          = if (GPred.testBit (.idx "T" (.add tOffE (.lit base))) (bitIdxE W)).eval
                (("j", (GExpr.lit 0).eval env aenv + k) :: env) aenv
            then [posSeg posBase segStride posStride segLen (W - 1 - ((0 : Nat) + k))]
            else [] := rfl
      rw [hbody] at hk2
      split at hk2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk2
        exact hpos (W - 1 - ((0 : Nat) + k)) (by omega) hk2
      · simp at hk2
  | succ m ih =>
      intro ctrlE base hanc hmem
      have hancd : p ≠ (ancBaseE.eval env aenv) + m := hanc m (Nat.lt_succ_self m)
      have hanc' : ∀ i, i < m → p ≠ (ancBaseE.eval env aenv) + i :=
        fun i hi => hanc i (Nat.lt_succ_of_lt hi)
      -- the node drives only `ancBase + m`, plus whatever the two sub-trees drive
      have hsplit : (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE
            (m + 1) ctrlE base).writeWires env aenv
          = [(GExpr.add ancBaseE (.lit m)).eval env aenv]
            ++ ((qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE m
                  (.add ancBaseE (.lit m)) (base + 2 ^ m)).writeWires env aenv
              ++ ([(GExpr.add ancBaseE (.lit m)).eval env aenv]
                ++ ((qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE m
                      (.add ancBaseE (.lit m)) base).writeWires env aenv
                  ++ ([(GExpr.add ancBaseE (.lit m)).eval env aenv]
                    ++ [(GExpr.add ancBaseE (.lit m)).eval env aenv,
                        (GExpr.add ancBaseE (.lit m)).eval env aenv])))) := rfl
      rw [hsplit] at hmem
      have hne : p ≠ (GExpr.add ancBaseE (.lit m)).eval env aenv := by
        show p ≠ ancBaseE.eval env aenv + m
        exact hancd
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h
      · exact hne h
      · exact ih (.add ancBaseE (.lit m)) (base + 2 ^ m) hanc' h
      · exact hne h
      · exact ih (.add ancBaseE (.lit m)) base hanc' h
      · exact hne h
      · rcases h with h | h
        · exact hne h
        · exact hne h

/-- **★★ The PHASE FIXUP drives NOTHING.**

Stage (3) of the unlookup is the sharpest case: its only non-`skip` leaf is
`Circ.ctrl (ppLow+mL) (Circ.Z (ppHigh+mH))`, and `Circ.Z q = .Rz q 0` whose `writeWires` arm is `[]`.
So the whole masked-phase-flip table drives no wire at all, at every parameter tuple and every
environment.

This is the write-set counterpart of `flipStage_denote` (the stage is the `denote` identity), and it
is *stronger* in the way that matters here: it holds without consulting `"Tbar"`, so it does not
inherit the footprint collapse that `Circ.wires`'s `.ite` arm suffers at an unbound table. -/
theorem mpfInner_writeWires_nil (env : VarEnv) (aenv : ArrEnv)
    (ppLowE ppHighE tOffE : GExpr) :
    (mpfInner ppLowE ppHighE tOffE).writeWires env aenv = [] := by
  show (if (GPred.testBit (.idx "Tbar" (.add tOffE (.var "mL"))) (.var "mH")).eval env aenv
        then (Circ.ctrl (.add ppLowE (.var "mL")) (Circ.Z (.add ppHighE (.var "mH")))).writeWires
              env aenv
        else ([] : List Nat)) = []
  split <;> rfl

theorem mpfBody_writeWires_notMem : ∀ (env : VarEnv) (aenv : ArrEnv)
    (kLE kHE ppLowE ppHighE tOffE : GExpr) (p : Nat),
    p ∉ (mpfBody kLE kHE ppLowE ppHighE tOffE).writeWires env aenv := by
  intro env aenv kLE kHE ppLowE ppHighE tOffE p hmem
  obtain ⟨mL, _, h2⟩ :=
    (mem_writeWires_forRange env aenv "mL" (.lit 0) (.pow (.lit 2) kLE)
      (Circ.forRange "mH" (.lit 0) (.pow (.lit 2) kHE) (mpfInner ppLowE ppHighE tOffE)) p).mp hmem
  obtain ⟨mH, _, h3⟩ :=
    (mem_writeWires_forRange (("mL", (GExpr.lit 0).eval env aenv + mL) :: env) aenv "mH"
      (.lit 0) (.pow (.lit 2) kHE) (mpfInner ppLowE ppHighE tOffE) p).mp h2
  rw [mpfInner_writeWires_nil] at h3
  simp at h3

theorem flipStage_writeWires_notMem (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE : GExpr) (p : Nat) :
    p ∉ (flipStage WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE).writeWires
          env aenv := by
  intro hmem
  obtain ⟨k, _, h1⟩ :=
    (mem_writeWires_forRange env aenv "i" (.lit 0) WE
      (Circ.cif (wireE posBaseE posStrideE segLenE segStrideE)
        (mpfBody (kLE wE) (kHE wE) ppLowE ppHighE
          (flipRowBase WE wE tOffE))) p).mp hmem
  exact mpfBody_writeWires_notMem _ aenv _ _ _ _ _ p h1

/-! ### The two stages that DO drive the word

`measStage` records each output wire (its `.measure q c` arm drives the qubit slot in `writeWires`'s
over-approximating sense) and `resetStage` flips it back; both are confined to the `W` word
positions. -/

/-- **★ Stage (1) drives only word positions.** -/
theorem measStage_writeWires_notMem (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE : GExpr) (p : Nat)
    (hp : ∀ k, k < WE.eval env aenv →
      p ≠ FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.wAt env aenv posBaseE posStrideE
            segLenE segStrideE k) :
    p ∉ (measStage WE posBaseE posStrideE segLenE segStrideE).writeWires env aenv := by
  intro hmem
  obtain ⟨k, hk, h1⟩ :=
    (mem_writeWires_forRange env aenv "i" (.lit 0) WE
      (Circ.seq (Circ.H (wireE posBaseE posStrideE segLenE segStrideE))
        (Circ.measure (wireE posBaseE posStrideE segLenE segStrideE)
          (wireE posBaseE posStrideE segLenE segStrideE))) p).mp hmem
  simp only [eval_lit, Nat.sub_zero] at hk
  have hb : ((0 : Nat) + k) = k := by omega
  have hlist : p ∈ ([] : List Nat)
      ++ [(wireE posBaseE posStrideE segLenE segStrideE).eval (("i", k) :: env) aenv] := by
    have : ((GExpr.lit 0).eval env aenv + k) = k := hb
    rw [this] at h1
    exact h1
  simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hlist
  exact hp k hk hlist

/-- **★ Stage (5) drives only word positions.** -/
theorem resetStage_writeWires_notMem (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE : GExpr) (p : Nat)
    (hp : ∀ k, k < WE.eval env aenv →
      p ≠ FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.wAt env aenv posBaseE posStrideE
            segLenE segStrideE k) :
    p ∉ (resetStage WE posBaseE posStrideE segLenE segStrideE).writeWires env aenv := by
  intro hmem
  obtain ⟨k, hk, h1⟩ :=
    (mem_writeWires_forRange env aenv "i" (.lit 0) WE
      (Circ.cif (wireE posBaseE posStrideE segLenE segStrideE)
        (Circ.X (wireE posBaseE posStrideE segLenE segStrideE))) p).mp hmem
  simp only [eval_lit, Nat.sub_zero] at hk
  have hb : ((GExpr.lit 0).eval env aenv + k) = k := by
    show (0 : Nat) + k = k
    omega
  rw [hb] at h1
  have hlist : p ∈ [(wireE posBaseE posStrideE segLenE segStrideE).eval (("i", k) :: env) aenv] :=
    h1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
  exact hp k hk hlist

/-! ## §3. ★★★ THE POWER-PRODUCT STAGES — no longer a residual

`Unlookup/Footprint.ppBody_confinedIn_at` bounds these on `Circ.wires`, via `ppSet`, which INCLUDES
the address block — because both bodies read `addrBase + i` as a CX/CCX control.  For the address
frame that set is too big by exactly the register in question, and it cannot be tightened: the
mention is real.  `Unlookup/WriteSet` re-runs the same footprint argument in `writeWires`, where the
answer is a HALF-SPACE (`ppBase ≤ ·`) and the address block drops out entirely.

`PPWritesConfined` is kept as a named predicate — it is the obligation the fold consumes, and naming
it is what made the missing piece a question about `writeWires` rather than about a tighter set. -/

/-- The obligation, as a predicate so it can be passed explicitly and inspected. -/
def PPWritesConfined (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr) : Prop :=
  ∀ p, p < ppBaseE.eval env aenv →
    p ∉ (ppBody kE addrBaseE ppBaseE).writeWires env aenv
    ∧ p ∉ (relBody kE addrBaseE ppBaseE).writeWires env aenv

/-- **★★★ DISCHARGED.**  The only hypotheses are that the base expression does not mention the two
loop binders — a property of the ARGUMENT, decidable at every call site, and independent of the
state.  `WriteSet.writesAbove_needs_hi` shows dropping either one makes the statement false. -/
theorem ppWritesConfined_of_avoids (env : VarEnv) (aenv : ArrEnv) (kE addrBaseE ppBaseE : GExpr)
    (hi : "i" ∉ ppBaseE.freeVars []) (hS : "S" ∉ ppBaseE.freeVars []) :
    PPWritesConfined env aenv kE addrBaseE ppBaseE :=
  fun p hp => pp_stages_notMem_writeWires env aenv kE addrBaseE ppBaseE p hi hS hp

/-! ## §4. ★★★ THE WHOLE UNLOOKUP — its write frame, from the six stage lemmas

Seven stages, and after §2–§3 each one is a citation.  Note what the hypotheses are and are not:
three facts about `p` (it is not a word position; it is below each power-product base) and four
DECIDABLE facts about the two base EXPRESSIONS.  Nothing about the state, and nothing about the
table — which is what makes this usable inside the fold, where the state changes every window. -/

/-- **★★ The unlookup drives only the word and the two power-product blocks.**

⚠ **SCOPE — read before citing.**  The two hypotheses `hlow`/`hhigh` are STRICT UPPER bounds, so
this frames only wires BELOW the running window's power-product zone.  For the fold's `addr_pinned`
that is windows `n ≤ m` only: at the shipped layout (`addrBase k = 19 + 12k`, `ppLow 0 = 25`) the
pair `m = 0, n = 1, i = 0` asks for `31 < 25`, which is unsatisfiable.  Window `n > m`'s registers
are covered by `Unlookup/WorkspaceAt.unlkAt_frame_above` instead, whose hypothesis points the other
way.  Neither alone is the whole obligation; see `no_single_bound_covers_addr_pinned` below. -/
theorem unlkAt_writeWires_notMem (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr) (p : Nat)
    (hlowI : "i" ∉ ppLowE.freeVars []) (hlowS : "S" ∉ ppLowE.freeVars [])
    (hhighI : "i" ∉ ppHighE.freeVars []) (hhighS : "S" ∉ ppHighE.freeVars [])
    (hword : ∀ k, k < WE.eval env aenv →
      p ≠ FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.wAt env aenv posBaseE posStrideE
            segLenE segStrideE k)
    (hlow : p < ppLowE.eval env aenv) (hhigh : p < ppHighE.eval env aenv) :
    p ∉ (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE
          ppHighE tOffE).writeWires env aenv := by
  intro hmem
  simp only [unlkAt, writeWires_seq, List.mem_append] at hmem
  rcases hmem with h | h | h | h | h | h | h
  · exact measStage_writeWires_notMem env aenv _ _ _ _ _ p hword h
  · exact (ppWritesConfined_of_avoids env aenv (kLE wE) addrBaseE ppLowE hlowI hlowS p hlow).1 h
  · exact (ppWritesConfined_of_avoids env aenv (kHE wE) (hiAddrE wE addrBaseE) ppHighE
      hhighI hhighS p hhigh).1 h
  · exact flipStage_writeWires_notMem env aenv _ _ _ _ _ _ _ _ _ p h
  · exact (ppWritesConfined_of_avoids env aenv (kLE wE) addrBaseE ppLowE hlowI hlowS p hlow).2 h
  · exact (ppWritesConfined_of_avoids env aenv (kHE wE) (hiAddrE wE addrBaseE) ppHighE
      hhighI hhighS p hhigh).2 h
  · exact resetStage_writeWires_notMem env aenv _ _ _ _ _ p hword h

/-- ★★★ **THE HOLE A HALF-SPACE LEAVES, on the record.**

At the shipped window-0 arguments, `unlkAt_writeWires_notMem`'s two hypotheses are jointly
unsatisfiable for window 1's first address wire (`p = 31`): it demands `31 < 25` and `31 < 27`.

This is recorded as a theorem, not a comment, because for one day the one-sided bound WAS reported
as closing the address frame.  The lesson generalises past this file: `Circ.writeWires` buys the
control-vs-target distinction that `Circ.wires` cannot make, but `WritesAbove` is a HALF-SPACE and
therefore strictly weaker than the two-sided `ppSet` bound in the upward direction.  Sharper in one
axis, weaker in another — so the two coexist rather than one superseding the other. -/
theorem no_single_bound_covers_addr_pinned :
    ¬ ((31 : Nat) < (GExpr.lit 25).eval [] [] ∧ (31 : Nat) < (GExpr.lit 27).eval [] []) := by
  decide

/-- ★ **ANTI-VACUITY: the unlookup writes.**  `unlkAt` at the shipped window-0 numbers really does
drive its power-product block, so §4 is not a theorem about an empty write set.

⚠ Corrected 2026-07-29: this was first stated at `w = 4, posStride = 3, segLen = 4, segStride = 12`,
none of which is shipped.  `w = 4` is not merely a different layout, it is a BROKEN one — it gives
`kL = kH = 2`, so the two power-product blocks are `[25,29)` and `[27,31)` and OVERLAP.  The real
`w = 3` gives `kL = 1, kH = 2`, blocks `[25,27)` and `[27,31)`: disjoint and adjacent, which is
exactly what `shipped_upward_is_tight` depends on.  A control at parameters the program never uses
is not a control.  Shipped tuple is `envShipped` (`Unlookup/Workspace.lean`).  Without this the
six stage lemmas would be jointly satisfiable by a gadget that emits nothing — which is precisely the
failure mode `flipStage` genuinely HAS, and which is fine for one stage but would be fatal for all
seven. -/
theorem unlkAt_really_writes :
    (25 : Nat) ∈ (unlkAt (.lit 5) (.lit 2) (.lit 2) (.lit 3) (.lit 9) (.lit 3) (.lit 19)
      (.lit 25) (.lit 27) (.lit 0)).writeWires [] [] := by decide

end FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant.qromXE_writeWires
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant.mpfInner_writeWires_nil
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant.mpfBody_writeWires_notMem
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant.flipStage_writeWires_notMem
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant.measStage_writeWires_notMem
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant.resetStage_writeWires_notMem
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant.ppWritesConfined_of_avoids
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant.unlkAt_writeWires_notMem
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant.no_single_bound_covers_addr_pinned
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldInvariant.unlkAt_really_writes
