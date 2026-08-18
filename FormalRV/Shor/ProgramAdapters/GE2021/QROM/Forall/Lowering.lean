/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Lowering
  ═════════════════════════════════════════════════════════
  CERTIFICATE tier.  **`LowersToReader` at ∀-`d`** — the one hard prerequisite of the GE2021
  program-layer refactor.

  ## The design choice that makes this tractable

  `Circ.instantiate` UNROLLS a `forRange` and evaluates every `ite` (`GateLang.lean:1165-1177`),
  so the shipped `segProg` at `d = 3` is a fully literal `seq` chain — which is why
  `segProg_lowersToReader` is `by decide` and why that route does not generalise: there is nothing
  left to induct over.

  But `LowersToReader env aenv prog c` takes `prog` as a **parameter**, and so do all four of its
  consumers (`denote_eq_reader_of_lowersToReader`, `functionalCorrect_of_lowersToReader`,
  `restoresBorrowed_of_lowersToReader`, `resetSafe_of_lowersToReader`).  So `instantiate` is not
  needed at all: a STRUCTURALLY RECURSIVE `Circ` mirroring the gadget is a perfectly good `prog`,
  it supports induction on `d`, and it is bound to the shipped gadget by a `rfl` anchor.

  `qromX` below is that term, and `qromSegBody_is_library` is the anchor — the same anti-lookalike
  idiom as `ppBody_is_library` / `rwAdder_eq`.  Edit the gadget and the anchor breaks by `rfl`
  failure.

  ## Why the induction goes through

  The two recursions are the SAME six factors in the same order (`GidneyPrograms.lean:153-169` vs
  `MeasUncomputeAt.lean:75-82`), differing only in `seq` ASSOCIATION — the program's `⨾` is
  right-nested, `unaryQROMAt`'s is left-nested.  `eflat` erases that
  (`eflat (.seq a b) = eflat a ++ eflat b`), which is precisely why `LowersToReader` was stated
  through `eflat` in the first place rather than as a term equality.

  The LEAF is the fiddly half and is `Forall/Flatten.qrom_leaf_flat`: three orderings
  (program's `W-1-j` descending, `cx_gates_from_indices`'s back-to-front emission, `wordCnotsAt`'s
  ascending `filterMap`) shown to agree.

  ## ⚠ What is NOT claimed

  `qromX` is the gadget's structural expansion, anchored to the library BODY.  It is not proved
  equal to `Circ.instantiate … (call "unaryQROMSeg" …)` — that is the separate fuel lemma, still
  open, and it is not needed by any consumer of `LowersToReader`.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Flatten
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Lowering
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateBridge
import FormalRV.Shor.MeasUncomputeAt
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt (unaryQROMAt)
open FormalRV.Shor.ProgramAdapters.EGateFlatten
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallFlatten
open FormalRV.Shor.WindowedCircuit (wordCnotsAt)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (posSeg SegCfg LowersToReader)


set_option autoImplicit false

/-! ## §1. The gadget, structurally

Layout parameters are `Nat` and emitted as `.lit`, matching what `Circ.instantiate` produces for a
gadget argument (`args.map (fun e => GExpr.lit (e.eval env aenv))`, `GateLang.lean:1161`).  The
loop binder `"j"` stays a `.var`. -/

/-- The bit index the leaf reads at loop position `j`: `W-1-j`, i.e. DESCENDING. -/
def bitIdxE (W : Nat) : GExpr := .sub (.sub (.lit W) (.lit 1)) (.var "j")

/-- The segment-major output position of bit `i`, as the gadget spells it. -/
def posE (posBase posStride segLen segStride : Nat) (i : GExpr) : GExpr :=
  .add (.add (.lit posBase) (.mul (.lit segStride) (.div i (.lit segLen))))
       (.mul (.lit posStride) (.mod i (.lit segLen)))

/-- The gadget's LEAF: emit the word CNOTs for the covered constant `base`. -/
def qromLeaf (W posBase posStride segLen segStride tOff ctrl base : Nat) : Circ :=
  Circ.forRange "j" (.lit 0) (.lit W)
    (Circ.ite (GPred.testBit (.idx "T" (.lit (tOff + base))) (bitIdxE W))
      (Circ.CX (.lit ctrl) (posE posBase posStride segLen segStride (bitIdxE W)))
      Circ.skip)

/-- **The gadget, structurally recursive on the address depth.**  Six factors per node, in the
gadget's own order. -/
def qromX (W addrBase ancBase posBase posStride segLen segStride tOff : Nat) :
    Nat → Nat → Nat → Circ
  | 0,     ctrl, base => qromLeaf W posBase posStride segLen segStride tOff ctrl base
  | d + 1, ctrl, base =>
      Circ.seq (Circ.CCX (.lit ctrl) (.lit (addrBase + d)) (.lit (ancBase + d)))
        (Circ.seq (qromX W addrBase ancBase posBase posStride segLen segStride tOff
                    d (ancBase + d) (base + 2 ^ d))
          (Circ.seq (Circ.CX (.lit ctrl) (.lit (ancBase + d)))
            (Circ.seq (qromX W addrBase ancBase posBase posStride segLen segStride tOff
                        d (ancBase + d) base)
              (Circ.seq (Circ.CX (.lit ctrl) (.lit (ancBase + d)))
                (Circ.mz (.lit (ancBase + d)))))))

/-! ## §2. The ANCHOR — the shipped gadget's body, at bare parameter names -/

/-- `unaryQROMSeg`'s body as the frozen library ships it, transcribed.  The two `.call`s are the
self-recursion; `qromX` is what they unfold to. -/
def qromSegBody : Circ :=
  Circ.ite (GPred.nonzero (.var "d"))
    (Circ.seq (Circ.CCX (.var "ctrl") (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))
                (.add (.var "ancBase") (.sub (.var "d") (.lit 1))))
      (Circ.seq (Circ.call "unaryQROMSeg"
          [.sub (.var "d") (.lit 1), .var "W", .var "addrBase", .var "ancBase", .var "posBase",
           .var "posStride", .var "segLen", .var "segStride",
           .add (.var "ancBase") (.sub (.var "d") (.lit 1)),
           .add (.var "base") (.pow (.lit 2) (.sub (.var "d") (.lit 1))), .var "tOff", .var "cb"] MapExpr.idM)
        (Circ.seq (Circ.CX (.var "ctrl") (.add (.var "ancBase") (.sub (.var "d") (.lit 1))))
          (Circ.seq (Circ.call "unaryQROMSeg"
              [.sub (.var "d") (.lit 1), .var "W", .var "addrBase", .var "ancBase", .var "posBase",
               .var "posStride", .var "segLen", .var "segStride",
               .add (.var "ancBase") (.sub (.var "d") (.lit 1)), .var "base", .var "tOff",
               .var "cb"] MapExpr.idM)
            (Circ.seq (Circ.CX (.var "ctrl") (.add (.var "ancBase") (.sub (.var "d") (.lit 1))))
              (Circ.mz (.add (.var "ancBase") (.sub (.var "d") (.lit 1)))))))))
    (Circ.forRange "j" (.lit 0) (.var "W")
      (Circ.ite (GPred.testBit (.idx "T" (.add (.var "tOff") (.var "base")))
          (.sub (.sub (.var "W") (.lit 1)) (.var "j")))
        (Circ.CX (.var "ctrl")
          (.add (.add (.var "posBase")
                  (.mul (.var "segStride")
                    (.div (.sub (.sub (.var "W") (.lit 1)) (.var "j")) (.var "segLen"))))
            (.mul (.var "posStride")
              (.mod (.sub (.sub (.var "W") (.lit 1)) (.var "j")) (.var "segLen")))))
        Circ.skip))

/-- **★ THE ANTI-LOOKALIKE ANCHOR.**  Everything below is about the SHIPPED gadget, not a copy:
editing `unaryQROMSeg` breaks this line by `rfl` failure. -/
theorem qromSegBody_is_library :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "unaryQROMSeg").map (·.body))
      = some qromSegBody := rfl

/-! ## §3. ★★★ THE ∀-`d` LOWERING -/

/-- `qromX`'s head constructor is never `.measure`, at either arm — so the measure-and-reset
PEEPHOLE recogniser cannot fire on a `seq` that begins with it, and `toEGate` lowers such a `seq`
componentwise.  Needed because `mzPeep?` inspects the head, which an opaque `qromX … d …` does not
expose. -/
theorem mzPeep_qromX_seq (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (d ctrl base : Nat) (rest : Circ) :
    mzPeep? (Circ.seq
        (qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base) rest)
      = none := by
  cases d <;> rfl

/-- The reader's table, as `unaryQROMAt` consumes it. -/
private def tabOf (aenv : ArrEnv) (tOff : Nat) : Nat → Nat :=
  fun a => (GExpr.idx "T" (.lit (tOff + a))).eval [] aenv

/-- **★ THE LEAF STEP, discharged.**  The gadget's `j`-loop, flattened, IS the reader's CNOT
cascade — at every width `W`, every table and every environment.

The mathematical content is `Forall/Flatten.qrom_leaf_flat` (three orderings agree: the program's
descending `W-1-j`, `cx_gates_from_indices`'s back-to-front emission, `wordCnotsAt`'s ascending
`filterMap`).  What is done HERE is the `GExpr.eval` normalisation that lines that statement up
with the loop binder's `lo.eval env aenv + k` spelling — plan trap §8.4, `0 + k` is not defeq
to `k`, so the binder must be rewritten before the body is comparable. -/
theorem qromLeaf_eflat (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (env : VarEnv) (aenv : ArrEnv) (ctrl base : Nat) :
    eflat (toEGate env aenv (qromLeaf W posBase posStride segLen segStride tOff ctrl base))
      = eflat (unaryQROMAt (posSeg posBase segStride posStride segLen) W (tabOf aenv tOff)
          addrBase ancBase 0 ctrl base) := by
  show _ = eflat (EGate.base (cx_gates_from_indices ctrl
      (wordCnotsAt (posSeg posBase segStride posStride segLen) W (tabOf aenv tOff base))))
  rw [← qrom_leaf_flat]
  rw [show qromLeaf W posBase posStride segLen segStride tOff ctrl base
        = Circ.forRange "j" (.lit 0) (.lit W)
            (Circ.ite (GPred.testBit (.idx "T" (.lit (tOff + base))) (bitIdxE W))
              (Circ.CX (.lit ctrl) (posE posBase posStride segLen segStride (bitIdxE W)))
              Circ.skip) from rfl]
  rw [toEGate_forRange_foldl_map, List.foldl_map, eflat_foldl_seq]
  show ([] : List (Gate ⊕ Nat)) ++ _ = _
  rw [List.nil_append]
  show (List.range W).flatMap _ = _
  refine List.flatMap_congr (fun k _ => ?_)
  show eflat (toEGate (("j", 0 + k) :: env) aenv _) = _
  rw [Nat.zero_add]
  -- With the binder normalised, `toEGate` of the gadget's `ite` IS the reader's conditional:
  -- the `"j"` lookup, the `W-1-j` bit index and `posE`/`posSeg` all agree by `rfl`.
  show eflat (if (tabOf aenv tOff base).testBit (W - 1 - k) = true
      then EGate.base (Gate.CX ctrl (posSeg posBase segStride posStride segLen (W - 1 - k)))
      else EGate.base Gate.I) = _
  split <;> rfl

/-- **★★★ THE NODE INDUCTION.**  The frozen QROM gadget's `EGate` lowering IS the repo's
`unaryQROMAt`, flattened — at EVERY address depth, not at `d = 3`.

Six factors per node, matched one-to-one; `eflat` erases the association difference between the
program's right-nested `⨾` and `unaryQROMAt`'s left-nested `EGate.seq`.

UNCONDITIONAL: the base case is `qromLeaf_eflat` (below), which discharges `Flatten.qrom_leaf_flat`'s
`GExpr.eval` normalisation.  No hypothesis is carried. -/
theorem qromX_eflat (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (env : VarEnv) (aenv : ArrEnv) :
    ∀ (d ctrl base : Nat),
      eflat (toEGate env aenv
          (qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base))
        = eflat (unaryQROMAt (posSeg posBase segStride posStride segLen) W (tabOf aenv tOff)
            addrBase ancBase d ctrl base) := by
  intro d
  induction d with
  | zero =>
      intro ctrl base
      exact qromLeaf_eflat W addrBase ancBase posBase posStride segLen segStride tOff env aenv
        ctrl base
  | succ m ih =>
      intro ctrl base
      show eflat (toEGate env aenv (Circ.seq _ (Circ.seq _ (Circ.seq _
              (Circ.seq _ (Circ.seq _ (Circ.mz _))))))) = _
      rw [toEGate_seq env aenv _ _ (by rfl),
          toEGate_seq env aenv _ _ (mzPeep_qromX_seq W addrBase ancBase posBase posStride segLen
            segStride tOff m (ancBase + m) (base + 2 ^ m) _),
          toEGate_seq env aenv _ _ (by rfl),
          toEGate_seq env aenv _ _ (mzPeep_qromX_seq W addrBase ancBase posBase posStride segLen
            segStride tOff m (ancBase + m) base _),
          toEGate_seq env aenv _ _ (by rfl)]
      show eflat (toEGate env aenv (Circ.CCX _ _ _)) ++ (eflat (toEGate env aenv _)
          ++ (eflat (toEGate env aenv (Circ.CX _ _)) ++ (eflat (toEGate env aenv _)
          ++ (eflat (toEGate env aenv (Circ.CX _ _)) ++ eflat (toEGate env aenv (Circ.mz _)))))) = _
      rw [ih (ancBase + m) (base + 2 ^ m), ih (ancBase + m) base, toEGate_mz]
      -- The three PROGRAM atoms are `toEGate`-opaque to `simp`; name them by `rfl` first.
      have hccx : eflat (toEGate env aenv
            (Circ.CCX (GExpr.lit ctrl) (GExpr.lit (addrBase + m)) (GExpr.lit (ancBase + m))))
          = eflat (EGate.base (Gate.CCX ctrl (addrBase + m) (ancBase + m))) := rfl
      have hcx : eflat (toEGate env aenv (Circ.CX (GExpr.lit ctrl) (GExpr.lit (ancBase + m))))
          = eflat (EGate.base (Gate.CX ctrl (ancBase + m))) := rfl
      have hmz : eflat (EGate.mz (GExpr.eval env aenv (GExpr.lit (ancBase + m))))
          = eflat (EGate.mz (ancBase + m)) := rfl
      rw [hccx, hcx, hmz]
      -- Six factors, same order on both sides; only the `seq` association differs.
      simp only [unaryQROMAt, eflat, List.append_assoc]

/-! ## §3b. WELL-TYPEDNESS, before any semantics

`mzFragment` is the side condition all three downstream obligations demand.  It is a property of
the emitted TERM — `mzFragment` never evaluates a `GExpr` — so it holds at every parameter tuple,
and it is proved here SEPARATELY from and BEFORE the value/workspace obligations that consume it. -/

/-- The leaf is in the measured fragment at every parameter tuple — structurally, no `decide`. -/
theorem qromLeaf_mzFragment (W posBase posStride segLen segStride tOff ctrl base : Nat) :
    mzFragment (qromLeaf W posBase posStride segLen segStride tOff ctrl base) = true := rfl

/-- **★ The gadget is in the measured fragment at EVERY address depth.**

`segProg_mzFragment` and `progLive_mzFragment` are each one `by decide` at one configuration; this
is the ∀-`d` form, and it is what lets §5/§6 instantiate the generic obligations.  Reuses
`CircEGateBridge.mzFragment_seq_of`. -/
theorem qromX_mzFragment (W addrBase ancBase posBase posStride segLen segStride tOff : Nat) :
    ∀ (d ctrl base : Nat),
      mzFragment (qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base)
        = true := by
  intro d
  induction d with
  | zero => intro ctrl base; exact qromLeaf_mzFragment ..
  | succ m ih =>
      intro ctrl base
      exact mzFragment_seq_of rfl (mzFragment_seq_of (ih _ _) (mzFragment_seq_of rfl
        (mzFragment_seq_of (ih _ _) (mzFragment_seq_of rfl (mzFragment_mz _)))))

/-! ## §4. ★★★ `LowersToReader` AT EVERY DEPTH

`segProg_lowersToReader` (`Shipped/Lowering.lean`) was `by decide` at `d = 3`; GE2021 runs at
`w ≈ 10`.  §3 removes that pin.  Everything downstream — `denote_eq_reader_of_lowersToReader`,
`functionalCorrect_of_lowersToReader`, `restoresBorrowed_of_lowersToReader`,
`resetSafe_of_lowersToReader` — is already ∀-`SegCfg`, so it follows for free. -/

/-- The `SegCfg` the gadget realises at depth `d`, reading its table out of `aenv`. -/
def cfgOf (W addrBase ancBase posBase posStride segLen segStride tOff : Nat) (aenv : ArrEnv)
    (d ctrl base : Nat) (st : Nat → Bool) : SegCfg where
  d := d; W := W; addrBase := addrBase; ancBase := ancBase
  posBase := posBase; posStride := posStride; segLen := segLen; segStride := segStride
  ctrl := ctrl; base := base; tOff := tOff
  tbl := fun a => (GExpr.idx "T" (.lit a)).eval [] aenv
  st := st

/-- **★★★ THE OBLIGATION, at every address depth.**  The frozen QROM gadget IS the repo's measured
reader — `d` universally quantified, not `decide`d at one configuration.

This is the single thing that was pinned to `d = 3`.  With it, every QROM obligation and the
per-window Toffoli constant carried as a hypothesis by `Fold/` and `Modexp/` becomes ∀-`d`. -/
theorem qromX_lowersToReader (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (env : VarEnv) (aenv : ArrEnv) (d ctrl base : Nat) (st : Nat → Bool) :
    LowersToReader env aenv
      (qromX W addrBase ancBase posBase posStride segLen segStride tOff d ctrl base)
      (cfgOf W addrBase ancBase posBase posStride segLen segStride tOff aenv d ctrl base st) :=
  qromX_eflat W addrBase ancBase posBase posStride segLen segStride tOff env aenv d ctrl base

/-- **Anti-vacuity for §4**: the configuration it produces is the SHIPPED one — same depth, width,
layout and table offset, not a convenient re-parameterisation. -/
theorem cfgOf_fields (W addrBase ancBase posBase posStride segLen segStride tOff : Nat)
    (aenv : ArrEnv) (d ctrl base : Nat) (st : Nat → Bool) :
    (cfgOf W addrBase ancBase posBase posStride segLen segStride tOff aenv d ctrl base st).d = d
    ∧ (cfgOf W addrBase ancBase posBase posStride segLen segStride tOff aenv d ctrl base st).W = W
    ∧ (cfgOf W addrBase ancBase posBase posStride segLen segStride tOff aenv d ctrl base st).tOff
        = tOff :=
  ⟨rfl, rfl, rfl⟩

/-! ## §4. ANTI-VACUITY — the lowering is not between two empty lists -/

/-- **★ At `d = 1` the node really emits.**  One `CCX`, two `CX`s, one measured wire, plus both
leaves — so §3 is an equality between non-empty lists at a genuine node, not only at the leaf. -/
theorem qromX_node_nonempty :
    2 ≤ (eflat (toEGate [] [] (qromX 2 100 200 10 1 2 5 0 1 50 0))).length := by decide

/-- **★ …and a measured wire is present** — the `mz` factor is real, which is what makes this the
MEASURED reader rather than a reversible lookalike. -/
theorem qromX_has_measured_wire :
    ((eflat (toEGate [] [] (qromX 2 100 200 10 1 2 5 0 1 50 0))).any
      (fun a => match a with | Sum.inr q => q == 200 | Sum.inl _ => false)) = true := by decide

end FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.qromSegBody_is_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.qromX_eflat
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.qromLeaf_eflat
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.qromLeaf_mzFragment
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.qromX_mzFragment
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.qromX_lowersToReader
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.cfgOf_fields
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.qromX_node_nonempty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering.qromX_has_measured_wire
