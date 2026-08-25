/-
  FormalRV.PPM.Proofs.PrimerMz
  ────────────────────────────
  **`01_primer.qppm`'s `mz` — THE FIRST MEASURING GADGET IN THE ORIGINAL TWELVE WHOSE COMPILED
  CHANNEL IS PROVED EQUAL TO ITS SOURCE CHANNEL.**

  Rungs 1–5 (`SmallPauli`) are pure-frame and close with unconditional `CEq`.  Every gadget in
  `PPM/Examples` measures.  This is the first one bridged, and it is bridged against the artifact on
  disk — the `Circ` shape in §2 is `decide`d out of the real parse, not transcribed.

  ## THE TWO SIDES

      .qppm   measure Z q[q0] -> c[cb] ⨾ when c[cb]: frame X q[q0]
      .prog   Circ.mzInto q0 cb           (= measure q0 cb ⨾ cif cb (X q0))

  and `toCircFresh` does NOT emit a direct measurement for the first: it copies onto a fresh
  ancilla, measures THAT, and copies back.  `MeasBridge` §2–§3 is the identity that closes the gap;
  this file supplies the artifact and the wiring.

  ## ⚠ WHAT IS AND IS NOT CLAIMED

  §3 proves the two CHANNELS agree on clean-ancilla states.  Composed with `Corpus.Primer.mz_correct`
  — the `.prog` triple, already proved — that is everything the meta theorem needs about this gadget
  EXCEPT the `ppmSpecSat` wrapper, which still wants a `CircAgreeOn` driver (`ExactLowering` §4g is
  stated for unconditional `CircAgree`).  ◻ That driver is the one remaining step, and it is
  plumbing, not mathematics.
-/
import FormalRV.PPM.Proofs.MeasBridge
import FormalRV.QParamSpecPPM.FromQppm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.PrimerMz

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.BQAlgo
open Matrix
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.PPM.Proofs.ExactLowering
open FormalRV.PPM.Proofs.MeasBridge

/-! ## §1 THE ARTIFACT -/

qppm_file_def primerQppm from "FormalRV/PPM/Examples/01_primer.qppm"

/-- The `mz` gadget's body, lifted out of the parse. -/
def mzBody : Option PPMSymN :=
  (primerQppm.gadgets.find? (fun g => g.name == "mz")).map (fun g => g.body)

/-! ## §2 ★★★ THE COMPILED SHAPE — `decide`d against the parse, not transcribed

⚠ THIS IS THE STEP THAT MAKES §3 A THEOREM ABOUT THE ARTIFACT.  Without it §3 would be a theorem
about a shape that might occur nowhere.  The `skip`s and the `add (lit 0)` are the compiler's own
residue.  ★ Note the ancilla wire is `measAnc` UNSHIFTED — `toCircFresh` does not offset it by
`ancBase`, and writing the pin by eye would have got that wrong. -/
theorem mzBody_toCirc :
    mzBody.bind (toCircFresh (.var "ab") (.var "mb") (.var "anc"))
      = some
        (Circ.seq
          (Circ.seq (Circ.seq Circ.skip Circ.skip)
            (Circ.seq
              (Circ.seq Circ.skip (Circ.CX (.add (.lit 0) (.var "q0")) (.var "anc")))
              (Circ.seq (Circ.measure (.var "anc") (.var "cb"))
                (Circ.seq
                  (Circ.seq Circ.skip (Circ.CX (.add (.lit 0) (.var "q0")) (.var "anc")))
                  (Circ.seq Circ.skip Circ.skip)))))
          (Circ.cif (.var "cb")
            (Circ.seq Circ.skip (Circ.X (.add (.lit 0) (.var "q0")))))) := by decide

/-! ## §3 ★★★★★★ **THE COMPILED CHANNEL IS THE SOURCE CHANNEL** -/

/-- ★★★★★★ **`mz`'s COMPILED CHANNEL AGREES WITH `Circ.mzInto`'s, ON EVERY CLEAN-ANCILLA STATE.**

The right-hand side is verbatim the `Com` that `Corpus.Primer.mz_correct` proves the triple for
(`Proof.lean` ~L1975), so the two compose with no reshaping.

★ THE PROOF IS THREE LINES BECAUSE THE `skip`s VANISH DEFINITIONALLY: `c_eval (useq cskip C)` and
`c_eval (useq C cskip)` are both `c_eval C` by `rfl`, and that holds THROUGH the `meas` arms too,
so the compiler's residue costs nothing.  What is left is exactly `MeasBridge` §3. -/
theorem mz_channels_agree (dim Q A R : Nat) (hQ : Q < dim) (hA : A < dim) (hR : R < dim)
    (hQA : Q ≠ A) (hRQ : R ≠ Q) (hRA : R ≠ A) :
    CEqOn (CleanAt dim A)
      (Com.useq
        (Com.useq (Com.useq Com.cskip Com.cskip)
          (Com.useq
            (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q A)))
            (Com.useq (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip)
              (Com.useq
                (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q A)))
                (Com.useq Com.cskip Com.cskip)))))
        (Com.meas R (Com.useq Com.cskip (Com.embedU (BaseUCom.X Q))) Com.cskip))
      (Com.useq (Com.meas Q (Com.embedU (BaseUCom.X R)) Com.cskip)
                (Com.meas R (Com.embedU (BaseUCom.X Q)) Com.cskip)) := by
  intro ρ hρ
  show c_eval (Com.meas R (Com.embedU (BaseUCom.X Q)) Com.cskip)
        (c_eval
          (Com.useq (Com.embedU (BaseUCom.CNOT Q A))
            (Com.useq (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip)
                      (Com.embedU (BaseUCom.CNOT Q A)))) ρ)
      = c_eval (Com.meas R (Com.embedU (BaseUCom.X Q)) Com.cskip)
          (c_eval (Com.meas Q (Com.embedU (BaseUCom.X R)) Com.cskip) ρ)
  rw [cEqOn_meas_through_ancilla_X dim Q A R hQ hA hR hQA hRQ hRA ρ hρ]

/-- ⚠⚠ **AND THE TWO CIRCUITS ARE NOT EQUAL AS TERMS.**  Without this, §3 could be read as "the
compiler is the identity on `mz`", which is false — the compiled form measures a DIFFERENT WIRE
(the ancilla `A`, not the data qubit `Q`).  Agreement is of CHANNELS, and only on clean states.
★ It needs NO wire hypothesis at all — the two terms differ structurally, whatever the wires. -/
theorem compiled_differs_from_source (dim Q A R : Nat) :
    (Com.useq
      (Com.useq (Com.useq Com.cskip Com.cskip)
        (Com.useq
          (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q A)))
          (Com.useq (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip)
            (Com.useq
              (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q A)))
              (Com.useq Com.cskip Com.cskip)))))
      (Com.meas R (Com.useq Com.cskip (Com.embedU (BaseUCom.X Q))) Com.cskip) : BaseCom dim)
    ≠ Com.useq (Com.meas Q (Com.embedU (BaseUCom.X R)) Com.cskip)
               (Com.meas R (Com.embedU (BaseUCom.X Q)) Com.cskip) := by
  intro h
  exact absurd (Com.useq.injEq _ _ _ _ ▸ h) (by simp)

#print axioms mzBody_toCirc
#print axioms mz_channels_agree

end FormalRV.PPM.Proofs.PrimerMz
