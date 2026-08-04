/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.LoweringE
  ══════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★ **The segmented QROM's expansion at `GExpr` layout parameters** — the
  object a `forRange "k"` fold body needs, and the blocker `Fold/WorkspaceAt.lean` §4 named.

  ## Why the `Nat` version cannot serve

  `Forall/Lowering.qromX` takes its layout parameters as `Nat` and injects them as `.lit`.  A fold
  body is ONE `Circ` term evaluated at `("k", 0+k) :: env`, so a `qromX` inside it reads the SAME
  address zone at every window — `Fold/WorkspaceAt.qromX_is_window_independent` pins that.  For the
  window fold's VALUE column the read is the whole content, so the address zone must move with `k`,
  which means the layout has to be a `GExpr`.

  ## This is a TRANSPORT, not a second induction

  `qromXE` below has the same shape as `qromX`, with `addrBase`/`ancBase`/`tOff`/`ctrl` as `GExpr`.
  The two differ only in HOW an index is written — `.add addrBaseE (.lit d)` against
  `.lit (addrBase + d)` — and `Circ.toEGate` EVALUATES every index, so the two lower to the same
  `EGate`.  §2 proves exactly that, by induction on the address depth, and then every existing
  `qromX` result transfers by rewriting:

  * `qromXE_eflat` is `qromX_eflat` composed with §2 — the node induction is NOT redone;
  * `qromXE_lowersToReader` follows, so `FunctionalCorrect`, `RestoresBorrowed`, `ResetSafe` and the
    Toffoli/T counts are all available at `GExpr` arguments for free, since each already takes
    `prog` as a parameter.

  ## ⚠ The `"j"` side conditions are real

  The LEAF is a `forRange "j"`, and `tOffE`/`ctrlE` are read INSIDE it.  If either mentioned `"j"`
  the loop binder would capture it and the transport would be false — the same capture that
  `CircSubst.wires_substE_needs_AvoidsB` exhibits on the footprint rail.  §1 states the conditions as
  `"j" ∉ freeVars`, discharged by `decide` at any real call site (a table offset is built from the
  window index and the slice width, never from the word-bit binder).
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.Lowering
import FormalRV.Descent.CallInv
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.MeasUncomputeAt (unaryQROMAt)
open FormalRV.Shor.ProgramAdapters.EGateFlatten
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (posSeg SegCfg LowersToReader)
open FormalRV.Descent.CallInv (eval_cons_notFree)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. THE GADGET, AT `GExpr` LAYOUT PARAMETERS

Only the four parameters a window fold must vary are lifted: the address zone, the ancilla zone, the
table offset, and the sub-tree control (which the recursion feeds from the ancilla zone, so it has to
move with it).  `W`, the output layout and the covered base stay `Nat` — they are the same at every
window. -/

/-- The LEAF, at a symbolic table offset and control. -/
def qromLeafE (W posBase posStride segLen segStride : Nat) (tOffE ctrlE : GExpr)
    (base : Nat) : Circ :=
  Circ.forRange "j" (.lit 0) (.lit W)
    (Circ.ite (GPred.testBit (.idx "T" (.add tOffE (.lit base))) (bitIdxE W))
      (Circ.CX ctrlE (posE posBase posStride segLen segStride (bitIdxE W)))
      Circ.skip)

/-- **The gadget, structurally recursive on the address depth, with a `GExpr` layout.** -/
def qromXE (W posBase posStride segLen segStride : Nat) (addrBaseE ancBaseE tOffE : GExpr) :
    Nat → GExpr → Nat → Circ
  | 0,     ctrlE, base => qromLeafE W posBase posStride segLen segStride tOffE ctrlE base
  | d + 1, ctrlE, base =>
      Circ.seq (Circ.CCX ctrlE (.add addrBaseE (.lit d)) (.add ancBaseE (.lit d)))
        (Circ.seq (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE
                    d (.add ancBaseE (.lit d)) (base + 2 ^ d))
          (Circ.seq (Circ.CX ctrlE (.add ancBaseE (.lit d)))
            (Circ.seq (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE
                        d (.add ancBaseE (.lit d)) base)
              (Circ.seq (Circ.CX ctrlE (.add ancBaseE (.lit d)))
                (Circ.mz (.add ancBaseE (.lit d)))))))

/-- The peephole cannot fire on a `seq` headed by this gadget, at either arm — the `GExpr`
counterpart of `mzPeep_qromX_seq`. -/
theorem mzPeep_qromXE_seq (W posBase posStride segLen segStride : Nat)
    (addrBaseE ancBaseE tOffE : GExpr) (d : Nat) (ctrlE : GExpr) (base : Nat) (rest : Circ) :
    mzPeep? (Circ.seq
        (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE d ctrlE base) rest)
      = none := by
  cases d <;> rfl

/-! ## §2. ★★★ THE TRANSPORT

`toEGate` evaluates every index, so writing an index as `.add addrBaseE (.lit d)` rather than
`.lit (addrBase + d)` changes the TERM and not its lowering.  That is the whole content. -/

/-- **★★★ The `GExpr` gadget lowers exactly like the `Nat` one at the evaluated parameters.**

The two `"j"` conditions are the leaf's: `tOffE` and `ctrlE` are read inside the word loop, so
neither may mention its binder. -/
theorem qromXE_toEGate (W posBase posStride segLen segStride : Nat)
    (addrBaseE ancBaseE tOffE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hjt : "j" ∉ tOffE.freeVars []) (hja : "j" ∉ ancBaseE.freeVars []) :
    ∀ (d : Nat) (ctrlE : GExpr), "j" ∉ ctrlE.freeVars [] → ∀ (base : Nat),
      toEGate env aenv
          (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE d ctrlE base)
        = toEGate env aenv
          (qromX W (addrBaseE.eval env aenv) (ancBaseE.eval env aenv) posBase posStride segLen
            segStride (tOffE.eval env aenv) d (ctrlE.eval env aenv) base) := by
  intro d
  induction d with
  | zero =>
      intro ctrlE hjc base
      show (List.range ((GExpr.lit W).eval env aenv - (GExpr.lit 0).eval env aenv)).foldl
          (fun acc k => EGate.seq acc (toEGate (("j", (GExpr.lit 0).eval env aenv + k) :: env) aenv
            (Circ.ite (GPred.testBit (.idx "T" (.add tOffE (.lit base))) (bitIdxE W))
              (Circ.CX ctrlE (posE posBase posStride segLen segStride (bitIdxE W)))
              Circ.skip))) (EGate.base Gate.I) = _
      have hbody : ∀ k : Nat,
          toEGate (("j", (GExpr.lit 0).eval env aenv + k) :: env) aenv
              (Circ.ite (GPred.testBit (.idx "T" (.add tOffE (.lit base))) (bitIdxE W))
                (Circ.CX ctrlE (posE posBase posStride segLen segStride (bitIdxE W)))
                Circ.skip)
            = toEGate (("j", (GExpr.lit 0).eval env aenv + k) :: env) aenv
              (Circ.ite (GPred.testBit
                  (.idx "T" (.lit (tOffE.eval env aenv + base))) (bitIdxE W))
                (Circ.CX (.lit (ctrlE.eval env aenv))
                  (posE posBase posStride segLen segStride (bitIdxE W)))
                Circ.skip) := by
        intro k
        have ht : tOffE.eval (("j", (0 : Nat) + k) :: env) aenv
            = tOffE.eval env aenv := eval_cons_notFree tOffE "j" hjt _ env aenv
        have hc : ctrlE.eval (("j", (0 : Nat) + k) :: env) aenv
            = ctrlE.eval env aenv := eval_cons_notFree ctrlE "j" hjc _ env aenv
        simp only [toEGate, GPred.eval, GExpr.eval]
        rw [ht, hc]
      rw [show (fun (acc : EGate) (k : Nat) => EGate.seq acc
            (toEGate (("j", (GExpr.lit 0).eval env aenv + k) :: env) aenv
              (Circ.ite (GPred.testBit (.idx "T" (.add tOffE (.lit base))) (bitIdxE W))
                (Circ.CX ctrlE (posE posBase posStride segLen segStride (bitIdxE W)))
                Circ.skip)))
          = (fun (acc : EGate) (k : Nat) => EGate.seq acc
            (toEGate (("j", (GExpr.lit 0).eval env aenv + k) :: env) aenv
              (Circ.ite (GPred.testBit
                  (.idx "T" (.lit (tOffE.eval env aenv + base))) (bitIdxE W))
                (Circ.CX (.lit (ctrlE.eval env aenv))
                  (posE posBase posStride segLen segStride (bitIdxE W)))
                Circ.skip))) from by funext acc k; rw [hbody k]]
      rfl
  | succ m ih =>
      intro ctrlE hjc base
      have hanc : "j" ∉ (GExpr.add ancBaseE (.lit m)).freeVars [] := by
        intro hmem
        simp only [GExpr.freeVars, List.mem_append] at hmem
        rcases hmem with h | h
        · exact hja h
        · simp only [GExpr.freeVars, List.not_mem_nil] at h
      show toEGate env aenv (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _)))))
        = toEGate env aenv (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _)))))
      rw [toEGate_seq env aenv _ _ (by rfl),
          toEGate_seq env aenv _ _ (mzPeep_qromXE_seq W posBase posStride segLen segStride
            addrBaseE ancBaseE tOffE m (.add ancBaseE (.lit m)) (base + 2 ^ m) _),
          toEGate_seq env aenv _ _ (by rfl),
          toEGate_seq env aenv _ _ (mzPeep_qromXE_seq W posBase posStride segLen segStride
            addrBaseE ancBaseE tOffE m (.add ancBaseE (.lit m)) base _),
          toEGate_seq env aenv _ _ (by rfl),
          toEGate_seq env aenv _ _ (by rfl),
          toEGate_seq env aenv _ _ (mzPeep_qromX_seq W (addrBaseE.eval env aenv)
            (ancBaseE.eval env aenv) posBase posStride segLen segStride (tOffE.eval env aenv) m
            (ancBaseE.eval env aenv + m) (base + 2 ^ m) _),
          toEGate_seq env aenv _ _ (by rfl),
          toEGate_seq env aenv _ _ (mzPeep_qromX_seq W (addrBaseE.eval env aenv)
            (ancBaseE.eval env aenv) posBase posStride segLen segStride (tOffE.eval env aenv) m
            (ancBaseE.eval env aenv + m) base _),
          toEGate_seq env aenv _ _ (by rfl),
          ih (.add ancBaseE (.lit m)) hanc (base + 2 ^ m),
          ih (.add ancBaseE (.lit m)) hanc base]
      -- `simp` cannot see through `toEGate` on a `Circ` constructor; name each atom by `rfl`.
      have hccx : toEGate env aenv
            (Circ.CCX ctrlE (.add addrBaseE (.lit m)) (.add ancBaseE (.lit m)))
          = EGate.base (Gate.CCX (ctrlE.eval env aenv) (addrBaseE.eval env aenv + m)
              (ancBaseE.eval env aenv + m)) := rfl
      have hcx : toEGate env aenv (Circ.CX ctrlE (.add ancBaseE (.lit m)))
          = EGate.base (Gate.CX (ctrlE.eval env aenv) (ancBaseE.eval env aenv + m)) := rfl
      have hmz1 : toEGate env aenv (Circ.mz (GExpr.add ancBaseE (.lit m)))
          = EGate.mz ((GExpr.add ancBaseE (.lit m)).eval env aenv) := toEGate_mz env aenv _
      have hmz2 : toEGate env aenv (Circ.mz (GExpr.lit (ancBaseE.eval env aenv + m)))
          = EGate.mz ((GExpr.lit (ancBaseE.eval env aenv + m)).eval env aenv) :=
        toEGate_mz env aenv _
      have hqe : (GExpr.add ancBaseE (.lit m)).eval env aenv = ancBaseE.eval env aenv + m := rfl
      -- …and the same for the RHS's `.lit`-indexed atoms, which `qromX` builds.
      have hccx' : toEGate env aenv
            (Circ.CCX (GExpr.lit (ctrlE.eval env aenv))
              (GExpr.lit (addrBaseE.eval env aenv + m)) (GExpr.lit (ancBaseE.eval env aenv + m)))
          = EGate.base (Gate.CCX (ctrlE.eval env aenv) (addrBaseE.eval env aenv + m)
              (ancBaseE.eval env aenv + m)) := rfl
      have hcx' : toEGate env aenv
            (Circ.CX (GExpr.lit (ctrlE.eval env aenv)) (GExpr.lit (ancBaseE.eval env aenv + m)))
          = EGate.base (Gate.CX (ctrlE.eval env aenv) (ancBaseE.eval env aenv + m)) := rfl
      have hlitq : (GExpr.lit (ancBaseE.eval env aenv + m)).eval env aenv
          = ancBaseE.eval env aenv + m := rfl
      rw [hccx, hcx, hmz1, hmz2, hqe, hccx', hcx', hlitq]

/-! ## §3. EVERY EXISTING `qromX` RESULT, AT `GExpr` ARGUMENTS

Each is `qromX`'s theorem rewritten along §2.  Nothing is re-proved. -/

/-- **★★★ The `GExpr` gadget IS the repo's measured reader**, at every address depth. -/
theorem qromXE_eflat (W posBase posStride segLen segStride : Nat)
    (addrBaseE ancBaseE tOffE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hjt : "j" ∉ tOffE.freeVars []) (hja : "j" ∉ ancBaseE.freeVars [])
    (d : Nat) (ctrlE : GExpr) (hjc : "j" ∉ ctrlE.freeVars []) (base : Nat) :
    eflat (toEGate env aenv
        (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE d ctrlE base))
      = eflat (unaryQROMAt (posSeg posBase segStride posStride segLen) W
          (fun a => (GExpr.idx "T" (.lit (tOffE.eval env aenv + a))).eval [] aenv)
          (addrBaseE.eval env aenv) (ancBaseE.eval env aenv) d (ctrlE.eval env aenv) base) := by
  rw [qromXE_toEGate W posBase posStride segLen segStride addrBaseE ancBaseE tOffE env aenv
    hjt hja d ctrlE hjc base]
  exact qromX_eflat W (addrBaseE.eval env aenv) (ancBaseE.eval env aenv) posBase posStride segLen
    segStride (tOffE.eval env aenv) env aenv d (ctrlE.eval env aenv) base

/-- **★★★ `LowersToReader` at `GExpr` arguments** — so `FunctionalCorrect`, `RestoresBorrowed`,
`ResetSafe` and the Toffoli/T counts are all immediately available for a window-fold body, since
each of those takes `prog` as a parameter. -/
theorem qromXE_lowersToReader (W posBase posStride segLen segStride : Nat)
    (addrBaseE ancBaseE tOffE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hjt : "j" ∉ tOffE.freeVars []) (hja : "j" ∉ ancBaseE.freeVars [])
    (d : Nat) (ctrlE : GExpr) (hjc : "j" ∉ ctrlE.freeVars []) (base : Nat) (st : Nat → Bool) :
    LowersToReader env aenv
      (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE d ctrlE base)
      (cfgOf W (addrBaseE.eval env aenv) (ancBaseE.eval env aenv) posBase posStride segLen
        segStride (tOffE.eval env aenv) aenv d (ctrlE.eval env aenv) base st) := by
  show eflat (toEGate env aenv _) = eflat _
  rw [qromXE_toEGate W posBase posStride segLen segStride addrBaseE ancBaseE tOffE env aenv
    hjt hja d ctrlE hjc base]
  exact qromX_lowersToReader W (addrBaseE.eval env aenv) (ancBaseE.eval env aenv) posBase posStride
    segLen segStride (tOffE.eval env aenv) env aenv d (ctrlE.eval env aenv) base st

/-- The measured-fragment guard, at `GExpr` arguments. -/
theorem qromXE_mzFragment (W posBase posStride segLen segStride : Nat)
    (addrBaseE ancBaseE tOffE : GExpr) :
    ∀ (d : Nat) (ctrlE : GExpr) (base : Nat),
      mzFragment
        (qromXE W posBase posStride segLen segStride addrBaseE ancBaseE tOffE d ctrlE base)
        = true := by
  intro d
  induction d with
  | zero => intro ctrlE base; rfl
  | succ m ih =>
      intro ctrlE base
      exact mzFragment_seq_of rfl (mzFragment_seq_of (ih _ _) (mzFragment_seq_of rfl
        (mzFragment_seq_of (ih _ _) (mzFragment_seq_of rfl (mzFragment_mz _)))))

/-! ## §4. ★ THE POINT — this gadget MOVES WITH THE WINDOW

What `qromX` could not do.  `Fold/WorkspaceAt.qromX_is_window_independent` shows the `Nat` version
reads one address zone whatever `"k"` is bound to; here the zone follows it. -/

/-- **★ The `GExpr` gadget's footprint DEPENDS on the window index**, which is exactly what a fold
body must do and what the `Nat` version cannot. -/
theorem qromXE_is_window_dependent :
    (qromXE 2 2 2 3 9 (.var "k") (.add (.var "k") (.lit 5)) (.lit 0) 1 (.lit 900) 0).wires
        (("k", 0) :: []) []
      ≠ (qromXE 2 2 2 3 9 (.var "k") (.add (.var "k") (.lit 5)) (.lit 0) 1 (.lit 900) 0).wires
        (("k", 40) :: []) [] := by decide

end FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE.mzPeep_qromXE_seq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE.qromXE_toEGate
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE.qromXE_eflat
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE.qromXE_lowersToReader
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE.qromXE_mzFragment
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE.qromXE_is_window_dependent
