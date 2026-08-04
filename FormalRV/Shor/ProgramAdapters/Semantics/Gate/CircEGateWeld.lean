/-
  FormalRV.Shor.ProgramAdapters.CircEGateWeld
  ───────────────────────────────────────────
  ★★★ THE WELD, paper-agnostic: one obligation relating a frozen `Circ` program to a certified
  `EGate` object, and the transports that carry EVERY obligation family along it.

  ## Why this module exists

  Both audited papers had grown their own copy of this.

  * Gidney2025 had `ProgramAdapters/Gidney2025/Keystone.lean` — `Weld` plus five transports, whose
    statements and proofs mention no Gidney2025 identifier and whose single Gidney2025 import was
    used by no proof term.
  * GE2021 had `GE2021/QROM/Shipped/Lowering.lean`'s `LowersToReader` — the SAME predicate without
    the `Cfg`-indexing and the `Pre` guard — carrying four hand-written transports of its own.

  Two developments, one idea, nine transports.  This module is the idea, once; both papers now
  instantiate it.  `LowersToReader` survives as GE2021's pointwise spelling and is related to `Weld`
  by `rfl` (`GE2021/QROM/Shipped/Lowering.lean`).

  ## The mechanism (all pre-existing; nothing is invented here)

      eflat (toEGate env aenv prog) = eflat egate            -- ONE decidable fact, per setting
        ⟹ EGate.applyNat (toEGate …) = EGate.applyNat egate  -- EGateFlatten.applyNat_eq_of_eflat_eq
        ⟹ the obligation families land on the PROGRAM        -- CircEGateRail.*_of_egate

  ★ Stated through `eflat` — the atom-list flattening — NOT as a term equality, for two independent
  reasons.  `eflat` erases `seq` association and `Gate.I` padding, which is exactly the difference
  between a program's lowering and a hand-built `EGate`; and `eflat_tcount` then turns any shape
  result into a cost result with no further circuit reasoning.

  ★ `SimulatesVia`, NOT `SameAction`.  `CircIR.denoteInterp` runs on `(Nat → Bool) × (Nat → Bool)`
  and any honest `EGate` interpretation on `Nat → Bool`; `SameAction` equates two state-transformer
  FUNCTIONS and so needs ONE state type.  `CircEGateRail` establishes this and REFUTES the
  `SameAction` route explicitly — it is not a preference.

  ## What is proved here, and what is a hypothesis

  The transports are proved OUTRIGHT, for an arbitrary program satisfying the weld.  The weld itself
  is a per-setting DECIDABLE fact about two flat atom lists and is a hypothesis throughout this
  module.  Discharging it is the paper's job: by `decide` at a concrete configuration
  (`GE2021QROMForall.eSeg_eflat_eq`, `Gidney2025Keystone.weld_*`) or symbolically at ∀ width
  (`Gidney2025/Forall.lean`).

  ★ THE ASYMMETRY THAT DECIDES WHAT GENERALISES CHEAPLY: the four semantic transports each need a
  `mzFragment` hypothesis, because the rail they ride only carries the measured fragment.
  `tcount_of_weld` needs the weld and NOTHING else — resource is a property of the emitted term,
  not of its action.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateRail
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.CircEGateWeld

open FormalRV.Contract
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.CircEGateRail
open FormalRV.Shor.ProgramAdapters.EGateFlatten

set_option autoImplicit false

universe u

variable {Cfg : Type u}

/-! ## §1. The weld, as an obligation

One decidable equality per configuration.  Stated over `eflat` because that is what
`EGateFlatten.applyNat_eq_of_eflat_eq` consumes, and because equal atom lists is a `decide` on a
list rather than on an exponential closure chain. -/

/-- **`Weld env aenv Pre prog egate`** — at every admissible configuration, the program's `EGate`
image and the certified `EGate` flatten to the same atom list.

★ This is the ONLY obligation in the file.  Everything below is a consequence of it. -/
def Weld (env : VarEnv) (aenv : ArrEnv) (Pre : Cfg → Prop)
    (prog : Cfg → Circ) (egate : Cfg → EGate) : Prop :=
  ∀ c, Pre c → eflat (toEGate env aenv (prog c)) = eflat (egate c)

/-- The weld's immediate consequence: the two act identically at EVERY state. -/
theorem Weld.action {env : VarEnv} {aenv : ArrEnv} {Pre : Cfg → Prop}
    {prog : Cfg → Circ} {egate : Cfg → EGate}
    (hw : Weld env aenv Pre prog egate) (c : Cfg) (hc : Pre c) (f : Nat → Bool) :
    EGate.applyNat (toEGate env aenv (prog c)) f = EGate.applyNat (egate c) f :=
  applyNat_eq_of_eflat_eq (hw c hc) f

/-- **The program's own `denote` IS the certified object's action**, on the qubit component.

This is the weld composed with the measured bridge, and it is the form a consumer wants when it
holds a raw semantic fact about the `EGate` rather than a `Contract` obligation.  GE2021 had this
as `denote_eq_reader_of_lowersToReader`, hand-written against one reader. -/
theorem Weld.denote {env : VarEnv} {aenv : ArrEnv} {Pre : Cfg → Prop}
    {prog : Cfg → Circ} {egate : Cfg → EGate}
    (hw : Weld env aenv Pre prog egate) (c : Cfg) (hc : Pre c)
    (hfrag : mzFragment (prog c) = true) (s : CircIR.DState) :
    (Circ.denote env aenv (prog c) s).1 = EGate.applyNat (egate c) s.1 := by
  rw [denote_eq_toEGate_of_mzFragment (prog c) hfrag env aenv s]
  exact hw.action c hc s.1

/-! ## §2. The four semantic transports

Each takes the weld plus the corresponding `EGate`-side certificate and lands the obligation on the
PROGRAM, in `Contract` vocabulary.  No new induction: the rail does the state-projection work and
`applyNat_eq_of_eflat_eq` does the identification. -/

/-- **Functional correctness lands on the program.** -/
theorem functionalCorrect_of_weld {V : Type} (env : VarEnv) (aenv : ArrEnv)
    (inState : Cfg → CircIR.DState) (Pre : Cfg → Prop)
    (prog : Cfg → Circ) (egate : Cfg → EGate)
    (decode : Cfg → (Nat → Bool) → V) (eval : Cfg → V)
    (hfrag : ∀ c, Pre c → mzFragment (prog c) = true)
    (hw : Weld env aenv Pre prog egate)
    (hf : FunctionalCorrect (EGateIR.interp (fun c => (inState c).1)) Pre decode eval egate) :
    FunctionalCorrect (CircIR.denoteInterp env aenv inState) Pre
      (fun c s => decode c (Prod.fst s)) eval prog := by
  refine functionalCorrect_of_egate hfrag ?_
  intro c hc
  show decode c (EGate.applyNat (toEGate env aenv (prog c)) (inState c).1) = eval c
  rw [hw.action c hc]
  exact hf c hc

/-- **Clean-workspace restoration lands on the program.** -/
theorem returnsZero_of_weld (env : VarEnv) (aenv : ArrEnv)
    (inState : Cfg → CircIR.DState) (Pre : Cfg → Prop)
    (prog : Cfg → Circ) (egate : Cfg → EGate)
    (roles : WorkspaceRoles Cfg (Nat → Bool))
    (hfrag : ∀ c, Pre c → mzFragment (prog c) = true)
    (hw : Weld env aenv Pre prog egate)
    (hz : ReturnsZero (EGateIR.interp (fun c => (inState c).1)) Pre roles egate) :
    ReturnsZero (CircIR.denoteInterp env aenv inState) Pre
      (WorkspaceRoles.pull Prod.fst roles) prog := by
  refine returnsZero_of_egate hfrag ?_
  intro c hc o ho
  show o (EGate.applyNat (toEGate env aenv (prog c)) (inState c).1) = 0
  rw [hw.action c hc]
  exact hz c hc o ho

/-- **Reset-safety lands on the program** — the obligation a MEASURED gadget actually has, and the
one a reversible-only rail could not carry at all. -/
theorem resetSafe_of_weld (env : VarEnv) (aenv : ArrEnv)
    (inState : Cfg → CircIR.DState) (Pre : Cfg → Prop)
    (prog : Cfg → Circ) (egate : Cfg → EGate)
    (roles : WorkspaceRoles Cfg (Nat → Bool))
    (hfrag : ∀ c, Pre c → mzFragment (prog c) = true)
    (hw : Weld env aenv Pre prog egate)
    (hr : ResetSafe (EGateIR.interp (fun c => (inState c).1)) Pre roles egate) :
    ResetSafe (CircIR.denoteInterp env aenv inState) Pre
      (WorkspaceRoles.pull Prod.fst roles) prog := by
  refine resetSafe_of_egate hfrag ?_
  intro c hc o v hov
  show o (EGate.applyNat (toEGate env aenv (prog c)) (inState c).1) = v
  rw [hw.action c hc]
  exact hr c hc o v hov

/-- **Borrowed-workspace restoration lands on the program.**  At an infinite borrowed role this is
the FRAME condition. -/
theorem restoresBorrowed_of_weld (env : VarEnv) (aenv : ArrEnv)
    (inState : Cfg → CircIR.DState) (Pre : Cfg → Prop)
    (prog : Cfg → Circ) (egate : Cfg → EGate)
    (roles : WorkspaceRoles Cfg (Nat → Bool))
    (hfrag : ∀ c, Pre c → mzFragment (prog c) = true)
    (hw : Weld env aenv Pre prog egate)
    (hb : RestoresBorrowed (EGateIR.interp (fun c => (inState c).1)) Pre roles egate) :
    RestoresBorrowed (CircIR.denoteInterp env aenv inState) Pre
      (WorkspaceRoles.pull Prod.fst roles) prog := by
  refine restoresBorrowed_of_egate hfrag ?_
  intro c hc o ho
  show o (EGate.applyNat (toEGate env aenv (prog c)) (inState c).1)
      = o ((EGateIR.interp (fun c => (inState c).1)).inState c)
  rw [hw.action c hc]
  exact hb c hc o ho

/-! ## §3. Cost transports too — and it needs NO weld at the action level

The resource column is a property of the emitted TERM, so it transports along the flattening alone:
`eflat_tcount` says the atom list determines the T-count.  Recorded separately because it is the
one column that does not need the state projection, the entry-state condition, or `mzFragment`. -/

/-- **The program's `EGate` image has the certified T-count.**  Note the hypotheses: the weld, and
nothing else — no `mzFragment`, no interpretation, no precondition on the state. -/
theorem tcount_of_weld {env : VarEnv} {aenv : ArrEnv} {Pre : Cfg → Prop}
    {prog : Cfg → Circ} {egate : Cfg → EGate}
    (hw : Weld env aenv Pre prog egate) (c : Cfg) (hc : Pre c) :
    EGate.tcount (toEGate env aenv (prog c)) = EGate.tcount (egate c) := by
  rw [← eflat_tcount, ← eflat_tcount, hw c hc]

/-! ## §4. Reindexing a weld

A weld proved at a gadget's own configuration type is a weld at any caller's, along the map naming
which instance each call site invokes.  This is `Contract.Transfer` §1b's `comap` for the one
predicate that lives outside the obligation layer, and it is what lets a paper state its weld once
at the natural parameter record and spend it at every consumer. -/

/-- **A weld reindexes along a configuration map.** -/
theorem Weld.comap {Cfg₂ : Type u} {env : VarEnv} {aenv : ArrEnv} {Pre : Cfg → Prop}
    {prog : Cfg → Circ} {egate : Cfg → EGate}
    (hw : Weld env aenv Pre prog egate) (r : Cfg₂ → Cfg) :
    Weld env aenv (fun c => Pre (r c)) (fun c => prog (r c)) (fun c => egate (r c)) :=
  fun c hc => hw (r c) hc

end FormalRV.Shor.ProgramAdapters.CircEGateWeld

-- ★ The `Contract.Transfer` §1b REINDEXING rules are gated HERE, for the same reason
-- `CircEGateRail` gates §2b: `Contract/` may not import the verifier (`Contract/README.md`,
-- "Why there is no `#verify_clean` inside this layer"), so the first consumer downstream of the
-- boundary carries the gates.  This module is that consumer — `Weld.comap` is the weld's own
-- instance of the same rule, and GE2021's four `*_of_lowersToReader` transports spend the rest.
#verify_clean FormalRV.Contract.Interp.comap_out
#verify_clean FormalRV.Contract.Interp.eq_comap
#verify_clean FormalRV.Contract.FunctionalCorrect.comap
#verify_clean FormalRV.Contract.ReturnsZero.comap
#verify_clean FormalRV.Contract.RestoresBorrowed.comap
#verify_clean FormalRV.Contract.ResetSafe.comap
#verify_clean FormalRV.Contract.AncillaRestored.comap
#verify_clean FormalRV.Contract.PreservesInvariant.comap
#verify_clean FormalRV.Contract.LayoutSafe.comap
#verify_clean FormalRV.Contract.SpaceBound.comap
#verify_clean FormalRV.Contract.CostBound.comap
#verify_clean FormalRV.Contract.ExactCost.comap

#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateWeld.Weld.action
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateWeld.Weld.denote
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateWeld.functionalCorrect_of_weld
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateWeld.returnsZero_of_weld
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateWeld.resetSafe_of_weld
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateWeld.restoresBorrowed_of_weld
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateWeld.tcount_of_weld
#verify_clean FormalRV.Shor.ProgramAdapters.CircEGateWeld.Weld.comap
