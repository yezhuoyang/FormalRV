import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeStage5

/-!
# Reading-independent forgotten wires of the reverse third loop

This module prepares the reverse third loop as a keyed stage of the branch invariant, in which its parsed
row, bound at every reading `m` of the forward records, moves each member pair with the reading's sign. It
proves that the row's forgotten wires do not depend on the reading: the `ensures` writer names the same
wires at every reading (`tpOutW_wires_rec`), so the row bound at any reading forgets the same wires
(`u3Rest_rec`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisForget (restWires_lt mem_restWires)
open HoareUnloop3Coherent (draftTop tpInKet tpOutKet tpOutW tpIn tpOut tpInIn tpOutIn S0R ctxR valsR valsR_ne sgnS tpFuel rs_vals_facts rs_bands tp_bands RWn topW allW slotA recWires recWires0_vals rd_fam_mem CWFN l3Defs)
open HoareUnloop3StepCells (bandWidth relW)
open HoareUnloop3StepLowering (flag)
open HoareUnloop3RoundsCells (withU2)
open HoareLoop3Coherent (keyL BrInv)
open HoareLoop4LawNumeric (bind_values)
open HoareDlogTables (Tables)

section wires
variable (F : Nat) (v : String → Nat) (ha : 2 ≤ v "W3a") (htop0 : CWFN v + HoareUnloop3RecordSource.fourthWidth v ≤ v "cb")
  (T : Tables) (hp1 : 1 < T.pr (v "i"))
  (hcap : T.pr (v "i") ≤ 2 ^ (v "W3b" * v "w3")) (hF : 2 * v "W3a" + 2 * v "W3b" + 30 ≤ F)
include ha htop0 hp1 hcap hF

/-- the `ensures` writer names the same wires at every reading -/
theorem tpOutW_wires_rec (c : Ctx) (hv : ∀ s, c.lookupVar s = (v s : ℂ)) (hT : T.At c) (m : Nat)
    (p p' : Nat × Nat) :
    Writer.wires l3Defs (F + 1) (ctxR (c.withVar "rec" (m : ℂ)) p) tpOutW =
      Writer.wires l3Defs (F + 1) (ctxR c p') tpOutW := by
  have hv' := bind_values c v hv "rec" m
  have ha' : 2 ≤ Symbolic.Env.update v "rec" m "W3a" := ha
  have htop0' : CWFN (Symbolic.Env.update v "rec" m) + HoareUnloop3RecordSource.fourthWidth (Symbolic.Env.update v "rec" m) ≤
      Symbolic.Env.update v "rec" m "cb" := htop0
  have hp1' : 1 < T.pr (Symbolic.Env.update v "rec" m "i") := hp1
  have hcap' : T.pr (Symbolic.Env.update v "rec" m "i") ≤
      2 ^ (Symbolic.Env.update v "rec" m "W3b" * Symbolic.Env.update v "rec" m "w3") := hcap
  have hF' : 2 * Symbolic.Env.update v "rec" m "W3a" + 2 * Symbolic.Env.update v "rec" m "W3b" + 30 ≤ F := hF
  obtain ⟨hw, ha1, ht1⟩ := rs_vals_facts F _ _ hv' ha' htop0' T hT hp1' hcap' hF' p
  obtain ⟨hw', ha2, ht2⟩ := rs_vals_facts F c v hv ha htop0 T hT hp1 hcap hF p'
  obtain ⟨-, bl, -, bd, br, ba, bp, b0r, b1r, b2r, bf, -, bs, brec⟩ :=
    rs_bands F _ (valsR (Symbolic.Env.update v "rec" m) p) hw ha1 ht1
  obtain ⟨-, bl', -, bd', br', ba', bp', b0r', b1r', b2r', bf', -, bs', brec'⟩ :=
    rs_bands F (ctxR c p') (valsR v p') hw' ha2 ht2
  obtain ⟨-, bhi⟩ := tp_bands F _ (valsR (Symbolic.Env.update v "rec" m) p) hw ha1 ht1
  obtain ⟨-, bhi'⟩ := tp_bands F (ctxR c p') (valsR v p') hw' ha2 ht2
  have e (v0 : String → Nat) (q : Nat × Nat) (s : String) (h1 : s ≠ "z") (h2 : s ≠ "dlog") :=
    valsR_ne v0 q s h1 h2
  have eb (s : String) (h : s ≠ "rec") : Symbolic.Env.update v "rec" m s = v s := by
    simp [Symbolic.Env.update, h]
  have eRW (v0 : String → Nat) (q : Nat × Nat) : RWn (valsR v0 q) = RWn v0 := by
    simp [RWn, valsR, Symbolic.Env.update]
  have eTW (v0 : String → Nat) (q : Nat × Nat) : topW (valsR v0 q) = topW v0 := by
    simp [topW, allW, relW, bandWidth, valsR, Symbolic.Env.update]
  have eFl (v0 : String → Nat) (q : Nat × Nat) : flag (valsR v0 q) = flag v0 := by
    simp [flag, valsR, Symbolic.Env.update]
  have eSl (v0 : String → Nat) (q : Nat × Nat) : slotA (valsR v0 q) = slotA v0 := by
    simp [slotA, valsR, Symbolic.Env.update]
  have eRWb : RWn (Symbolic.Env.update v "rec" m) = RWn v := by simp [RWn, Symbolic.Env.update]
  have eTWb : topW (Symbolic.Env.update v "rec" m) = topW v := by
    simp [topW, allW, relW, bandWidth, Symbolic.Env.update]
  have eFlb : flag (Symbolic.Env.update v "rec" m) = flag v := by simp [flag, Symbolic.Env.update]
  have eSlb : slotA (Symbolic.Env.update v "rec" m) = slotA v := by simp [slotA, Symbolic.Env.update]
  have eRec : recWires (withU2 (Symbolic.Env.update v "rec" m) 0) = recWires (withU2 v 0) := rfl
  simp only [tpOutW, Writer.wires, bl, bhi, bd, br, brec, ba, bp, b0r, b1r, b2r, bf, bs,
    bl', bhi', bd', br', brec', ba', bp', b0r', b1r', b2r', bf', bs', eRW, eTW, eFl, eSl,
    recWires0_vals, eRWb, eTWb, eFlb, eSlb, eRec,
    e _ p "cb" (by decide) (by decide), e _ p' "cb" (by decide) (by decide),
    e _ p "dim" (by decide) (by decide), e _ p' "dim" (by decide) (by decide),
    e _ p "dlogBase" (by decide) (by decide), e _ p' "dlogBase" (by decide) (by decide),
    e _ p "W3a" (by decide) (by decide), e _ p' "W3a" (by decide) (by decide),
    e _ p "w3" (by decide) (by decide), e _ p' "w3" (by decide) (by decide),
    e _ p "resBase" (by decide) (by decide), e _ p' "resBase" (by decide) (by decide),
    e _ p "addrBase" (by decide) (by decide), e _ p' "addrBase" (by decide) (by decide),
    e _ p "ppBase" (by decide) (by decide), e _ p' "ppBase" (by decide) (by decide),
    e _ p "helpBase" (by decide) (by decide), e _ p' "helpBase" (by decide) (by decide),
    e _ p "ell" (by decide) (by decide), e _ p' "ell" (by decide) (by decide),
    eb "cb" (by decide), eb "dim" (by decide), eb "dlogBase" (by decide), eb "W3a" (by decide),
    eb "w3" (by decide), eb "resBase" (by decide), eb "addrBase" (by decide),
    eb "ppBase" (by decide), eb "helpBase" (by decide), eb "ell" (by decide)]

omit hF in
/-- the row bound at any reading forgets the same wires -/
theorem u3Rest_rec (cc : Ctx) (hv : ∀ s, cc.lookupVar s = (v s : ℂ)) (hT : T.At cc) (m : Nat)
    (G : Nat) (hG : tpFuel F v = G + 1) (hGF : 2 * v "W3a" + 2 * v "W3b" + 30 ≤ G) :
    restWires (Symbolic.Env.update v "rec" m "dim") (Ket.wires l3Defs (tpFuel F (Symbolic.Env.update v "rec" m))
        (cc.withVar "rec" (m : ℂ)) tpOutKet) =
      restWires (v "dim") (Ket.wires l3Defs (tpFuel F v) cc tpOutKet) := by
  rw [show Symbolic.Env.update v "rec" m "dim" = v "dim" from rfl]
  have hv' := bind_values cc v hv "rec" m
  have hfu : tpFuel F (Symbolic.Env.update v "rec" m) = tpFuel F v := rfl
  have hmem (x : Nat) : x ∈ Ket.wires l3Defs (G + 1) (cc.withVar "rec" (m : ℂ)) tpOutKet ↔
      x ∈ Ket.wires l3Defs (G + 1) cc tpOutKet := by
    rw [tpOutKet, rd_fam_mem (G + 1) _ (Symbolic.Env.update v "rec" m) hv' _ tpOutW x
        (x ∈ Writer.wires l3Defs (G + 1) (ctxR cc (0, 0)) tpOutW) (fun p' _ ↦ by
          rw [tpOutW_wires_rec G v ha htop0 T hp1 hcap hGF cc hv hT m p' (0, 0)]),
      rd_fam_mem (G + 1) cc v hv _ tpOutW x
        (x ∈ Writer.wires l3Defs (G + 1) (ctxR cc (0, 0)) tpOutW) (fun p' _ ↦ by
          rw [tpOutW_wires_eq G v ha htop0 T hp1 hcap hGF cc cc hv hv hT hT p' (0, 0)])]
  rw [hfu, hG]
  unfold restWires
  apply List.filter_congr
  intro x _
  rw [decide_eq_decide, hmem x]

end wires

#verify_clean tpOutW_wires_rec
#verify_clean u3Rest_rec

end FormalRV.Audit.Gidney2025.OnePrimeFramed
