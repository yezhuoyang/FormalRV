import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Stages.OnePrimeStage5b

/-!
# The reverse third loop as a keyed stage

This module makes the reverse third loop a keyed stage of the branch invariant (`u3_stage`), from its parsed
row bound at every reading of the forward records.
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
open HoareUnloop3Coherent (draftTop tpOutKet tpOutW tpIn tpOut tpInIn tpOutIn S0R ctxR valsR sgnS tpFuel rs_vals_facts rs_bands recWires recWires0_vals rd_fam_mem CWFN l3Defs)
open HoareUnloop3RoundsCells (withU2)
open HoareLoop3Coherent (keyL BrInv)
open HoareLoop4LawNumeric (bind_values)
open HoareDlogTables (Tables)

/-- the reverse third loop as a keyed stage of the branch invariant, from its parsed row -/
theorem u3_stage (F : Nat) (cc : Ctx) (w : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
    (hv : ∀ s, cc.lookupVar s = (w s : ℂ))
    (ht : ∀ n, cc.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hb : ∀ n, cc.lookupArr "Tbar" n = (tb n : ℂ)) (TB : Tables) (hT : TB.At cc)
    (hr : ∀ (m : Nat) α, SProp'.holds l3Defs (tpFuel F (Symbolic.Env.update w "rec" m))
      (ampC (cc.withVar "rec" (m : ℂ)) α) draftTop.requires)
    (hWn : (recWires (withU2 w 0)).Nodup) (hcb : w "cb" ≤ w "dim")
    (hWd : ∀ x ∈ recWires (withU2 w 0), x < w "dim")
    (hdW : ∀ c, c < w "W3a" * w "w3" → w "dlogBase" + 1 + 3 * c ∉ recWires (withU2 w 0))
    (hdd : w "dlogBase" + 1 + 3 * (w "W3a" * w "w3") ≤ w "dim")
    (hWR : ∀ x ∈ restWires (w "dim") (Ket.wires l3Defs (tpFuel F w) cc tpOutKet),
      ∀ q ∈ recWires (withU2 w 0), q ≠ x)
    (B : List Nat) (hB : ∀ x ∈ B, x < w "dim")
    (hWB : ∀ x ∈ B, ∀ q ∈ recWires (withU2 w 0), q ≠ x) (hBs : ∀ x ∈ B, SpectU3 w x)
    {κ : Type} (T : Finset κ) (amp : Nat → κ → ℂ) (lb : Nat → κ → Nat → Bool)
    (rho : DensityMat (w "dim")) (I : BrInv (recWires (withU2 w 0)) B T amp lb rho)
    (hlab : ∀ m < 2 ^ (recWires (withU2 w 0)).length, ∀ x ∈ T,
      (canon3 w (lb m x)).2 ∈ Finset.range (2 ^ (w "W3a" * w "w3")) ∧
      ∀ q, q < w "dim" → tpIn TB (Symbolic.Env.update w "rec" m) (bitWord (lb m x) (w "dim"))
        (canon3 w (lb m x)).2 q = lb m x q) :
    BrInv (recWires (withU2 w 0))
      (restWires (w "dim") (Ket.wires l3Defs (tpFuel F w) cc tpOutKet) ++ B) T
      (fun m x ↦ amp m x * sgnS TB (Symbolic.Env.update w "rec" m) (canon3 w (lb m x)).2)
      (fun m x ↦ tpOut TB (Symbolic.Env.update w "rec" m) (bitWord (lb m x) (w "dim"))
        (canon3 w (lb m x)).2)
      (c_eval (HoareUnloop3TopLowering.command w aenv tb) rho) := by
  set W := recWires (withU2 w 0) with hWdef
  have hv0 := bind_values cc w hv "rec" 0
  have hva (α : ℕ → ℂ) : ∀ s, (ampC (cc.withVar "rec" ((0 : Nat) : ℂ)) α).lookupVar s =
      (Symbolic.Env.update w "rec" 0 s : ℂ) := fun s ↦ hv0 s
  have ht0 : ∀ n, (cc.withVar "rec" ((0 : Nat) : ℂ)).lookupArr "Tanf" n =
      (arrAt aenv "Tanf" n : ℂ) := fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! ht n
  have hb0 : ∀ n, (cc.withVar "rec" ((0 : Nat) : ℂ)).lookupArr "Tbar" n = (tb n : ℂ) :=
    fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! hb n
  have N := HoareUnloop3Coherent.top_num (F + 2 * w "W3a" + 2 * w "W3b" + 31) _
    (Symbolic.Env.update w "rec" 0) (arrAt aenv "Tanf") tb (hva 0) (fun n ↦ ht0 n) (fun n ↦ hb0 n)
    TB hT (hr 0 0)
  obtain ⟨a1, a2, a3, -⟩ := HoareUnloop3Coherent.top_all _ _ tb N
  have ha : 2 ≤ w "W3a" := a3
  have htop0' : CWFN (Symbolic.Env.update w "rec" 0) + HoareUnloop3RecordSource.fourthWidth (Symbolic.Env.update w "rec" 0) ≤
      Symbolic.Env.update w "rec" 0 "cb" := by have := N.rs.top; omega
  have htop0 : CWFN w + HoareUnloop3RecordSource.fourthWidth w ≤ w "cb" := htop0'
  have hp1' : 1 < TB.pr (Symbolic.Env.update w "rec" 0 "i") := by have := N.rs.p_two; omega
  have hp1 : 1 < TB.pr (w "i") := hp1'
  have hcap' : TB.pr (Symbolic.Env.update w "rec" 0 "i") ≤
      2 ^ (Symbolic.Env.update w "rec" 0 "W3b" * Symbolic.Env.update w "rec" 0 "w3") :=
    le_trans N.rs.p_le (Nat.pow_le_pow_right (by norm_num) N.rs.ell_le)
  have hcap : TB.pr (w "i") ≤ 2 ^ (w "W3b" * w "w3") := hcap'
  set G := tpFuel F w - 1 with hGdef
  have hG : tpFuel F w = G + 1 := by
    rw [hGdef]
    unfold tpFuel HoareUnloop3Coherent.rsFuel HoareUnloop3Coherent.roundFuel
      FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel
    omega
  have hGF : 2 * w "W3a" + 2 * w "W3b" + 30 ≤ G := by
    rw [hGdef]
    unfold tpFuel HoareUnloop3Coherent.rsFuel HoareUnloop3Coherent.roundFuel
      FormalRV.Audit.Gidney2025.HoareUnloop3StepCells.rowFuel
    omega
  have hWm (m : Nat) : recWires (withU2 (Symbolic.Env.update w "rec" m) 0) = W := rfl
  have hWn' (m : Nat) : (recWires (withU2 (Symbolic.Env.update w "rec" m) 0)).Nodup := hWn
  -- the member labels, read through the record writer
  have hIn (m z x q : Nat) : tpIn TB (Symbolic.Env.update w "rec" m) z x q =
      if q ∈ W then m.testBit (W.idxOf q) else tpInIn TB (Symbolic.Env.update w "rec" m) z x q := by
    show writeBits (recWires (withU2 (Symbolic.Env.update w "rec" m) 0)) m
      (tpInIn TB (Symbolic.Env.update w "rec" m) z x) q = _
    rw [writeBits_list _ (hWn' m), hWm]
  have hOut (m z x q : Nat) : tpOut TB (Symbolic.Env.update w "rec" m) z x q =
      if q ∈ W then m.testBit (W.idxOf q) else tpOutIn TB (Symbolic.Env.update w "rec" m) z x q := by
    show writeBits (recWires (withU2 (Symbolic.Env.update w "rec" m) 0)) m
      (tpOutIn TB (Symbolic.Env.update w "rec" m) z x) q = _
    rw [writeBits_list _ (hWn' m), hWm]
  have hsp (q : Nat) (hq : ¬ (¬ SpectU3 w q ∧ q ∉ W)) (hqW : q ∉ W) : SpectU3 w q := by
    by_contra hn; exact hq ⟨hn, hqW⟩
  exact stage_local_keyed W B _ hWd hB (fun x hx ↦ restWires_lt _ _ x hx) hWB hWR
    (fun q ↦ ¬ SpectU3 w q ∧ q ∉ W) (fun x hx h ↦ h.1 (hBs x hx)) (fun x hx h ↦ h.2 hx)
    (Finset.range (2 ^ (w "W3a" * w "w3"))) (fun f ↦ (canon3 w f).2)
    (fun f f' h ↦ by
      show bitWord _ _ = bitWord _ _
      exact FormalRV.QParamSpec.Hoare.bitWord_congr _ _ _ (fun c hc ↦
        h _ (by omega) ⟨fun hs ↦ hs.2.2.2.2.2.2.2.2.2.2 ⟨by omega, by omega, by omega⟩,
          hdW c hc⟩))
    (fun m z x ↦ tpIn TB (Symbolic.Env.update w "rec" m) z x)
    (fun m z x ↦ tpOut TB (Symbolic.Env.update w "rec" m) z x)
    (fun m z x q hq hqW ↦ by
      show tpIn _ _ z x q = _
      rw [hIn, ite_eq_right hqW]
      exact tpInIn_spect TB (Symbolic.Env.update w "rec" m) z x q (hsp q hq hqW))
    (fun m z z' x q hq ↦ by
      show tpIn _ _ z x q = tpIn _ _ z' x q
      rw [hIn, hIn, ite_eq_right hq.2, ite_eq_right hq.2]
      exact tpInIn_reg TB (Symbolic.Env.update w "rec" m) z z' x q hq.1)
    (fun m hm z x ↦ keyL_of_bits W hWn _ m hm (fun q hq ↦ by
      show tpIn _ _ z x q = _
      rw [hIn, ite_eq_left hq]))
    (fun m z x q hq hqW ↦ by
      show tpOut _ _ z x q = _
      rw [hOut, ite_eq_right hqW]
      exact tpOutIn_spect TB (Symbolic.Env.update w "rec" m) z x q (hsp q hq hqW))
    (fun m z z' x q hq ↦ by
      show tpOut _ _ z x q = tpOut _ _ z' x q
      rw [hOut, hOut, ite_eq_right hq.2, ite_eq_right hq.2]
      exact tpOutIn_reg TB (Symbolic.Env.update w "rec" m) hcb z z' x q hq.1)
    (fun m hm z x ↦ keyL_of_bits W hWn _ m hm (fun q hq ↦ by
      show tpOut _ _ z x q = _
      rw [hOut, ite_eq_left hq]))
    (fun m d ↦ sgnS TB (Symbolic.Env.update w "rec" m) d) (HoareUnloop3TopLowering.command w aenv tb)
    (fun m _ z hz x hx z' hz' x' hx' ↦ by
      have hp := u3_pair F (cc.withVar "rec" (m : ℂ)) (Symbolic.Env.update w "rec" m) aenv tb
        (bind_values cc w hv "rec" m) (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! ht n)
        (fun n ↦ by simpa [Ctx.withVar, Ctx.lookupArr] using! hb n) TB hT (hr m) (z, x) (z', x')
        (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hz, hx⟩)
        (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hz', hx'⟩)
      rw [u3Rest_rec F w ha htop0 TB hp1 hcap cc hv hT m G hG hGF] at hp
      exact hp)
    T amp lb rho I hlab

#verify_clean u3_stage

end FormalRV.Audit.Gidney2025.OnePrimeFramed
