import FormalRV.Audit.Beverland2022.Semantic.Composition.Point

/-!
# Beverland et al. 2022: headline theorems, as statements

Each theorem is stated as the library states it, with `sorry` in place of the proof.
`FormalRVChallenge/Beverland2022.json` configures `lake comparator`, which checks them against
`FormalRVChallenge.Proofs.Beverland2022`.
-/

set_option warn.sorry false

namespace FormalRV.Headline.Beverland2022

section

open FormalRV.Audit.Beverland2022.Semantic FormalRV.Audit.Beverland2022 FormalRV.Audit
open scoped BigOperators Classical
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open GEWordContract (word)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open Matrix

/-- **At the assumed point the parsed program's source success is at least `0.9958`.** The assumed
point (`Resource/Inputs/Assumed/Assumed.inputs`) chooses `cm = 44`, `nA = 2048`, `ehL = 1024`, and
the cutoffs `A = 2^1031`, `r₀ = 2^1017` are those of `bound_at_assumed`. For a context meeting the
parsed `requires` at those values, the parsed program lowers to a channel whose state reads an
outcome recoverable by Ekerå's lattice step with probability at least `0.9958`. The premises are
the paper instance's: RSA-2048's factorisation `N = p·q` with its logarithm `d`
(`2(d + 2^1024 + 1) = p + q`, `d < 2^1024`) and the period guard. -/
theorem bv_source_success_at_assumed (F f : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (T tb : Nat → Nat)
    (hv : ∀ name, c.lookupVar name = (v name : ℂ))
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    (hreq : SProp'.holds bvDefs (F + 8) c bvTopArithmetic.requires)
    (hdim : v "dim" = v "ctrl" + 1 + v "recSlots")
    (hcm : v "cm" = 44) (hnA : v "nA" = 2048) (hehL : v "ehL" = 1024)
    {p q d : Nat} (hpp : p.Prime) (hqq : q.Prime) (hpq : p ≠ q) (hNpq : v "N" = p * q)
    (hD : 2 * (d + 2 ^ 1024 + 1) = p + q) (hsum : d < 2 ^ 1024)
    (hguard : ∀ t : Nat, t < 2 ^ (1024 + 1024) + d * (2 ^ 1024 - 1) →
      t = 0 ∨ v "g" ^ t % v "N" ≠ 1) :
    ∃ B : BaseCom (v "dim"),
      (elabAt bvGadgets aenv (f + 6 * (v "wExp" + v "wMul") + 60) env bvProgram).toBaseCom
        aenv (v "dim") venv 0 = some B ∧
      (9958 / 10000 : ℝ) ≤
        ∑ w ∈ Finset.range (2 ^ (1024 + 1024 + 1024)),
          if Recoverable 1024 1024 d (2 ^ 1031) (2 ^ 1017) (bitWord (Nat.testBit w) (1024 + 1024))
              (bitWord (fun j ↦ Nat.testBit w ((1024 + 1024) + j)) 1024)
          then (bandReadsProb (v "dim")
            ((List.range (1024 + 1024 + 1024)).map (fun j ↦ v "ctrl" + 1 + v "readBase" + j)) w
            (c_eval B (word (v "dim") 0 * (word (v "dim") 0)ᴴ))).re
          else 0 := sorry

end

end FormalRV.Headline.Beverland2022
