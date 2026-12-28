import FormalRV.Audit.Beverland2022.Semantic.Composition.Chain
import FormalRV.Audit.Beverland2022.Semantic.Composition.Lower

/-!
# Beverland 2022: the parsed program's source success

The parsed program `beverlandRecycled` lowers to the two coset preparations, the control flip and
the shared window loop (`bv_prog_lower`), each callee through its parsed row. The rows give the
callees' actions: the coset preparations' (`FullState.coset_rowAction`, under `CosetGeom`,
which the point's layout and arithmetic give, `bv_cosetGeom`), the window Hadamards'
(`FullState.had_rowAction`) and each window's multiplication's marginal action
(`Runway.rm_rowAction`, its `requires` from `Runway.rm_req`, as Zhou2025's `zh_top_semantic`
derives them). With these the family equation holds (`bv_chain`), and the channel the parsed
program lowers to reads an outcome recoverable by Ekerå's lattice step with probability at least
`1 − (√ehTail + √(2K/2^cm))²` (`bv_source_success`).

What is left is the point: its values (`v`), layout and arithmetic as the `requires` of
`beverlandRecycled` state them, its tables (the residue tables `T`, the phase tables `Tbar`), and
the factoring facts the requires do not carry (the factorisation `N = p·q`, the logarithm `d`, the
period guard). These are hypotheses; `bound_at_assumed` is the number at the assumed point.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Beverland2022.Semantic

open FormalRV.Audit.GidneyEkera2021 FormalRV.Audit.Shared FormalRV.Audit.SharedGadgets
open scoped BigOperators Classical
open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParam.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail (bitWord)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Shared.WordContract (word setRegN PairAction MargAction)
open FormalRV.Audit.SharedGadgets.WordContract (Binds bindCtx)
open FormalRV.Audit.SharedGadgets.FullState (prepZeroN cosetBinds hadBinds CosetGeom)
open FormalRV.Audit.Shared.FullState (hadS)
open FormalRV.Audit.Shared.Semiclassical (qpeW qpeLoop)
open FormalRV.Shor.EkeraHastad.Recover (Recoverable ehTail)
open Matrix

/-- **`CosetGeom` of Beverland's two preparations**, from the point's layout and arithmetic: the
coset register of `bits + cm` wires at `reg`, the accumulator at `outBase`, the work band at
`addBase`. -/
theorem bv_cosetGeom {dim bits cm N Ninv k reg acc add : Nat} (hb : 0 < bits) (hcm0 : 0 < cm)
    (hk : k < N) (hodd : N % 2 = 1) (hinv : N * Ninv % 2 ^ (bits + cm) = 1)
    (hNi : Ninv < 2 ^ (bits + cm)) (hN : N < 2 ^ bits) (hra : reg + (bits + cm) ≤ acc)
    (hacc : acc + (bits + cm) ≤ add) (hfit : add + (bits + cm) + 1 ≤ dim) :
    CosetGeom dim (bits + cm) cm N Ninv k reg acc add :=
  ⟨⟨by omega, hacc, hfit⟩, hcm0, by omega, hk, hodd, hinv, hNi,
    lt_of_lt_of_le hN (Nat.pow_le_pow_right (by norm_num) (by omega)), hra⟩

/-- **The parsed program's source success.** For the point `v` (the program's values as its
environment reads them) with the layout, arithmetic and tables of `beverlandRecycled`'s `requires`
and the factoring facts, the parsed program lowers to a channel `B` whose state, from all wires
clear, reads an outcome recoverable by Ekerå's lattice step with probability at least
`1 − (√ehTail + √(2K/2^cm))²`, `K = 2·numMults·(numWinMul + 2)`. -/
theorem bv_source_success (F f : Nat) (env venv : VarEnv) (aenv : ArrEnv) (c : Ctx)
    (v : String → Nat) (T tb : Nat → Nat)
    (hargs : ∀ name, name ≠ "dim" → (GExpr.var name).eval env aenv = v name)
    (hTT : ∀ row, arrAt aenv "T" row = T row)
    (hTB : aenv.find? (fun p ↦ p.1 == "Tbar") = some ("Tbar", tb))
    (hT : ∀ row, c.lookupArr "T" row = (T row : ℂ))
    (hB : ∀ row, c.lookupArr "Tbar" row = (tb row : ℂ))
    -- the point's layout and arithmetic, as `beverlandRecycled`'s `requires` state them
    (hwE : v "wExp" = 5) (hW : v "W" = v "bits") (hb : 0 < v "bits") (hcm0 : 0 < v "cm")
    (hcmb : v "cm" < v "bits") (hwM : 0 < v "wMul") (hnW : 0 < v "numWinMul")
    (hnWc : v "numWinMul" =
      (Runway.vwWidthN 1 (v "bits") (v "bits" + v "cm") + v "wMul" - 1) / v "wMul")
    (hpw : v "pBase" + (v "bits" + v "cm" + 1) ≤ v "wBase")
    (hwo : v "wBase" + (v "bits" + v "cm" + 1) ≤ v "outBase")
    (hoa : v "outBase" + v "bits" + v "cm" ≤ v "addBase")
    (haz : v "addBase" + v "bits" + v "cm" + 1 ≤ v "addrZone")
    (hzx : v "addrZone" + FormalRV.Audit.SharedGadgets.FullState.lwS 5 (v "wMul") ≤ v "expWire")
    (hxc : v "expWire" + 5 ≤ v "ctrl")
    (hX : 2 * v "numWinMul" * FullState.laM (5 + v "wMul") (v "W") = v "windowRecords")
    (hrb : v "readBase" = v "numMults" * v "windowRecords")
    (hcov : ∀ k < v "numMults", k * 5 < v "nA" + v "ehL")
    (hN1 : 1 < v "N") (hN : v "N" < 2 ^ v "bits") (hodd : v "N" % 2 = 1)
    (hinv : v "N" * v "Ninv" % 2 ^ (v "bits" + v "cm") = 1)
    (hNi : v "Ninv" < 2 ^ (v "bits" + v "cm"))
    (hcover : Runway.vwWidthN 1 (v "bits") (v "bits" + v "cm") ≤ v "numWinMul" * v "wMul")
    (hTW : ∀ k < v "numMults", ∀ p, p < 2 → ∀ j, j < v "numWinMul" →
      ∀ a, a < 2 ^ (v "wExp" + v "wMul") →
        T (((2 * k + p) * v "numWinMul" + j) * v "tSize" + a) < 2 ^ v "W")
    (hTab : ∀ k < v "numMults", ∀ p, p < 2 → ∀ j, j < v "numWinMul" →
      FormalRV.Audit.SharedGadgets.FullState.UNLTable (v "W") ((v "wExp" + v "wMul") / 2)
        (v "wExp" + v "wMul" - (v "wExp" + v "wMul") / 2)
        (((2 * k + p) * v "numWinMul" + j) * v "tSize") T tb)
    -- the exponent split, the cutoffs and the factoring facts
    {g gInv p q d ℓ m A r₀ : Nat} (hℓv : v "ehL" = ℓ) (hmv : v "nA" = ℓ + m)
    (hfit : v "ctrl" + 1 + v "readBase" + (ℓ + m + ℓ) ≤ v "dim")
    (hexp : (ℓ + m) + ℓ ≤ v "numMults" * 5)
    (hpp : p.Prime) (hqq : q.Prime) (hpq : p ≠ q) (hNpq : v "N" = p * q)
    (hD : 2 * (d + 2 ^ m + 1) = p + q)
    (hg : g.Coprime (v "N")) (hInv : g * gInv % v "N" = 1 % v "N")
    (hcap : v "N" ≤ 2 ^ (1 * v "bits"))
    (hTab2 : ∀ k < v "numMults", ∀ pass < 2, ∀ j < v "numWinMul", ∀ a < 2 ^ (5 + v "wMul"),
      T (((2 * k + pass) * v "numWinMul" + j) * v "tSize" + a) =
        Runway.tableRwN 1 (v "N") g gInv 5 (v "wMul") (v "bits") (v "bits" + v "cm") (ℓ + m)
          ((ℓ + m) + ℓ) k pass j a)
    (hℓ : 0 < ℓ) (hsum : d < 2 ^ m)
    (hguard : ∀ t : Nat, t < 2 ^ (ℓ + m) + d * (2 ^ ℓ - 1) → t = 0 ∨ g ^ t % v "N" ≠ 1)
    (hℓm : 5 ≤ ℓ + m) (hA : 0 < A) (hr0 : 0 < r₀) (hr : r₀ ≤ 2 ^ m) :
    ∃ B : BaseCom (v "dim"),
      (elabAt bvGadgets aenv (f + 6 * (v "wExp" + v "wMul") + 60) env bvProgram).toBaseCom
        aenv (v "dim") venv 0 = some B ∧
      Runway.rwComplBound (ehTail ℓ m A r₀) (2 * v "numMults" * (1 * v "numWinMul" + 1 + 1))
          (v "cm") ≤
        ∑ w ∈ Finset.range (2 ^ (ℓ + m + ℓ)),
          if Recoverable ℓ m d A r₀ (bitWord (Nat.testBit w) (ℓ + m))
              (bitWord (fun j ↦ Nat.testBit w ((ℓ + m) + j)) ℓ)
          then (bandReadsProb (v "dim")
            ((List.range (ℓ + m + ℓ)).map (fun j ↦ v "ctrl" + 1 + v "readBase" + j)) w
            (c_eval B (word (v "dim") 0 * (word (v "dim") 0)ᴴ))).re
          else 0 := by
  -- the callees' contexts
  let c1 := bindCtx c (cosetBinds (v "dim") (v "bits" + v "cm") (v "cm") (v "N") (v "Ninv") 1
    (v "pBase") (v "outBase") (v "addBase"))
  have hc1 : Binds c1 (cosetBinds (v "dim") (v "bits" + v "cm") (v "cm") (v "N") (v "Ninv") 1
      (v "pBase") (v "outBase") (v "addBase")) := by
    simp [c1, Binds, bindCtx, Ctx.lookupVar]
  let c2 := bindCtx c (cosetBinds (v "dim") (v "bits" + v "cm") (v "cm") (v "N") (v "Ninv") 0
    (v "wBase") (v "outBase") (v "addBase"))
  have hc2 : Binds c2 (cosetBinds (v "dim") (v "bits" + v "cm") (v "cm") (v "N") (v "Ninv") 0
      (v "wBase") (v "outBase") (v "addBase")) := by
    simp [c2, Binds, bindCtx, Ctx.lookupVar]
  let cH := fun k ↦ bindCtx c (hadBinds (v "dim") (v "expWire") (qpeW 5 (v "nA" + v "ehL") k))
  have hcH : ∀ k, Binds (cH k) (hadBinds (v "dim") (v "expWire")
      (qpeW 5 (v "nA" + v "ehL") k)) := fun k ↦ by
    simp [cH, Binds, bindCtx, Ctx.lookupVar]
  let cM := fun k ↦ bindCtx c (Runway.rmBinds (v "dim") (v "wExp") (v "wMul") (v "W")
    (v "bits") (v "bits") (v "bits" + v "cm") (v "pBase") (v "wBase") (v "outBase")
    (v "addrZone") (v "expWire") 0 k (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl")
    (v "ctrl" + 1 + k * v "windowRecords"))
  have hcM : ∀ k, Binds (cM k) (Runway.rmBinds (v "dim") (v "wExp") (v "wMul") (v "W")
      (v "bits") (v "bits") (v "bits" + v "cm") (v "pBase") (v "wBase") (v "outBase")
      (v "addrZone") (v "expWire") 0 k (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl")
      (v "ctrl" + 1 + k * v "windowRecords")) := fun k ↦ by
    simp [cM, Binds, bindCtx, Ctx.lookupVar]
  -- the program, lowered
  obtain ⟨C1, C2, Mf, hb1, hb2, hHf, hMf, hlow⟩ := bv_prog_lower (v "dim") F f aenv env venv v
    hargs T tb hTT hTB c1 c2 hc1 hc2 cH cM hcH hcM (fun _ j ↦ hT j) (fun _ j ↦ hB j)
  refine ⟨_, hlow, ?_⟩
  -- the preparations' actions
  have hb1' : FormalRV.QParamSpec.Hoare.Block bvCoset bvDefs
      ((f + 6 * (v "wExp" + v "wMul") + 38) + 5) c1 (v "dim") C1 := by
    rw [show (f + 6 * (v "wExp" + v "wMul") + 38) + 5 = f + 6 * (v "wExp" + v "wMul") + 43 by
      omega]
    exact hb1
  have hb2' : FormalRV.QParamSpec.Hoare.Block bvCoset bvDefs
      ((f + 6 * (v "wExp" + v "wMul") + 37) + 5) c2 (v "dim") C2 := by
    rw [show (f + 6 * (v "wExp" + v "wMul") + 37) + 5 = f + 6 * (v "wExp" + v "wMul") + 42 by
      omega]
    exact hb2
  have p1 := FullState.coset_rowAction (f + 6 * (v "wExp" + v "wMul") + 38) (v "dim")
    (v "bits" + v "cm") (v "cm") (v "N") (v "Ninv") 1 (v "pBase") (v "outBase") (v "addBase") c1
    hc1 (bv_cosetGeom hb hcm0 hN1 hodd hinv hNi hN (by omega) (by omega) (by omega)) C1
    (by simpa only [beverland_coset_contract, beverland_arithmetic_definitions] using! hb1')
  have p2 := FullState.coset_rowAction (f + 6 * (v "wExp" + v "wMul") + 37) (v "dim")
    (v "bits" + v "cm") (v "cm") (v "N") (v "Ninv") 0 (v "wBase") (v "outBase") (v "addBase") c2
    hc2 (bv_cosetGeom hb hcm0 (by omega) hodd hinv hNi hN (by omega) (by omega) (by omega)) C2
    (by simpa only [beverland_coset_contract, beverland_arithmetic_definitions] using! hb2')
  -- the Hadamards' actions
  have hH : ∀ k < v "numMults", PairAction (FormalRV.QParam.Ex1.hBandCom (v "dim") (v "expWire")
      (qpeW 5 (v "nA" + v "ehL") k))
      (fun z ↦ setRegN z (v "expWire") (qpeW 5 (v "nA" + v "ehL") k) 0)
      (fun z ↦ hadS (qpeW 5 (v "nA" + v "ehL") k) •
        ∑ a ∈ Finset.range (2 ^ qpeW 5 (v "nA" + v "ehL") k),
          word (v "dim") (setRegN z (v "expWire") (qpeW 5 (v "nA" + v "ehL") k) a)) := by
    intro k hk
    have hc := hcov k hk
    have hpos : 0 < qpeW 5 (v "nA" + v "ehL") k := by
      unfold qpeW; split_ifs <;> omega
    have hle := FormalRV.Audit.Shared.Semiclassical.qpeW_le 5 (v "nA" + v "ehL") k
    exact FullState.had_rowAction F (v "dim") (v "expWire") (qpeW 5 (v "nA" + v "ehL") k)
      (cH k) (hcH k) hpos (by omega) _ (hHf k)
  -- the multiplications' marginal actions
  have hP := bv_one_piece hb
  have hM : ∀ k < v "numMults", MargAction (Mf k)
      (Runway.mrPreN 1 (v "bits" + v "cm") (v "pBase") (v "wBase") (v "outBase") (v "addrZone")
        (FullState.lwS 5 (v "wMul")) (v "ctrl") (v "ctrl" + 1 + k * v "windowRecords")
        (v "windowRecords"))
      (restWires (v "dim") (WordContract.gapWires (v "dim") (v "ctrl" + 1 + k * v "windowRecords")
        (v "ctrl" + 1 + k * v "windowRecords" + v "windowRecords")))
      (FormalRV.Audit.SharedGadgets.Driver.mulOut T 1 (v "bits") (v "bits" + v "cm") (v "pBase")
        (v "wBase") (v "outBase") (v "addrZone") (FullState.lwS 5 (v "wMul")) (v "ctrl")
        (v "expWire") k (v "numWinMul") (v "tSize") 5 (v "wMul")
        (v "ctrl" + 1 + k * v "windowRecords") (v "windowRecords")) := by
    intro k hk
    have hkX : (k + 1) * v "windowRecords" ≤ v "numMults" * v "windowRecords" :=
      Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at hkX
    have GM : Runway.RMGeom (v "dim") (v "W") (v "bits") (v "bits") (v "bits" + v "cm")
        (v "pBase") (v "wBase") (v "outBase") (v "addrZone") (v "expWire") 0 (v "numWinMul")
        (v "wExp") (v "wMul") (v "ctrl") (v "ctrl" + 1 + k * v "windowRecords") := by
      refine ⟨hnW, hwM, by omega, by rw [hP]; exact hnWc, by rw [hP]; omega, by rw [hP]; omega,
        by rw [hP]; omega, by rw [hwE]; exact hzx, by rw [hwE]; omega, by omega, by omega,
        by rw [hwE, hX]; omega, hb, hb, by omega, by omega, by rw [hW]; exact hb,
        by rw [hW, hP]; omega⟩
    have h := Runway.rm_rowAction F (v "dim") (v "wExp") (v "wMul") (v "W") (v "bits") (v "bits")
      (v "bits" + v "cm") (v "pBase") (v "wBase") (v "outBase") (v "addrZone") (v "expWire") 0 k
      (v "numWin") (v "numWinMul") (v "tSize") (v "ctrl") (v "ctrl" + 1 + k * v "windowRecords") T
      (cM k) (hcM k) (fun j ↦ hT j) GM
      (fun g' ↦ Runway.rm_req (F + 3 * ((v "bits" + v "bits" - 1) / v "bits" - 1) + 6) _
        ((hcM k).amp g') (fun j ↦ hT j) (fun j ↦ hB j) GM (hTW k hk) (hTab k hk)) (Mf k) (hMf k)
    rw [hwE] at h
    rw [hX, hP] at h
    have hg : (fun z ↦ setRegN (Runway.rmQN T 1 (v "bits") (v "bits" + v "cm") (v "pBase")
        (v "wBase") (v "outBase") (v "addrZone") (FullState.lwS 5 (v "wMul")) (v "ctrl")
        (v "expWire" + 0 * 5) k (v "numWinMul") (v "tSize") 5 (v "wMul") z)
        (v "ctrl" + 1 + k * v "windowRecords")
        (v "ctrl" + 1 + k * v "windowRecords" + v "windowRecords" -
          (v "ctrl" + 1 + k * v "windowRecords")) 0) =
        FormalRV.Audit.SharedGadgets.Driver.mulOut T 1 (v "bits") (v "bits" + v "cm") (v "pBase")
          (v "wBase") (v "outBase") (v "addrZone") (FullState.lwS 5 (v "wMul")) (v "ctrl")
          (v "expWire") k (v "numWinMul") (v "tSize") 5 (v "wMul")
          (v "ctrl" + 1 + k * v "windowRecords") (v "windowRecords") := by
      funext z
      unfold FormalRV.Audit.SharedGadgets.Driver.mulOut
      rw [Nat.zero_mul, Nat.add_zero, Nat.add_sub_cancel_left]
    rw [hg] at h
    exact h
  -- the chain and the bound
  unfold bvProgCom
  rw [c_eval_useq, c_eval_useq, c_eval_useq]
  rw [hmv, hℓv] at hH ⊢
  rw [hmv, hℓv] at hcov
  exact bv_source_success_of_actions T (pb := v "pBase") (wb := v "wBase") (ob := v "outBase")
    (add := v "addBase") (az := v "addrZone") (xw := v "expWire") (wE := 5) (ctrl := v "ctrl")
    (R0 := v "ctrl" + 1 + v "readBase") (nZ := FullState.lwS 5 (v "wMul"))
    (X := v "windowRecords") (wM := v "wMul") (nW := v "numWinMul") (tSize := v "tSize")
    (nM := v "numMults") c hb hN hpw hwo hoa haz hzx hxc (by omega) (by omega) hcov hcm0 hcmb
    hN1 hpp hqq hpq hNpq hodd hD hg hInv hcap hcover hTab2 hℓ hexp hsum hguard hℓm hA hr0 hr C1 C2
    Mf p1 p2 hH hM

#verify_clean bv_cosetGeom
#verify_clean bv_source_success

end FormalRV.Audit.Beverland2022.Semantic
