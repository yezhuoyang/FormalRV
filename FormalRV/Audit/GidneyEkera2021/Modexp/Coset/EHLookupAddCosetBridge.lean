/-
  FormalRV.Audit.GidneyEkera2021 — EHLookupAddCosetBridge: the EH branch constant on the ACTUAL
  paper-faithful lookup-add/coset SYNTACTIC circuit.

  GE2021 (1905.09749, l.555-557, l.667-670, l.1007-1020): the accumulation register is coset-encoded and
  every multiplication is a windowed sequence of LOOKUP ADDITIONS whose table entries are classically
  canonicalized into `[0, N)`.  The repo's syntactic realization of exactly that is
  `cosetModMulCircuitOf cuccaroAdder w bits N a numWin` (ReducedLookupCosetGate): a `List.range numWin`
  fold of `copyWindow ; lookupAddAtOf (tableValue a N w j) ; copyWindow` steps, with the REAL table family
  `tableValue a N w j v = (a·(2^w)^j·v) % N` — every offset `< N`.

  ★ THIS FILE (Deliverable A): instantiates the PROVEN syntactic off-bad theorem
  `reducedLookupWindowedMul_embedAgreeOff_local` at the EH BRANCH CONSTANT
  `a := ehModexpGroupTarget g y_inv N e₁ e₂ = (g^e₁·y_inv^e₂) % N` and MULTIPLICAND/CONTROL branch
  `y := 1`.  ⚠ OBJECT PRECISION: in `cosetInput w bits numWin N cm 0 1` the accumulator is a FRESH
  `coset(0)` register and `1` is the active MULTIPLIER branch value (the lookup-address register) — this
  is the OUT-OF-PLACE `acc += a·y` multiplier leg, NOT the paper's in-place accumulation register
  initialized to one (l.1007-1009; the in-place register is realized by the two-pass
  `gidneyInPlaceWithSwap`, of which this out-of-place leg is pass 1).  The conclusion mentions the actual
  `uc_eval (Gate.toUCom … (cosetModMulCircuitOf …))` object; the accumulator branch (`branchOfE`/`xCtrl`)
  agrees OFF an explicit bad set `B` with the ideal `cosetState (2^bits) N cm (ehModexpGroupTarget …)`,
  with Born mass ≤ numWin/2^cm on BOTH sides.  No selected representative, no `IsCosetRep`-as-state-equality,
  no basis-vector = cosetState shortcut; the σ here is the identity (the agreement is literal amplitude
  equality off `B`).

  HONEST SCOPE / the PRECISE remaining gap toward Deliverable B (two-register lift): this theorem is
  PER-BRANCH — the branch constant `(g^e₁·y_inv^e₂) % N` is a CLASSICAL parameter of the gate (the table
  family is branch-dependent).  The paper's oracle takes the exponent windows as QUANTUM ADDRESS qubits
  (l.1015: "the phased exponent qubits are used as address qubits during a windowed modular
  multiplication").  The missing syntactic object is the CONTROLLED lookup-add multiplier — a gate whose
  lookup stage is addressed by exponent qubits, with an `applyNat`/`uc_eval` theorem on basis exponents
  `|e⟩ ⊗ cosetInput ↦ |e⟩ ⊗ (branch-e output)`.  Given that gate, THIS theorem (per basis branch) plus
  linearity yields the two-register pre-QFT off-bad state, and `control_qft_summed_good_transfer`
  (EHSelectedRepOffBad) finishes the marginal transfer.  Hand-assembling the two-register superposition
  from per-branch gates WITHOUT that controlled gate would be a shadow state, not a circuit weld — refused.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.Shor.GidneyInPlace.ReducedLookup.Spec.ReducedLookupCosetShift
import FormalRV.Audit.GidneyEkera2021.Oracle.OracleWeld.EkeraHastadFaithfulOracleWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHLookupAddCosetBridge

open FormalRV.BQAlgo (Gate.toUCom cuccaroAdder)
open FormalRV.Shor.GidneyInPlace.ReducedLookupCosetGate (cosetModMulCircuitOf cosetDim)
open FormalRV.Shor.GidneyInPlace.ReducedLookupEgate (e_gate xCtrl cosetInput)
open FormalRV.Shor.GidneyInPlace.ReducedLookupCosetShift
  (reducedLookupWindowedMul_embedAgreeOff_local)
open FormalRV.Shor.GidneyInPlace.ApproxOp (cosetState)
open FormalRV.Shor.GidneyInPlace.BranchFactor (branchOfE)
open FormalRV.Shor.GidneyInPlace.CosetMul (runningSum)
open FormalRV.Shor.GidneyInPlace.CosetTableSum (cosetWindowConst cosetWindowConst_lt)
open FormalRV.Shor.GidneyInPlace.CosetFoldWindowed (runningSum_lt)
open FormalRV.Shor.CosetBornWeight (bornWeightOn)
open FormalRV.Audit.GidneyEkera2021.EkeraHastadFaithfulOracleWeld (ehModexpGroupTarget)

/-- The EH branch constant is a canonical residue: `ehModexpGroupTarget g y_inv N e₁ e₂ < N`. -/
theorem ehModexpGroupTarget_lt (g y_inv N e1 e2 : Nat) (hN : 0 < N) :
    ehModexpGroupTarget g y_inv N e1 e2 < N := by
  unfold ehModexpGroupTarget
  exact Nat.mod_lt _ hN

/-- **★★ Deliverable A — the EH branch on the ACTUAL lookup-add/coset syntactic circuit.**
    For a fixed EH exponent branch `(e₁, e₂)`, the REAL windowed lookup-add multiplication circuit
    `cosetModMulCircuitOf cuccaroAdder w bits N a numWin` at the branch constant
    `a := ehModexpGroupTarget g y_inv N e₁ e₂` (mod-N-canonicalized table family
    `tableValue a N w j v = (a·(2^w)^j·v) % N`, every offset `< N` — paper l.667-670), applied via
    `uc_eval (Gate.toUCom …)` to the coset input with FRESH accumulator `coset(0)` and MULTIPLIER/CONTROL
    branch value `1` (the out-of-place `acc += a·y` leg — NOT the paper's in-place accumulator-one
    register, which is the two-pass `gidneyInPlaceWithSwap` composition),
    produces an accumulator branch that agrees OFF the explicit bad set `B` with the ideal
    `cosetState (2^bits) N cm (ehModexpGroupTarget g y_inv N e₁ e₂)` — with Born mass ≤ `numWin/2^cm`
    on BOTH the physical (unreduced running-sum) and ideal sides.

    Instantiates `reducedLookupWindowedMul_embedAgreeOff_local` (`y := 1`); the residue equality
    `(a·1) % N = ehModexpGroupTarget` holds because the branch constant is already canonical.
    Sizing: `hsize` (`numWin·N + (2^cm−1)·N ≤ 2^bits`) discharges the window-fit via
    `runningSum_lt` + `cosetWindowConst_lt` (each lookup offset `< N`). -/
theorem eh_branch_lookupAdd_coset_offBad (w bits N cm numWin g y_inv e1 e2 : Nat)
    (hw : 0 < w) (hnw : 0 < numWin) (hbits : numWin * w = bits) (hN : 0 < N)
    (hsize : numWin * N + (2 ^ cm - 1) * N ≤ 2 ^ bits) :
    ∃ B : Finset (Fin (2 ^ bits)),
      (∀ z, z ∉ B →
        branchOfE (e_gate w bits numWin)
            (FormalRV.Framework.uc_eval (Gate.toUCom (cosetDim w bits)
                (cosetModMulCircuitOf cuccaroAdder w bits N
                  (ehModexpGroupTarget g y_inv N e1 e2) numWin))
              * (id (cosetInput w bits numWin N cm 0 1) :
                  Matrix (Fin (2 ^ cosetDim w bits)) (Fin 1) ℂ))
            (xCtrl w bits numWin 1) z 0
          = cosetState (2 ^ bits) N cm (ehModexpGroupTarget g y_inv N e1 e2) z 0)
      ∧ bornWeightOn (cosetState (2 ^ bits) N cm
            (runningSum (cosetWindowConst (ehModexpGroupTarget g y_inv N e1 e2) N w 1) numWin)) B
          ≤ (numWin : ℝ) / 2 ^ cm
      ∧ bornWeightOn (cosetState (2 ^ bits) N cm (ehModexpGroupTarget g y_inv N e1 e2)) B
          ≤ (numWin : ℝ) / 2 ^ cm := by
  have htgt_lt : ehModexpGroupTarget g y_inv N e1 e2 < N :=
    ehModexpGroupTarget_lt g y_inv N e1 e2 hN
  have hres : (ehModexpGroupTarget g y_inv N e1 e2 * 1) % N
      = ehModexpGroupTarget g y_inv N e1 e2 := by
    rw [mul_one, Nat.mod_eq_of_lt htgt_lt]
  have h2w : 1 < 2 ^ w := by
    calc 1 < 2 := by norm_num
      _ ≤ 2 ^ w := Nat.le_self_pow (by omega) 2
  have hy1 : 1 < (2 ^ w) ^ numWin := by
    calc 1 < 2 ^ w := h2w
      _ ≤ (2 ^ w) ^ numWin := Nat.le_self_pow (by omega) _
  have hcs_lt : ∀ i, cosetWindowConst (ehModexpGroupTarget g y_inv N e1 e2) N w 1 i < N :=
    fun i => cosetWindowConst_lt _ N w 1 hN i
  have hrs := runningSum_lt (cosetWindowConst (ehModexpGroupTarget g y_inv N e1 e2) N w 1) N
    hcs_lt numWin hnw
  have hfitAll : runningSum (cosetWindowConst (ehModexpGroupTarget g y_inv N e1 e2) N w 1) numWin
      + (2 ^ cm - 1) * N < 2 ^ bits := by omega
  obtain ⟨B, hag, hm1, hm2⟩ := reducedLookupWindowedMul_embedAgreeOff_local w bits N
    (ehModexpGroupTarget g y_inv N e1 e2) numWin 1 cm hw hbits hN hy1 hfitAll
  refine ⟨B, fun z hz => ?_, hm1, ?_⟩
  · have h := hag z hz
    rw [hres] at h
    exact h
  · have h := hm2
    rw [hres] at h
    exact h

#verify_clean FormalRV.Audit.GidneyEkera2021.EHLookupAddCosetBridge.ehModexpGroupTarget_lt
#verify_clean FormalRV.Audit.GidneyEkera2021.EHLookupAddCosetBridge.eh_branch_lookupAdd_coset_offBad

end FormalRV.Audit.GidneyEkera2021.EHLookupAddCosetBridge
