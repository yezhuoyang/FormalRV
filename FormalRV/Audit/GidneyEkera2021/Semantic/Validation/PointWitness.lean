import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwReqExact
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Top.TopRwFinal
import FormalRV.Shor.Witness.RSA2048
import FormalRV.Shor.Witness.Tables
import FormalRV.Shor.Witness.Context

/-!
# GE2021's parsed `requires` at any parameter list that checks

A point of GE2021's runway source is a list of its parameters. At any list `ps`:

* `numericOK ps`: every clause of the decoded `requires` (`Runway.RwTopReq`) that is arithmetic on
  the numbers, and the three bounds `rw_requires_of_req` reads besides, as one decidable test
  (the kernel decides it at a point);
* `req_of`, `requires_holds_of`: when the test passes and the modulus, the generator and the
  Ekerå–Håstad numbers are the certified RSA-2048-shaped witness (`FormalRV.Shor.Witness.RSA2048`),
  the parsed top `requires` holds in the witness context `ctxOf ps`, whose two tables are the
  decoders of `FormalRV.Shor.Witness.Tables` at the list: the table and phase clauses hold for every
  index at once, and no entry is computed;
* `source_row_of`: there GE2021's source row holds (`Runway.rw_top_semantic`): the parsed
  program lowers, in the list's environments, to a command that meets the parsed `assumes`,
  `ensures` and `outcomes` (the recoverable event with probability at least
  `1 − ehTail − 2^{−ehB}`), the records at `ctrl + 1`;
* `layout_of`: with `dim = ctrl + 1 + recSlots + 2·2^64 + 1`, the layout premises of
  `Compilation.artifact_meets_printed_spec` (a data region, then a pool of `2^64` sites and `2^64`
  record slots below `dim`) are satisfiable.

`PaperPointRequires` proves the same at the paper point clause by clause; a further point of the
same program (`GidneyEkera2021Fixed`) is one instance of these theorems.
-/

set_option autoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.PointWitness

open FormalRV.Audit.GidneyEkera2021
open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisRail (bitN)
open FormalRV.Audit.SharedGadgets.Runway (RwTopReq rwP tableRwN)
open FormalRV.Audit.GidneyEkera2021.Runway (rw_requires_of_req)
open FormalRV.Audit.Shared.Runway (vwWidthN)
open FormalRV.Audit.GidneyEkera2021.FullState (newDefs newTop)
open FormalRV.Audit.SharedGadgets.ResourceProof (measLaChainN)
open FormalRV.Shor.Witness (decodeTable decodePhase decodeTable_clause decodePhase_clause mod_lt_pow
  paramOf witnessCtx witnessCtx_var)

variable (ps : List (String × Nat))

/-- the table formula the table clause reads, at the list -/
def tableOf : Nat → Nat → Nat → Nat → Nat :=
  tableRwN (rwP (paramOf ps)) (paramOf ps "N") (paramOf ps "g") (paramOf ps "gInv")
    (paramOf ps "wExp") (paramOf ps "wMul") (paramOf ps "gSep") (paramOf ps "pieceLen")
    (paramOf ps "nA") (paramOf ps "nA" + paramOf ps "ehL")

/-- the lookup table: entry `((2m + pass)·numWinMul + k)·tSize + a` is `tableOf m pass k a` -/
def TOf : Nat → Nat := decodeTable (paramOf ps "numWinMul") (paramOf ps "tSize") (tableOf ps)

/-- the packed phase word the phase clause reads -/
def phaseOf (b i lo : Nat) : Nat :=
  SharedGadgets.HoarePhaseTablePacking.phaseWordN ((paramOf ps "wExp" + paramOf ps "wMul") / 2)
    ((paramOf ps "wExp" + paramOf ps "wMul") - (paramOf ps "wExp" + paramOf ps "wMul") / 2)
    (fun a ↦ bitN (TOf ps (b * paramOf ps "tSize" + a)) i) lo

/-- the phase table: entry `(b·tSize)·(W·2^h) + i·2^h + lo` is `phaseOf b i lo` -/
def tbOf : Nat → Nat :=
  decodePhase (paramOf ps "tSize") (paramOf ps "W") ((paramOf ps "wExp" + paramOf ps "wMul") / 2)
    (phaseOf ps)

/-- the two tables, as the context's arrays -/
noncomputable def arrsOf : List (String × (Nat → ℂ)) :=
  [("T", fun j ↦ (TOf ps j : ℂ)), ("Tbar", fun j ↦ (tbOf ps j : ℂ))]

/-- the witness's context: the parameters and the two tables -/
noncomputable def ctxOf : Ctx := witnessCtx ps (arrsOf ps)

/-- **The arithmetic clauses of the decoded `requires`, as one test**, and the three bounds
`rw_requires_of_req` reads besides (`0 < gInv < N`, `N < 2^W`). -/
def numericOK : Bool :=
  let v := paramOf ps
  decide (0 < v "wExp") && decide (0 < v "numMults") && decide (0 < v "nA") && decide (0 < v "cm")
  && decide (v "cm" < v "gSep") && decide (v "pieceLen" = v "gSep" + v "cm")
  && decide (4 ^ (v "ehB" + 1) * (2 * v "numMults" * (rwP v * v "numWinMul" + 2)) ≤ 2 ^ v "cm")
  && decide (rwP v = 1 ∨ 2 ^ ((rwP v - 1) * v "gSep" + v "cm" + 1) ≤ v "N")
  && decide (v "N" % 2 = 1) && decide (v "N" < 2 ^ v "bits")
  && decide (v "N" * v "Ninv" % 2 ^ (v "bits" + v "cm") = 1)
  && decide (v "Ninv" < 2 ^ (v "bits" + v "cm"))
  && decide (1 < v "g") && decide (v "g" < v "N") && decide (v "g" * v "gInv" % v "N" = 1 % v "N")
  && decide (0 < v "wMul") && decide (v "tSize" = 2 ^ (v "wExp" + v "wMul"))
  && decide (0 < v "numWinMul")
  && decide (v "numWinMul" = (vwWidthN (rwP v) (v "gSep") (v "pieceLen") + v "wMul" - 1) / v "wMul")
  && decide (1 ≤ v "ehL") && decide (2 ≤ v "ehM") && decide (v "ehD" < 2 ^ v "ehM")
  && decide (5 ≤ v "nA") && decide (0 < v "ehA") && decide (0 < v "ehR0")
  && decide (v "ehR0" ≤ 2 ^ v "ehM") && decide (v "nA" = v "ehL" + v "ehM")
  && decide (v "numMults" = (v "nA" + v "ehL" + v "wExp" - 1) / v "wExp")
  && decide (v "recSlots" = measLaChainN (v "wExp") (v "wMul") (v "W") (v "numMults")
      (v "numWinMul") + v "nA" + v "ehL" + rwP v * (v "pieceLen" + 1))
  && decide (v "ctrl" + 1 + v "recSlots" ≤ v "dim")
  && decide (v "pBase" + rwP v * (v "pieceLen" + 1) ≤ v "wBase")
  && decide (v "wBase" + rwP v * (v "pieceLen" + 1) ≤ v "outBase")
  && decide (v "outBase" + rwP v * (v "pieceLen" + 1) ≤ v "addrZone")
  && decide (v "addrZone" + (2 * (v "wExp" + v "wMul") + 2 ^ ((v "wExp" + v "wMul") / 2)
      + 2 ^ ((v "wExp" + v "wMul") - (v "wExp" + v "wMul") / 2)) ≤ v "expWire")
  && decide (v "expWire" + v "numMults" * v "wExp" ≤ v "ctrl")
  && decide (v "outBase" + v "bits" + v "cm" ≤ v "addBase")
  && decide (v "addBase" + v "bits" + v "cm" + 1 ≤ v "ctrl")
  && decide (v "ctrl" < v "dim") && decide (0 < v "bits") && decide (0 < v "W")
  && decide (v "W" ≤ v "gSep" * rwP v)
  && decide (0 < v "gInv") && decide (v "gInv" < v "N") && decide (v "N" < 2 ^ v "W")

section
open FormalRV.Shor.Witness.RSA2048

/-- **The decoded `requires` at a list that checks**, with the certified witness's modulus,
generator and Ekerå–Håstad numbers. -/
theorem req_of (hN : paramOf ps "N" = N) (hg : paramOf ps "g" = g) (hnA : paramOf ps "nA" = nA)
    (hehD : paramOf ps "ehD" = ehD) (hehL : paramOf ps "ehL" = ehL) (hehM : paramOf ps "ehM" = ehM)
    (h : numericOK ps = true) : RwTopReq (paramOf ps) (TOf ps) (tbOf ps) := by
  simp only [numericOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨wE, nM, nA', cm, cmG, piece, budget, wrap, odd, Nbits, inv, Ninv, g1, gN, ginv, wM, ts,
    nW, nWc, ehL', ehM', ehD', nA5, ehA, ehR0, ehR0M, nAeq, nMc, recS, fitR, pw, wo, oz, zx, xc, oa,
    ac, cd, bits, W0, WP, -, -, NW⟩ := h
  obtain ⟨-, hS, hlo, -, -, -, hpq⟩ := size_clauses
  have hN0 : 0 < paramOf ps "N" := by rw [hN]; exact lt_of_lt_of_le (Nat.two_pow_pos _) hlo
  have hts : 0 < paramOf ps "tSize" := by rw [ts]; exact Nat.two_pow_pos _
  exact
    { wE, nM, nA := nA', cm, cmG, piece, budget, wrap, odd, Nbits, inv, Ninv, g1, gN, ginv, wM, ts,
      nW, nWc, ehL := ehL', ehM := ehM', ehD := ehD', nA5, ehA, ehR0, ehR0M, nAeq, nMc, recS, fitR,
      pw, wo, oz, zx, xc, oa, ac, cd, bits, W0, WP,
      tbound := fun j _ ↦ by
        unfold TOf decodeTable tableOf tableRwN
        exact mod_lt_pow hN0 NW,
      table := decodeTable_clause (paramOf ps "numMults") (paramOf ps "numWinMul")
        (paramOf ps "tSize") (tableOf ps),
      phase := decodePhase_clause (2 * paramOf ps "numMults" * paramOf ps "numWinMul")
        (paramOf ps "W") ((paramOf ps "wExp" + paramOf ps "wMul") / 2) (paramOf ps "tSize") hts
        (phaseOf ps),
      guard := by rw [hnA, hehD, hehL, hg, hN]; exact period_guard,
      factors := ⟨p, q, p_prime, q_prime, Nat.ne_of_lt hpq, by rw [hN]; rfl,
        by rw [hehD, hehM]; exact hS⟩ }

/-- **GE2021's parsed top `requires` holds at a list that checks**, in the list's witness
context, with the certified witness's modulus, generator and Ekerå–Håstad numbers. -/
theorem requires_holds_of (hN : paramOf ps "N" = N) (hg : paramOf ps "g" = g)
    (hnA : paramOf ps "nA" = nA) (hehD : paramOf ps "ehD" = ehD) (hehL : paramOf ps "ehL" = ehL)
    (hehM : paramOf ps "ehM" = ehM) (h : numericOK ps = true) (F : Nat) :
    SProp'.holds newDefs (F + 6) (ctxOf ps) newTop.requires := by
  have h' := h
  simp only [numericOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, gi0, giN, NW⟩ := h'
  exact rw_requires_of_req F (ctxOf ps) (paramOf ps) (TOf ps) (tbOf ps)
    (witnessCtx_var ps (arrsOf ps)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (req_of ps hN hg hnA hehD hehL hehM h) gi0 giN NW

/-- the witness's context with the records at `ctrl + 1`, the program's declared quantum width -/
noncomputable def ctxROf : Ctx := { ctxOf ps with rbase := paramOf ps "ctrl" + 1 }

/-- the program's scalar environment at the list -/
def envOf : FormalRV.QParam.GateLang.VarEnv := ps

/-- the program's arrays at the list: the two tables -/
def aenvOf : FormalRV.QParam.GateLang.ArrEnv := [("T", TOf ps), ("Tbar", tbOf ps)]

/-- **GE2021's source row at a list that checks**: the parsed program lowers to a command that
meets the parsed `assumes`/`ensures` and reads a recoverable outcome with probability at least
`1 − ehTail − 2^{−ehB}` (`Runway.rw_top_semantic`, the records at `ctrl + 1`). -/
theorem source_row_of (hN : paramOf ps "N" = N) (hg : paramOf ps "g" = g)
    (hnA : paramOf ps "nA" = nA) (hehD : paramOf ps "ehD" = ehD) (hehL : paramOf ps "ehL" = ehL)
    (hehM : paramOf ps "ehM" = ehM) (h : numericOK ps = true) (F fuel : Nat) :
    ∃ B : FormalRV.Core.BaseCom (paramOf ps "dim"),
      (FormalRV.QParam.elabAt FormalRV.Audit.GidneyEkera2021.SemanticProof.geGadgets (aenvOf ps)
          (fuel + 6 * (paramOf ps "wExp" + paramOf ps "wMul") + 50) (envOf ps)
          FullState.newProg).toBaseCom (aenvOf ps) (paramOf ps "dim") [] 0 = some B ∧
      FormalRV.QParamSpec.Hoare.SemanticAt newTop newDefs (F + 6) (ctxROf ps) (paramOf ps "dim")
        B := by
  have h' := h
  simp only [numericOK, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, gi0, giN, NW⟩ := h'
  have hreq : SProp'.holds newDefs (F + 6) (ctxROf ps) newTop.requires :=
    rw_requires_of_req F (ctxROf ps) (paramOf ps) (TOf ps) (tbOf ps)
      (witnessCtx_var ps (arrsOf ps)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (req_of ps hN hg hnA hehD hehL hehM h) gi0 giN NW
  refine Runway.rw_top_semantic F fuel (envOf ps) [] (aenvOf ps) (ctxROf ps) (paramOf ps)
    (TOf ps) (tbOf ps) (witnessCtx_var ps (arrsOf ps)) (fun _ _ ↦ rfl)
    ⟨.add (.var "ctrl") (.lit 1), rfl, ?_⟩ (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) hreq
  show paramOf ps "ctrl" + 1 =
    toN (SExpr.evalF newDefs (F + 6) (ctxROf ps) (.add (.var "ctrl") (.lit 1)))
  rw [evalF_add_any, evalF_var_any, evalF_lit_any,
    show (ctxROf ps).lookupVar "ctrl" = (paramOf ps "ctrl" : ℂ)
      from witnessCtx_var ps (arrsOf ps) "ctrl", ← Nat.cast_add, toN_natCast]

end

/-- **The layout premises are satisfiable** when `dim` leaves a pool of `2^64` sites and `2^64`
record slots above the data region `[0, ctrl + 1 + recSlots)`. -/
theorem layout_of
    (hdim : paramOf ps "dim" = paramOf ps "ctrl" + 1 + paramOf ps "recSlots" + 2 * 2 ^ 64 + 1) :
    ∃ D Bmax Rmax ab mb ma : Nat, paramOf ps "ctrl" + 1 + paramOf ps "recSlots" ≤ D ∧ D ≤ ab ∧
      ab + Bmax ≤ mb ∧ mb + Rmax ≤ ma ∧ ma < paramOf ps "dim" ∧ Bmax = 2 ^ 64 ∧ Rmax = 2 ^ 64 := by
  set D := paramOf ps "ctrl" + 1 + paramOf ps "recSlots"
  exact ⟨D, 2 ^ 64, 2 ^ 64, D, D + 2 ^ 64, D + 2 ^ 64 + 2 ^ 64, le_rfl, le_rfl, le_rfl, le_rfl,
    by rw [hdim]; omega, rfl, rfl⟩

#verify_clean req_of
#verify_clean requires_holds_of
#verify_clean source_row_of
#verify_clean layout_of

end FormalRV.Audit.GidneyEkera2021.PointWitness
