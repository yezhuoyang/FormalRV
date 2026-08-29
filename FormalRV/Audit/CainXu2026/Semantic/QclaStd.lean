/-
  FormalRV.Audit.CainXu2026.Semantic.QclaStd — the STANDARD-LAYOUT wrappers.

      gadget qclaInPlaceStd[q: 4*n + 1](n, lg):
        qclaInPlace(n, lg, 0, n, 1, 2*n, 3*n + 1) @ id()

  ★★ THESE ROWS ADD NO CIRCUIT AND NO ARITHMETIC.  Each is one call at `st = 1` into a contiguous
  layout, so `QclaCarry`'s action lemmas apply verbatim and every disjointness hypothesis is an
  `omega` from the single `4*n + 1 ≤ dim`.

  ⚠⚠ WHAT IS **NOT** FREE IS THE BAND SHAPE.  The general blocks write STRIDED bands
  (`q[qa, qa + st*n : st)`); these write RANGES (`q[0, n)`).  Those are different `Band`
  constructors and therefore different `Writer`s, so the row cannot be a `rfl` transport of the
  general one — it needs its own `specTriple_of_basis_relabel`, with `wires_range_q` where the
  general row used `wires_strided_q`.  ★ The two agree because `strideWires b 1 m` IS the range's
  wire list, and that is the only thing being reused.

  ⚠ THIS FILE IS SEPARATE FROM `QclaCarry.lean` DELIBERATELY.  That file is ~6,000 lines and is
  about the carry tree; these rows are about a LAYOUT.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.QclaCarry

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusCarryTree
open FormalRV.QParamSpec.CorpusCcxLevel
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open Matrix FormalRV.BQAlgo

/-! ## §1 THE STANDARD LAYOUT, AS PARSED — four RANGE bands over `4n + 1` wires -/

def stdABand : Band := .range .q (.lit 0) (.var "n")

def stdBBand : Band := .range .q (.var "n") ((SExpr.lit 2).mul (.var "n"))

def stdZBand : Band :=
  .range .q ((SExpr.lit 2).mul (.var "n")) (((SExpr.lit 3).mul (.var "n")).add (.lit 1))

def stdXBand : Band :=
  .range .q (((SExpr.lit 3).mul (.var "n")).add (.lit 1))
    (((SExpr.lit 4).mul (.var "n")).add (.lit 1))

def stdPre : Writer :=
  .tensor (.tensor (.tensor (.ketE (.var "u") stdABand) (.ketE (.var "v") stdBBand))
    (.ketConst false stdZBand)) (.ketConst false stdXBand)

/-- `qclaInPlaceStd`'s `ensures`: the sum lands on the OPERAND band, mod `2^n`. -/
def stdIpPost : Writer :=
  .tensor (.tensor (.tensor (.ketE (.var "u") stdABand)
      (.ketE (SExpr.mod ((SExpr.var "u").add (.var "v")) ((SExpr.lit 2).pow (.var "n")))
        stdBBand))
    (.ketConst false stdZBand)) (.ketConst false stdXBand)

/-- `qclaOutOfPlaceStd`'s `ensures`: both operands survive and the sum lands on the ancilla band,
    `n + 1` wires wide because the top one is the carry-out. -/
def stdOopPost : Writer :=
  .tensor (.tensor (.tensor (.ketE (.var "u") stdABand) (.ketE (.var "v") stdBBand))
    (.ketE ((SExpr.var "u").add (.var "v")) stdZBand)) (.ketConst false stdXBand)

qparmspec_def cxInPlaceStdReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  for "qclaInPlaceStd"

qparmspec_def cxOutOfPlaceStdReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  for "qclaOutOfPlaceStd"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem cxStdReqs_are_full_triples :
    (cxInPlaceStdReq.assumes.isSome && cxInPlaceStdReq.ensures.isSome) = true
      ∧ (cxOutOfPlaceStdReq.assumes.isSome && cxOutOfPlaceStdReq.ensures.isSome) = true :=
  ⟨rfl, rfl⟩

theorem std_ip_assumes : cxInPlaceStdReq.assumes = some { ket := .w stdPre } := rfl

theorem std_ip_ensures : cxInPlaceStdReq.ensures = some { ket := .w stdIpPost } := rfl

theorem std_oop_assumes : cxOutOfPlaceStdReq.assumes = some { ket := .w stdPre } := rfl

theorem std_oop_ensures : cxOutOfPlaceStdReq.ensures = some { ket := .w stdOopPost } := rfl

/-- ⭐ BOTH WRAPPERS OPEN WITH THE SAME BINDER PREFIX AS THE GENERAL BLOCKS. -/
theorem std_binders :
    cxInPlaceStdReq.binders = cxComputeReq.binders
      ∧ cxOutOfPlaceStdReq.binders = cxComputeReq.binders :=
  ⟨rfl, rfl⟩


/-! ## §2 THE TWO ROWS

★ Everything below is layout bookkeeping.  The circuit facts are `inPlaceGate_action` and
`outOfPlaceGate_action`, unchanged, and every disjointness hypothesis is an `omega` from the
block's single `4*n + 1 ≤ dim`. -/

theorem qclaInPlaceStd_lower (dim n lg F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 23) env
        (Circ.call "qclaInPlaceStd" [GExpr.lit n, GExpr.lit lg]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (inPlaceGate n lg 0 n 1 (2 * n) (3 * n + 1))) := by
  have hel : elabAt cxGadgets [] (F + 23) env
      (Circ.call "qclaInPlaceStd" [GExpr.lit n, GExpr.lit lg]
        (MapExpr.gen (GExpr.var "#i")))
      = elabAt cxGadgets [] (F + 22) env
          (Circ.call "qclaInPlace"
            [GExpr.lit n, GExpr.lit lg, GExpr.lit 0, GExpr.lit n, GExpr.lit 1,
             GExpr.lit (2 * n), GExpr.lit (3 * n + 1)]
            (MapExpr.gen (GExpr.var "#i"))) := rfl
  rw [hel]
  exact qclaInPlace_lower dim n lg 0 n 1 (2 * n) (3 * n + 1) F env venv

theorem qclaOutOfPlaceStd_lower (dim n lg F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 17) env
        (Circ.call "qclaOutOfPlaceStd" [GExpr.lit n, GExpr.lit lg]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (outOfPlaceGate n lg 0 n 1 (2 * n) (3 * n + 1))) := by
  have hel : elabAt cxGadgets [] (F + 17) env
      (Circ.call "qclaOutOfPlaceStd" [GExpr.lit n, GExpr.lit lg]
        (MapExpr.gen (GExpr.var "#i")))
      = elabAt cxGadgets [] (F + 16) env
          (Circ.call "qclaOutOfPlace"
            [GExpr.lit n, GExpr.lit lg, GExpr.lit 0, GExpr.lit n, GExpr.lit 1,
             GExpr.lit (2 * n), GExpr.lit (3 * n + 1)]
            (MapExpr.gen (GExpr.var "#i"))) := rfl
  rw [hel]
  exact qclaOutOfPlace_lower dim n lg 0 n 1 (2 * n) (3 * n + 1) F env venv

set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **`qclaInPlaceStd` MEETS ITS SPEC.** -/
theorem qclaInPlaceStd_correct (F : Nat) (c : Ctx) (dim n lg : Nat)
    (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) (hd : 4 * n + 1 ≤ dim)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) :
    specTriple cxInPlaceStdReq cxDefs (F + 2) c dim
      (gateCom dim (inPlaceGate n lg 0 n 1 (2 * n) (3 * n + 1))) := by
  have hwt := inPlaceGate_wellTyped dim n lg 0 n 1 (2 * n) (3 * n + 1) (by omega) h2n hlo hhi
    (by omega) (by omega) (by omega) (by omega)
    (by intro i _ j _; omega) (by intro i _ j _; omega) (by intro i _ j _; omega)
    (by intro i _ w _; omega) (by intro w _ j _; omega)
  refine specTriple_of_basis_relabel cxInPlaceStdReq cxDefs (F + 2) c dim _ stdPre stdIpPost
    (fun c' => Gate.applyNat (inPlaceGate n lg 0 n 1 (2 * n) (3 * n + 1))
      (basisOf cxDefs (F + 2) c' stdPre (fun _ => false)))
    rfl rfl rfl rfl ?_
  rw [std_binders.1, cmp_binders]
  intro ju hju jv hjv
  set cc : Ctx := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hnn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hn]; rfl)
  have huu : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hvv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hu2 : ju < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + 2) c _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ hn))] at hju
    exact hju
  have hv2 : jv < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + 2) _ _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by rw [← hn]; rfl)))] at hjv
    exact hjv
  have hwa : Band.wires cxDefs (F + 2) cc stdABand = strideWires 0 1 n := by
    rw [stdABand, wires_range_q cxDefs (F + 2) cc _ _ 0 n (valN_lit _ _ _ _) (hnn _)]
    congr 1
  have hwb : Band.wires cxDefs (F + 2) cc stdBBand = strideWires n 1 n := by
    rw [stdBBand, wires_range_q cxDefs (F + 2) cc _ _ n (2 * n) (hnn _)
      (valN_mul _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hnn _))]
    congr 1; omega
  have hwz : Band.wires cxDefs (F + 2) cc stdZBand = strideWires (2 * n) 1 (n + 1) := by
    rw [stdZBand, wires_range_q cxDefs (F + 2) cc _ _ (2 * n) (3 * n + 1)
      (valN_mul _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hnn _))
      (valN_add _ _ _ _ _ (3 * n) 1 (valN_mul _ _ _ _ _ 3 n (valN_lit _ _ _ _) (hnn _))
        (valN_lit _ _ _ _))]
    congr 1; omega
  have hwx : Band.wires cxDefs (F + 2) cc stdXBand = strideWires (3 * n + 1) 1 n := by
    rw [stdXBand, wires_range_q cxDefs (F + 2) cc _ _ (3 * n + 1) (4 * n + 1)
      (valN_add _ _ _ _ _ (3 * n) 1 (valN_mul _ _ _ _ _ 3 n (valN_lit _ _ _ _) (hnn _))
        (valN_lit _ _ _ _))
      (valN_add _ _ _ _ _ (4 * n) 1 (valN_mul _ _ _ _ _ 4 n (valN_lit _ _ _ _) (hnn _))
        (valN_lit _ _ _ _))]
    congr 1; omega
  have hSum : toN (SExpr.evalF cxDefs (F + 2) cc
      (SExpr.mod ((SExpr.var "u").add (.var "v")) ((SExpr.lit 2).pow (.var "n"))))
      = (ju + jv) % 2 ^ n :=
    valN_toN (valN_mod _ _ _ _ _ (ju + jv) (2 ^ n)
      (valN_add _ _ _ _ _ ju jv (huu _) (hvv _))
      (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hnn _)) (Nat.two_pow_pos n))
  have hpre : basisOf cxDefs (F + 2) cc stdPre (fun _ => false)
      = cmpEnc0 n 0 n 1 (2 * n) (3 * n + 1) ju jv := by
    simp only [basisOf, stdPre, hwa, hwb, hwz, hwx, valN_toN (huu _), valN_toN (hvv _), cmpEnc0]
  have hact : Gate.applyNat (inPlaceGate n lg 0 n 1 (2 * n) (3 * n + 1))
      (basisOf cxDefs (F + 2) cc stdPre (fun _ => false))
      = cmpEnc1 n 0 n 1 (2 * n) (3 * n + 1) ju ((ju + jv) % 2 ^ n) 0 := by
    rw [hpre]
    exact inPlaceGate_action n lg 0 n 1 (2 * n) (3 * n + 1) ju jv (by omega) h2n hlo hhi
      hu2 hv2 (by intro i _ j _; omega) (by intro i _ j _; omega) (by intro i _ j _; omega)
      (by intro i _ w _; omega) (by intro i _ w _; omega) (by intro w _ j _; omega)
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [writerCells, stdIpPost, hwa, hwb, hwz, hwx, valN_toN (huu _), hSum,
      List.mem_append] at hq
    dsimp only
    rw [hact]
    rcases hq with ((hq | hq) | hq) | hq
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem 0 1 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval]
      exact cmpEnc1_qa n 0 n 1 (2 * n) (3 * n + 1) ju _ 0 r.2 (by omega) hlt
        (by intro i _ j _; omega) (by intro i _ j _; omega) (by intro i _ w _; omega)
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem n 1 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval]
      exact cmpEnc1_qb n 0 n 1 (2 * n) (3 * n + 1) ju _ 0 r.2 (by omega) hlt
        (by intro i _ j _; omega) (by intro i _ w _; omega)
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem (2 * n) 1 (n + 1) r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show 2 * n + 1 * r.2 = 2 * n + r.2 from by ring,
        cmpEnc1_qz n 0 n 1 (2 * n) (3 * n + 1) ju _ 0 r.2 (by omega)
          (by intro w _ j _; omega)]
      simp
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem (3 * n + 1) 1 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show 3 * n + 1 + 1 * r.2 = 3 * n + 1 + r.2 from by ring]
      exact cmpEnc1_qx n 0 n 1 (2 * n) (3 * n + 1) ju _ 0 r.2 hlt
  · dsimp only
    exact c_eval_gateCom (inPlaceGate n lg 0 n 1 (2 * n) (3 * n + 1)) hwt _

set_option maxHeartbeats 8000000 in
/-- ★★★★★★ **`qclaOutOfPlaceStd` MEETS ITS SPEC.** -/
theorem qclaOutOfPlaceStd_correct (F : Nat) (c : Ctx) (dim n lg : Nat)
    (h1n : 1 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) (hd : 4 * n + 1 ≤ dim)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ)) :
    specTriple cxOutOfPlaceStdReq cxDefs (F + 2) c dim
      (gateCom dim (outOfPlaceGate n lg 0 n 1 (2 * n) (3 * n + 1))) := by
  have hwt := outOfPlaceGate_wellTyped dim n lg 0 n 1 (2 * n) (3 * n + 1) (by omega) h1n
    (by omega) (by omega) (by omega) (by omega)
    (by intro i _ j _; omega) (by intro i _ j _; omega) (by intro i _ j _; omega)
    (by intro i _ w _; omega) (by intro w _ j _; omega)
  refine specTriple_of_basis_relabel cxOutOfPlaceStdReq cxDefs (F + 2) c dim _ stdPre stdOopPost
    (fun c' => Gate.applyNat (outOfPlaceGate n lg 0 n 1 (2 * n) (3 * n + 1))
      (basisOf cxDefs (F + 2) c' stdPre (fun _ => false)))
    rfl rfl rfl rfl ?_
  rw [std_binders.2, cmp_binders]
  intro ju hju jv hjv
  set cc : Ctx := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hnn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hn]; rfl)
  have huu : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hvv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hu2 : ju < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + 2) c _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ hn))] at hju
    exact hju
  have hv2 : jv < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + 2) _ _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by rw [← hn]; rfl)))] at hjv
    exact hjv
  have hwa : Band.wires cxDefs (F + 2) cc stdABand = strideWires 0 1 n := by
    rw [stdABand, wires_range_q cxDefs (F + 2) cc _ _ 0 n (valN_lit _ _ _ _) (hnn _)]
    congr 1
  have hwb : Band.wires cxDefs (F + 2) cc stdBBand = strideWires n 1 n := by
    rw [stdBBand, wires_range_q cxDefs (F + 2) cc _ _ n (2 * n) (hnn _)
      (valN_mul _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hnn _))]
    congr 1; omega
  have hwz : Band.wires cxDefs (F + 2) cc stdZBand = strideWires (2 * n) 1 (n + 1) := by
    rw [stdZBand, wires_range_q cxDefs (F + 2) cc _ _ (2 * n) (3 * n + 1)
      (valN_mul _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hnn _))
      (valN_add _ _ _ _ _ (3 * n) 1 (valN_mul _ _ _ _ _ 3 n (valN_lit _ _ _ _) (hnn _))
        (valN_lit _ _ _ _))]
    congr 1; omega
  have hwx : Band.wires cxDefs (F + 2) cc stdXBand = strideWires (3 * n + 1) 1 n := by
    rw [stdXBand, wires_range_q cxDefs (F + 2) cc _ _ (3 * n + 1) (4 * n + 1)
      (valN_add _ _ _ _ _ (3 * n) 1 (valN_mul _ _ _ _ _ 3 n (valN_lit _ _ _ _) (hnn _))
        (valN_lit _ _ _ _))
      (valN_add _ _ _ _ _ (4 * n) 1 (valN_mul _ _ _ _ _ 4 n (valN_lit _ _ _ _) (hnn _))
        (valN_lit _ _ _ _))]
    congr 1; omega
  have hSum : toN (SExpr.evalF cxDefs (F + 2) cc ((SExpr.var "u").add (.var "v")))
      = ju + jv := valN_toN (valN_add _ _ _ _ _ ju jv (huu _) (hvv _))
  have hpre : basisOf cxDefs (F + 2) cc stdPre (fun _ => false)
      = cmpEnc0 n 0 n 1 (2 * n) (3 * n + 1) ju jv := by
    simp only [basisOf, stdPre, hwa, hwb, hwz, hwx, valN_toN (huu _), valN_toN (hvv _), cmpEnc0]
  have hact := outOfPlaceGate_action n lg 0 n 1 (2 * n) (3 * n + 1) ju jv (by omega) h1n hlo hhi
    hu2 hv2 (by intro i _ j _; omega) (by intro i _ j _; omega) (by intro i _ j _; omega)
    (by intro i _ w _; omega) (by intro i _ w _; omega) (by intro w _ j _; omega)
    (cmpEnc0 n 0 n 1 (2 * n) (3 * n + 1) ju jv)
    (fun i hi => cmpEnc0_qa n 0 n 1 (2 * n) (3 * n + 1) ju jv i (by omega) hi
      (by intro a _ b _; omega) (by intro a _ b _; omega) (by intro a _ w _; omega))
    (fun i hi => cmpEnc0_qb n 0 n 1 (2 * n) (3 * n + 1) ju jv i (by omega) hi
      (by intro a _ b _; omega) (by intro a _ w _; omega))
    (fun j hj => cmpEnc0_qz n 0 n 1 (2 * n) (3 * n + 1) ju jv j hj (by intro w _ i _; omega))
    (fun w hw => cmpEnc0_qx n 0 n 1 (2 * n) (3 * n + 1) ju jv w hw)
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [writerCells, stdOopPost, hwa, hwb, hwz, hwx, valN_toN (huu _), valN_toN (hvv _),
      hSum, List.mem_append] at hq
    dsimp only
    rw [hpre]
    rcases hq with ((hq | hq) | hq) | hq
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem 0 1 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval]; exact hact.1 r.2 hlt
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem n 1 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval]; exact hact.2.1 r.2 hlt
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem (2 * n) 1 (n + 1) r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show 2 * n + 1 * r.2 = 2 * n + r.2 from by ring]
      exact hact.2.2.1 r.2 (by omega)
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem (3 * n + 1) 1 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show 3 * n + 1 + 1 * r.2 = 3 * n + 1 + r.2 from by ring]
      exact hact.2.2.2 r.2 hlt
  · dsimp only
    exact c_eval_gateCom (outOfPlaceGate n lg 0 n 1 (2 * n) (3 * n + 1)) hwt _

/-! ## §3 THE WELDS AND THE WITNESSES -/

/-- the witness context: `n = 4`, `lg = 2` — `dim = 17 = 4·4 + 1`, the block's own width. -/
noncomputable def stdCtx : Ctx := { vars := [("n", ((4 : Nat) : ℂ))] }

theorem qclaInPlaceStd_is_satisfiable (F G : Nat) :
    ∃ C : BaseCom 17,
      (elabAt cxGadgets [] (G + 23) []
          (Circ.call "qclaInPlaceStd" [GExpr.lit 4, GExpr.lit 2]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] 17 [] 0 = some C
        ∧ specTriple cxInPlaceStdReq cxDefs (F + 2) stdCtx 17 C :=
  ⟨gateCom 17 (inPlaceGate 4 2 0 4 1 8 13),
   qclaInPlaceStd_lower 17 4 2 G [] [],
   qclaInPlaceStd_correct F stdCtx 17 4 2 (by omega) (by norm_num) (by norm_num) (by omega) rfl⟩

theorem qclaOutOfPlaceStd_is_satisfiable (F G : Nat) :
    ∃ C : BaseCom 17,
      (elabAt cxGadgets [] (G + 17) []
          (Circ.call "qclaOutOfPlaceStd" [GExpr.lit 4, GExpr.lit 2]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] 17 [] 0 = some C
        ∧ specTriple cxOutOfPlaceStdReq cxDefs (F + 2) stdCtx 17 C :=
  ⟨gateCom 17 (outOfPlaceGate 4 2 0 4 1 8 13),
   qclaOutOfPlaceStd_lower 17 4 2 G [] [],
   qclaOutOfPlaceStd_correct F stdCtx 17 4 2 (by omega) (by norm_num) (by norm_num)
     (by omega) rfl⟩

/-- ⚠⚠ ANTI-VACUITY: the WITNESS RUNS AT THE BLOCK'S OWN WIDTH.  `dim = 17 = 4·4 + 1` is exactly
`qclaInPlaceStd[q: 4*n + 1]`'s declared footprint, so nothing is hidden in slack wires — and the
two rows really differ, since in-place WRAPS where out-of-place keeps the carry-out. -/
theorem std_witness_is_at_the_declared_width :
    4 * 4 + 1 = 17 ∧ (15 + 3) % 2 ^ 4 ≠ 15 + 3 := by
  refine ⟨by decide, by decide⟩

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
