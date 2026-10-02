import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Arithmetic.RunwayAdd
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComBridge
import FormalRV.QParamSpec.Basis.CZBasis

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## The masked-phase leaves under their full-state phase rows

`maskedPhaseParity` (GE2021, §3–§6): cell `(mL, mH)` applies `CZ(ppLow + mL, ppHigh + mH)` once
for every selected record that reads `1`. On a word pair whose records agree, each cell multiplies
the pair by the sign of its `CZ` on each word, so the grid multiplies a word with record band `r`
by `(-1)^parityPhase(…, r, z)`.

`maskedPhaseFlips` (Gidney2025, CainXu2026, §1–§2): each `CZ` of the masked grid multiplies a word
by `-1` when both of its wires hold `1`; the row keeps every word and records the sign
`(-1)^maskedPhase(…, z)`. The lemmas take the gadget table, the define table and the spec block,
so each paper instantiates them with its own parse. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisAsc (ascCom ascCom_succ ascCom_zero)
open FormalRV.QParamSpec.BasisCZ (czGridMat c_eval_czGridCom czGridMat_on_basis czCom czUCom
  f_to_vec_cz)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf cif_pair_channel cifKappa cifSem)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets mpfCom MpfDefines mpf_arg_lower
  tripOff)
open GEWordContract
open Matrix

qparmspec_def newMPP from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "maskedPhaseParity"

/-! ### §1 `maskedPhaseFlips`: the grid, its lowering and its sign -/

/-- the masked grid's sign count on a word -/
def mpfCount (kL kH ppLow ppHigh tOff : Nat) (tb : Nat → Nat) (z : Nat) : Nat :=
  ∑ i ∈ Finset.range (2 ^ kL), ∑ j ∈ Finset.range (2 ^ kH),
    bitN (tb (tOff + i)) j * bitN z (ppLow + i) * bitN z (ppHigh + j)

/-- the parsed `maskedPhaseFlips` call, in any gadget table carrying it -/
theorem mpf_lower (genv : GadgetEnv) (hdef : MpfDefines genv)
    (dim kL kH ppLow ppHigh tOff F : Nat) (aenv : ArrEnv)
    (env venv : List (String × Nat)) (tb : Nat → Nat)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb)) :
    (elabAt genv aenv (F + 6) env
      (Circ.call "maskedPhaseFlips" [GExpr.lit kL, GExpr.lit kH, GExpr.lit ppLow,
        GExpr.lit ppHigh, GExpr.lit tOff] MapExpr.idM)).toBaseCom aenv dim venv 0 =
      some (mpfCom dim (fun i j ↦ Nat.testBit (tb (tOff + i)) j) ppLow ppHigh
        (2 ^ kL) (2 ^ kH)) :=
  mpf_arg_lower genv hdef dim F aenv env venv _ _ _ _ _ MapExpr.idM rfl tb htb kL kH ppLow ppHigh
    tOff rfl rfl rfl rfl rfl

theorem mpf_cell (T z i j lo hi : Nat) :
    (if (Nat.testBit T j && Nat.testBit z (lo + i) && Nat.testBit z (hi + j)) then 1 else 0 :
      Nat) = bitN T j * bitN z (lo + i) * bitN z (hi + j) := by
  unfold bitN
  cases Nat.testBit T j <;> cases Nat.testBit z (lo + i) <;> cases Nat.testBit z (hi + j) <;> rfl

/-- ★ the grid's action: every word keeps its value and gains its sign -/
theorem mpf_pairAction (dim kL kH ppLow ppHigh tOff : Nat) (tb : Nat → Nat)
    (hsep : ppLow + 2 ^ kL ≤ ppHigh) (hdim : ppHigh + 2 ^ kH ≤ dim) :
    PairAction (mpfCom dim (fun i j ↦ Nat.testBit (tb (tOff + i)) j) ppLow ppHigh
        (2 ^ kL) (2 ^ kH)) id
      (fun z ↦ ((-1 : ℂ) ^ mpfCount kL kH ppLow ppHigh tOff tb z) • word dim z) := by
  have hposL : (0 : Nat) < 2 ^ kL := Nat.two_pow_pos kL
  have hposH : (0 : Nat) < 2 ^ kH := Nat.two_pow_pos kH
  have hb := fun x : Nat ↦ czGridMat_on_basis dim (fun i j ↦ Nat.testBit (tb (tOff + i)) j)
    (fun i ↦ ppLow + i) (fun j ↦ ppHigh + j) (2 ^ kL) (2 ^ kH)
    (fun i hi ↦ show ppLow + i < dim by omega) (fun j hj ↦ show ppHigh + j < dim by omega)
    (fun i hi j hj ↦ show ppLow + i ≠ ppHigh + j by omega) (Nat.testBit x)
  have hcnt : ∀ x : Nat, (∑ i ∈ Finset.range (2 ^ kL), ∑ j ∈ Finset.range (2 ^ kH),
      (if (Nat.testBit (tb (tOff + i)) j && Nat.testBit x (ppLow + i) &&
        Nat.testBit x (ppHigh + j)) then 1 else 0 : Nat)) =
      mpfCount kL kH ppLow ppHigh tOff tb x := by
    intro x
    unfold mpfCount
    exact Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ mpf_cell _ _ _ _ _ _))
  intro z z' _ _
  rw [mpfCom, c_eval_czGridCom]
  show czGridMat dim _ _ _ _ _ * (word dim z * (word dim z')ᴴ) * (czGridMat dim _ _ _ _ _)ᴴ = _
  rw [show ∀ (M : Square dim) (u v : Vec dim), M * (u * vᴴ) * Mᴴ = (M * u) * (M * v)ᴴ from
    fun M u v ↦ by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]]
  rw [word, word, hb z, hb z', hcnt, hcnt]
  rfl

/-! ### §2 `maskedPhaseFlips`: the phase define and the row -/

def mpfParams : List String := ["kL", "kH", "ppLow", "ppHigh", "tOff", "z"]

def mpfPhaseBody : SExpr :=
  .sum "mL" ((SExpr.lit 2).pow (.var "kL")) (.sum "mH" ((SExpr.lit 2).pow (.var "kH"))
    (((SExpr.app "bit" [SExpr.idx "Tbar" ((SExpr.var "tOff").add (.var "mL")), .var "mH"]).mul
      (SExpr.app "bit" [.var "z", (SExpr.var "ppLow").add (.var "mL")])).mul
      (SExpr.app "bit" [.var "z", (SExpr.var "ppHigh").add (.var "mH")])))

theorem new_maskedPhase_lookup : newDefs.find? (fun p => p.1 == "maskedPhase") =
    some ("maskedPhase", { params := mpfParams, body := mpfPhaseBody }) := rfl

structure MpfLk (c : Ctx) (kL kH ppLow ppHigh tOff : Nat) (tb : Nat → Nat) : Prop where
  kL : c.lookupVar "kL" = (kL : ℂ)
  kH : c.lookupVar "kH" = (kH : ℂ)
  lo : c.lookupVar "ppLow" = (ppLow : ℂ)
  hi : c.lookupVar "ppHigh" = (ppHigh : ℂ)
  off : c.lookupVar "tOff" = (tOff : ℂ)
  arr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)

theorem MpfLk.bind {c : Ctx} {kL kH ppLow ppHigh tOff : Nat} {tb : Nat → Nat}
    (h : MpfLk c kL kH ppLow ppHigh tOff tb) (v : String)
    (hv : v ∉ ["kL", "kH", "ppLow", "ppHigh", "tOff"]) (x : ℂ) :
    MpfLk (c.withVar v x) kL kH ppLow ppHigh tOff tb := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
  exact ⟨lk_ne _ hv.1 h.kL, lk_ne _ hv.2.1 h.kH, lk_ne _ hv.2.2.1 h.lo,
    lk_ne _ hv.2.2.2.1 h.hi, lk_ne _ hv.2.2.2.2 h.off, h.arr⟩

theorem mpfPhaseBody_value (de : DefEnv)
    (hbit : de.find? (fun p => p.1 == "bit") =
      some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) {kL kH ppLow ppHigh tOff z : Nat}
    {tb : Nat → Nat} (h : MpfLk c kL kH ppLow ppHigh tOff tb)
    (hz : c.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF de (F + 1) c mpfPhaseBody =
      (mpfCount kL kH ppLow ppHigh tOff tb z : ℂ) := by
  refine (evalF_sum_nat de (F + 1) c "mL" _ _ (2 ^ kL)
    (fun i ↦ ∑ j ∈ Finset.range (2 ^ kH),
      bitN (tb (tOff + i)) j * bitN z (ppLow + i) * bitN z (ppHigh + j))
    (by rw [valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h.kL)];
        exact toN_cast _)
    (fun i _ ↦ ?_)).trans rfl
  have hi := h.bind "mL" (by decide) (i : ℂ)
  have hzi : (c.withVar "mL" (i : ℂ)).lookupVar "z" = (z : ℂ) := lk_ne _ (by decide) hz
  have hmL : (c.withVar "mL" (i : ℂ)).lookupVar "mL" = (i : ℂ) := lk_top _ _ _
  refine (evalF_sum_nat de (F + 1) _ "mH" _ _ (2 ^ kH)
    (fun j ↦ bitN (tb (tOff + i)) j * bitN z (ppLow + i) * bitN z (ppHigh + j))
    (by rw [valN_pow _ _ _ _ _ 2 kH (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hi.kH)];
        exact toN_cast _)
    (fun j _ ↦ ?_)).trans rfl
  have hj := hi.bind "mH" (by decide) (j : ℂ)
  have hzj : ((c.withVar "mL" (i : ℂ)).withVar "mH" (j : ℂ)).lookupVar "z" = (z : ℂ) :=
    lk_ne _ (by decide) hzi
  have hmLj : ((c.withVar "mL" (i : ℂ)).withVar "mH" (j : ℂ)).lookupVar "mL" = (i : ℂ) :=
    lk_ne _ (by decide) hmL
  have hmH : ((c.withVar "mL" (i : ℂ)).withVar "mH" (j : ℂ)).lookupVar "mH" = (j : ℂ) :=
    lk_top _ _ _
  have hT : SExpr.evalF de F ((c.withVar "mL" (i : ℂ)).withVar "mH" (j : ℂ))
      (SExpr.idx "Tbar" ((SExpr.var "tOff").add (.var "mL"))) = ((tb (tOff + i) : Nat) : ℂ) := by
    rw [evalF_idx_any, valN_toN (valN_add de F _ _ _ tOff i
      (valN_var _ _ _ _ _ hj.off) (valN_var _ _ _ _ _ hmLj))]
    exact hj.arr (tOff + i)
  exact valN_mul _ _ _ _ _ _ _
    (valN_mul _ _ _ _ _ _ _
      (bit_value_gen de hbit F _ _ _ (tb (tOff + i)) j hT (valN_var _ _ _ _ _ hmH))
      (bit_value_gen de hbit F _ _ _ z (ppLow + i) (valN_var _ _ _ _ _ hzj)
        (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hj.lo) (valN_var _ _ _ _ _ hmLj))))
    (bit_value_gen de hbit F _ _ _ z (ppHigh + j) (valN_var _ _ _ _ _ hzj)
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hj.hi) (valN_var _ _ _ _ _ hmH)))

def mpfS : SExpr :=
  (SExpr.neg (.lit 1)).pow (.app "maskedPhase" [.var "kL", .var "kH", .var "ppLow",
    .var "ppHigh", .var "tOff", .var "z"])

abbrev mpfBinds (dim kL kH ppLow ppHigh tOff : Nat) : List (String × Nat) :=
  [("dim", dim), ("kL", kL), ("kH", kH), ("ppLow", ppLow), ("ppHigh", ppHigh), ("tOff", tOff)]

theorem mpfLk_of (c : Ctx) {dim kL kH ppLow ppHigh tOff : Nat} {tb : Nat → Nat}
    (hc : Binds c (mpfBinds dim kL kH ppLow ppHigh tOff))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) :
    MpfLk c kL kH ppLow ppHigh tOff tb :=
  ⟨hc.get "kL" kL, hc.get "kH" kH, hc.get "ppLow" ppLow, hc.get "ppHigh" ppHigh,
    hc.get "tOff" tOff, harr⟩

theorem mpfCtx_binds (c : Ctx) (dim kL kH pl ph tOff : Nat) :
    Binds (bindCtx c (mpfBinds dim kL kH pl ph tOff)) (mpfBinds dim kL kH pl ph tOff) := by
  intro p hp
  simp only [mpfBinds, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [bindCtx, Ctx.lookupVar]

/-- the row's phase, in any define table carrying `maskedPhase` and `bit` -/
theorem mpfS_valueD (de : DefEnv)
    (hmp : de.find? (fun p => p.1 == "maskedPhase") =
      some ("maskedPhase", { params := mpfParams, body := mpfPhaseBody }))
    (hbit : de.find? (fun p => p.1 == "bit") =
      some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (cc : Ctx) {kL kH ppLow ppHigh tOff z : Nat} {tb : Nat → Nat}
    (h : MpfLk cc kL kH ppLow ppHigh tOff tb) (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF de (F + 2) cc mpfS =
      (-1 : ℂ) ^ mpfCount kL kH ppLow ppHigh tOff tb z := by
  apply valN_pow_neg_one
  rw [evalF_app_any de (F + 1) _ "maskedPhase" "maskedPhase" _ _ hmp]
  apply mpfPhaseBody_value de hbit
  · refine ⟨?_, ?_, ?_, ?_, ?_, h.arr⟩ <;>
      simp [Ctx.lookupVar, mpfParams, valN_var _ _ _ _ _ h.kL, valN_var _ _ _ _ _ h.kH,
        valN_var _ _ _ _ _ h.lo, valN_var _ _ _ _ _ h.hi, valN_var _ _ _ _ _ h.off]
  · simp [Ctx.lookupVar, mpfParams, valN_var _ _ _ _ _ hz]

/-- the parsed `requires` of `maskedPhaseFlips` -/
def mpfReq : SProp' :=
  .and (.cmp .le ((SExpr.var "ppLow").add ((SExpr.lit 2).pow (.var "kL"))) (.var "ppHigh"))
    (.cmp .le ((SExpr.var "ppHigh").add ((SExpr.lit 2).pow (.var "kH"))) (.var "dim"))

/-- the requires, decoded -/
theorem mpf_geomOf (b : SpecBlock) (hb : b.requires = mpfReq) (de : DefEnv) (F : Nat) (c : Ctx)
    {dim kL kH ppLow ppHigh tOff : Nat} (hc : Binds c (mpfBinds dim kL kH ppLow ppHigh tOff))
    (hr : SProp'.holds de F c b.requires) :
    ppLow + 2 ^ kL ≤ ppHigh ∧ ppHigh + 2 ^ kH ≤ dim := by
  rw [hb] at hr
  exact ⟨le_of_holds _ _ _ _ _ _ _
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "ppLow" ppLow))
      (valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get "kL" kL))))
      (valN_var _ _ _ _ _ (hc.get "ppHigh" ppHigh)) hr.1,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "ppHigh" ppHigh))
      (valN_pow _ _ _ _ _ 2 kH (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get "kH" kH))))
      (valN_var _ _ _ _ _ (hc.get "dim" dim)) hr.2⟩

/-- the requires, from the geometry -/
theorem mpf_reqOf (b : SpecBlock) (hb : b.requires = mpfReq) (de : DefEnv) (F : Nat) (c : Ctx)
    {dim kL kH ppLow ppHigh tOff : Nat} (hc : Binds c (mpfBinds dim kL kH ppLow ppHigh tOff))
    (hsep : ppLow + 2 ^ kL ≤ ppHigh) (hdim : ppHigh + 2 ^ kH ≤ dim) :
    SProp'.holds de F c b.requires := by
  rw [hb]
  exact ⟨holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "ppLow" ppLow))
      (valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get "kL" kL))))
      (valN_var _ _ _ _ _ (hc.get "ppHigh" ppHigh)) hsep,
    holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "ppHigh" ppHigh))
      (valN_pow _ _ _ _ _ 2 kH (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get "kH" kH))))
      (valN_var _ _ _ _ _ (hc.get "dim" dim)) hdim⟩

/-- the output column of a phase row whose phase evaluates to the grid's sign -/
theorem mpf_phaseCol (de : DefEnv) (fuel dim kL kH ppLow ppHigh tOff : Nat) (tb : Nat → Nat)
    (c : Ctx) (S : SExpr) (hd : c.lookupVar "dim" = (dim : ℂ))
    (hS : ∀ (g : Nat → ℂ) (z : Nat),
      SExpr.evalF de fuel ((ampCtx c g).withVar "z" (z : ℂ)) S =
        (-1 : ℂ) ^ mpfCount kL kH ppLow ppHigh tOff tb z) (g : Nat → ℂ) :
    Ket.toVec de fuel (ampCtx c g) dim (phaseKet S (.var "z")) =
      outKet dim (fun z ↦ ((-1 : ℂ) ^ mpfCount kL kH ppLow ppHigh tOff tb z) • word dim z)
        g := by
  rw [phaseKet_toVec de fuel dim (ampCtx c g) S (.var "z")
    (fun z ↦ (-1 : ℂ) ^ mpfCount kL kH ppLow ppHigh tOff tb z) id hd (hS g)
    (fun z ↦ valN_var _ _ _ _ _ (wordVar c g z))]
  exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp]; rfl)

/-- ★ The masked grid meets every full-state phase row whose phase is the grid's sign and whose
`requires` gives the two tables' geometry. -/
theorem mpf_blockOf (b : SpecBlock) (de : DefEnv) (fuel dim kL kH ppLow ppHigh tOff : Nat)
    (tb : Nat → Nat) (c : Ctx) (S : SExpr) (hbind : b.binders = [("α", none)])
    (hA : b.assumes = some { ket := fullKet (.var "z") })
    (hE : b.ensures = some { ket := phaseKet S (.var "z") })
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hS : ∀ (g : Nat → ℂ) (z : Nat),
      SExpr.evalF de fuel ((ampCtx c g).withVar "z" (z : ℂ)) S =
        (-1 : ℂ) ^ mpfCount kL kH ppLow ppHigh tOff tb z)
    (hgeom : ∀ g, SProp'.holds de fuel (ampCtx c g) b.requires →
      ppLow + 2 ^ kL ≤ ppHigh ∧ ppHigh + 2 ^ kH ≤ dim) :
    Block b de fuel c dim
      (mpfCom dim (fun i j ↦ Nat.testBit (tb (tOff + i)) j) ppLow ppHigh (2 ^ kL) (2 ^ kH)) :=
  block_of_pairActionR b de fuel dim c _ (.var "z") _ id
    (fun z ↦ ((-1 : ℂ) ^ mpfCount kL kH ppLow ppHigh tOff tb z) • word dim z)
    hbind hA hE hd (fun g _ z ↦ valN_var _ _ _ _ _ (wordVar c g z))
    (fun g _ ↦ mpf_phaseCol de fuel dim kL kH ppLow ppHigh tOff tb c S hd hS g)
    (fun _ _ ↦ phaseKet_wires de fuel dim _ S (.var "z") hd)
    (fun g hr ↦ mpf_pairAction dim kL kH ppLow ppHigh tOff tb (hgeom g hr).1 (hgeom g hr).2)

/-- the action of any such row, read from the row alone -/
theorem mpf_rowActionOf (b : SpecBlock) (de : DefEnv) (fuel dim kL kH ppLow ppHigh tOff : Nat)
    (tb : Nat → Nat) (c : Ctx) (S : SExpr) (hbind : b.binders = [("α", none)])
    (hA : b.assumes = some { ket := fullKet (.var "z") })
    (hE : b.ensures = some { ket := phaseKet S (.var "z") })
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hS : ∀ (g : Nat → ℂ) (z : Nat),
      SExpr.evalF de fuel ((ampCtx c g).withVar "z" (z : ℂ)) S =
        (-1 : ℂ) ^ mpfCount kL kH ppLow ppHigh tOff tb z)
    (hreq : ∀ g, SProp'.holds de fuel (ampCtx c g) b.requires)
    (C : BaseCom dim) (hrow : Block b de fuel c dim C) :
    PairAction C id
      (fun z ↦ ((-1 : ℂ) ^ mpfCount kL kH ppLow ppHigh tOff tb z) • word dim z) :=
  pairAction_of_blockR b de fuel dim c C (.var "z") _ id _ hbind hA hE hd
    (fun g _ z ↦ valN_var _ _ _ _ _ (wordVar c g z))
    (fun g _ ↦ mpf_phaseCol de fuel dim kL kH ppLow ppHigh tOff tb c S hd hS g)
    (fun _ _ ↦ phaseKet_wires de fuel dim _ S (.var "z") hd)
    hreq hrow

/-! ### §3 `maskedPhaseParity`: the grid on word pairs with equal records -/

/-- one parity cell: on record `r` reading `1`, `CZ(a, b)` -/
noncomputable def parCell (dim : Nat) (m : Bool) (r a b : Nat) : BaseCom dim :=
  if m then Com.meas r (czCom dim a b) Com.cskip else Com.cskip

/-- the lowered grid: cell `(i, j)` is the parity chain over the `W` records -/
noncomputable def mppCom (dim : Nat) (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat) :
    BaseCom dim :=
  ascCom dim (fun i ↦ ascCom dim (fun j ↦ ascCom dim (fun k ↦
    parCell dim (msk k i j) (cb + k) (pl + i) (ph + j)) W) nH) nL

/-- a Boolean as a count -/
def ind (b : Bool) : Nat := if b then 1 else 0

theorem ite_sign (b : Bool) : (if b then (-1 : ℂ) else 1) = (-1 : ℂ) ^ ind b := by
  cases b <;> simp [ind]

theorem czCom_pair (dim x y : Nat) (hx : x < dim) (hy : y < dim) (hxy : x ≠ y)
    (a b : Nat → Bool) :
    c_eval (czCom dim x y) (outerOf dim a b) =
      ((-1 : ℂ) ^ ind (a x && a y) * (-1 : ℂ) ^ ind (b x && b y)) • outerOf dim a b := by
  show uc_eval (czUCom dim x y) * (f_to_vec dim a * (f_to_vec dim b)ᴴ) *
    (uc_eval (czUCom dim x y))ᴴ = _
  rw [show uc_eval (czUCom dim x y) * (f_to_vec dim a * (f_to_vec dim b)ᴴ) *
      (uc_eval (czUCom dim x y))ᴴ = (uc_eval (czUCom dim x y) * f_to_vec dim a) *
      (uc_eval (czUCom dim x y) * f_to_vec dim b)ᴴ by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc],
    f_to_vec_cz dim x y hx hy hxy a, f_to_vec_cz dim x y hx hy hxy b,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ite_sign, ite_sign]
  congr 1
  simp [ind]
  split_ifs <;> simp

/-- ★ one parity cell on a pair whose record agrees -/
theorem parCell_pair (dim : Nat) (m : Bool) (r x y : Nat) (hr : r < dim) (hx : x < dim)
    (hy : y < dim) (hxy : x ≠ y) (a b : Nat → Bool) (hab : a r = b r) :
    c_eval (parCell dim m r x y) (outerOf dim a b) =
      ((-1 : ℂ) ^ ind (m && a r && a x && a y) * (-1 : ℂ) ^ ind (m && b r && b x && b y)) •
        outerOf dim a b := by
  cases m with
  | false => simp [parCell, ind]
  | true =>
    rw [parCell, if_pos rfl, cif_pair_channel dim r hr (czCom dim x y) id
      (fun a b ↦ (-1 : ℂ) ^ ind (a x && a y) * (-1 : ℂ) ^ ind (b x && b y))
      (fun a b ↦ czCom_pair dim x y hx hy hxy a b) a b]
    simp only [cifKappa, cifSem, hab, if_true, id]
    cases hb : b r <;> simp [ind]

/-- ★ an ascending fold of cells that each sign a pair signs it by the sum -/
theorem ascCom_sign (dim : Nat) (cell : Nat → BaseCom dim)
    (D : (Nat → Bool) → (Nat → Bool) → Prop) (e : Nat → (Nat → Bool) → Nat) :
    ∀ n, (∀ k, k < n → ∀ a b, D a b → c_eval (cell k) (outerOf dim a b) =
      ((-1 : ℂ) ^ e k a * (-1 : ℂ) ^ e k b) • outerOf dim a b) →
    ∀ a b, D a b → c_eval (ascCom dim cell n) (outerOf dim a b) =
      ((-1 : ℂ) ^ (∑ k ∈ Finset.range n, e k a) * (-1 : ℂ) ^ (∑ k ∈ Finset.range n, e k b)) •
        outerOf dim a b := by
  intro n
  induction n with
  | zero => intro _ a b _; simp [ascCom_zero]
  | succ n ih =>
    intro h a b hab
    rw [ascCom_succ, c_eval_useq, ih (fun k hk ↦ h k (by omega)) a b hab, c_eval_smul,
      h n (by omega) a b hab, smul_smul, Finset.sum_range_succ, Finset.sum_range_succ, pow_add,
      pow_add]
    congr 1
    ring

/-- the grid's sign count on a basis label -/
def mppCount (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat) (a : Nat → Bool) : Nat :=
  ∑ i ∈ Finset.range nL, ∑ j ∈ Finset.range nH, ∑ k ∈ Finset.range W,
    ind (msk k i j && a (cb + k) && a (pl + i) && a (ph + j))

/-- ★★ **the grid on a pair whose records agree**: each label keeps its value and gains its sign -/
theorem mpp_pair (dim : Nat) (msk : Nat → Nat → Nat → Bool) (pl ph cb W nL nH : Nat)
    (hlh : pl + nL ≤ ph) (hhc : ph + nH ≤ cb) (hcd : cb + W ≤ dim)
    (a b : Nat → Bool) (hab : ∀ k, k < W → a (cb + k) = b (cb + k)) :
    c_eval (mppCom dim msk pl ph cb W nL nH) (outerOf dim a b) =
      ((-1 : ℂ) ^ mppCount msk pl ph cb W nL nH a * (-1 : ℂ) ^ mppCount msk pl ph cb W nL nH b) •
        outerOf dim a b := by
  have hk : ∀ i, i < nL → ∀ j, j < nH → ∀ k, k < W → ∀ a b : Nat → Bool,
      (∀ k, k < W → a (cb + k) = b (cb + k)) →
      c_eval (parCell dim (msk k i j) (cb + k) (pl + i) (ph + j)) (outerOf dim a b) =
        ((-1 : ℂ) ^ ind (msk k i j && a (cb + k) && a (pl + i) && a (ph + j)) *
          (-1 : ℂ) ^ ind (msk k i j && b (cb + k) && b (pl + i) && b (ph + j))) •
          outerOf dim a b :=
    fun i hi j hj k hk a b hab ↦ parCell_pair dim _ _ _ _ (by omega) (by omega) (by omega)
      (by omega) a b (hab k hk)
  have hj : ∀ i, i < nL → ∀ j, j < nH → ∀ a b : Nat → Bool,
      (∀ k, k < W → a (cb + k) = b (cb + k)) →
      c_eval (ascCom dim (fun k ↦ parCell dim (msk k i j) (cb + k) (pl + i) (ph + j)) W)
        (outerOf dim a b) =
        ((-1 : ℂ) ^ (∑ k ∈ Finset.range W,
            ind (msk k i j && a (cb + k) && a (pl + i) && a (ph + j))) *
          (-1 : ℂ) ^ (∑ k ∈ Finset.range W,
            ind (msk k i j && b (cb + k) && b (pl + i) && b (ph + j)))) • outerOf dim a b :=
    fun i hi j hj ↦ ascCom_sign dim _ (fun a b ↦ ∀ k, k < W → a (cb + k) = b (cb + k))
      (fun k a ↦ ind (msk k i j && a (cb + k) && a (pl + i) && a (ph + j))) W
      (fun k hk' ↦ hk i hi j hj k hk')
  have hi : ∀ i, i < nL → ∀ a b : Nat → Bool,
      (∀ k, k < W → a (cb + k) = b (cb + k)) →
      c_eval (ascCom dim (fun j ↦ ascCom dim (fun k ↦
          parCell dim (msk k i j) (cb + k) (pl + i) (ph + j)) W) nH) (outerOf dim a b) =
        ((-1 : ℂ) ^ (∑ j ∈ Finset.range nH, ∑ k ∈ Finset.range W,
            ind (msk k i j && a (cb + k) && a (pl + i) && a (ph + j))) *
          (-1 : ℂ) ^ (∑ j ∈ Finset.range nH, ∑ k ∈ Finset.range W,
            ind (msk k i j && b (cb + k) && b (pl + i) && b (ph + j)))) • outerOf dim a b :=
    fun i hi ↦ ascCom_sign dim _ (fun a b ↦ ∀ k, k < W → a (cb + k) = b (cb + k))
      (fun j a ↦ ∑ k ∈ Finset.range W, ind (msk k i j && a (cb + k) && a (pl + i) && a (ph + j)))
      nH (fun j hj' ↦ hj i hi j hj')
  unfold mppCom mppCount
  exact ascCom_sign dim _ (fun a b ↦ ∀ k, k < W → a (cb + k) = b (cb + k))
    (fun i a ↦ ∑ j ∈ Finset.range nH, ∑ k ∈ Finset.range W,
      ind (msk k i j && a (cb + k) && a (pl + i) && a (ph + j))) nL hi a b hab

/-! ### §4 The sign on words: `parityPhase` -/

/-- the table bit of cell `(i, j)` for record `k` — the call's predicate, verbatim -/
def mppMsk (W kL tv : Nat) (tb : Nat → Nat) : Nat → Nat → Nat → Bool :=
  fun k i j ↦ Nat.testBit (tb (tripOff W kL tv k + i)) j

/-- `parityPhase(W, kL, kH, ppLow, ppHigh, tOff, r, z)` -/
def parN (W kL kH pl ph tv : Nat) (tb : Nat → Nat) (r z : Nat) : Nat :=
  ((List.range W).map (fun i ↦ bitN r i * mpfCount kL kH pl ph (tripOff W kL tv i) tb z)).sum

theorem ind_and4 (A B C D : Bool) :
    ind (A && B && C && D) = (if B then 1 else 0) * ((if A then 1 else 0) *
      (if C then 1 else 0) * (if D then 1 else 0)) := by
  cases A <;> cases B <;> cases C <;> cases D <;> rfl

/-- ★ the grid's sign count on a word with record band `r` is `parityPhase` -/
theorem mppCount_word (W kL kH pl ph tv cb : Nat) (tb : Nat → Nat) (z r : Nat)
    (hlh : pl + 2 ^ kL ≤ ph) (hhc : ph + 2 ^ kH ≤ cb) :
    mppCount (mppMsk W kL tv tb) pl ph cb W (2 ^ kL) (2 ^ kH) (Nat.testBit (setRegN z cb W r)) =
      parN W kL kH pl ph tv tb r z := by
  have hrec : ∀ k, k < W → (setRegN z cb W r).testBit (cb + k) = r.testBit k := by
    intro k hk
    rw [testBit_setRegN, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  have hlo : ∀ i, i < 2 ^ kL → (setRegN z cb W r).testBit (pl + i) = z.testBit (pl + i) := by
    intro i hi
    have := Nat.two_pow_pos kH
    rw [testBit_setRegN, if_neg (by omega)]
  have hhi : ∀ j, j < 2 ^ kH → (setRegN z cb W r).testBit (ph + j) = z.testBit (ph + j) := by
    intro j hj
    rw [testBit_setRegN, if_neg (by omega)]
  unfold mppCount
  rw [parN, ← finset_range_sum_eq_list]
  calc (∑ i ∈ Finset.range (2 ^ kL), ∑ j ∈ Finset.range (2 ^ kH), ∑ k ∈ Finset.range W,
        ind (mppMsk W kL tv tb k i j && (setRegN z cb W r).testBit (cb + k) &&
          (setRegN z cb W r).testBit (pl + i) && (setRegN z cb W r).testBit (ph + j)))
      = ∑ i ∈ Finset.range (2 ^ kL), ∑ j ∈ Finset.range (2 ^ kH), ∑ k ∈ Finset.range W,
          bitN r k * (bitN (tb (tripOff W kL tv k + i)) j * bitN z (pl + i) * bitN z (ph + j)) := by
        refine Finset.sum_congr rfl (fun i hi ↦ Finset.sum_congr rfl (fun j hj ↦
          Finset.sum_congr rfl (fun k hk ↦ ?_)))
        rw [hrec k (Finset.mem_range.mp hk), hlo i (Finset.mem_range.mp hi),
          hhi j (Finset.mem_range.mp hj), ind_and4]
        rfl
    _ = ∑ i ∈ Finset.range (2 ^ kL), ∑ k ∈ Finset.range W, ∑ j ∈ Finset.range (2 ^ kH),
          bitN r k * (bitN (tb (tripOff W kL tv k + i)) j * bitN z (pl + i) * bitN z (ph + j)) :=
        Finset.sum_congr rfl (fun i _ ↦ Finset.sum_comm)
    _ = ∑ k ∈ Finset.range W, ∑ i ∈ Finset.range (2 ^ kL), ∑ j ∈ Finset.range (2 ^ kH),
          bitN r k * (bitN (tb (tripOff W kL tv k + i)) j * bitN z (pl + i) * bitN z (ph + j)) :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun k _ ↦ ?_)
        rw [mpfCount, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [Finset.mul_sum]

/-! ### §5 The defines' values -/

theorem maskedPhase_valueD (de : DefEnv)
    (hmp : de.find? (fun p => p.1 == "maskedPhase") =
      some ("maskedPhase", { params := mpfParams, body := mpfPhaseBody }))
    (hbit : de.find? (fun p => p.1 == "bit") =
      some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (A1 A2 A3 A4 A5 A6 : SExpr)
    (kL kH pl ph tOff z : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (h1 : SExpr.evalF de (F + 1) c A1 = (kL : ℂ))
    (h2 : SExpr.evalF de (F + 1) c A2 = (kH : ℂ))
    (h3 : SExpr.evalF de (F + 1) c A3 = (pl : ℂ))
    (h4 : SExpr.evalF de (F + 1) c A4 = (ph : ℂ))
    (h5 : SExpr.evalF de (F + 1) c A5 = (tOff : ℂ))
    (h6 : SExpr.evalF de (F + 1) c A6 = (z : ℂ)) :
    SExpr.evalF de (F + 2) c (.app "maskedPhase" [A1, A2, A3, A4, A5, A6]) =
      (mpfCount kL kH pl ph tOff tb z : ℂ) := by
  rw [evalF_app_any de (F + 1) c "maskedPhase" "maskedPhase" _ _ hmp]
  simp only [List.map_cons, List.map_nil, h1, h2, h3, h4, h5, h6, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append, mpfParams]
  exact mpfPhaseBody_value de hbit F _ ⟨rfl, rfl, rfl, rfl, rfl, harr⟩ rfl

def parityPhaseParams : List String := ["W", "kL", "kH", "ppLow", "ppHigh", "tOff", "r", "z"]

def parityPhaseBody : SExpr :=
  .sum "i" (.var "W")
    ((SExpr.app "bit" [.var "r", .var "i"]).mul
      (SExpr.app "maskedPhase" [.var "kL", .var "kH", .var "ppLow", .var "ppHigh",
        ((SExpr.var "tOff").mul ((SExpr.var "W").mul ((SExpr.lit 2).pow (.var "kL")))).add
          ((SExpr.var "i").mul ((SExpr.lit 2).pow (.var "kL"))), .var "z"]))

theorem parityPhase_valueD (de : DefEnv)
    (hpp : de.find? (fun p => p.1 == "parityPhase") =
      some ("parityPhase", { params := parityPhaseParams, body := parityPhaseBody }))
    (hmp : de.find? (fun p => p.1 == "maskedPhase") =
      some ("maskedPhase", { params := mpfParams, body := mpfPhaseBody }))
    (hbit : de.find? (fun p => p.1 == "bit") =
      some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (G : Nat) (c : Ctx) (A1 A2 A3 A4 A5 A6 A7 A8 : SExpr)
    (W kL kH pl ph tv r z : Nat) (tb : Nat → Nat)
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (h1 : SExpr.evalF de (G + 2) c A1 = (W : ℂ))
    (h2 : SExpr.evalF de (G + 2) c A2 = (kL : ℂ))
    (h3 : SExpr.evalF de (G + 2) c A3 = (kH : ℂ))
    (h4 : SExpr.evalF de (G + 2) c A4 = (pl : ℂ))
    (h5 : SExpr.evalF de (G + 2) c A5 = (ph : ℂ))
    (h6 : SExpr.evalF de (G + 2) c A6 = (tv : ℂ))
    (h7 : SExpr.evalF de (G + 2) c A7 = (r : ℂ))
    (h8 : SExpr.evalF de (G + 2) c A8 = (z : ℂ)) :
    SExpr.evalF de (G + 3) c (.app "parityPhase" [A1, A2, A3, A4, A5, A6, A7, A8]) =
      (parN W kL kH pl ph tv tb r z : ℂ) := by
  rw [evalF_app_any de (G + 2) c "parityPhase" "parityPhase" _ _ hpp]
  simp only [List.map_cons, List.map_nil, h1, h2, h3, h4, h5, h6, h7, h8, List.zip_cons_cons,
    List.zip_nil_right, List.cons_append, List.nil_append, parityPhaseParams]
  set c' : Ctx := { c with vars := [("W", (W : ℂ)), ("kL", (kL : ℂ)), ("kH", (kH : ℂ)),
    ("ppLow", (pl : ℂ)), ("ppHigh", (ph : ℂ)), ("tOff", (tv : ℂ)), ("r", (r : ℂ)),
    ("z", (z : ℂ))] ++ c.vars }
  refine (evalF_sum_nat de (G + 2) c' "i" (.var "W") _ W
    (fun i ↦ bitN r i * mpfCount kL kH pl ph (tripOff W kL tv i) tb z)
    (by rw [evalF_var_any]; exact toN_cast W) (fun i _ ↦ ?_)).trans rfl
  have vr : ∀ (s : String) (x : Nat), (c'.withVar "i" (i : ℂ)).lookupVar s = (x : ℂ) → ∀ fu,
      SExpr.evalF de fu (c'.withVar "i" (i : ℂ)) (.var s) = (x : ℂ) :=
    fun s x h fu ↦ valN_var _ _ _ _ _ h
  have hv : ∀ (s : String) (x : Nat), c'.lookupVar s = (x : ℂ) → s ≠ "i" → ∀ fu,
      SExpr.evalF de fu (c'.withVar "i" (i : ℂ)) (.var s) = (x : ℂ) :=
    fun s x h hs fu ↦ vr s x (lk_ne _ (Ne.symm hs) h) fu
  have hi := vr "i" i (lk_top _ _ _)
  have hkL := hv "kL" kL rfl (by decide)
  have hW := hv "W" W rfl (by decide)
  have harr' : ∀ j, (c'.withVar "i" (i : ℂ)).lookupArr "Tbar" j = ((tb j : Nat) : ℂ) := harr
  exact valN_mul _ _ _ _ _ _ _
    (bit_value_gen de hbit (G + 1) _ _ _ r i (hv "r" r rfl (by decide) _) (hi _))
    (maskedPhase_valueD de hmp hbit G _ _ _ _ _ _ _ kL kH pl ph (tripOff W kL tv i) z tb harr'
      (hkL _) (hv "kH" kH rfl (by decide) _) (hv "ppLow" pl rfl (by decide) _)
      (hv "ppHigh" ph rfl (by decide) _)
      (valN_add _ _ _ _ _ _ _
        (valN_mul _ _ _ _ _ _ _ (hv "tOff" tv rfl (by decide) _)
          (valN_mul _ _ _ _ _ _ _ (hW _) (valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (hkL _))))
        (valN_mul _ _ _ _ _ _ _ (hi _) (valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (hkL _))))
      (hv "z" z rfl (by decide) _))

theorem new_parityPhase_lookup : newDefs.find? (fun p => p.1 == "parityPhase") =
    some ("parityPhase", { params := parityPhaseParams, body := parityPhaseBody }) := rfl

/-! ### §6 The row, and the parsed call -/

/-- the word at record band `r` -/
def mppE : SExpr := .app "setReg" [.var "z", .var "cb", .var "W", .var "r"]

/-- the row's phase -/
def mppS : SExpr :=
  (SExpr.neg (.lit 1)).pow (.app "parityPhase" [.var "W", .var "kL", .var "kH", .var "ppLow",
    .var "ppHigh", .var "tOff", .var "r", .var "z"])

/-- the row at one record band: its α binder alone -/
def mppA : SpecBlock := { newMPP with binders := [("α", none)] }

theorem mpp_binders :
    newMPP.binders = [("r", some ((SExpr.lit 2).pow (.var "W"))), ("α", none)] := rfl
theorem mppA_binders : mppA.binders = [("α", none)] := rfl
theorem mpp_assumes : newMPP.assumes = some { ket := fullKet mppE } := rfl
theorem mpp_ensures : newMPP.ensures = some { ket := phaseKet mppS mppE } := rfl

abbrev mppBinds (dim W kL kH pl ph tv cb : Nat) : List (String × Nat) :=
  [("dim", dim), ("W", W), ("kL", kL), ("kH", kH), ("ppLow", pl), ("ppHigh", ph), ("tOff", tv),
    ("cb", cb)]

theorem mppR_binds {c : Ctx} {dim W kL kH pl ph tv cb : Nat}
    (hc : Binds c (mppBinds dim W kL kH pl ph tv cb)) (r : Nat) :
    Binds (c.withVar "r" (r : ℂ)) (("r", r) :: mppBinds dim W kL kH pl ph tv cb) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact lk_top _ _ _
  · exact (hc.bind "r" (by simp) _) p hp

theorem mppE_value (F : Nat) (cc : Ctx) {dim W kL kH pl ph tv cb r z : Nat}
    (h : Binds cc (("r", r) :: mppBinds dim W kL kH pl ph tv cb))
    (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 3) cc mppE = (setRegN z cb W r : ℂ) :=
  setReg_value newDefs new_setReg_lookup (F + 2) cc _ _ _ _ z cb W r (valN_var _ _ _ _ _ hz)
    (valN_var _ _ _ _ _ (h.get "cb" cb)) (valN_var _ _ _ _ _ (h.get "W" W))
    (valN_var _ _ _ _ _ (h.get "r" r))

theorem mppS_value (F : Nat) (cc : Ctx) {dim W kL kH pl ph tv cb r z : Nat} {tb : Nat → Nat}
    (h : Binds cc (("r", r) :: mppBinds dim W kL kH pl ph tv cb))
    (harr : ∀ j, cc.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hz : cc.lookupVar "z" = (z : ℂ)) :
    SExpr.evalF newDefs (F + 3) cc mppS = (-1 : ℂ) ^ parN W kL kH pl ph tv tb r z := by
  apply valN_pow_neg_one
  exact parityPhase_valueD newDefs new_parityPhase_lookup new_maskedPhase_lookup new_bit_lookup F cc
    _ _ _ _ _ _ _ _ W kL kH pl ph tv r z tb harr
    (valN_var _ _ _ _ _ (h.get "W" W)) (valN_var _ _ _ _ _ (h.get "kL" kL))
    (valN_var _ _ _ _ _ (h.get "kH" kH)) (valN_var _ _ _ _ _ (h.get "ppLow" pl))
    (valN_var _ _ _ _ _ (h.get "ppHigh" ph)) (valN_var _ _ _ _ _ (h.get "tOff" tv))
    (valN_var _ _ _ _ _ (h.get "r" r)) (valN_var _ _ _ _ _ hz)

/-- ★ the grid's action at one record band: every word keeps its value and gains its sign -/
theorem mpp_pairAction (dim W kL kH pl ph tv cb : Nat) (tb : Nat → Nat) (r : Nat)
    (hlh : pl + 2 ^ kL ≤ ph) (hhc : ph + 2 ^ kH ≤ cb) (hcd : cb + W ≤ dim) :
    PairAction (mppCom dim (mppMsk W kL tv tb) pl ph cb W (2 ^ kL) (2 ^ kH))
      (fun z ↦ setRegN z cb W r)
      (fun z ↦ ((-1 : ℂ) ^ parN W kL kH pl ph tv tb r z) • word dim (setRegN z cb W r)) := by
  intro z z' _ _
  have hrec : ∀ x k, k < W → (setRegN x cb W r).testBit (cb + k) = r.testBit k := by
    intro x k hk
    rw [testBit_setRegN, if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]
  rw [word_outer, mpp_pair dim _ pl ph cb W _ _ hlh hhc hcd _ _
      (fun k hk ↦ by rw [hrec z k hk, hrec z' k hk]),
    mppCount_word W kL kH pl ph tv cb tb z r hlh hhc,
    mppCount_word W kL kH pl ph tv cb tb z' r hlh hhc,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, word_outer]
  congr 1
  simp [star_pow]

/-- the requires, decoded -/
theorem mpp_geom (F : Nat) (c : Ctx) {dim W kL kH pl ph tv cb : Nat}
    (hc : Binds c (mppBinds dim W kL kH pl ph tv cb))
    (hr : SProp'.holds newDefs F c newMPP.requires) :
    pl + 2 ^ kL ≤ ph ∧ ph + 2 ^ kH ≤ cb ∧ cb + W ≤ dim :=
  ⟨le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "ppLow" pl))
      (valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get "kL" kL))))
      (valN_var _ _ _ _ _ (hc.get "ppHigh" ph)) hr.1,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "ppHigh" ph))
      (valN_pow _ _ _ _ _ 2 kH (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get "kH" kH))))
      (valN_var _ _ _ _ _ (hc.get "cb" cb)) hr.2.1,
    le_of_holds _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "cb" cb))
      (valN_var _ _ _ _ _ (hc.get "W" W))) (valN_var _ _ _ _ _ (hc.get "dim" dim)) hr.2.2⟩

/-- the requires, from the geometry -/
theorem mpp_req (F : Nat) (c : Ctx) {dim W kL kH pl ph tv cb : Nat}
    (hc : Binds c (mppBinds dim W kL kH pl ph tv cb)) (hlh : pl + 2 ^ kL ≤ ph)
    (hhc : ph + 2 ^ kH ≤ cb) (hcd : cb + W ≤ dim) : SProp'.holds newDefs F c newMPP.requires :=
  ⟨holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "ppLow" pl))
      (valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get "kL" kL))))
      (valN_var _ _ _ _ _ (hc.get "ppHigh" ph)) hlh,
    holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "ppHigh" ph))
      (valN_pow _ _ _ _ _ 2 kH (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get "kH" kH))))
      (valN_var _ _ _ _ _ (hc.get "cb" cb)) hhc,
    holds_le _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ (hc.get "cb" cb))
      (valN_var _ _ _ _ _ (hc.get "W" W))) (valN_var _ _ _ _ _ (hc.get "dim" dim)) hcd⟩

/-- the output column at one record band -/
theorem mpp_phaseCol (F dim W kL kH pl ph tv cb r : Nat) (tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (("r", r) :: mppBinds dim W kL kH pl ph tv cb))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (g : Nat → ℂ) :
    Ket.toVec newDefs (F + 3) (ampCtx c g) dim (phaseKet mppS mppE) =
      outKet dim (fun z ↦ ((-1 : ℂ) ^ parN W kL kH pl ph tv tb r z) • word dim (setRegN z cb W r))
        g := by
  rw [phaseKet_toVec newDefs (F + 3) dim (ampCtx c g) mppS mppE
    (fun z ↦ (-1 : ℂ) ^ parN W kL kH pl ph tv tb r z) (fun z ↦ setRegN z cb W r)
    (hc.get "dim" dim)
    (fun z ↦ mppS_value F _ (hc.word (by simp) g z) harr (wordVar c g z))
    (fun z ↦ mppE_value F _ (hc.word (by simp) g z) (wordVar c g z))]
  exact Finset.sum_congr rfl (fun z _ ↦ by rw [ampCtx_amp])

/-- ★ the row at one record band -/
theorem mpp_blockR (F dim W kL kH pl ph tv cb r : Nat) (tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (("r", r) :: mppBinds dim W kL kH pl ph tv cb))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) :
    Block mppA newDefs (F + 3) c dim
      (mppCom dim (mppMsk W kL tv tb) pl ph cb W (2 ^ kL) (2 ^ kH)) := by
  have hc' : Binds c (mppBinds dim W kL kH pl ph tv cb) :=
    fun p hp ↦ hc p (List.mem_cons_of_mem _ hp)
  exact block_of_pairActionR mppA newDefs (F + 3) dim c _ mppE _ (fun z ↦ setRegN z cb W r)
    (fun z ↦ ((-1 : ℂ) ^ parN W kL kH pl ph tv tb r z) • word dim (setRegN z cb W r))
    mppA_binders mpp_assumes mpp_ensures (hc.get "dim" dim)
    (fun g _ z ↦ mppE_value F _ (hc.word (by simp) g z) (wordVar c g z))
    (fun g _ ↦ mpp_phaseCol F dim W kL kH pl ph tv cb r tb c hc harr g)
    (fun _ _ ↦ phaseKet_wires _ _ dim _ mppS mppE (hc.get "dim" dim))
    (fun g hr ↦ by
      obtain ⟨h1, h2, h3⟩ := mpp_geom _ _ (hc'.amp g) hr
      exact mpp_pairAction dim W kL kH pl ph tv cb tb r h1 h2 h3)

/-- ★★ **`maskedPhaseParity`'s row, on the lowered grid**: at every record band -/
theorem mpp_block (F dim W kL kH pl ph tv cb : Nat) (tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (mppBinds dim W kL kH pl ph tv cb))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) :
    Block newMPP newDefs (F + 3) c dim
      (mppCom dim (mppMsk W kL tv tb) pl ph cb W (2 ^ kL) (2 ^ kH)) := by
  unfold Block
  rw [mpp_binders]
  intro r _
  exact mpp_blockR F dim W kL kH pl ph tv cb r tb _ (mppR_binds hc r) harr

/-- ★ the row's action at every record band, read from the row alone -/
theorem mpp_rowAction (F dim W kL kH pl ph tv cb : Nat) (tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (mppBinds dim W kL kH pl ph tv cb))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (hlh : pl + 2 ^ kL ≤ ph) (hhc : ph + 2 ^ kH ≤ cb) (hcd : cb + W ≤ dim)
    (C : BaseCom dim) (hrow : Block newMPP newDefs (F + 3) c dim C) (r : Nat) (hr : r < 2 ^ W) :
    PairAction C (fun z ↦ setRegN z cb W r)
      (fun z ↦ ((-1 : ℂ) ^ parN W kL kH pl ph tv tb r z) • word dim (setRegN z cb W r)) := by
  have hcr := mppR_binds hc r
  have hcr' : Binds (c.withVar "r" (r : ℂ)) (mppBinds dim W kL kH pl ph tv cb) :=
    fun p hp ↦ hcr p (List.mem_cons_of_mem _ hp)
  have hW : toN (SExpr.evalF newDefs (F + 3) c ((SExpr.lit 2).pow (.var "W"))) = 2 ^ W :=
    valN_toN (valN_pow _ _ _ _ _ 2 W (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (hc.get "W" W)))
  exact pairAction_of_blockR mppA newDefs (F + 3) dim _ C mppE _ _ _ mppA_binders mpp_assumes
    mpp_ensures (hcr.get "dim" dim)
    (fun g _ z ↦ mppE_value F _ (hcr.word (by simp) g z) (wordVar _ g z))
    (fun g _ ↦ mpp_phaseCol F dim W kL kH pl ph tv cb r tb _ hcr harr g)
    (fun _ _ ↦ phaseKet_wires _ _ dim _ mppS mppE (hcr.get "dim" dim))
    (fun g ↦ mpp_req _ _ (hcr'.amp g) hlh hhc hcd)
    (by unfold Block at hrow; rw [mpp_binders] at hrow; exact hrow r (by rw [hW]; exact hr))

theorem foldl_range_congr {dim : Nat} (f g : Nat → BaseCom dim) :
    ∀ n, (∀ k, k < n → f k = g k) →
      (List.range n).foldl (fun a k ↦ Com.useq a (f k)) Com.cskip =
        (List.range n).foldl (fun a k ↦ Com.useq a (g k)) Com.cskip := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih (fun k hk ↦ h k (by omega)), h n (by omega)]

theorem mpp_defines :
    ∃ d : GadgetDef, GadgetEnv.find geGadgets "maskedPhaseParity" = some d
      ∧ d.params = ["W", "kL", "kH", "ppLow", "ppHigh", "tOff", "cb"]
      ∧ d.body =
          Circ.forRange "mL" (.lit 0) (GExpr.pow (.lit 2) (.var "kL"))
            (Circ.forRange "mH" (.lit 0) (GExpr.pow (.lit 2) (.var "kH"))
              (Circ.cifPar "i" (.var "W") (GExpr.add (.var "cb") (.var "i"))
                (GPred.testBit
                  (GExpr.idx "Tbar" (GExpr.add (GExpr.add
                    (GExpr.mul (.var "tOff")
                      (GExpr.mul (.var "W") (GExpr.pow (.lit 2) (.var "kL"))))
                    (GExpr.mul (.var "i") (GExpr.pow (.lit 2) (.var "kL")))) (.var "mL")))
                  (.var "mH"))
                (Circ.ctrl (GExpr.add (.var "ppLow") (.var "mL"))
                  (Circ.Rz (GExpr.add (.var "ppHigh") (.var "mH")) (.lit 0))))) :=
  ⟨_, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
/-- ★ the parsed `maskedPhaseParity` call lowers to the grid of parity cells -/
theorem mpp_lower (dim g : Nat) (aenv : ArrEnv) (eenv venv : VarEnv)
    (W kL kH pl ph tv cb : Nat) (tb : Nat → Nat)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb)) :
    (elabAt geGadgets aenv (g + 7) eenv
        (Circ.call "maskedPhaseParity" [GExpr.lit W, GExpr.lit kL, GExpr.lit kH, GExpr.lit pl,
          GExpr.lit ph, GExpr.lit tv, GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (mppCom dim (mppMsk W kL tv tb) pl ph cb W (2 ^ kL) (2 ^ kH)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := mpp_defines
  have hsub : d.body.substE (d.params.zip
      ([GExpr.lit W, GExpr.lit kL, GExpr.lit kH, GExpr.lit pl, GExpr.lit ph, GExpr.lit tv,
        GExpr.lit cb].map (fun e ↦ GExpr.lit (e.eval eenv aenv))))
      = Circ.forRange "mL" (.lit 0) (GExpr.pow (.lit 2) (.lit kL))
          (Circ.forRange "mH" (.lit 0) (GExpr.pow (.lit 2) (.lit kH))
            (Circ.cifPar "i" (.lit W) (GExpr.add (.lit cb) (.var "i"))
              (GPred.testBit
                (GExpr.idx "Tbar" (GExpr.add (GExpr.add
                  (GExpr.mul (.lit tv) (GExpr.mul (.lit W) (GExpr.pow (.lit 2) (.lit kL))))
                  (GExpr.mul (.var "i") (GExpr.pow (.lit 2) (.lit kL)))) (.var "mL")))
                (.var "mH"))
              (Circ.ctrl (GExpr.add (.lit pl) (.var "mL"))
                (Circ.Rz (GExpr.add (.lit ph) (.var "mH")) (.lit 0))))) := by
    rw [hparams, hbody]; rfl
  rw [show g + 7 = (g + 6) + 1 from rfl,
    FormalRV.QParam.elab_call_idM (genv := geGadgets) (aenv := aenv) (f := g + 6) (env := eenv)
      (h := hfind) (args := [GExpr.lit W, GExpr.lit kL, GExpr.lit kH, GExpr.lit pl,
        GExpr.lit ph, GExpr.lit tv, GExpr.lit cb]) (hm := rfl), hsub,
    show g + 6 = (g + 5) + 1 from rfl, FormalRV.QParam.elab_forRange]
  have hb0 : ((GExpr.pow (.lit 2) (.lit kL)).eval eenv aenv - (GExpr.lit 0).eval eenv aenv)
      = 2 ^ kL := by
    simp [nexpr_eval]
  have hl0 : (GExpr.lit 0).eval eenv aenv = 0 := rfl
  rw [hb0, hl0, mppCom]
  refine FormalRV.QParamSpec.BasisAsc.toBaseCom_unrollAsc_asc aenv venv 0 _ _ (fun i ↦ ?_) _
  rw [show g + 5 = (g + 4) + 1 from rfl, FormalRV.QParam.elab_forRange]
  have hb1 : ((GExpr.pow (.lit 2) (.lit kH)).eval (("mL", 0 + i) :: eenv) aenv
      - (GExpr.lit 0).eval (("mL", 0 + i) :: eenv) aenv) = 2 ^ kH := by
    simp [nexpr_eval]
  have hl1 : (GExpr.lit 0).eval (("mL", 0 + i) :: eenv) aenv = 0 := rfl
  rw [hb1, hl1]
  refine FormalRV.QParamSpec.BasisAsc.toBaseCom_unrollAsc_asc aenv venv 0 _ _ (fun j ↦ ?_) _
  rw [show g + 4 = (g + 3) + 1 from rfl,
    FormalRV.QParam.elab_cifPar_keep (genv := geGadgets) (aenv := aenv) (f := g + 3)
      (env := ("mH", 0 + j) :: ("mL", 0 + i) :: eenv) (h := rfl)]
  have hbody : elabAt geGadgets aenv (g + 3) (("mH", 0 + j) :: ("mL", 0 + i) :: eenv)
      (Circ.ctrl (GExpr.add (.lit pl) (.var "mL"))
        (Circ.Rz (GExpr.add (.lit ph) (.var "mH")) (.lit 0))) =
      Circ.ctrl (GExpr.lit (pl + i)) (Circ.Rz (GExpr.lit (ph + j)) (GExpr.lit 0)) := by
    show Circ.ctrl (GExpr.lit (pl + (0 + i)))
        (Circ.Rz (GExpr.lit (ph + (0 + j))) (GExpr.lit 0)) = _
    rw [Nat.zero_add, Nat.zero_add]
  rw [hbody, FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_cifPar_foldl dim aenv venv 0
    "i" _ _ _ _ rfl (fun _ ↦ czCom dim (pl + i) (ph + j))
    (fun k ↦ FormalRV.QParamSpec.BasisCZ.toBaseCom_cz dim (pl + i) (ph + j) aenv _),
    FormalRV.QParamSpec.BasisAsc.ascCom_eq_foldl]
  congr 1
  have hW : (GExpr.lit W).eval (("mH", 0 + j) :: ("mL", 0 + i) :: eenv) aenv = W := rfl
  rw [hW]
  refine foldl_range_congr _ _ W (fun k hk ↦ ?_)
  rw [FormalRV.QParam.parSel_read "i" _ hk, FormalRV.QParam.parTable_read "i" _ hk]
  have hrec : (GExpr.add (.lit cb) (.var "i")).eval
      (("i", k) :: ("mH", 0 + j) :: ("mL", 0 + i) :: eenv) aenv = cb + k := rfl
  have hsel : (GPred.testBit
      (GExpr.idx "Tbar" (GExpr.add (GExpr.add
        (GExpr.mul (.lit tv) (GExpr.mul (.lit W) (GExpr.pow (.lit 2) (.lit kL))))
        (GExpr.mul (.var "i") (GExpr.pow (.lit 2) (.lit kL)))) (.var "mL")))
      (.var "mH")).eval (("i", k) :: ("mH", 0 + j) :: ("mL", 0 + i) :: eenv) aenv =
      mppMsk W kL tv tb k i j := by
    simp [GPred.eval, nexpr_eval, htb, mppMsk, tripOff]
  rw [hrec, hsel, parCell]

/-- ★★ **`maskedPhaseParity`, the parsed call and its row** -/
theorem mpp_parsedCall (F G dim W kL kH pl ph tv cb : Nat) (tb : Nat → Nat) (c : Ctx)
    (hc : Binds c (mppBinds dim W kL kH pl ph tv cb)) (aenv : ArrEnv)
    (htb : aenv.find? (fun p => p.1 == "Tbar") = some ("Tbar", tb))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ)) (eenv venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 7) eenv
        (Circ.call "maskedPhaseParity" [GExpr.lit W, GExpr.lit kL, GExpr.lit kH, GExpr.lit pl,
          GExpr.lit ph, GExpr.lit tv, GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block newMPP newDefs (F + 3) c dim C :=
  ⟨_, mpp_lower dim G aenv eenv venv W kL kH pl ph tv cb tb htb,
    mpp_block F dim W kL kH pl ph tv cb tb c hc harr⟩

#verify_clean mpf_lower
#verify_clean mpf_blockOf
#verify_clean mpf_rowActionOf
#verify_clean mpp_pair
#verify_clean mppCount_word
#verify_clean parityPhase_valueD
#verify_clean mpp_block
#verify_clean mpp_rowAction
#verify_clean mpp_lower
#verify_clean mpp_parsedCall

end GEFullStatePilot
