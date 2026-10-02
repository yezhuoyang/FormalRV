import FormalRV.Audit.GidneyEkera2021.Semantic.Bindings.QppmBindings
import FormalRV.Audit.GidneyEkera2021.Semantic.Preparation.HoareCopyWindow
import FormalRV.QParamSpec.DefEnvCongr
import FormalRV.QParamSpec.Basis.BasisAct

/-! The canonical copy row retains arbitrary coherence over the entire data register.
Its arithmetic evaluator and cascade channel are reused from the maintained source proof.
This proves the selected source-spec obligation; physical PPM compilation remains separate. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

namespace FormalRV.Audit.GidneyEkera2021.HoareCopyWindowContract

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParam FormalRV.Shor.Program.GateLang
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.DefCongr
open FormalRV.QParamSpec.BasisRail FormalRV.QParamSpec.BasisMulConst
open FormalRV.QParamSpec.BasisTransport
open FormalRV.Shor.ProgramAdapters.CircPairRail
open FormalRV.Audit.GidneyEkera2021.SemanticProof
open FormalRV.Audit.GidneyEkera2021.HoareCopyWindow
open Matrix

private def copyDefinitions : List String :=
  ["copyWindow", "xorBitAt", "copySrc", "copyTgt", "bit"]

private theorem copy_definitions_closed : DefClosedOn geDefs copyDefinitions := by
  intro nm hn d hd x hx
  simp only [copyDefinitions, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [geDefs] at hd
    subst d
    simp_all [SExpr.appsOf, copyDefinitions] <;> tauto

theorem copy_definitions_agree : DefAgreeOn geDefs QppmBindings.defs copyDefinitions := by
  intro nm hn
  simp only [copyDefinitions, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem copy_eval_agrees (fuel : Nat) (e : SExpr)
    (he : CallsWithin copyDefinitions e) (c : Ctx) :
    SExpr.evalF geDefs fuel c e = SExpr.evalF QppmBindings.defs fuel c e :=
  evalF_defEnv_congr geDefs QppmBindings.defs copyDefinitions
    copy_definitions_agree copy_definitions_closed fuel e he c

private def copyValue : SExpr :=
  .app "copyWindow" [.var "w", .var "f", .var "w", .var "yBase", .var "j", .var "addrBase"]

private def fullKet (value : SExpr) : Ket :=
  .sum "f" (.pow (.lit 2) (.var "dim"))
    (.smul (.amp "α" (.var "f")) (.w (.ketE value (.range .q (.lit 0) (.var "dim")))))

theorem parsed_quantum_row :
    QppmBindings.copyWindowTo.spec.binders = [("α", none)] ∧
    QppmBindings.copyWindowTo.spec.assumes = some { ket := fullKet (.var "f") } ∧
    QppmBindings.copyWindowTo.spec.ensures = some { ket := fullKet copyValue } :=
  ⟨rfl, rfl, rfl⟩

private theorem fullKet_toVec (de : DefEnv) (fuel dim width : Nat) (c : Ctx)
    (value : SExpr) (label : Nat → Nat)
    (hd : c.lookupVar "dim" = (width : ℂ))
    (hv : ∀ f : Nat, SExpr.evalF de fuel (c.withVar "f" (f : ℂ)) value = (label f : ℂ)) :
    Ket.toVec de fuel c dim (fullKet value) =
      ∑ f ∈ Finset.range (2 ^ width), c.lookupAmp "α" f •
        f_to_vec dim (writeBits (List.range width) (label f) (fun _ ↦ false)) := by
  rw [fullKet, toVec_sum, evalF_pow_two_var de fuel c "dim" width hd]
  simp only [toN, toI_natCast, Int.toNat_natCast]
  have branch : ∀ f : Nat,
      Ket.toVec de fuel (c.withVar "f" (f : ℂ)) dim
        (.smul (.amp "α" (.var "f")) (.w (.ketE value (.range .q (.lit 0) (.var "dim"))))) =
      c.lookupAmp "α" f •
        f_to_vec dim (writeBits (List.range width) (label f) (fun _ ↦ false)) := by
    intro f
    have hd' : (c.withVar "f" (f : ℂ)).lookupVar "dim" = (width : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hd
    have ha : SExpr.evalF de fuel (c.withVar "f" (f : ℂ)) (.amp "α" (.var "f")) =
        c.lookupAmp "α" f := by
      simp [SExpr.evalF, Ctx.withVar, Ctx.lookupVar, Ctx.lookupAmp,
        toN, toI_natCast]
    rw [toVec_smul, ha, toVec_of_isBasis _ _ _ _ _ rfl]
    congr 2
    simp only [basisOf, wires_range_q de fuel _ (.lit 0) (.var "dim") 0 width
      (by simpa using evalF_lit_any de fuel (c.withVar "f" (f : ℂ)) 0)
      (by simpa only [evalF_var_any] using hd'), Nat.sub_zero, hv f,
      toN, toI_natCast, Int.toNat_natCast]
    simp [strideWires]
  simp [branch, finset_range_sum_eq_list, map_flatMap_singleton]

private theorem copy_value (F w yBase j addrBase : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = (w : ℂ)) (hy : c.lookupVar "yBase" = (yBase : ℂ))
    (hj : c.lookupVar "j" = (j : ℂ)) (ha : c.lookupVar "addrBase" = (addrBase : ℂ))
    (f : Nat) :
    SExpr.evalF QppmBindings.defs (F + 2 * w + 2) (c.withVar "f" (f : ℂ)) copyValue =
      (copyWindowN f w yBase j addrBase w : ℂ) := by
  rw [← copy_eval_agrees _ _ (by simp [CallsWithin, copyValue, SExpr.appsOf, copyDefinitions])]
  apply ge_copyWindow_value f w yBase j addrBase w F
  all_goals
    first | intro fuel | skip
    apply valN_var
    first
    | simpa [Ctx.withVar, Ctx.lookupVar] using hw
    | simpa [Ctx.withVar, Ctx.lookupVar] using hy
    | simpa [Ctx.withVar, Ctx.lookupVar] using hj
    | simpa [Ctx.withVar, Ctx.lookupVar] using ha

private theorem cascade_write (dim w yBase j addrBase f : Nat)
    (hdisj : ∀ i, i < w → ∀ k, k < w → yBase + j * w + i ≠ addrBase + k)
    (hs : yBase + j * w + w ≤ dim) (ht : addrBase + w ≤ dim) :
    cascFold (yBase + j * w) addrBase w
        (writeBits (List.range dim) f (fun _ ↦ false)) =
      writeBits (List.range dim) (copyWindowN f w yBase j addrBase w) (fun _ ↦ false) := by
  rw [cascFold_foldl]
  exact copyWindow_fold_eq dim w yBase j addrBase f hdisj hs ht w le_rfl

/-- The full-register amplitude family obeys the existing cascade channel, including every
off-diagonal term. Geometry is later extracted from this row's actual parsed precondition. -/
theorem coherent_row_padded (F dim width w yBase j addrBase : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = (w : ℂ)) (hy : c.lookupVar "yBase" = (yBase : ℂ))
    (hj : c.lookupVar "j" = (j : ℂ)) (ha : c.lookupVar "addrBase" = (addrBase : ℂ))
    (hd : c.lookupVar "dim" = (width : ℂ)) (hwidth : width ≤ dim)
    (hdisj : ∀ i, i < w → ∀ k, k < w → yBase + j * w + i ≠ addrBase + k)
    (hs : yBase + j * w + w ≤ width) (ht : addrBase + w ≤ width) :
    specTriple QppmBindings.copyWindowTo.spec QppmBindings.defs (F + 2 * w + 2) c dim
      (cascCom dim (yBase + j * w) addrBase w) := by
  rw [specTriple, parsed_quantum_row.1, parsed_quantum_row.2.1, parsed_quantum_row.2.2]
  intro α
  apply satisfiesKetStab_of_eq
  let ca : Ctx := { c with amps := ("α", α) :: c.amps }
  change c_eval (cascCom dim (yBase + j * w) addrBase w)
      (Ket.toVec QppmBindings.defs (F + 2 * w + 2) ca dim (fullKet (.var "f")) *
        (Ket.toVec QppmBindings.defs (F + 2 * w + 2) ca dim (fullKet (.var "f")))ᴴ) =
    Ket.toVec QppmBindings.defs (F + 2 * w + 2) ca dim (fullKet copyValue) *
      (Ket.toVec QppmBindings.defs (F + 2 * w + 2) ca dim (fullKet copyValue))ᴴ
  have hp := fullKet_toVec QppmBindings.defs (F + 2 * w + 2) dim width ca (.var "f") id hd
    (fun f ↦ valN_var _ _ _ _ _ (by simp [Ctx.withVar, Ctx.lookupVar]))
  have hq := fullKet_toVec QppmBindings.defs (F + 2 * w + 2) dim width ca copyValue
    (fun f ↦ copyWindowN f w yBase j addrBase w) hd
    (copy_value F w yBase j addrBase ca hw hy hj ha)
  rw [hp, hq, ← superOf_eq_ket, ← superOf_eq_ket,
    cascade_superposition dim (yBase + j * w) addrBase w (hs.trans hwidth) (ht.trans hwidth)
      (fun i hi ↦ hdisj i hi i hi)]
  congr 1
  funext f
  exact cascade_write width w yBase j addrBase f hdisj hs ht

theorem coherent_row (F dim w yBase j addrBase : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = (w : ℂ)) (hy : c.lookupVar "yBase" = (yBase : ℂ))
    (hj : c.lookupVar "j" = (j : ℂ)) (ha : c.lookupVar "addrBase" = (addrBase : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hdisj : ∀ i, i < w → ∀ k, k < w → yBase + j * w + i ≠ addrBase + k)
    (hs : yBase + j * w + w ≤ dim) (ht : addrBase + w ≤ dim) :
    specTriple QppmBindings.copyWindowTo.spec QppmBindings.defs (F + 2 * w + 2) c dim
      (cascCom dim (yBase + j * w) addrBase w) :=
  coherent_row_padded F dim dim w yBase j addrBase c hw hy hj ha hd le_rfl hdisj hs ht

private theorem src_value (F w yBase j i : Nat) (c : Ctx) (name : String)
    (hw : c.lookupVar "w" = (w : ℂ)) (hy : c.lookupVar "yBase" = (yBase : ℂ))
    (hj : c.lookupVar "j" = (j : ℂ)) (hi : c.lookupVar name = (i : ℂ)) :
    SExpr.evalF QppmBindings.defs (F + 1) c
      (.app "copySrc" [.var "w", .var "yBase", .var "j", .var name]) =
      ((yBase + j * w + i : Nat) : ℂ) := by
  rw [← copy_eval_agrees _ _ (by simp [CallsWithin, SExpr.appsOf, copyDefinitions])]
  exact ge_copySrc_value F c _ _ _ _ w yBase j i
    (valN_var _ _ _ _ _ hw) (valN_var _ _ _ _ _ hy)
    (valN_var _ _ _ _ _ hj) (valN_var _ _ _ _ _ hi)

private theorem tgt_value (F addrBase i : Nat) (c : Ctx) (name : String)
    (ha : c.lookupVar "addrBase" = (addrBase : ℂ)) (hi : c.lookupVar name = (i : ℂ)) :
    SExpr.evalF QppmBindings.defs (F + 1) c
      (.app "copyTgt" [.var "addrBase", .var name]) = ((addrBase + i : Nat) : ℂ) := by
  rw [← copy_eval_agrees _ _ (by simp [CallsWithin, SExpr.appsOf, copyDefinitions])]
  exact ge_copyTgt_value F c _ _ addrBase i (valN_var _ _ _ _ _ ha) (valN_var _ _ _ _ _ hi)

/-- Geometry is read from the selected canonical row rather than supplied as an output law. -/
theorem geometry_of_requires (F dim w yBase j addrBase : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = (w : ℂ)) (hy : c.lookupVar "yBase" = (yBase : ℂ))
    (hj : c.lookupVar "j" = (j : ℂ)) (ha : c.lookupVar "addrBase" = (addrBase : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hp : QppmBindings.copyWindowTo.spec.pre QppmBindings.defs (F + 1) c) :
    (∀ i, i < w → ∀ k, k < w → yBase + j * w + i ≠ addrBase + k) ∧
      yBase + j * w + w ≤ dim ∧ addrBase + w ≤ dim := by
  let ca : Ctx := { c with amps := ("α", fun _ ↦ 0) :: c.amps }
  obtain ⟨_, hdisj, hs, ht⟩ := hp (fun _ ↦ 0)
  have sw := src_value F w yBase j w ca "w" hw hy hj hw
  have tw := tgt_value F addrBase w ca "w" ha hw
  have vd := valN_var QppmBindings.defs (F + 1) ca "dim" dim hd
  change toI (SExpr.evalF QppmBindings.defs (F + 1) ca
      (.app "copySrc" [.var "w", .var "yBase", .var "j", .var "w"])) ≤
      toI (SExpr.evalF QppmBindings.defs (F + 1) ca (.var "dim")) at hs
  change toI (SExpr.evalF QppmBindings.defs (F + 1) ca
      (.app "copyTgt" [.var "addrBase", .var "w"])) ≤
      toI (SExpr.evalF QppmBindings.defs (F + 1) ca (.var "dim")) at ht
  rw [sw, vd, toI_natCast, toI_natCast] at hs
  rw [tw, vd, toI_natCast, toI_natCast] at ht
  refine ⟨?_, by exact_mod_cast hs, by exact_mod_cast ht⟩
  intro i hi k hk
  have hi' : i < toN (SExpr.evalF QppmBindings.defs (F + 1) ca (.var "w")) := by
    simpa only [valN_var QppmBindings.defs (F + 1) ca "w" w hw,
      toN, toI_natCast, Int.toNat_natCast] using hi
  have hwi : (ca.withVar "i" (i : ℂ)).lookupVar "w" = (w : ℂ) := by
    simpa [ca, Ctx.withVar, Ctx.lookupVar] using hw
  have hk' : k < toN (SExpr.evalF QppmBindings.defs (F + 1)
      (ca.withVar "i" (i : ℂ)) (.var "w")) := by
    simpa only [valN_var _ _ _ _ _ hwi, toN, toI_natCast, Int.toNat_natCast] using hk
  have hc := hdisj i hi' k hk'
  let cik := (ca.withVar "i" (i : ℂ)).withVar "i2" (k : ℂ)
  have s := src_value F w yBase j i cik "i"
    (by simpa [cik, ca, Ctx.withVar, Ctx.lookupVar] using hw)
    (by simpa [cik, ca, Ctx.withVar, Ctx.lookupVar] using hy)
    (by simpa [cik, ca, Ctx.withVar, Ctx.lookupVar] using hj)
    (by simp [cik, Ctx.withVar, Ctx.lookupVar])
  have t := tgt_value F addrBase k cik "i2"
    (by simpa [cik, ca, Ctx.withVar, Ctx.lookupVar] using ha)
    (by simp [cik, Ctx.withVar, Ctx.lookupVar])
  change toI (SExpr.evalF QppmBindings.defs (F + 1) cik
      (.app "copySrc" [.var "w", .var "yBase", .var "j", .var "i"])) ≠
      toI (SExpr.evalF QppmBindings.defs (F + 1) cik
        (.app "copyTgt" [.var "addrBase", .var "i2"])) at hc
  rw [s, t, toI_natCast, toI_natCast] at hc
  exact_mod_cast hc

/-- Exact parsed assumes/ensures, under the exact parsed requires and explicit evaluator fuel. -/
theorem correct (F dim w yBase j addrBase : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = (w : ℂ)) (hy : c.lookupVar "yBase" = (yBase : ℂ))
    (hj : c.lookupVar "j" = (j : ℂ)) (ha : c.lookupVar "addrBase" = (addrBase : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hp : QppmBindings.copyWindowTo.spec.pre QppmBindings.defs (F + 2 * w + 2) c) :
    specTriple QppmBindings.copyWindowTo.spec QppmBindings.defs (F + 2 * w + 2) c dim
      (cascCom dim (yBase + j * w) addrBase w) := by
  have hg := geometry_of_requires (F + 2 * w + 1) dim w yBase j addrBase c hw hy hj ha hd hp
  exact coherent_row F dim w yBase j addrBase c hw hy hj ha hd hg.1 hg.2.1 hg.2.2

/-- The existing writer semantics zero-pad the logical source state inside a larger physical
register. Every logical spectator remains present, and the extra wires are not source inputs. -/
theorem correct_padded (F dim width w yBase j addrBase : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = (w : ℂ)) (hy : c.lookupVar "yBase" = (yBase : ℂ))
    (hj : c.lookupVar "j" = (j : ℂ)) (ha : c.lookupVar "addrBase" = (addrBase : ℂ))
    (hd : c.lookupVar "dim" = (width : ℂ)) (hwidth : width ≤ dim)
    (hp : QppmBindings.copyWindowTo.spec.pre QppmBindings.defs (F + 2 * w + 2) c) :
    specTriple QppmBindings.copyWindowTo.spec QppmBindings.defs (F + 2 * w + 2) c dim
      (cascCom dim (yBase + j * w) addrBase w) := by
  have hg := geometry_of_requires (F + 2 * w + 1) width w yBase j addrBase c hw hy hj ha hd hp
  exact coherent_row_padded F dim width w yBase j addrBase c hw hy hj ha hd hwidth
    hg.1 hg.2.1 hg.2.2

/-- The command in the semantic theorem is obtained from the actual parsed source gadget.
The canonical row is used unchanged; the PPM compiler's verification fields are not assumed. -/
theorem parsed_source_call_meets_row (F G dim w yBase j addrBase : Nat) (c : Ctx)
    (hw : c.lookupVar "w" = (w : ℂ)) (hy : c.lookupVar "yBase" = (yBase : ℂ))
    (hj : c.lookupVar "j" = (j : ℂ)) (ha : c.lookupVar "addrBase" = (addrBase : ℂ))
    (hd : c.lookupVar "dim" = (dim : ℂ))
    (hp : QppmBindings.copyWindowTo.spec.pre QppmBindings.defs (F + 2 * w + 2) c)
    (aenv : ArrEnv) (env venv : VarEnv) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets aenv (G + 3) env
        (Circ.call "copyWindowTo" [.lit w, .lit yBase, .lit j, .lit addrBase] MapExpr.idM)).toBaseCom
          aenv dim venv 0 = some C ∧
      specTriple QppmBindings.copyWindowTo.spec QppmBindings.defs (F + 2 * w + 2) c dim C :=
  ⟨_, parsed_window_lower dim w yBase j addrBase G aenv env venv,
    correct F dim w yBase j addrBase c hw hy hj ha hd hp⟩

/-- A separated one-bit copy is admitted by the exact canonical precondition. -/
theorem requires_is_satisfiable :
    ∃ c : Ctx, QppmBindings.copyWindowTo.spec.pre QppmBindings.defs 4 c := by
  let c : Ctx := { vars := [("dim", ((2 : Nat) : ℂ)), ("w", ((1 : Nat) : ℂ)),
    ("yBase", ((0 : Nat) : ℂ)), ("j", ((0 : Nat) : ℂ)), ("addrBase", ((1 : Nat) : ℂ))] }
  refine ⟨c, ?_⟩
  intro α
  let ca : Ctx := { c with amps := ("α", α) :: c.amps }
  refine ⟨?_, ?_, ?_, ?_⟩
  · change toI (SExpr.evalF QppmBindings.defs 4 ca (.lit 0)) <
      toI (SExpr.evalF QppmBindings.defs 4 ca (.var "w"))
    rw [valN_lit, valN_var QppmBindings.defs 4 ca "w" 1 rfl]
    norm_num [toI]
  · intro i hi k hk
    change i < toN (SExpr.evalF QppmBindings.defs 4 ca (.var "w")) at hi
    rw [valN_var QppmBindings.defs 4 ca "w" 1 rfl] at hi
    norm_num [toN, toI] at hi
    have hi0 : i = 0 := by omega
    subst i
    change k < toN (SExpr.evalF QppmBindings.defs 4
      (ca.withVar "i" ((0 : Nat) : ℂ)) (.var "w")) at hk
    rw [valN_var QppmBindings.defs 4 (ca.withVar "i" ((0 : Nat) : ℂ)) "w" 1 rfl] at hk
    norm_num [toN, toI] at hk
    have hk0 : k = 0 := by omega
    subst k
    let cik := (ca.withVar "i" ((0 : Nat) : ℂ)).withVar "i2" ((0 : Nat) : ℂ)
    change toI (SExpr.evalF QppmBindings.defs 4 cik
        (.app "copySrc" [.var "w", .var "yBase", .var "j", .var "i"])) ≠
      toI (SExpr.evalF QppmBindings.defs 4 cik
        (.app "copyTgt" [.var "addrBase", .var "i2"]))
    rw [src_value 3 1 0 0 0 cik "i" rfl rfl rfl rfl,
      tgt_value 3 1 0 cik "i2" rfl rfl]
    norm_num [toI]
  · change toI (SExpr.evalF QppmBindings.defs 4 ca
        (.app "copySrc" [.var "w", .var "yBase", .var "j", .var "w"])) ≤
      toI (SExpr.evalF QppmBindings.defs 4 ca (.var "dim"))
    rw [src_value 3 1 0 0 1 ca "w" rfl rfl rfl rfl,
      valN_var QppmBindings.defs 4 ca "dim" 2 rfl]
    norm_num [toI]
  · change toI (SExpr.evalF QppmBindings.defs 4 ca
        (.app "copyTgt" [.var "addrBase", .var "w"])) ≤
      toI (SExpr.evalF QppmBindings.defs 4 ca (.var "dim"))
    rw [tgt_value 3 1 1 ca "w" rfl rfl, valN_var QppmBindings.defs 4 ca "dim" 2 rfl] <;>
      norm_num [toI]

#verify_clean copy_definitions_agree
#verify_clean parsed_quantum_row
#verify_clean fullKet_toVec
#verify_clean copy_value
#verify_clean cascade_write
#verify_clean coherent_row
#verify_clean coherent_row_padded
#verify_clean correct
#verify_clean correct_padded
#verify_clean parsed_source_call_meets_row
#verify_clean requires_is_satisfiable

end FormalRV.Audit.GidneyEkera2021.HoareCopyWindowContract
