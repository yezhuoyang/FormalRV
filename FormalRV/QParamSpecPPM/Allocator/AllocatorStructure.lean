import FormalRV.QParamSpecPPM.Semantics.Obligation

/-!
# Structural equations for the existing fresh allocator

These lemmas expose `allocCircAt`'s actual state transitions for a compiler induction. They
introduce no allocator, expression evaluator, or quantum semantics. In particular, these
equations do not prove slot disjointness: loop-width stability, freshness, record-map validity,
and physical gadget correctness remain premises of the semantic induction.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpecPPM.AllocatorStructure

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.ToCirc

/-- Sequential allocation passes both the returned slot counter and the updated record map. -/
theorem alloc_app_of (ab mb ma off base : GExpr) (cm : CMap) (a b : QParamPPMAST)
    (ca cb : Circ) (base₁ base₂ : GExpr) (cm₁ cm₂ : CMap)
    (ha : allocCircAt ab mb ma off base cm a = some (ca, base₁, cm₁))
    (hb : allocCircAt ab mb ma off base₁ cm₁ b = some (cb, base₂, cm₂)) :
    allocCircAt ab mb ma off base cm (.app a b) = some (.seq ca cb, base₂, cm₂) := by
  simp only [allocCircAt, ha, hb, Option.map_some]

/-- A successful sequence exposes the exact intermediate allocator state; the second half
cannot be interpreted again at slot zero or with an empty record map. -/
theorem alloc_app_some_iff (ab mb ma off base : GExpr) (cm : CMap) (a b : QParamPPMAST)
    (c : Circ) (base₂ : GExpr) (cm₂ : CMap) :
    allocCircAt ab mb ma off base cm (.app a b) = some (c, base₂, cm₂) ↔
      ∃ (ca : Circ) (base₁ : GExpr) (cm₁ : CMap) (cb : Circ),
        allocCircAt ab mb ma off base cm a = some (ca, base₁, cm₁) ∧
        allocCircAt ab mb ma off base₁ cm₁ b = some (cb, base₂, cm₂) ∧
        c = .seq ca cb := by
  constructor
  · intro h
    simp only [allocCircAt] at h
    rcases ha : allocCircAt ab mb ma off base cm a with _ | ⟨ca, base₁, cm₁⟩
    · simp only [ha, reduceCtorEq] at h
    · simp only [ha, Option.map_eq_some_iff] at h
      obtain ⟨⟨cb, base', cm'⟩, hb, heq⟩ := h
      cases heq
      exact ⟨ca, base₁, cm₁, cb, rfl, hb, rfl⟩
  · rintro ⟨ca, base₁, cm₁, cb, ha, hb, rfl⟩
    exact alloc_app_of ab mb ma off base cm a b ca cb base₁ base₂ cm₁ cm₂ ha hb

/-- The emitter's smart sequencing only removes an actual syntactic `nop`. -/
theorem alloc_appS_cases (ab mb ma off base : GExpr) (cm : CMap) (a b : QParamPPMAST) :
    allocCircAt ab mb ma off base cm (a.appS b) =
      if a = .nop then allocCircAt ab mb ma off base cm b
      else if b = .nop then allocCircAt ab mb ma off base cm a
      else allocCircAt ab mb ma off base cm (.app a b) := by
  cases a <;> cases b <;> simp [QParamPPMAST.appS]

/-- Placement changes data offsets while retaining the same resource origins and map. -/
theorem alloc_embed (ab mb ma off base offset : GExpr) (cm : CMap) (p : QParamPPMAST) :
    allocCircAt ab mb ma off base cm (.embed offset p) =
      allocCircAt ab mb ma (.add off offset) base cm p := rfl

/-- Source classical controls use their declared record wire. -/
theorem alloc_cond_c_of (ab mb ma off base record : GExpr) (cm : CMap) (p : QParamPPMAST)
    (c : Circ) (base' : GExpr) (cm' : CMap)
    (hb : allocCircAt ab mb ma off base cm p = some (c, base', cm')) :
    allocCircAt ab mb ma off base cm (.cond ⟨record, .c⟩ p) =
      some (.cif record c, base', cm') := by
  simp only [allocCircAt, hb, Option.map_some]

/-- A resource-record control reads precisely the wire found in the incoming record map. -/
theorem alloc_cond_m_of (ab mb ma off base record wire : GExpr) (cm : CMap)
    (p : QParamPPMAST) (c : Circ) (base' : GExpr) (cm' : CMap)
    (hlookup : (cm.find? (fun e => e.1 == record)).map Prod.snd = some wire)
    (hb : allocCircAt ab mb ma off base cm p = some (c, base', cm')) :
    allocCircAt ab mb ma off base cm (.cond ⟨record, .m⟩ p) =
      some (.cif wire c, base', cm') := by
  simp only [allocCircAt, hlookup, hb, Option.map_some]

/-- Missing resource-record bindings are refused, not silently assigned to wire zero. -/
theorem alloc_cond_m_unbound (ab mb ma off base record : GExpr) (cm : CMap)
    (p : QParamPPMAST) (hlookup : cm.find? (fun e => e.1 == record) = none) :
    allocCircAt ab mb ma off base cm (.cond ⟨record, .m⟩ p) = none := by
  simp only [allocCircAt, hlookup, Option.map_none]

/-- Both branches reserve slots. The second starts after the first, but each receives the
incoming record map; neither branch's updated map escapes. -/
theorem alloc_ite_of (ab mb ma off base : GExpr) (cm : CMap) (guard : GPred)
    (a b : QParamPPMAST) (ca cb : Circ) (base₁ base₂ : GExpr) (cm₁ cm₂ : CMap)
    (ha : allocCircAt ab mb ma off base cm a = some (ca, base₁, cm₁))
    (hb : allocCircAt ab mb ma off base₁ cm b = some (cb, base₂, cm₂)) :
    allocCircAt ab mb ma off base cm (.ite guard a b) =
      some (.ite guard ca cb, base₂, cm) := by
  simp only [allocCircAt, ha, hb, Option.map_some]

/-- The ascending body uses the checked binder-independent record pitch. Its updated map
does not escape the loop. The layout premise is a check of the actual allocator. -/
theorem alloc_forRange_of (ab mb ma off base : GExpr) (cm : CMap) (v : String)
    (lo hi : GExpr) (p : QParamPPMAST) (c : Circ) (bodyNext : GExpr) (bodyMap : CMap)
    (layout : recordLayoutOK v hi p = true)
    (hb : allocCircAt ab mb ma off
      (.add base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth p)))) cm p =
        some (c, bodyNext, bodyMap)) :
    allocCircAt ab mb ma off base cm (.forRange v lo hi p) =
      some (.forRange v lo hi c,
        .add base (.mul (.sub hi lo) (recordPitch v hi (mWidth p))), cm) := by
  simp only [allocCircAt, layout, Bool.not_true, Bool.false_eq_true, ite_false,
    hb, Option.map_some]

/-- The head-loop form uses the same actual trip-indexed slot formula. -/
theorem alloc_forRangeH_of (ab mb ma off base : GExpr) (cm : CMap) (v : String)
    (lo hi : GExpr) (p : QParamPPMAST) (c : Circ) (bodyNext : GExpr) (bodyMap : CMap)
    (layout : recordLayoutOK v hi p = true)
    (hb : allocCircAt ab mb ma off
      (.add base (.mul (.sub (.var v) lo) (recordPitch v hi (mWidth p)))) cm p =
        some (c, bodyNext, bodyMap)) :
    allocCircAt ab mb ma off base cm (.forRangeH v lo hi p) =
      some (.forRangeH v lo hi c,
        .add base (.mul (.sub hi lo) (recordPitch v hi (mWidth p))), cm) := by
  simp only [allocCircAt, layout, Bool.not_true, Bool.false_eq_true, ite_false,
    hb, Option.map_some]

/-- Descending iteration uses the same checked record pitch. -/
theorem alloc_forRangeDown_of (ab mb ma off base : GExpr) (cm : CMap) (v : String)
    (hi : GExpr) (p : QParamPPMAST) (c : Circ) (bodyNext : GExpr) (bodyMap : CMap)
    (layout : recordLayoutOK v hi p = true)
    (hb : allocCircAt ab mb ma off
      (.add base (.mul (.var v) (recordPitch v hi (mWidth p)))) cm p =
      some (c, bodyNext, bodyMap)) :
    allocCircAt ab mb ma off base cm (.forRangeDown v hi p) =
      some (.forRangeDown v hi c,
        .add base (.mul hi (recordPitch v hi (mWidth p))), cm) := by
  simp only [allocCircAt, layout, Bool.not_true, Bool.false_eq_true, ite_false,
    hb, Option.map_some]

/-- Expose the fresh allocator's actual output behind the public circuit adapter. -/
theorem toCircFresh_some_iff (ab mb ma : GExpr) (p : QParamPPMAST) (c : Circ) :
    toCircFresh ab mb ma p = some c ↔
      ∃ next cm, allocCircAt ab mb ma (.lit 0) (.lit 0) [] p = some (c, next, cm) := by
  simp only [toCircFresh, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨c', next, cm⟩, h, heq⟩
    cases heq
    exact ⟨next, cm, h⟩
  · rintro ⟨next, cm, h⟩
    exact ⟨(c, next, cm), h, rfl⟩

/-- Successful `ppmDenote` factors through the existing inliner, allocator, and source circuit
lowering. This is a pin of the real adapter, not a new interpretation. -/
theorem ppmDenote_some_iff (genv : PPMGadgetEnv) (ifuel : Nat) (aenv : ArrEnv)
    (dim : Nat) (ab mb ma : GExpr) (env : VarEnv) (p : QParamPPMAST) (C : BaseCom dim) :
    Obligation.ppmDenote genv ifuel aenv dim ab mb ma env p = some C ↔
      ∃ (c : Circ) (next : GExpr) (cm : CMap),
        allocCircAt ab mb ma (.lit 0) (.lit 0) [] (inlineCalls genv ifuel p) =
          some (c, next, cm) ∧ c.toBaseCom aenv dim env 0 = some C := by
  simp only [Obligation.ppmDenote, Option.bind_eq_some_iff, toCircFreshInlined,
    toCircFresh_some_iff]
  constructor
  · rintro ⟨c, ⟨next, cm, ha⟩, hc⟩
    exact ⟨c, next, cm, ha, hc⟩
  · rintro ⟨c, next, cm, ha, hc⟩
    exact ⟨c, ⟨next, cm, ha⟩, hc⟩

#print axioms alloc_app_some_iff
#print axioms alloc_forRange_of
#print axioms ppmDenote_some_iff

end FormalRV.QParamSpecPPM.AllocatorStructure
