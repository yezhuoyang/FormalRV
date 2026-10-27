import FormalRV.Audit.Gidney2025.Semantic.Readout.Fourier.HoareQftMeasureSteps
import FormalRV.QParamSpec.Hoare.Record.RecordRelativePlacement

/-! # `gQftMeasure`'s PARSED COLUMNS, EVALUATED

The five columns of `spec gQftMeasure`, pinned to the parse (§0), and their meaning on the
row's instance: the guard gives the geometry (§1), the bands give the wires (§2), the parsed
`qftReadPhase`/`wordRev`/amplitude expressions evaluate to the numbers of
`HoareQftMeasureState` (§3), the writers write the labels `lab` (§4), and the two kets are the
state family's vectors at stage `0` and stage `w` (§5).  Nothing here is a channel fact. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Gidney2025.HoareQftMeasureValues

open FormalRV.Framework FormalRV.Framework.BaseCom Matrix
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.QParamSpec.BasisRail
open ResourceProof (gDefs gQftReq gBit_app_value)
open HoareReadoutContracts (evalF_div_any)
open HoareQftMeasureState
open HoareQftMeasureSteps (S amp nrm)

/-! ## §0 THE PARSE, PINNED -/

def rail0B : Band := .strided .q (.var "gradBase")
  ((SExpr.var "gradBase").add ((SExpr.lit 3).mul (.var "g"))) (.lit 3)
def rail1B : Band := .strided .q ((SExpr.var "gradBase").add (.lit 1))
  (((SExpr.var "gradBase").add ((SExpr.lit 3).mul (.var "g"))).add (.lit 1)) (.lit 3)
def rail2B : Band := .strided .q ((SExpr.var "gradBase").add (.lit 2))
  (((SExpr.var "gradBase").add ((SExpr.lit 3).mul (.var "g"))).add (.lit 2)) (.lit 3)
def dataB : Band := .range .q (.var "base") ((SExpr.var "base").add (.var "w"))
def recB : Band := .range .q (.var "cb")
  (((SExpr.var "cb").add (.var "w")).add
    (((SExpr.var "w").sub (.lit 1)).mul ((SExpr.var "g").sub (.lit 1))))
def slotB : Band := .range .c ((SExpr.var "cb").sub (.var "top"))
  (((SExpr.var "cb").add (.var "w")).sub (.var "top"))

def phaseE : SExpr := .app "qftReadPhase" [.var "w", .var "g", .var "r", .var "x"]
def revE : SExpr := .app "wordRev" [.var "w", .var "r"]

def inAmp : SExpr :=
  (SExpr.omega ((SExpr.neg phaseE).sub (.var "k")) ((SExpr.lit 2).pow (.var "g"))).div
    ((SExpr.sqrt ((SExpr.lit 2).pow (.var "w"))).mul (.sqrt ((SExpr.lit 2).pow (.var "g"))))
def inWriter : Writer :=
  .tensor (.tensor (.tensor (.tensor (.ketConst false rail0B) (.ketE (.var "k") rail1B))
    (.ketConst false rail2B)) (.ketE (.var "x") dataB)) (.ketConst false recB)
def inputKet : Ket :=
  .sum "x" ((SExpr.lit 2).pow (.var "w"))
    (.sum "k" ((SExpr.lit 2).pow (.var "g")) (.smul inAmp (.w inWriter)))

def outAmp : SExpr :=
  (SExpr.omega (SExpr.neg (.var "k")) ((SExpr.lit 2).pow (.var "g"))).div
    (.sqrt ((SExpr.lit 2).pow (.var "g")))
def outWriter : Writer :=
  .tensor (.tensor (.tensor (.ketConst false rail0B) (.ketE (.var "k") rail1B))
    (.ketConst false rail2B)) (.ketE revE dataB)
def outputKet : Ket := .sum "k" ((SExpr.lit 2).pow (.var "g")) (.smul outAmp (.w outWriter))

theorem unit_pin : gQftReq.unit = "gQftMeasure" := rfl
/-- 2026-09-30: the parsed row is now the spectator-framed coherent family (`∀ r < 2^w . ∀α`,
a `given` record, `outcomes none`), proved in `QftFramedRow`; the earlier basis-level
`assumes`/`ensures`/`outcomes` pins were removed. `inputKet`/`outputKet` describe one member. -/
theorem binders_shape :
    gQftReq.binders = [("r", some ((SExpr.lit 2).pow (.var "w"))), ("α", none)] := rfl
theorem requires_shape : gQftReq.requires =
    .and (.cmp .lt (.lit 0) (.var "w"))
      (.and (.cmp .le (.lit 2) (.var "g"))
        (.and (.or (.cmp .le ((SExpr.var "gradBase").add ((SExpr.lit 3).mul (.var "g"))) (.var "base"))
            (.and (.cmp .le ((SExpr.var "base").add (.var "w")) (.var "gradBase"))
              (.cmp .le ((SExpr.var "gradBase").add ((SExpr.lit 3).mul (.var "g"))) (.var "top"))))
          (.and (.cmp .le ((SExpr.var "base").add (.var "w")) (.var "top"))
            (.and (.cmp .le (.var "top") (.var "dim"))
              (.and (.cmp .le (((SExpr.var "cb").add (.var "w")).add
                  (((SExpr.var "w").sub (.lit 1)).mul ((SExpr.var "g").sub (.lit 1))))
                  (.var "dim"))
                (.cmp .le (.var "top") (.var "cb"))))))) := rfl

/-- the two parsed defines the columns call -/
def phaseBody : SExpr :=
  .sum "u" (.var "w")
    (.mul (.app "bit" [.var "x", ((SExpr.var "w").sub (.lit 1)).sub (.var "u")])
      (.add (.mul (.app "bit" [.var "r", .var "u"])
          ((SExpr.lit 2).pow ((SExpr.var "g").sub (.lit 1))))
        (.sum "d" (.min (.var "g") ((SExpr.var "u").add (.lit 1)))
          (.iteCmp .eq (.var "d") (.lit 0) (.lit 0)
            (.mul (.app "bit" [.var "r", (SExpr.var "u").sub (.var "d")])
              ((SExpr.lit 2).pow (((SExpr.var "g").sub (.var "d")).sub (.lit 1))))))))

theorem qftReadPhase_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "qftReadPhase") = some ("qftReadPhase", d)
      ∧ d.params = ["w", "g", "r", "x"] ∧ d.body = phaseBody :=
  ⟨_, rfl, rfl, rfl⟩

def revBody : SExpr :=
  .sum "i" (.var "n")
    (.mul (.app "bit" [.var "x", .var "i"])
      ((SExpr.lit 2).pow (((SExpr.var "n").sub (.lit 1)).sub (.var "i"))))

theorem wordRev_lookup :
    ∃ d : Defn, gDefs.find? (fun p => p.1 == "wordRev") = some ("wordRev", d)
      ∧ d.params = ["n", "x"] ∧ d.body = revBody :=
  ⟨_, rfl, rfl, rfl⟩

/-! ## §1 THE GUARD IS THE GEOMETRY -/

def names : List String := ["base", "w", "gradBase", "g", "cb", "dim", "top"]

structure RowCtx (v : String → Nat) (c : Ctx) : Prop where
  values : ∀ name ∈ names, c.lookupVar name = (v name : ℂ)
  record_base : c.recBase = v "top"

theorem RowCtx.bind {v : String → Nat} {c : Ctx} (h : RowCtx v c)
    (name : String) (hn : name ∉ names) (z : ℂ) : RowCtx v (c.withVar name z) := by
  refine ⟨?_, h.record_base⟩
  intro x hx
  rw [lookupVar_withVar_ne' _ _ _ _ (by intro he; subst x; exact hn hx)]
  exact h.values x hx

theorem row_context (F : Nat) (v : String → Nat)
    (env : FormalRV.Shor.Program.GateLang.VarEnv)
    (hv : ∀ n ∈ names,
      (blockCtx gQftReq gDefs F (v "dim") env).lookupVar n = (v n : ℂ)) :
    RowCtx v (blockCtx gQftReq gDefs F (v "dim") env) := by
  refine ⟨hv, ?_⟩
  have ht := valN_toN (valN_var gDefs F
    (blockCtx gQftReq gDefs F (v "dim") env) "top" _ (hv _ (by simp [names])))
  have hq : gQftReq.qWidth = some (.var "top") := rfl
  simpa only [blockCtx, Ctx.recBase, hq, SExpr.evalF, Ctx.lookupVar] using ht

/-- the instance a row context names, at outcome `r` -/
def inst (v : String → Nat) (r : Nat) : Inst :=
  { dim := v "dim", base := v "base", w := v "w", gradBase := v "gradBase", g := v "g",
    cb := v "cb", r := r }

theorem hv (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) (s : String)
    (hs : s ∈ names) : SExpr.evalF gDefs F c (.var s) = (v s : ℂ) :=
  valN_var _ _ _ _ _ (hc.values s hs)

theorem geo_of_requires (F : Nat) (v : String → Nat) (c : Ctx) (hc : RowCtx v c) (r : Nat)
    (hr : r < 2 ^ v "w") (hreq : SProp'.holds gDefs F c gQftReq.requires) : Geo (inst v r) := by
  rw [requires_shape] at hreq
  obtain ⟨h1, h2, h3, h5, h6, h7, h8⟩ := hreq
  have hw : 0 < v "w" := lt_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _)
    (hv F v c hc "w" (by simp [names])) h1
  have hg : 2 ≤ v "g" := le_of_holds _ _ _ _ _ _ _ (valN_lit _ _ _ _)
    (hv F v c hc "g" (by simp [names])) h2
  have hgb : v "gradBase" + 3 * v "g" ≤ v "base" ∨
      (v "base" + v "w" ≤ v "gradBase" ∧ v "gradBase" + 3 * v "g" ≤ v "top") := by
    rcases h3 with h4 | ⟨h4a, h4b⟩
    · exact Or.inl (le_of_holds _ _ _ _ _ _ _
        (valN_add _ _ _ _ _ _ _ (hv F v c hc "gradBase" (by simp [names]))
          (valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ _) (hv F v c hc "g" (by simp [names]))))
        (hv F v c hc "base" (by simp [names])) h4)
    · exact Or.inr ⟨le_of_holds _ _ _ _ _ _ _
          (valN_add _ _ _ _ _ _ _ (hv F v c hc "base" (by simp [names]))
            (hv F v c hc "w" (by simp [names])))
          (hv F v c hc "gradBase" (by simp [names])) h4a,
        le_of_holds _ _ _ _ _ _ _
          (valN_add _ _ _ _ _ _ _ (hv F v c hc "gradBase" (by simp [names]))
            (valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ _) (hv F v c hc "g" (by simp [names]))))
          (hv F v c hc "top" (by simp [names])) h4b⟩
  have hbt : v "base" + v "w" ≤ v "top" := le_of_holds _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _ (hv F v c hc "base" (by simp [names]))
      (hv F v c hc "w" (by simp [names]))) (hv F v c hc "top" (by simp [names])) h5
  have hcd : v "cb" + v "w" + (v "w" - 1) * (v "g" - 1) ≤ v "dim" := le_of_holds _ _ _ _ _ _ _
    (valN_add _ _ _ _ _ _ _
      (valN_add _ _ _ _ _ _ _ (hv F v c hc "cb" (by simp [names]))
        (hv F v c hc "w" (by simp [names])))
      (valN_mul _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (hv F v c hc "w" (by simp [names])) (valN_lit _ _ _ _) (by omega))
        (valN_sub _ _ _ _ _ _ _ (hv F v c hc "g" (by simp [names])) (valN_lit _ _ _ _)
          (by omega))))
    (hv F v c hc "dim" (by simp [names])) h7
  have htc : v "top" ≤ v "cb" := le_of_holds _ _ _ _ _ _ _
    (hv F v c hc "top" (by simp [names])) (hv F v c hc "cb" (by simp [names])) h8
  exact ⟨hw, hg, by
      show v "gradBase" + 3 * v "g" ≤ v "base" ∨
        (v "base" + v "w" ≤ v "gradBase" ∧ v "gradBase" + 3 * v "g" ≤ v "cb")
      omega, by show v "base" + v "w" ≤ v "cb"; omega, hcd, hr⟩

/-! ## §2 THE BANDS ARE THE WIRES -/

section wires
variable (Q : Inst) (F : Nat) (c : Ctx)
  (hw : c.lookupVar "w" = (Q.w : ℂ)) (hg : c.lookupVar "g" = (Q.g : ℂ))
  (hgb : c.lookupVar "gradBase" = (Q.gradBase : ℂ)) (hbase : c.lookupVar "base" = (Q.base : ℂ))
  (hcb : c.lookupVar "cb" = (Q.cb : ℂ))

include hgb hg in
theorem rail0_wires : Band.wires gDefs F c rail0B = strideWires Q.gradBase 3 Q.g := by
  rw [rail0B, wires_strided_q gDefs F c _ _ _ Q.gradBase (Q.gradBase + 3 * Q.g) 3
    (valN_var _ _ _ _ _ hgb)
    (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hgb)
      (valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hg)))
    (valN_lit _ _ _ _) (by norm_num)]
  congr 1; omega

include hgb hg in
theorem rail1_wires : Band.wires gDefs F c rail1B = strideWires (Q.gradBase + 1) 3 Q.g := by
  rw [rail1B, wires_strided_q gDefs F c _ _ _ (Q.gradBase + 1) (Q.gradBase + 3 * Q.g + 1) 3
    (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hgb) (valN_lit _ _ _ _))
    (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hgb)
      (valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hg))) (valN_lit _ _ _ _))
    (valN_lit _ _ _ _) (by norm_num)]
  congr 1; omega

include hgb hg in
theorem rail2_wires : Band.wires gDefs F c rail2B = strideWires (Q.gradBase + 2) 3 Q.g := by
  rw [rail2B, wires_strided_q gDefs F c _ _ _ (Q.gradBase + 2) (Q.gradBase + 3 * Q.g + 2) 3
    (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hgb) (valN_lit _ _ _ _))
    (valN_add _ _ _ _ _ _ _ (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hgb)
      (valN_mul _ _ _ _ _ _ _ (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hg))) (valN_lit _ _ _ _))
    (valN_lit _ _ _ _) (by norm_num)]
  congr 1; omega

include hbase hw in
theorem data_wires : Band.wires gDefs F c dataB = strideWires Q.base 1 Q.w := by
  rw [dataB, wires_range_q gDefs F c _ _ Q.base (Q.base + Q.w) (valN_var _ _ _ _ _ hbase)
    (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hbase) (valN_var _ _ _ _ _ hw))]
  congr 1; omega

include hcb hw hg in
theorem rec_wires (hw1 : 1 ≤ Q.w) (hg1 : 1 ≤ Q.g) :
    Band.wires gDefs F c recB = strideWires Q.cb 1 (Q.w + (Q.w - 1) * (Q.g - 1)) := by
  rw [recB, wires_range_q gDefs F c _ _ Q.cb (Q.cb + Q.w + (Q.w - 1) * (Q.g - 1))
    (valN_var _ _ _ _ _ hcb)
    (valN_add _ _ _ _ _ _ _
      (valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hcb) (valN_var _ _ _ _ _ hw))
      (valN_mul _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hw) (valN_lit _ _ _ _) hw1)
        (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hg) (valN_lit _ _ _ _) hg1)))]
  congr 1; omega

include hcb hw in
theorem slot_wires (htop : c.lookupVar "top" = (c.recBase : ℂ))
    (hrec : c.recBase ≤ Q.cb) :
    Band.wires gDefs F c slotB = (List.range Q.w).map (fun j ↦ Q.cb + j) := by
  have hb := valN_var gDefs F c "cb" _ hcb
  have ht := valN_var gDefs F c "top" _ htop
  have hhi := valN_add gDefs F c _ _ _ _ hb (valN_var _ _ _ _ _ hw)
  have hlo := valN_sub gDefs F c _ _ _ _ hb ht hrec
  have hhi' := valN_sub gDefs F c _ _ _ _ hhi ht (by omega)
  have he := FormalRV.QParamSpec.Hoare.RecordPlacement.relative_range_wires
    gDefs F c _ _ Q.cb Q.w hrec (valN_toN hlo) (valN_toN hhi')
  simpa [slotB, strideWires] using he

end wires

/-- every wire the `assumes` names -/
def allW (Q : Inst) : List Nat :=
  strideWires Q.gradBase 3 Q.g ++ strideWires (Q.gradBase + 1) 3 Q.g ++
    strideWires (Q.gradBase + 2) 3 Q.g ++ strideWires Q.base 1 Q.w ++
    strideWires Q.cb 1 (Q.w + (Q.w - 1) * (Q.g - 1))

/-- every wire the `ensures` names -/
def outW (Q : Inst) : List Nat :=
  strideWires Q.gradBase 3 Q.g ++ strideWires (Q.gradBase + 1) 3 Q.g ++
    strideWires (Q.gradBase + 2) 3 Q.g ++ strideWires Q.base 1 Q.w

/-- the parsed values, transported through the binder contexts -/
structure Vals (Q : Inst) (c : Ctx) : Prop where
  w : c.lookupVar "w" = (Q.w : ℂ)
  g : c.lookupVar "g" = (Q.g : ℂ)
  gradBase : c.lookupVar "gradBase" = (Q.gradBase : ℂ)
  base : c.lookupVar "base" = (Q.base : ℂ)
  cb : c.lookupVar "cb" = (Q.cb : ℂ)
  r : c.lookupVar "r" = (Q.r : ℂ)

theorem Vals.bind {Q : Inst} {c : Ctx} (h : Vals Q c) (name : String)
    (hn : name ≠ "w" ∧ name ≠ "g" ∧ name ≠ "gradBase" ∧ name ≠ "base" ∧ name ≠ "cb" ∧
      name ≠ "r") (z : ℂ) : Vals Q (c.withVar name z) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hn
  exact ⟨by rw [lookupVar_withVar_ne' _ _ _ _ h1]; exact h.w,
    by rw [lookupVar_withVar_ne' _ _ _ _ h2]; exact h.g,
    by rw [lookupVar_withVar_ne' _ _ _ _ h3]; exact h.gradBase,
    by rw [lookupVar_withVar_ne' _ _ _ _ h4]; exact h.base,
    by rw [lookupVar_withVar_ne' _ _ _ _ h5]; exact h.cb,
    by rw [lookupVar_withVar_ne' _ _ _ _ h6]; exact h.r⟩

theorem Vals.x {Q : Inst} {c : Ctx} (h : Vals Q c) (z : ℂ) : Vals Q (c.withVar "x" z) :=
  h.bind "x" (by decide) z

theorem Vals.k {Q : Inst} {c : Ctx} (h : Vals Q c) (z : ℂ) : Vals Q (c.withVar "k" z) :=
  h.bind "k" (by decide) z

theorem mem_wires_sum (de : DefEnv) (F : Nat) (c : Ctx) (v : String) (bd : SExpr) (k : Ket)
    (n : Nat) (hn : toN (SExpr.evalF de F c bd) = n) (q : Nat) :
    q ∈ Ket.wires de F c (.sum v bd k) ↔
      ∃ j : ℕ, j < n ∧ q ∈ Ket.wires de F (c.withVar v ((j : ℕ) : ℂ)) k := by
  simp only [Ket.wires, hn, List.bind_eq_flatMap, List.pure_def, List.mem_flatMap, List.mem_range,
    List.mem_singleton]
  constructor
  · rintro ⟨z, ⟨a, ha, rfl⟩, hq⟩; exact ⟨a, ha, hq⟩
  · rintro ⟨a, ha, hq⟩; exact ⟨(a : ℂ), ⟨a, ha, rfl⟩, hq⟩

theorem wires_smul (de : DefEnv) (F : Nat) (c : Ctx) (e : SExpr) (k : Ket) :
    Ket.wires de F c (.smul e k) = Ket.wires de F c k := rfl

theorem wires_w (de : DefEnv) (F : Nat) (c : Ctx) (x : Writer) :
    Ket.wires de F c (.w x) = Writer.wires de F c x := rfl

theorem inWriter_wires (Q : Inst) (G : Geo Q) (F : Nat) (c : Ctx) (h : Vals Q c) :
    Writer.wires gDefs F c inWriter = allW Q := by
  have hw1 : 1 ≤ Q.w := G.w_pos
  have hg1 : 1 ≤ Q.g := by have := G.g2; omega
  show Band.wires gDefs F c rail0B ++ Band.wires gDefs F c rail1B ++ Band.wires gDefs F c rail2B ++
    Band.wires gDefs F c dataB ++ Band.wires gDefs F c recB = _
  rw [rail0_wires Q F c h.g h.gradBase, rail1_wires Q F c h.g h.gradBase,
    rail2_wires Q F c h.g h.gradBase, data_wires Q F c h.w h.base,
    rec_wires Q F c h.w h.g h.cb hw1 hg1]
  rfl

theorem outWriter_wires (Q : Inst) (F : Nat) (c : Ctx) (h : Vals Q c) :
    Writer.wires gDefs F c outWriter = outW Q := by
  show Band.wires gDefs F c rail0B ++ Band.wires gDefs F c rail1B ++ Band.wires gDefs F c rail2B ++
    Band.wires gDefs F c dataB = _
  rw [rail0_wires Q F c h.g h.gradBase, rail1_wires Q F c h.g h.gradBase,
    rail2_wires Q F c h.g h.gradBase, data_wires Q F c h.w h.base]
  rfl

theorem mem_input_wires (Q : Inst) (G : Geo Q) (F : Nat) (c : Ctx) (h : Vals Q c) (q : Nat) :
    q ∈ Ket.wires gDefs F c inputKet ↔ q ∈ allW Q := by
  have hbw : toN (SExpr.evalF gDefs F c ((SExpr.lit 2).pow (.var "w"))) = 2 ^ Q.w :=
    valN_toN (valN_pow _ _ _ _ _ 2 Q.w (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h.w))
  have hbg : ∀ z : ℂ, toN (SExpr.evalF gDefs F (c.withVar "x" z) ((SExpr.lit 2).pow (.var "g")))
      = 2 ^ Q.g := fun z ↦
    valN_toN (valN_pow _ _ _ _ _ 2 Q.g (valN_lit _ _ _ _) (valN_var _ _ _ _ _ (h.x z).g))
  rw [inputKet, mem_wires_sum gDefs F c "x" _ _ (2 ^ Q.w) hbw]
  constructor
  · rintro ⟨a, _, hq⟩
    rw [mem_wires_sum gDefs F _ "k" _ _ (2 ^ Q.g) (hbg _)] at hq
    obtain ⟨b, _, hq⟩ := hq
    rw [wires_smul, wires_w, inWriter_wires Q G F _ ((h.x _).k _)] at hq
    exact hq
  · intro hq
    refine ⟨0, Nat.two_pow_pos _, ?_⟩
    rw [mem_wires_sum gDefs F _ "k" _ _ (2 ^ Q.g) (hbg _)]
    refine ⟨0, Nat.two_pow_pos _, ?_⟩
    rw [wires_smul, wires_w, inWriter_wires Q G F _ ((h.x _).k _)]
    exact hq

theorem mem_output_wires (Q : Inst) (F : Nat) (c : Ctx) (h : Vals Q c) (q : Nat) :
    q ∈ Ket.wires gDefs F c outputKet ↔ q ∈ outW Q := by
  have hbg : toN (SExpr.evalF gDefs F c ((SExpr.lit 2).pow (.var "g"))) = 2 ^ Q.g :=
    valN_toN (valN_pow _ _ _ _ _ 2 Q.g (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h.g))
  rw [outputKet, mem_wires_sum gDefs F c "k" _ _ (2 ^ Q.g) hbg]
  constructor
  · rintro ⟨a, _, hq⟩
    rw [wires_smul, wires_w, outWriter_wires Q F _ (h.k _)] at hq
    exact hq
  · intro hq
    refine ⟨0, Nat.two_pow_pos _, ?_⟩
    rw [wires_smul, wires_w, outWriter_wires Q F _ (h.k _)]
    exact hq

theorem mem_strideWires (a st n q : Nat) :
    q ∈ strideWires a st n ↔ ∃ j, j < n ∧ q = a + st * j := by
  simp only [strideWires, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem outside_of_not_mem (Q : Inst) (q : Nat) (hq : q ∉ allW Q) :
    HoareQftMeasureLowering.Outside Q.base Q.w Q.gradBase Q.g Q.cb q := by
  simp only [allW, List.mem_append, mem_strideWires, not_or, not_exists, not_and] at hq
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, hd⟩, hr⟩ := hq
  refine ⟨fun i hi he ↦ ?_, fun i hi he ↦ hd i hi (by omega), fun i hi he ↦ hr i hi (by omega)⟩
  rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h | h | h
  · exact h0 (i / 3) (by omega) (by omega)
  · exact h1 (i / 3) (by omega) (by omega)
  · exact h2 (i / 3) (by omega) (by omega)

theorem out_sub (Q : Inst) (q : Nat) (hq : q ∈ outW Q) : q ∈ allW Q := by
  simp only [outW, List.mem_append] at hq
  simp only [allW, List.mem_append]
  tauto

theorem slot_mem (Q : Inst) (i : Nat) (hi : i < Q.w) : Q.cb + i ∈ allW Q := by
  simp only [allW, List.mem_append, mem_strideWires]
  right
  exact ⟨i, by omega, by ring⟩

theorem rec_not_out (Q : Inst) (G : Geo Q) (i : Nat) : Q.cb + i ∉ outW Q := by
  have := G.grad_sep; have := G.base_cb
  simp only [outW, List.mem_append, mem_strideWires, not_or, not_exists, not_and]
  refine ⟨⟨⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩, fun j hj ↦ ?_⟩, fun j hj ↦ ?_⟩ <;> omega

/-! ## §3 THE NUMBERS -/

theorem evalF_omega (de : DefEnv) (F : Nat) (c : Ctx) (a b : SExpr) :
    SExpr.evalF de F c (.omega a b) =
      if SExpr.evalF de F c b = 0 then 1
      else Complex.exp (2 * (Real.pi : ℂ) * Complex.I * SExpr.evalF de F c a /
        SExpr.evalF de F c b) := by
  simp only [SExpr.evalF]

theorem evalF_sqrt (de : DefEnv) (F : Nat) (c : Ctx) (a : SExpr) :
    SExpr.evalF de F c (.sqrt a) = ((Real.sqrt (SExpr.evalF de F c a).re : ℝ) : ℂ) := by
  simp only [SExpr.evalF]

/-- the parsed `qftReadPhase` body is `P 0` -/
theorem phase_body_value (Q : Inst) (F : Nat) (c : Ctx) (x : Nat)
    (hw : c.lookupVar "w" = (Q.w : ℂ)) (hg : c.lookupVar "g" = (Q.g : ℂ))
    (hr : c.lookupVar "r" = (Q.r : ℂ)) (hx : c.lookupVar "x" = (x : ℂ)) (hg1 : 1 ≤ Q.g) :
    SExpr.evalF gDefs (F + 1) c phaseBody = ((P Q 0 x : ℕ) : ℂ) := by
  unfold phaseBody
  rw [valN_sum gDefs (F + 1) c "u" (.var "w") _ Q.w
    (fun u ↦ HoareQftMeasureState.bitN x (Q.w - 1 - u) * term Q u)
    (valN_var _ _ _ _ _ hw) ?_]
  · rw [foldl_range_add_eq_sum]
    unfold P
    simp only [Nat.sub_zero, Nat.zero_add]
  · intro u hu
    have hwu : (c.withVar "u" ((u : ℕ) : ℂ)).lookupVar "w" = (Q.w : ℂ) := by
      rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hw
    have hgu : (c.withVar "u" ((u : ℕ) : ℂ)).lookupVar "g" = (Q.g : ℂ) := by
      rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hg
    have hru : (c.withVar "u" ((u : ℕ) : ℂ)).lookupVar "r" = (Q.r : ℂ) := by
      rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hr
    have hxu : (c.withVar "u" ((u : ℕ) : ℂ)).lookupVar "x" = (x : ℂ) := by
      rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hx
    have huu : (c.withVar "u" ((u : ℕ) : ℂ)).lookupVar "u" = (u : ℂ) :=
      lookupVar_withVar_shadows _ _ _
    refine valN_mul gDefs (F + 1) _ _ _ _ _
      (gBit_app_value F _ _ _ x (Q.w - 1 - u) (valN_var _ _ _ _ _ hxu)
        (valN_sub _ _ _ _ _ _ _
          (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hwu) (valN_lit _ _ _ _) (by omega))
          (valN_var _ _ _ _ _ huu) (by omega))) ?_
    refine valN_add gDefs (F + 1) _ _ _ _ _
      (valN_mul _ _ _ _ _ _ _
        (gBit_app_value F _ _ _ Q.r u (valN_var _ _ _ _ _ hru) (valN_var _ _ _ _ _ huu))
        (valN_pow _ _ _ _ _ 2 (Q.g - 1) (valN_lit _ _ _ _)
          (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hgu) (valN_lit _ _ _ _) hg1))) ?_
    unfold a
    rw [← foldl_range_add_eq_sum]
    refine valN_sum gDefs (F + 1) _ "d" _ _ (min Q.g (u + 1))
      (fun d ↦ if d = 0 then 0 else HoareQftMeasureState.bitN Q.r (u - d) * 2 ^ (Q.g - d - 1)) ?_ ?_
    · rw [evalF_min_any, valN_var _ _ _ _ _ hgu,
        valN_add _ _ _ _ _ _ _ (valN_var _ _ _ _ _ huu) (valN_lit _ _ _ _)]
      simp only [Complex.natCast_re]
      by_cases hle : Q.g ≤ u + 1
      · rw [if_pos (by exact_mod_cast hle)]
        exact_mod_cast (min_eq_left hle).symm
      · rw [if_neg (by exact_mod_cast hle)]
        exact_mod_cast (min_eq_right (by omega)).symm
    · intro d hd
      have hdg : d < Q.g := lt_of_lt_of_le hd (Nat.min_le_left _ _)
      have hdu : d ≤ u := by have := lt_of_lt_of_le hd (Nat.min_le_right _ _); omega
      have hgd : ((c.withVar "u" ((u : ℕ) : ℂ)).withVar "d" ((d : ℕ) : ℂ)).lookupVar "g" =
          (Q.g : ℂ) := by
        rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hgu
      have hrd : ((c.withVar "u" ((u : ℕ) : ℂ)).withVar "d" ((d : ℕ) : ℂ)).lookupVar "r" =
          (Q.r : ℂ) := by
        rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hru
      have hud : ((c.withVar "u" ((u : ℕ) : ℂ)).withVar "d" ((d : ℕ) : ℂ)).lookupVar "u" =
          (u : ℂ) := by
        rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact huu
      have hdd : ((c.withVar "u" ((u : ℕ) : ℂ)).withVar "d" ((d : ℕ) : ℂ)).lookupVar "d" =
          (d : ℂ) := lookupVar_withVar_shadows _ _ _
      refine valN_iteCmp_eq gDefs (F + 1) _ _ _ _ _ d 0 _ (valN_var _ _ _ _ _ hdd)
        (valN_lit _ _ _ _) (fun h0 ↦ ?_) (fun hne ↦ ?_)
      · dsimp only
        rw [if_pos h0]; exact valN_lit _ _ _ _
      · dsimp only
        rw [if_neg hne]
        exact valN_mul _ _ _ _ _ _ _
          (gBit_app_value F _ _ _ Q.r (u - d) (valN_var _ _ _ _ _ hrd)
            (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hud) (valN_var _ _ _ _ _ hdd) hdu))
          (valN_pow _ _ _ _ _ 2 (Q.g - d - 1) (valN_lit _ _ _ _)
            (valN_sub _ _ _ _ _ _ _
              (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hgd) (valN_var _ _ _ _ _ hdd)
                (by omega))
              (valN_lit _ _ _ _) (by omega)))

theorem phase_value (Q : Inst) (F : Nat) (c : Ctx) (x : Nat)
    (hw : c.lookupVar "w" = (Q.w : ℂ)) (hg : c.lookupVar "g" = (Q.g : ℂ))
    (hr : c.lookupVar "r" = (Q.r : ℂ)) (hx : c.lookupVar "x" = (x : ℂ)) (hg1 : 1 ≤ Q.g) :
    SExpr.evalF gDefs (F + 2) c phaseE = ((P Q 0 x : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qftReadPhase_lookup
  rw [phaseE, evalF_app_any gDefs (F + 1) c "qftReadPhase" "qftReadPhase" _ d hfind, hparams,
    hbody]
  have hwe : SExpr.evalF gDefs (F + 1) c (.var "w") = (Q.w : ℂ) := valN_var _ _ _ _ _ hw
  have hge : SExpr.evalF gDefs (F + 1) c (.var "g") = (Q.g : ℂ) := valN_var _ _ _ _ _ hg
  have hre : SExpr.evalF gDefs (F + 1) c (.var "r") = (Q.r : ℂ) := valN_var _ _ _ _ _ hr
  have hxe : SExpr.evalF gDefs (F + 1) c (.var "x") = (x : ℂ) := valN_var _ _ _ _ _ hx
  refine phase_body_value Q F _ x ?_ ?_ ?_ ?_ hg1
  · simp [Ctx.lookupVar, hwe]
  · simp [Ctx.lookupVar, hge]
  · simp [Ctx.lookupVar, hre]
  · simp [Ctx.lookupVar, hxe]

/-- the reversed outcome word: bit `j` reads `r_{w-1-j}` -/
def revN (Q : Inst) : Nat :=
  ∑ i ∈ Finset.range Q.w, HoareQftMeasureState.bitN Q.r i * 2 ^ (Q.w - 1 - i)

theorem revN_eq (Q : Inst) :
    revN Q = ∑ j ∈ Finset.range Q.w, if Q.r.testBit (Q.w - 1 - j) then 2 ^ j else 0 := by
  unfold revN
  rw [← Finset.sum_range_reflect (fun i ↦ HoareQftMeasureState.bitN Q.r i * 2 ^ (Q.w - 1 - i))
    Q.w]
  refine Finset.sum_congr rfl (fun i hi ↦ ?_)
  rw [Finset.mem_range] at hi
  unfold HoareQftMeasureState.bitN
  rw [show Q.w - 1 - (Q.w - 1 - i) = i by omega]
  split <;> simp

theorem revN_testBit (Q : Inst) (j : Nat) (hj : j < Q.w) :
    (revN Q).testBit j = Q.r.testBit (Q.w - 1 - j) := by
  rw [revN_eq, testBit_sum_ite, decide_eq_true hj, Bool.true_and]

theorem rev_body_value (Q : Inst) (F : Nat) (c : Ctx) (hn : c.lookupVar "n" = (Q.w : ℂ))
    (hx : c.lookupVar "x" = (Q.r : ℂ)) (hw1 : 1 ≤ Q.w) :
    SExpr.evalF gDefs (F + 1) c revBody = ((revN Q : ℕ) : ℂ) := by
  unfold revBody revN
  rw [← foldl_range_add_eq_sum]
  refine valN_sum gDefs (F + 1) c "i" _ _ Q.w
    (fun i ↦ HoareQftMeasureState.bitN Q.r i * 2 ^ (Q.w - 1 - i)) (valN_var _ _ _ _ _ hn) ?_
  intro i hi
  have hni : (c.withVar "i" ((i : ℕ) : ℂ)).lookupVar "n" = (Q.w : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hn
  have hxi : (c.withVar "i" ((i : ℕ) : ℂ)).lookupVar "x" = (Q.r : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact hx
  have hii : (c.withVar "i" ((i : ℕ) : ℂ)).lookupVar "i" = (i : ℂ) :=
    lookupVar_withVar_shadows _ _ _
  refine valN_mul _ _ _ _ _ _ _
    (gBit_app_value F _ _ _ Q.r i (valN_var _ _ _ _ _ hxi) (valN_var _ _ _ _ _ hii))
    (valN_pow _ _ _ _ _ 2 (Q.w - 1 - i) (valN_lit _ _ _ _)
      (valN_sub _ _ _ _ _ _ _
        (valN_sub _ _ _ _ _ _ _ (valN_var _ _ _ _ _ hni) (valN_lit _ _ _ _) hw1)
        (valN_var _ _ _ _ _ hii) (by omega)))

theorem rev_value (Q : Inst) (F : Nat) (c : Ctx) (hw : c.lookupVar "w" = (Q.w : ℂ))
    (hr : c.lookupVar "r" = (Q.r : ℂ)) (hw1 : 1 ≤ Q.w) :
    SExpr.evalF gDefs (F + 2) c revE = ((revN Q : ℕ) : ℂ) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := wordRev_lookup
  rw [revE, evalF_app_any gDefs (F + 1) c "wordRev" "wordRev" _ d hfind, hparams, hbody]
  have hwe : SExpr.evalF gDefs (F + 1) c (.var "w") = (Q.w : ℂ) := valN_var _ _ _ _ _ hw
  have hre : SExpr.evalF gDefs (F + 1) c (.var "r") = (Q.r : ℂ) := valN_var _ _ _ _ _ hr
  refine rev_body_value Q F _ ?_ ?_ hw1
  · simp [Ctx.lookupVar, hwe]
  · simp [Ctx.lookupVar, hre]

theorem two_pow_cast_ne (n : Nat) : (((2 ^ n : ℕ) : ℂ)) ≠ 0 := by
  exact_mod_cast (Nat.two_pow_pos n).ne'

/-- the parsed input amplitude is `amp 0` -/
theorem inAmp_value (Q : Inst) (F : Nat) (c : Ctx) (x k : Nat)
    (hw : c.lookupVar "w" = (Q.w : ℂ)) (hg : c.lookupVar "g" = (Q.g : ℂ))
    (hr : c.lookupVar "r" = (Q.r : ℂ)) (hx : c.lookupVar "x" = (x : ℂ))
    (hk : c.lookupVar "k" = (k : ℂ)) (hg1 : 1 ≤ Q.g) :
    SExpr.evalF gDefs (F + 2) c inAmp = amp Q 0 x k := by
  unfold amp nrm ω
  rw [inAmp, evalF_div_any, evalF_omega, evalF_sub_any, evalF_neg_any,
    phase_value Q F c x hw hg hr hx hg1, evalF_var_any, hk, evalF_mul_any, evalF_sqrt, evalF_sqrt,
    valN_pow gDefs (F + 2) c _ _ 2 Q.g (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hg),
    valN_pow gDefs (F + 2) c _ _ 2 Q.w (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw),
    if_neg (two_pow_cast_ne Q.g), div_eq_mul_one_div]
  simp only [Nat.sub_zero, Complex.natCast_re]
  push_cast
  ring_nf

/-- the parsed output amplitude is `amp w` -/
theorem outAmp_value (Q : Inst) (F : Nat) (c : Ctx) (k : Nat)
    (hg : c.lookupVar "g" = (Q.g : ℂ)) (hk : c.lookupVar "k" = (k : ℂ)) :
    SExpr.evalF gDefs (F + 2) c outAmp = amp Q Q.w 0 k := by
  unfold amp nrm ω
  rw [P_top Q Q.w le_rfl, outAmp, evalF_div_any, evalF_omega, evalF_neg_any, evalF_var_any, hk,
    evalF_sqrt, valN_pow gDefs (F + 2) c _ _ 2 Q.g (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hg),
    if_neg (two_pow_cast_ne Q.g), div_eq_mul_one_div]
  simp only [Nat.sub_self, pow_zero, Real.sqrt_one, Complex.ofReal_one, one_mul, Nat.cast_zero,
    neg_zero, zero_sub, Complex.natCast_re]
  push_cast
  ring_nf

/-! ## §4 THE WRITERS WRITE THE LABELS -/

/-- the `ensures` label: the final label with the outcome records forgotten -/
def labE (Q : Inst) (k : Nat) : Nat → Bool :=
  fun i ↦ if Q.cb ≤ i ∧ i < Q.cb + Q.w then false else lab Q Q.w Q.w 0 k i

theorem in_basis (Q : Inst) (G : Geo Q) (F : Nat) (c : Ctx) (h : Vals Q c) (x k : Nat)
    (hk : c.lookupVar "k" = (k : ℂ)) (hx : c.lookupVar "x" = (x : ℂ)) :
    basisOf gDefs F c inWriter (fun _ ↦ false) = lab Q 0 0 x k := by
  have hgb := G.grad_sep; have hbc := G.base_cb
  have hw1 : 1 ≤ Q.w := G.w_pos
  have hg1 : 1 ≤ Q.g := by have := G.g2; omega
  have e0 := rail0_wires Q F c h.g h.gradBase
  have e1 := rail1_wires Q F c h.g h.gradBase
  have e2 := rail2_wires Q F c h.g h.gradBase
  have ed := data_wires Q F c h.w h.base
  have er := rec_wires Q F c h.w h.g h.cb hw1 hg1
  have hkN : toN (SExpr.evalF gDefs F c (.var "k")) = k := valN_toN (valN_var _ _ _ _ _ hk)
  have hxN : toN (SExpr.evalF gDefs F c (.var "x")) = x := valN_toN (valN_var _ _ _ _ _ hx)
  have step1 : basisOf gDefs F c (.tensor (.ketConst false rail0B) (.ketE (.var "k") rail1B))
      (fun _ ↦ false) = writeBits (strideWires (Q.gradBase + 1) 3 Q.g) k (fun _ ↦ false) := by
    show basisOf gDefs F c (.ketE (.var "k") rail1B)
      (basisOf gDefs F c (.ketConst false rail0B) (fun _ ↦ false)) = _
    rw [basisOf_ketConst_of_agrees gDefs F c false rail0B _ (fun _ _ ↦ rfl)]
    simp only [basisOf, e1, hkN]
  have hf1 : ∀ w ∈ strideWires (Q.gradBase + 2) 3 Q.g,
      writeBits (strideWires (Q.gradBase + 1) 3 Q.g) k (fun _ ↦ false) w = false := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := (mem_strideWires _ _ _ _).mp hw
    rw [writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by omega)]
  have step2 : basisOf gDefs F c (.tensor (.tensor (.ketConst false rail0B)
      (.ketE (.var "k") rail1B)) (.ketConst false rail2B)) (fun _ ↦ false) =
      writeBits (strideWires (Q.gradBase + 1) 3 Q.g) k (fun _ ↦ false) := by
    rw [basisOf_tensor_ketConst_of_agrees _ _ _ _ _ _ _ (by rw [step1, e2]; exact hf1), step1]
  have step3 : basisOf gDefs F c (.tensor (.tensor (.tensor (.ketConst false rail0B)
      (.ketE (.var "k") rail1B)) (.ketConst false rail2B)) (.ketE (.var "x") dataB))
      (fun _ ↦ false) = writeBits (strideWires Q.base 1 Q.w) x
        (writeBits (strideWires (Q.gradBase + 1) 3 Q.g) k (fun _ ↦ false)) := by
    show basisOf gDefs F c (.ketE (.var "x") dataB) (basisOf gDefs F c _ (fun _ ↦ false)) = _
    rw [step2]
    simp only [basisOf, ed, hxN]
  have hf3 : ∀ w ∈ strideWires Q.cb 1 (Q.w + (Q.w - 1) * (Q.g - 1)),
      writeBits (strideWires Q.base 1 Q.w) x
        (writeBits (strideWires (Q.gradBase + 1) 3 Q.g) k (fun _ ↦ false)) w = false := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := (mem_strideWires _ _ _ _).mp hw
    rw [writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by omega),
      writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by omega)]
  rw [inWriter, basisOf_tensor_ketConst_of_agrees _ _ _ _ _ _ _ (by rw [step3, er]; exact hf3),
    step3]
  funext i
  rcases classify Q G i with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ |
    ⟨j, hj, rfl⟩ | ho
  · rw [lab_rail0 Q G _ _ _ _ _ hj, writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by
        unfold rail0; omega),
      writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by unfold rail0; omega)]
  · rw [lab_rail1 Q _ _ _ _ _ hj, writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by
        unfold rail1; omega),
      show rail1 Q j = Q.gradBase + 1 + 3 * j by unfold rail1; ring,
      writeBits_stride_at _ _ _ (by norm_num) _ _ _ hj]
  · rw [lab_rail2 Q G _ _ _ _ _ hj, writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by
        unfold rail2; omega),
      writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by unfold rail2; omega)]
  · rw [lab_data_lo Q G _ _ _ _ _ (by omega), show Q.base + j = Q.base + 1 * j by ring,
      writeBits_stride_at _ _ _ (by norm_num) _ _ _ hj]
  · rw [lab_zero Q _ _ _ _ _ (fun i hi ↦ by omega) (fun i hi ↦ by omega)
      (fun i hi ↦ by omega),
      writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by omega),
      writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by omega)]
  · rw [lab_zero Q _ _ _ _ _ ho.grad ho.data (fun i hi ↦ by omega),
      writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by have := ho.data i hi; omega),
      writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by
        have := ho.grad (1 + 3 * i) (by omega); omega)]

theorem out_basis (Q : Inst) (G : Geo Q) (F : Nat) (c : Ctx) (h : Vals Q c) (k : Nat)
    (hk : c.lookupVar "k" = (k : ℂ)) :
    basisOf gDefs (F + 2) c outWriter (fun _ ↦ false) = labE Q k := by
  have hgb := G.grad_sep; have hbc := G.base_cb
  have hw1 : 1 ≤ Q.w := G.w_pos
  have e0 := rail0_wires Q (F + 2) c h.g h.gradBase
  have e1 := rail1_wires Q (F + 2) c h.g h.gradBase
  have e2 := rail2_wires Q (F + 2) c h.g h.gradBase
  have ed := data_wires Q (F + 2) c h.w h.base
  have hkN : toN (SExpr.evalF gDefs (F + 2) c (.var "k")) = k :=
    valN_toN (valN_var _ _ _ _ _ hk)
  have hrN : toN (SExpr.evalF gDefs (F + 2) c revE) = revN Q :=
    valN_toN (rev_value Q F c h.w h.r hw1)
  have step1 : basisOf gDefs (F + 2) c (.tensor (.ketConst false rail0B) (.ketE (.var "k") rail1B))
      (fun _ ↦ false) = writeBits (strideWires (Q.gradBase + 1) 3 Q.g) k (fun _ ↦ false) := by
    show basisOf gDefs (F + 2) c (.ketE (.var "k") rail1B)
      (basisOf gDefs (F + 2) c (.ketConst false rail0B) (fun _ ↦ false)) = _
    rw [basisOf_ketConst_of_agrees gDefs (F + 2) c false rail0B _ (fun _ _ ↦ rfl)]
    simp only [basisOf, e1, hkN]
  have hf1 : ∀ w ∈ strideWires (Q.gradBase + 2) 3 Q.g,
      writeBits (strideWires (Q.gradBase + 1) 3 Q.g) k (fun _ ↦ false) w = false := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := (mem_strideWires _ _ _ _).mp hw
    rw [writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by omega)]
  have step2 : basisOf gDefs (F + 2) c (.tensor (.tensor (.ketConst false rail0B)
      (.ketE (.var "k") rail1B)) (.ketConst false rail2B)) (fun _ ↦ false) =
      writeBits (strideWires (Q.gradBase + 1) 3 Q.g) k (fun _ ↦ false) := by
    rw [basisOf_tensor_ketConst_of_agrees _ _ _ _ _ _ _ (by rw [step1, e2]; exact hf1), step1]
  rw [outWriter]
  show basisOf gDefs (F + 2) c (.ketE revE dataB) (basisOf gDefs (F + 2) c _ (fun _ ↦ false)) = _
  rw [step2]
  simp only [basisOf, ed, hrN]
  funext i
  rcases classify Q G i with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ |
    ⟨j, hj, rfl⟩ | ho
  · unfold labE
    rw [if_neg (by unfold rail0; omega), lab_rail0 Q G _ _ _ _ _ hj,
      writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by unfold rail0; omega),
      writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by unfold rail0; omega)]
  · unfold labE
    rw [if_neg (by unfold rail1; omega), lab_rail1 Q _ _ _ _ _ hj,
      writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by unfold rail1; omega),
      show rail1 Q j = Q.gradBase + 1 + 3 * j by unfold rail1; ring,
      writeBits_stride_at _ _ _ (by norm_num) _ _ _ hj]
  · unfold labE
    rw [if_neg (by unfold rail2; omega), lab_rail2 Q G _ _ _ _ _ hj,
      writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by unfold rail2; omega),
      writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by unfold rail2; omega)]
  · unfold labE
    rw [if_neg (by omega), lab_data_hi Q G _ _ _ _ _ (by omega) hj,
      show Q.base + j = Q.base + 1 * j by ring, writeBits_stride_at _ _ _ (by norm_num) _ _ _ hj,
      revN_testBit Q j hj]
  · unfold labE
    rw [writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by omega),
      writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by omega)]
    by_cases hjw : j < Q.w
    · rw [if_pos ⟨by omega, by omega⟩]
    · rw [if_neg (by omega), lab_zero Q _ _ _ _ _ (fun i hi ↦ by omega) (fun i hi ↦ by omega)
        (fun i hi ↦ by omega)]
  · unfold labE
    rw [if_neg (fun h ↦ ho.record (i - Q.cb) (by omega) (by omega)),
      lab_zero Q _ _ _ _ _ ho.grad ho.data (fun i hi ↦ ho.record i (by omega)),
      writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by have := ho.data i hi; omega),
      writeBits_stride_off _ _ _ _ _ _ (fun i hi ↦ by
        have := ho.grad (1 + 3 * i) (by omega); omega)]

/-! ## §5 THE TWO KETS ARE THE STATE FAMILY'S VECTORS -/

theorem sum_toVec (de : DefEnv) (F dim : Nat) (c : Ctx) (v : String) (bound : SExpr)
    (body : Ket) (n : Nat) (hn : SExpr.evalF de F c bound = (n : ℂ)) :
    Ket.toVec de F c dim (.sum v bound body) =
      ∑ i ∈ Finset.range n, Ket.toVec de F (c.withVar v (i : ℂ)) dim body := by
  rw [toVec_sum, valN_toN hn, finset_range_sum_eq_list]
  simp only [List.bind_eq_flatMap, List.pure_def, map_flatMap_singleton]

theorem input_vec (Q : Inst) (G : Geo Q) (F : Nat) (c : Ctx) (h : Vals Q c) :
    Ket.toVec gDefs (F + 2) c Q.dim inputKet =
      ∑ p ∈ S Q 0, amp Q 0 p.1 p.2 • f_to_vec Q.dim (lab Q 0 0 p.1 p.2) := by
  have hg1 : 1 ≤ Q.g := by have := G.g2; omega
  rw [inputKet, sum_toVec _ _ _ _ _ _ _ (2 ^ Q.w)
    (valN_pow _ _ _ _ _ 2 Q.w (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h.w))]
  unfold S
  rw [Nat.sub_zero, Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  have hx := h.x ((x : ℕ) : ℂ)
  rw [sum_toVec _ _ _ _ _ _ _ (2 ^ Q.g)
    (valN_pow _ _ _ _ _ 2 Q.g (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hx.g))]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  have hxk := hx.k ((k : ℕ) : ℂ)
  have hkv : ((c.withVar "x" ((x : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "k" = (k : ℂ) :=
    lookupVar_withVar_shadows _ _ _
  have hxv : ((c.withVar "x" ((x : ℕ) : ℂ)).withVar "k" ((k : ℕ) : ℂ)).lookupVar "x" = (x : ℂ) := by
    rw [lookupVar_withVar_ne' _ _ _ _ (by decide)]; exact lookupVar_withVar_shadows _ _ _
  rw [toVec_smul, toVec_of_isBasis gDefs (F + 2) _ Q.dim inWriter rfl,
    inAmp_value Q F _ x k hxk.w hxk.g hxk.r hxv hkv hg1, in_basis Q G (F + 2) _ hxk x k hkv hxv]

theorem output_vec (Q : Inst) (G : Geo Q) (F : Nat) (c : Ctx) (h : Vals Q c) :
    Ket.toVec gDefs (F + 2) c Q.dim outputKet =
      ∑ k ∈ Finset.range (2 ^ Q.g), amp Q Q.w 0 k • f_to_vec Q.dim (labE Q k) := by
  rw [outputKet, sum_toVec _ _ _ _ _ _ _ (2 ^ Q.g)
    (valN_pow _ _ _ _ _ 2 Q.g (valN_lit _ _ _ _) (valN_var _ _ _ _ _ h.g))]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  have hk := h.k ((k : ℕ) : ℂ)
  have hkv : (c.withVar "k" ((k : ℕ) : ℂ)).lookupVar "k" = (k : ℂ) :=
    lookupVar_withVar_shadows _ _ _
  rw [toVec_smul, toVec_of_isBasis gDefs (F + 2) _ Q.dim outWriter rfl,
    outAmp_value Q F _ k hk.g hkv, out_basis Q G F _ hk k hkv]

#verify_clean slot_wires
#verify_clean row_context
#verify_clean geo_of_requires
#verify_clean mem_input_wires
#verify_clean phase_value
#verify_clean inAmp_value
#verify_clean in_basis
#verify_clean out_basis
#verify_clean input_vec
#verify_clean output_vec

end FormalRV.Audit.Gidney2025.HoareQftMeasureValues
