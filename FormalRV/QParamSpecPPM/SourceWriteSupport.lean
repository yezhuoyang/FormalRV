import FormalRV.QParamSpecPPM.ScopedGuardedPacket
import FormalRV.QParamSpecPPM.ScopedProductionCore

/-! Compositional source write support. The certificate constructs successful source execution
and checks operand membership; it assumes no source or target channel identity. A measured
control is a read, whereas its record destination is a write. Calls use the actual argument
substitution, so an induction over a recursive parameter can reuse a child's support theorem. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.SourceWriteSupport

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParam FormalRV.QParamSpecPPM.ClassicalRead

def Supported (gs : GadgetEnv) (sf : Nat) (ae : ArrEnv) (dim : Nat) (env : VarEnv)
    (off : Nat) (src : Circ) (writes : Nat → Prop) : Prop :=
  ∃ C : BaseCom dim, SourceExecution.At gs sf ae dim env off src C ∧
    ∀ r, ¬writes r → ReadOnly r C

variable {gs : GadgetEnv} {sf dim off : Nat} {ae : ArrEnv} {env : VarEnv}
variable {src a b : Circ} {writes larger : Nat → Prop}

theorem Supported.mono (h : Supported gs sf ae dim env off src writes)
    (hw : ∀ w, writes w → larger w) : Supported gs sf ae dim env off src larger := by
  obtain ⟨C, he, hr⟩ := h
  exact ⟨C, he, fun r hn ↦ hr r (fun hp ↦ hn (hw r hp))⟩

theorem Supported.readOnly (h : Supported gs sf ae dim env off src writes)
    (r : Nat) (hr : ¬writes r) :
    ReadOnly r (ScopedProductionCore.sourceCommand gs sf ae dim env off src) := by
  obtain ⟨C, he, hw⟩ := h
  rw [ScopedProductionCore.source_eq he]
  exact hw r hr

theorem skip : Supported gs (sf+1) ae dim env off .skip writes :=
  ⟨Com.cskip, SourceExecution.At.skip _ _ _ _ _ _, fun _ _ ↦ trivial⟩

theorem x (q : GExpr) (hq : writes (off + q.eval env ae)) :
    Supported gs (sf+1) ae dim env off (.X q) writes := by
  refine ⟨Com.embedU (BaseUCom.X (off + q.eval env ae)), fun _ ↦ rfl, ?_⟩
  intro r hr
  exact fun he ↦ hr (he ▸ hq)

theorem h (q : GExpr) (hq : writes (off + q.eval env ae)) :
    Supported gs (sf+1) ae dim env off (.H q) writes := by
  refine ⟨Com.embedU (BaseUCom.H (off + q.eval env ae)), fun _ ↦ rfl, ?_⟩
  intro r hr
  exact fun he ↦ hr (he ▸ hq)

theorem rz (q k : GExpr) (hq : writes (off + q.eval env ae)) :
    Supported gs (sf+1) ae dim env off (.Rz q k) writes := by
  refine ⟨Com.embedU (BaseUCom.Rz (-(Real.pi / 2^(k.eval env ae)))
    (off + q.eval env ae)), fun _ ↦ rfl, ?_⟩
  intro r hr
  exact fun he ↦ hr (he ▸ hq)

theorem cx (q t : GExpr) (hq : writes (off + q.eval env ae))
    (ht : writes (off + t.eval env ae)) :
    Supported gs (sf+1) ae dim env off (.CX q t) writes := by
  refine ⟨Com.embedU (BaseUCom.CNOT (off + q.eval env ae) (off + t.eval env ae)),
    fun _ ↦ rfl, ?_⟩
  intro r hr
  exact ⟨fun he ↦ hr (he ▸ hq), fun he ↦ hr (he ▸ ht)⟩

theorem ccx (q t u : GExpr) (hq : writes (off + q.eval env ae))
    (ht : writes (off + t.eval env ae)) (hu : writes (off + u.eval env ae)) :
    Supported gs (sf+1) ae dim env off (.CCX q t u) writes := by
  refine ⟨Com.embedU (BaseUCom.CCX (off + q.eval env ae) (off + t.eval env ae)
    (off + u.eval env ae)), fun _ ↦ rfl, ?_⟩
  intro r hr
  have hq' : r ≠ off + q.eval env ae := fun he ↦ hr (he ▸ hq)
  have ht' : r ≠ off + t.eval env ae := fun he ↦ hr (he ▸ ht)
  have hu' : r ≠ off + u.eval env ae := fun he ↦ hr (he ▸ hu)
  simp [ReadOnly, BaseUCom.CCX, BaseUCom.H, BaseUCom.CNOT, BaseUCom.T,
    BaseUCom.TDAG, BaseUCom.is_fresh, hq', ht', hu']

theorem measure (q c : GExpr) (hc : writes (c.eval env ae)) :
    Supported gs (sf+1) ae dim env off (.measure q c) writes := by
  refine ⟨Com.meas (off + q.eval env ae)
    (Com.embedU (BaseUCom.X (c.eval env ae))) Com.cskip, fun _ ↦ rfl, ?_⟩
  intro r hr
  exact ⟨fun he ↦ hr (he ▸ hc), trivial⟩

theorem Supported.seq (ha : Supported gs sf ae dim env off a writes)
    (hb : Supported gs sf ae dim env off b writes) :
    Supported gs (sf+1) ae dim env off (.seq a b) writes := by
  obtain ⟨A, ha, wa⟩ := ha
  obtain ⟨B, hb, wb⟩ := hb
  exact ⟨Com.useq A B, ha.seq hb, fun r hr ↦ ⟨wa r hr, wb r hr⟩⟩

theorem Supported.cif (r : GExpr) (h : Supported gs sf ae dim env off src writes) :
    Supported gs (sf+1) ae dim env off (.cif r src) writes := by
  obtain ⟨C, he, hw⟩ := h
  exact ⟨Com.meas (r.eval env ae) C Com.cskip, he.cif r, fun w hn ↦ ⟨hw w hn, trivial⟩⟩

theorem Supported.ite (p : GPred)
    (h : Supported gs sf ae dim env off (if p.eval env ae then a else b) writes) :
    Supported gs (sf+1) ae dim env off (.ite p a b) writes := by
  obtain ⟨C, he, hw⟩ := h
  refine ⟨C, ?_, hw⟩
  intro reader
  rw [elab_ite]
  cases hp : p.eval env ae <;> simpa only [hp, Bool.false_eq_true, Bool.true_eq,
    if_false, if_true] using he reader

theorem Supported.call_id (name : String) (args : List GExpr) (g : GadgetDef)
    (hg : gs.find name = some g) (hf : isRev name = false)
    (_ha : args.length = g.params.length)
    (h : Supported gs sf ae dim env off
      (g.body.substE (g.params.zip (args.map (fun e ↦ .lit (e.eval env ae)))) ) writes) :
    Supported gs (sf+1) ae dim env off (.call name args MapExpr.idM) writes := by
  obtain ⟨C, he, hw⟩ := h
  exact ⟨C, he.call_id args MapExpr.idM hg hf rfl, hw⟩

theorem Supported.embed (shift : GExpr)
    (h : Supported gs sf ae dim env (off + shift.eval env ae) src writes) :
    Supported gs (sf+1) ae dim env off (.embed shift src) writes := by
  obtain ⟨C, he, hw⟩ := h
  exact ⟨C, he.embed shift, hw⟩

theorem Supported.call_placed (name : String) (args : List GExpr) (g : GadgetDef)
    (place : MapExpr) (placed : Circ) (hg : gs.find name = some g)
    (hf : isRev name = false) (hp : place.isId = false)
    (_ha : args.length = g.params.length)
    (hplace : Circ.place (place.freeze env ae)
      (g.body.substE (g.params.zip (args.map (fun e ↦ .lit (e.eval env ae))))) = some placed)
    (h : Supported gs sf ae dim env off placed writes) :
    Supported gs (sf+1) ae dim env off (.call name args place) writes := by
  obtain ⟨C, he, hw⟩ := h
  exact ⟨C, he.call_placed args place placed hg hf hp hplace, hw⟩

theorem readOnly_foldl (xs : List Nat) (C : Nat → BaseCom dim) (r : Nat)
    (h : ∀ k ∈ xs, ReadOnly r (C k)) (A : BaseCom dim) (ha : ReadOnly r A) :
    ReadOnly r (xs.foldl (fun acc k ↦ Com.useq acc (C k)) A) := by
  induction xs generalizing A with
  | nil => exact ha
  | cons k ks ih =>
    exact ih (fun j hj ↦ h j (by simp [hj])) _ ⟨ha, h k (by simp)⟩

theorem Supported.forRange (v : String) (lo hi : GExpr)
    (h : ∀ k < hi.eval env ae - lo.eval env ae,
      Supported gs sf ae dim ((v, lo.eval env ae+k)::env) off src writes) :
    Supported gs (sf+1) ae dim env off (.forRange v lo hi src) writes := by
  classical
  let n := hi.eval env ae - lo.eval env ae
  have choice : ∀ k : Fin n, ∃ C : BaseCom dim,
      SourceExecution.At gs sf ae dim ((v, lo.eval env ae+k.val)::env) off src C ∧
      ∀ r, ¬writes r → ReadOnly r C := fun k ↦ h k.val k.isLt
  choose C he hw using choice
  let F := fun k ↦ if hk : k < n then C ⟨k, hk⟩ else Com.cskip
  refine ⟨_, SourceExecution.At.forRange v lo hi F ?_, ?_⟩
  · intro k hk
    have hk' : k < n := hk
    simpa only [F, dif_pos hk'] using he ⟨k, hk'⟩
  · intro r hr
    apply readOnly_foldl _ F r _ Com.cskip trivial
    intro k hk
    have hn : k < n := List.mem_range.mp hk
    simpa only [F, dif_pos hn] using hw ⟨k, hn⟩ r hr

theorem readOnly_foldr (xs : List Nat) (C : Nat → BaseCom dim) (r : Nat)
    (h : ∀ k ∈ xs, ReadOnly r (C k)) :
    ReadOnly r (xs.foldr (fun k acc ↦ Com.useq (C k) acc) Com.cskip) := by
  induction xs with
  | nil => trivial
  | cons k ks ih => exact ⟨h k (by simp), ih (fun j hj ↦ h j (by simp [hj]))⟩

theorem Supported.forRangeH (v : String) (lo hi : GExpr)
    (h : ∀ k < hi.eval env ae - lo.eval env ae,
      Supported gs sf ae dim ((v, lo.eval env ae+k)::env) off src writes) :
    Supported gs (sf+1) ae dim env off (.forRangeH v lo hi src) writes := by
  classical
  let n := hi.eval env ae - lo.eval env ae
  have choice : ∀ k : Fin n, ∃ C : BaseCom dim,
      SourceExecution.At gs sf ae dim ((v, lo.eval env ae+k.val)::env) off src C ∧
      ∀ r, ¬writes r → ReadOnly r C := fun k ↦ h k.val k.isLt
  choose C he hw using choice
  let F := fun k ↦ if hk : k < n then C ⟨k, hk⟩ else Com.cskip
  refine ⟨_, SourceExecution.At.forRangeH v lo hi F ?_, ?_⟩
  · intro k hk
    have hk' : k < n := hk
    simpa only [F, dif_pos hk'] using he ⟨k, hk'⟩
  · intro r hr
    apply readOnly_foldr _ F r
    intro k hk
    have hn : k < n := List.mem_range.mp hk
    simpa only [F, dif_pos hn] using hw ⟨k, hn⟩ r hr

theorem Supported.forRangeDown (v : String) (hi : GExpr)
    (h : ∀ k < hi.eval env ae, Supported gs sf ae dim ((v, k)::env) off src writes) :
    Supported gs (sf+1) ae dim env off (.forRangeDown v hi src) writes := by
  classical
  let n := hi.eval env ae
  have choice : ∀ k : Fin n, ∃ C : BaseCom dim,
      SourceExecution.At gs sf ae dim ((v, k.val)::env) off src C ∧
      ∀ r, ¬writes r → ReadOnly r C := fun k ↦ h k.val k.isLt
  choose C he hw using choice
  let F := fun k ↦ if hk : k < n then C ⟨k, hk⟩ else Com.cskip
  refine ⟨_, SourceExecution.At.forRangeDown v hi F ?_, ?_⟩
  · intro k hk
    have hk' : k < n := hk
    simpa only [F, dif_pos hk'] using he ⟨k, hk'⟩
  · intro r hr
    apply readOnly_foldl _ F r _ Com.cskip trivial
    intro k hk
    have hn : k < n := List.mem_range.mp (List.mem_reverse.mp hk)
    simpa only [F, dif_pos hn] using hw ⟨k, hn⟩ r hr

#verify_clean Supported.mono
#verify_clean Supported.readOnly
#verify_clean skip
#verify_clean x
#verify_clean h
#verify_clean rz
#verify_clean cx
#verify_clean ccx
#verify_clean measure
#verify_clean Supported.seq
#verify_clean Supported.cif
#verify_clean Supported.ite
#verify_clean Supported.call_id
#verify_clean Supported.embed
#verify_clean Supported.call_placed
#verify_clean Supported.forRange
#verify_clean Supported.forRangeH
#verify_clean Supported.forRangeDown

end FormalRV.QParamSpecPPM.SourceWriteSupport
