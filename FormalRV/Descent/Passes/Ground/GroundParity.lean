import FormalRV.Descent.Passes.Ground.GroundPacket
import FormalRV.Descent.Passes.Observable.ObsParity
import FormalRV.Descent.Passes.ParityInvolution

/-!
# The record-parity branch, as a ground packet

At a parameter point a record parity `when ⊕ v < n . (c[k(v)] ∧ q(v)): b` instantiates to one
ground parity step over the selected records `rs` and one branch on its record.  The allocator
gives the parity record a fresh wire `w`, flipped by a classically controlled `X` for each record
of `rs` (`allocated_parity`: the command `parCom w rs`).  The source executes the body once per
selected record that reads one (`GAt.cifPar_chain`: the command `chainCom Bs rs`).  With the body
its own inverse and fresh on the records and on `w`, the body's packet becomes the parity's
(`GP.parity`, from `parity_capsule`).
-/

set_option autoImplicit false

namespace FormalRV.Descent.Passes

open FormalRV.Framework FormalRV.Framework.BaseCom FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamSpecPPM.ContextualAllocation (Placement AllocatedAs)
open FormalRV.QParamSpecPPM.SourceSequenceAssociation (Related)
open FormalRV.QParamSpecPPM.Junk (ComFresh)
open FormalRV.Descent.Passes.ParityMat (flipCom flipsCom chainCom parCom parity_capsule)

local notation "ACursor" => FormalRV.QParamSpecPPM.ContextualAllocation.Cursor

variable {dim : Nat}

/-! ## Folds -/

/-- A fold over the positions of a list is the fold over the list. -/
theorem foldl_range_getD {α : Type*} (f : α → Nat → α) :
    ∀ (rs : List Nat) (S : α), (List.range rs.length).foldl (fun acc k ↦ f acc (rs.getD k 0)) S
      = rs.foldl f S
  | [], _ => rfl
  | r :: rs, S => by
      rw [List.length_cons, List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
      simp only [List.getD_cons_zero, List.getD_cons_succ]
      exact foldl_range_getD f rs (f S r)

/-- `toBaseCom`'s loop fold, when every cell lowers. -/
theorem foldl_opt (g : Nat → Option (BaseCom dim)) (c : Nat → BaseCom dim) :
    ∀ (l : List Nat), (∀ k ∈ l, g k = some (c k)) → ∀ S : BaseCom dim,
      l.foldl (fun acc k ↦ match acc, g k with
        | some x, some y => some (Com.useq x y) | _, _ => none) (some S)
        = some (l.foldl (fun acc k ↦ Com.useq acc (c k)) S)
  | [], _, _ => rfl
  | k :: l, h, S => by
      rw [List.foldl_cons, List.foldl_cons, h k List.mem_cons_self]
      exact foldl_opt g c l (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)) _

/-- Skipped cells drop out of a sequence. -/
theorem rel_foldl_filter (p : Nat → Bool) (f : Nat → BaseCom dim) :
    ∀ (l : List Nat) (S S' : BaseCom dim), Related S S' →
      Related (l.foldl (fun acc k ↦ Com.useq acc (if p k then f k else Com.cskip)) S)
        ((l.filter p).foldl (fun acc k ↦ Com.useq acc (f k)) S')
  | [], _, _, h => h
  | k :: l, S, S', h => by
      rw [List.foldl_cons, List.filter_cons]
      cases hp : p k
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact rel_foldl_filter p f l _ _ (rel_trans (rel_skipR S) h)
      · simp only [↓reduceIte, List.foldl_cons]
        exact rel_foldl_filter p f l _ _ (rel_seq h (Related.refl _))

/-! ## The target -/

/-- One cell of the allocator's grounded parity: flip the wire `w` if the record the literal
table names at position `k` reads one. -/
def flipCell (v : String) (w : GExpr) (rs : List Nat) (k : Nat) : Circ :=
  .ite ((GPred.nonzero (.lit 1)).subst [(v, .lit k)])
    (.cif ((litTable v 0 rs).subst [(v, .lit k)]) (.X w)) .skip

/-- The allocator's grounded parity: the flips of the parity record's wire `w`, one per entry of
the literal record table, unrolled. -/
def flipCirc (v : String) (w : GExpr) (rs : List Nat) : Circ :=
  (List.range rs.length).foldl (fun acc k ↦ .seq acc (flipCell v w rs k)) .skip

theorem toBaseCom_flipCirc (ae : ArrEnv) (v : String) (w : GExpr) (rs : List Nat) :
    (flipCirc v w rs).toBaseCom ae dim [] 0 = some (flipsCom (w.eval [] ae) rs) := by
  rw [flipCirc, FormalRV.QParamSpecPPM.SourceExecution.lower_foldl ae dim [] 0 _ _
    (fun k ↦ flipCom (rs.getD k 0) (w.eval [] ae)) (fun k hk ↦ ?_) .skip Com.cskip rfl]
  · rw [foldl_range_getD (fun acc r ↦ Com.useq acc (flipCom r (w.eval [] ae))) rs Com.cskip]
    rfl
  · have ht := litTable_eval v ae [] rs 0 k (List.mem_range.mp hk)
    have hs : ((litTable v 0 rs).subst [(v, GExpr.lit k)]).eval [] ae = rs.getD k 0 := by
      rw [FormalRV.Contract.CircIR.eval_subst, ← ht]
      simp [nexpr_eval]
    have hq : ((GPred.nonzero (.lit 1)).subst [(v, GExpr.lit k)]).eval [] ae = true := by
      simp only [GPred.subst, GPred.eval]
      rw [FormalRV.Contract.CircIR.eval_subst]
      simp [nexpr_eval]
    simp only [flipCell, Circ.toBaseCom, hq, ↓reduceIte, hs, Nat.zero_add, flipCom]

/-- **The allocated parity is the grounded parity command**: the flips of the fresh record's
wire, then the body on that record. -/
theorem allocated_parity {cfg : Placement} {s0 s1 : ACursor} {ae : ArrEnv} {v : String}
    {rs : List Nat} {d : Nat} {b : QParamPPMAST} {C : BaseCom dim}
    (h : AllocatedAs cfg ⟨.add s0.base (.lit 1), (.lit d, .add cfg.mBase s0.base) :: s0.cmap⟩ s1
      ae dim [] b C) :
    AllocatedAs cfg s0 s1 ae dim []
      (.app (.parityC v (.lit rs.length) ⟨litTable v 0 rs, .c⟩ (.nonzero (.lit 1)) ⟨.lit d, .m⟩)
        (.cond ⟨.lit d, .m⟩ b))
      (parCom ((GExpr.add cfg.mBase s0.base).eval [] ae) rs C) := by
  obtain ⟨c, actual, halloc, hbc, heq⟩ := h
  refine ⟨.seq (flipCirc v (.add cfg.mBase s0.base) rs) (.cif (.add cfg.mBase s0.base) c),
    Com.useq (flipsCom ((GExpr.add cfg.mBase s0.base).eval [] ae) rs)
      (Com.meas ((GExpr.add cfg.mBase s0.base).eval [] ae) actual Com.cskip), ?_, ?_, fun ρ ↦ ?_⟩
  · rw [FormalRV.QParamSpecPPM.AllocatorStructure.alloc_app_some_iff]
    refine ⟨flipCirc v (.add cfg.mBase s0.base) rs, .add s0.base (.lit 1),
      (.lit d, .add cfg.mBase s0.base) :: s0.cmap, .cif (.add cfg.mBase s0.base) c, ?_, ?_, rfl⟩
    · rfl
    · dsimp only at halloc
      simp only [ToCirc.allocCircAt, List.find?_cons, beq_self_eq_true, Option.map_some,
        halloc]
  · simp only [Circ.toBaseCom, toBaseCom_flipCirc ae v _ rs, hbc]
  · simp only [parCom, c_eval_useq, c_eval_meas, heq]

/-! ## The source -/

/-- **The source's per-record chain.**  A body that executes to `Bs` at every binder value (it
does not read the binder) makes the record parity execute to a command related to the chain of
`Bs` over the selected records. -/
theorem GAt.cifPar_chain {gs : GadgetEnv} {ae : ArrEnv} {env : VarEnv} {off : Nat} {v : String}
    {n k : GExpr} {q : GPred} {b : Circ} {Bs : BaseCom dim}
    (hb : ∀ j, GAt gs ae dim ((v, j) :: env) off b Bs) :
    ∃ Cs, GAt gs ae dim env off (.cifPar v n k q b) Cs ∧
      Related Cs (chainCom Bs (paritySel env ae v n ⟨k, .c⟩ q)) := by
  let X : Nat → BaseCom dim := fun j ↦
    if q.eval ((v, j) :: env) ae then Com.meas (k.eval ((v, j) :: env) ae) Bs Com.cskip
    else Com.cskip
  refine ⟨(List.range (n.eval env ae - (GExpr.lit 0).eval env ae)).foldl
      (fun acc j ↦ Com.useq acc (X j)) Com.cskip, ?_, ?_⟩
  · refine GAt.cifPar_unfold.mpr (GAt.forRange_iff.mpr ⟨X, fun j _ ↦ ?_, rfl⟩)
    have hj : (GExpr.lit 0).eval env ae + j = j := by simp [nexpr_eval]
    rw [hj]
    refine GAt.ite_iff.mpr ?_
    by_cases hq : q.eval ((v, j) :: env) ae = true
    · simp only [hq, ite_true, X]
      exact GAt.cif_iff.mpr ⟨Bs, hb j, rfl⟩
    · simp only [Bool.not_eq_true] at hq
      simp only [hq, Bool.false_eq_true, ↓reduceIte, X]
      exact GAt.skip _ _
  · have e : (GExpr.lit 0).eval env ae = 0 := by simp [nexpr_eval]
    rw [e, Nat.sub_zero]
    have := rel_foldl_filter (fun j ↦ q.eval ((v, j) :: env) ae)
      (fun j ↦ Com.meas (k.eval ((v, j) :: env) ae) Bs Com.cskip) (List.range (n.eval env ae))
      Com.cskip Com.cskip (Related.refl _)
    refine rel_trans (by simpa [X] using! this) ?_
    simp only [chainCom, paritySel, List.foldl_map]
    exact Related.refl _

/-! ## The bodies a record parity admits -/

/-- The leaves a record parity's body may be: `X`, `CX` and `CZ`, each its own inverse. -/
def parLeaf : Circ → Bool
  | .X _ | .CX _ _ => true
  | .ctrl _ (.Rz _ (.lit 0)) => true
  | _ => false

/-- A leaf's wires at a parameter point. -/
def leafWires (ae : ArrEnv) (env : VarEnv) (off : Nat) : Circ → List Nat
  | .X q => [off + q.eval env ae]
  | .CX a t => [off + a.eval env ae, off + t.eval env ae]
  | .ctrl a (.Rz t _) => [off + a.eval env ae, off + t.eval env ae]
  | _ => []

/-- A leaf's free names. -/
def leafFree : Circ → List String
  | .X q => q.freeVars []
  | .CX a t => a.freeVars [] ++ t.freeVars []
  | .ctrl a (.Rz t k) => a.freeVars [] ++ t.freeVars [] ++ k.freeVars []
  | _ => []

/-- A leaf's channel at a parameter point. -/
noncomputable def leafCom (ae : ArrEnv) (env : VarEnv) (off : Nat) : Circ → BaseCom dim
  | .X q => Com.embedU (BaseUCom.X (off + q.eval env ae))
  | .CX a t => Com.embedU (BaseUCom.CNOT (off + a.eval env ae) (off + t.eval env ae))
  | .ctrl a (.Rz t _) =>
      Com.embedU (BaseUCom.controlled_Rz (off + a.eval env ae) (off + t.eval env ae) (-Real.pi))
  | _ => Com.cskip

/-- On a parity leaf a lowering relation is the source's execution. -/
theorem Lowers.gat_of_leaf {gs : GadgetEnv} {ae : ArrEnv}
    {L : VarEnv → Nat → Circ → BaseCom dim → Prop} [Lowers gs ae dim L] {env : VarEnv} {off : Nat}
    {S : BaseCom dim} : ∀ (b : Circ), parLeaf b = true → L env off b S → GAt gs ae dim env off b S
  | .X _, _, h => Lowers.leaf_X h
  | .CX _ _, _, h => Lowers.leaf_CX h
  | .ctrl _ (.Rz _ (.lit 0)), _, h => Lowers.leaf_cRz h

/-- An admitted leaf executes to its channel. -/
theorem GAt_leaf {gs : GadgetEnv} {ae : ArrEnv} {env : VarEnv} {off : Nat} :
    ∀ (b : Circ), parLeaf b = true → GAt gs ae dim env off b (leafCom ae env off b)
  | .X q, _ => ⟨2, fun g hg r ↦ by
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 + 1 := ⟨g - 2, by omega⟩
      rw [FormalRV.QParam.elab_X]; simp [Circ.toBaseCom, leafCom, nexpr_eval]⟩
  | .CX a t, _ => ⟨2, fun g hg r ↦ by
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 + 1 := ⟨g - 2, by omega⟩
      rw [FormalRV.QParam.elab_CX]; simp [Circ.toBaseCom, leafCom, nexpr_eval]⟩
  | .ctrl a (.Rz t (.lit 0)), _ => ⟨2, fun g hg r ↦ by
      obtain ⟨g, rfl⟩ : ∃ g', g = g' + 1 + 1 := ⟨g - 2, by omega⟩
      rw [FormalRV.QParam.elab_ctrl, FormalRV.QParam.elab_Rz]
      simp [Circ.toBaseCom, leafCom, nexpr_eval, BaseUCom.controlled_Rz]⟩

/-- An admitted leaf, on distinct in-range wires, is its own inverse. -/
theorem leaf_invol {ae : ArrEnv} {env : VarEnv} {off : Nat} :
    ∀ (b : Circ), parLeaf b = true → (∀ x ∈ leafWires ae env off b, x < dim) →
      (leafWires ae env off b).Nodup →
      ∀ ρ, c_eval (leafCom ae env off b : BaseCom dim) (c_eval (leafCom ae env off b) ρ) = ρ
  | .X q, _, hin, _ =>
      ParityInvolution.c_eval_embedU_invol _ (ParityInvolution.X_sq (hin _ (by simp [leafWires])))
  | .CX a t, _, hin, hnd => by
      simp only [leafWires, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true] at hnd
      exact ParityInvolution.c_eval_embedU_invol _ (ParityInvolution.CNOT_sq
        (hin _ (by simp [leafWires])) (hin _ (by simp [leafWires])) hnd)
  | .ctrl a (.Rz t (.lit 0)), _, hin, hnd => by
      simp only [leafWires, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, and_true] at hnd
      exact ParityInvolution.c_eval_embedU_invol _ (ParityInvolution.CZ_sq
        (hin _ (by simp [leafWires])) (hin _ (by simp [leafWires])) hnd)

/-- An admitted leaf is fresh on every wire it does not name. -/
theorem leaf_fresh {ae : ArrEnv} {env : VarEnv} {off : Nat} :
    ∀ (b : Circ), parLeaf b = true → ∀ x, x ∉ leafWires ae env off b →
      ComFresh x (leafCom ae env off b : BaseCom dim)
  | .X q, _, x, hx => by
      simp only [leafWires, List.mem_singleton] at hx
      exact hx
  | .CX a t, _, x, hx => by
      simp only [leafWires, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hx
      exact hx
  | .ctrl a (.Rz t (.lit 0)), _, x, hx => by
      simp only [leafWires, List.mem_cons, List.not_mem_nil, or_false,
        not_or] at hx
      exact ⟨hx.1, ⟨hx.1, hx.2⟩, hx.2, ⟨hx.1, hx.2⟩, hx.2⟩

/-- A leaf that does not read the binder is the same leaf at every binder value. -/
theorem leaf_binder {ae : ArrEnv} {env : VarEnv} {off : Nat} (v : String) (j : Nat) :
    ∀ (b : Circ), v ∉ leafFree b →
      leafCom ae ((v, j) :: env) off b = (leafCom ae env off b : BaseCom dim) ∧
        leafWires ae ((v, j) :: env) off b = leafWires ae env off b := by
  intro b hv
  cases b with
  | X q =>
      simp only [leafFree] at hv
      simp [leafCom, leafWires, FormalRV.QParam.EmbedMap.eval_cons_notFree q v j env ae hv]
  | CX a t =>
      simp only [leafFree, List.mem_append, not_or] at hv
      simp [leafCom, leafWires, FormalRV.QParam.EmbedMap.eval_cons_notFree a v j env ae hv.1,
        FormalRV.QParam.EmbedMap.eval_cons_notFree t v j env ae hv.2]
  | ctrl a body =>
      cases body with
      | Rz t k =>
          simp only [leafFree, List.mem_append, not_or] at hv
          simp [leafCom, leafWires, FormalRV.QParam.EmbedMap.eval_cons_notFree a v j env ae hv.1.1,
            FormalRV.QParam.EmbedMap.eval_cons_notFree t v j env ae hv.1.2]
      | _ => exact ⟨rfl, rfl⟩
  | _ => exact ⟨rfl, rfl⟩

/-- **What a record parity's body must be** at a parameter point, as a check: an admitted leaf
that does not read the binder, on distinct data wires, none of which is a selected record. -/
def parBodyOK (D : Nat) (ae : ArrEnv) (env : VarEnv) (off : Nat) (v : String) (c : Circ)
    (rs : List Nat) : Bool :=
  parLeaf c && !((leafFree c).contains v) && (leafWires ae env off c).all (· < D) &&
    decide (leafWires ae env off c).Nodup && rs.all (fun r ↦ !((leafWires ae env off c).contains r))

theorem parBodyOK_spec {D : Nat} {ae : ArrEnv} {env : VarEnv} {off : Nat} {v : String} {c : Circ}
    {rs : List Nat} (h : parBodyOK D ae env off v c rs = true) :
    parLeaf c = true ∧ v ∉ leafFree c ∧ (∀ x ∈ leafWires ae env off c, x < D) ∧
      (leafWires ae env off c).Nodup ∧ ∀ r ∈ rs, r ∉ leafWires ae env off c := by
  simp only [parBodyOK, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ## The packet -/

variable {gs : GadgetEnv} {cfg : Placement} {ae : ArrEnv} {env : VarEnv} {off D M : Nat}

/-- **The record-parity branch, as a ground packet.**  The body's packet, laid one record past
the parity record `lo`, becomes the packet of the parity branch with the body's error — when the
body is its own inverse and fresh on the selected records (data wires) and on the parity record. -/
theorem GP.parity {s0 s2 : ACursor} {hi : Nat} {v : String} {n k : GExpr} {q : GPred} {b : Circ}
    {T : List QParamPPMAST} {Cp Bs : BaseCom dim} {ε : ℝ} (d : Nat)
    (hbase : (GExpr.add cfg.mBase s0.base).eval [] ae = cfg.mBase.eval [] ae + s0.base.eval [] ae)
    (hbody : GP gs cfg ⟨.add s0.base (.lit 1), (.lit d, .add cfg.mBase s0.base) :: s0.cmap⟩ s2 ae
      dim env off D M (cfg.mBase.eval [] ae + s0.base.eval [] ae + 1) hi b T Cp Bs ε)
    (hsrc : ∀ j, GAt gs ae dim ((v, j) :: env) off b Bs)
    (hlo : D ≤ cfg.mBase.eval [] ae + s0.base.eval [] ae)
    (hrs : ∀ r ∈ paritySel env ae v n ⟨k, .c⟩ q, r < D)
    (hinv : ∀ ρ, c_eval Bs (c_eval Bs ρ) = ρ)
    (hfr : ∀ r ∈ paritySel env ae v n ⟨k, .c⟩ q, ComFresh r Bs)
    (hfw : ComFresh (cfg.mBase.eval [] ae + s0.base.eval [] ae) Bs) :
    ∃ Cs, GP gs cfg s0 s2 ae dim env off D M (cfg.mBase.eval [] ae + s0.base.eval [] ae) hi
      (.cifPar v n k q b)
      [.parityC v (.lit (paritySel env ae v n ⟨k, .c⟩ q).length)
          ⟨litTable v 0 (paritySel env ae v n ⟨k, .c⟩ q), .c⟩ (.nonzero (.lit 1)) ⟨.lit d, .m⟩,
        .cond ⟨.lit d, .m⟩ (QParamPPMAST.seqAll T)]
      (parCom (cfg.mBase.eval [] ae + s0.base.eval [] ae) (paritySel env ae v n ⟨k, .c⟩ q) Cp)
      Cs ε := by
  obtain ⟨Cs, hCs, hrel⟩ := GAt.cifPar_chain (n := n) (k := k) (q := q) hsrc
  refine ⟨Cs, ⟨hCs, ?_, ?_⟩⟩
  · have := allocated_parity (v := v) (rs := paritySel env ae v n ⟨k, .c⟩ q) hbody.allocated
    rw [hbase] at this
    simpa [QParamPPMAST.seqAll] using! this
  · exact (parity_capsule _ hbody.region hlo hrs hinv hfr hfw).source_congr (rel_symm hrel)

#verify_clean GAt_leaf
#verify_clean leaf_invol
#verify_clean leaf_fresh
#verify_clean allocated_parity
#verify_clean GAt.cifPar_chain
#verify_clean GP.parity

end FormalRV.Descent.Passes
