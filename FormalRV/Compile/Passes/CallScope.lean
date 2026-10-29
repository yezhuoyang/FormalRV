import FormalRV.Compile.Passes.Select.SelectSound

/-!
# Scope: the source's dynamic calls agree with the target's static calls

The source semantics (and VQEC, `veval`) enters a callee with its formals bound in front of the
caller's whole environment: a name the callee does not bind is looked up dynamically.  The
QEC semantics enters a callee with its formals and the program's globals only.  The two agree
when a read map `R` covers what each gadget's cone reads (`VClosed R`: a body mentions only its
formals, the data base and `R g`, and `R` is closed under calls), and every caller still shows
the globals its calls read (`Visible (R g) P`).  A formal or loop binder may reuse a global's
name as long as no gadget below it reads that name (`vbelow`).

`veval_congr`: a run depends only on the names the program mentions and those read below it.
`called_static`: a closed callee runs the same from the dynamic context as from the static one.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Select

open FormalRV.Shor.Program.GateLang
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.Symbolic (ScalarEnv NExpr)
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)

/-! ## §1. Names -/

def Operand.fv : Operand → List String
  | .data f => f.patch.freeVars [] ++ f.logical.freeVars []
  | .port e _ => e.freeVars []

def opsFv (ops : List Operand) : List String := ops.flatMap Operand.fv

def VLeaf.fv : VLeaf → List String
  | .measure ops dst => opsFv ops ++ dst.idx.freeVars []
  | .prepare _ slot => slot.freeVars []
  | .rotate _ axis exp _ _ _ _ _ => opsFv axis ++ exp.freeVars []
  | .frame ops => opsFv ops
  | .condFrame site ops => site.idx.freeVars [] ++ opsFv ops
  | .readout slot _ dst => slot.freeVars [] ++ dst.idx.freeVars []
  | .fused _ c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =>
      opsFv [.data c, .data t] ++ a₀.freeVars [] ++ a₁.freeVars [] ++ a₂.freeVars [] ++
        [r₀, r₁, r₂, r₃, r₄, r₅].flatMap (·.idx.freeVars [])
  | .fusedH c t h₁ p h₂ =>
      opsFv [.data c, .data t] ++ (h₁.ports ++ p.ports ++ h₂.ports).flatMap (·.freeVars []) ++
        (h₁.records ++ p.records ++ h₂.records).flatMap (·.idx.freeVars [])
  | .hadamard q _ h =>
      opsFv [.data q] ++ h.ports.flatMap (·.freeVars []) ++ h.records.flatMap (·.idx.freeVars [])
  | .fusedPair c t u p a₃ r₆ r₇ =>
      opsFv [.data c, .data t, .data u] ++ (p.ports ++ [a₃]).flatMap (·.freeVars []) ++
        (p.records ++ [r₆, r₇]).flatMap (·.idx.freeVars [])
  | .ccz a b c us ns =>
      opsFv [.data a, .data b, .data c] ++ (cczPorts us ns).flatMap (·.freeVars []) ++
        (cczRecords us ns).flatMap (·.idx.freeVars [])
  | .toffoli a b t pre x₁ us ns x₂ post =>
      opsFv [.data a, .data b, .data t] ++ (toffPorts pre x₁ us ns x₂ post).flatMap (·.freeVars []) ++
        (toffRecords pre x₁ us ns x₂ post).flatMap (·.idx.freeVars [])

/-- The names a VQEC program reads, bound loop binders excepted. -/
def vfv : VProg → List String
  | .skip => []
  | .leaf l => l.fv
  | .seq a b => vfv a ++ vfv b
  | .forRange v lo hi b => lo.freeVars [] ++ hi.freeVars [] ++ (vfv b).filter (· != v)
  | .forDown v hi b => hi.freeVars [] ++ (vfv b).filter (· != v)
  | .ite p a b => p.freeVars [] ++ vfv a ++ vfv b
  | .guard site b => site.idx.freeVars [] ++ vfv b
  | .call _ args base => args.flatMap (·.freeVars []) ++ base.freeVars []

/-- The loop binders of a VQEC program. -/
def vbinders : VProg → List String
  | .seq a b | .ite _ a b => vbinders a ++ vbinders b
  | .forRange v _ _ b | .forDown v _ b => v :: vbinders b
  | .guard _ b => vbinders b
  | _ => []

/-- The gadgets a VQEC program calls directly. -/
def vcalls : VProg → List String
  | .seq a b | .ite _ a b => vcalls a ++ vcalls b
  | .forRange _ _ _ b | .forDown _ _ b | .guard _ b => vcalls b
  | .call g _ _ => [g]
  | _ => []

/-- The names a program's calls read, by the read map `R`. -/
def vbelow (R : String → List String) (v : VProg) : List String := (vcalls v).flatMap R

/-- The read map covers every gadget: its body mentions only its formals, the data base and
`R` of it, and what its calls read is in `R` of it. -/
def VClosed (R : String → List String) (vgs : List VGadget) : Prop :=
  ∀ vg ∈ vgs, (∀ x ∈ vfv vg.body, x ∈ vg.params ∨ x = rvDatabase ∨ x ∈ R vg.name) ∧
    ∀ x ∈ vbelow R vg.body, x ∈ R vg.name

theorem vbelow_call (R : String → List String) (g : String) (args : List GExpr) (base : GExpr) :
    vbelow R (.call g args base) = R g := by
  simp [vbelow, vcalls]

/-- The context still shows the globals `P` at every name of `K`. -/
def Visible (K : List String) (P : VarEnv) (vctx : VContext) : Prop :=
  ∀ x ∈ K, x ≠ rvDatabase → ScalarEnv.get vctx.env x = ScalarEnv.get P x

/-! ## §2. Agreement -/

/-- Two contexts with the same tables and data base, agreeing on the names `xs`. -/
structure CtxAgree (xs : List String) (c1 c2 : VContext) : Prop where
  aenv : c1.aenv = c2.aenv
  base : c1.base = c2.base
  env : ∀ x ∈ xs, x ≠ rvDatabase → ScalarEnv.get c1.env x = ScalarEnv.get c2.env x

theorem CtxAgree.mono {xs ys : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2)
    (hsub : ∀ x ∈ ys, x ∈ xs) : CtxAgree ys c1 c2 :=
  ⟨h.aenv, h.base, fun x hx hd ↦ h.env x (hsub x hx) hd⟩

theorem CtxAgree.eval {xs : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2) {e : GExpr}
    (he : ∀ x ∈ e.freeVars [], x ∈ xs) : c1.eval e = c2.eval e := by
  simp only [VContext.eval, VContext.scope, h.aenv]
  apply eval_congr_on
  intro x hx
  rw [Symbolic.ScalarEnv.get_cons, Symbolic.ScalarEnv.get_cons]
  by_cases hd : rvDatabase = x
  · simp [hd, h.base]
  · simp only [if_neg hd]
    exact h.env x (he x hx) (Ne.symm hd)

theorem CtxAgree.pred {xs : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2) {p : GPred}
    (hp : ∀ x ∈ p.freeVars [], x ∈ xs) :
    p.eval c1.scope c1.aenv = p.eval c2.scope c2.aenv := by
  have hc := fun (e : GExpr) (he : ∀ x ∈ e.freeVars [], x ∈ p.freeVars []) ↦
    h.eval (e := e) (fun x hx ↦ hp x (he x hx))
  simp only [VContext.eval] at hc
  cases p with
  | testBit c n =>
      simp only [GPred.eval,
        hc c (fun x hx ↦ by simp [GPred.freeVars, hx]),
        hc n (fun x hx ↦ by simp [GPred.freeVars, hx])]
  | isZero e => simp only [GPred.eval, hc e (fun x hx ↦ by simpa [GPred.freeVars] using hx)]
  | nonzero e => simp only [GPred.eval, hc e (fun x hx ↦ by simpa [GPred.freeVars] using hx)]

theorem CtxAgree.bind {xs : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2) (v : String)
    (n : Nat) (ys : List String) (hys : ∀ x ∈ ys, x ≠ v → x ∈ xs) :
    CtxAgree ys { c1 with env := (v, n) :: c1.env } { c2 with env := (v, n) :: c2.env } := by
  refine ⟨h.aenv, h.base, fun x hx hd ↦ ?_⟩
  simp only [Symbolic.ScalarEnv.get_cons]
  by_cases hv : v = x
  · simp [hv]
  · simp only [if_neg hv]
    exact h.env x (hys x hx (Ne.symm hv)) hd

/-! ## §3. The leaves read only their own names -/

variable {dataCapacity logicalWidth k : Nat}

theorem vWord_congr {xs : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2) (o : Operand)
    (ho : ∀ x ∈ o.fv, x ∈ xs) :
    vWord dataCapacity logicalWidth k c1 o = vWord dataCapacity logicalWidth k c2 o := by
  cases o with
  | data f =>
      simp only [vWord, h.eval (e := f.patch) (fun x hx ↦ ho x (by simp [Operand.fv, hx])),
        h.eval (e := f.logical) (fun x hx ↦ ho x (by simp [Operand.fv, hx]))]
  | port e kind => simp only [vWord, h.eval (e := e) (fun x hx ↦ ho x (by simp [Operand.fv, hx]))]

theorem vWords_congr {xs : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2) :
    ∀ (ops : List Operand), (∀ x ∈ opsFv ops, x ∈ xs) →
      vWords dataCapacity logicalWidth k c1 ops = vWords dataCapacity logicalWidth k c2 ops
  | [], _ => rfl
  | o :: ops, ho => by
      have hsub : ∀ x ∈ opsFv ops, x ∈ opsFv (o :: ops) := fun x hx ↦ by
        simp only [opsFv, List.flatMap_cons, List.mem_append] at hx ⊢
        exact Or.inr hx
      have h1 := vWord_congr (dataCapacity := dataCapacity) (logicalWidth := logicalWidth) (k := k)
        h o (fun x hx ↦ ho x (by simp [opsFv, hx]))
      have h2 := vWords_congr h ops (fun x hx ↦ ho x (hsub x hx))
      simp only [vWords] at h2 ⊢
      rw [List.mapM_cons, List.mapM_cons, h1, h2]

theorem vBase_congr {xs : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2) (l : VLeaf)
    (hl : ∀ x ∈ l.fv, x ∈ xs) :
    vBase dataCapacity logicalWidth k c1 l = vBase dataCapacity logicalWidth k c2 l := by
  funext s
  cases l with
  | measure ops dst =>
      have hw := vWords_congr (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        (k := k) h ops (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      have hd := h.eval (e := dst.idx) (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      simp only [vBase, hw, hd]
  | prepare sp slot =>
      have hd := h.eval (e := slot) (fun x hx ↦ hl x (by simpa [VLeaf.fv] using hx))
      simp only [vBase, hd]
  | frame ops =>
      have hw := vWords_congr (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        (k := k) h ops (fun x hx ↦ hl x (by simpa [VLeaf.fv] using hx))
      simp only [vBase, vFrame, hw]
  | condFrame site ops =>
      have hw := vWords_congr (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        (k := k) h ops (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      have hd := h.eval (e := site.idx) (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      simp only [vBase, vFrame, hw, hd]
  | rotate => rfl
  | readout => rfl
  | fused => rfl
  | fusedH => rfl
  | hadamard => rfl
  | fusedPair => rfl
  | ccz => rfl
  | toffoli => rfl

theorem runBase_congr {xs : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2) :
    ∀ ls : List VLeaf, (∀ l ∈ ls, ∀ x ∈ l.fv, x ∈ xs) →
      runBase dataCapacity logicalWidth k c1 ls = runBase dataCapacity logicalWidth k c2 ls
  | [], _ => rfl
  | l :: ls, hl => by
      funext s
      simp only [runBase]
      rw [vBase_congr h l (hl l (List.mem_cons_self ..)),
        runBase_congr h ls (fun l' hl' ↦ hl l' (List.mem_cons_of_mem _ hl'))]

/-- The names a fused leaf's seventeen leaves read are the fused leaf's. -/
theorem fusedLeaves_fv (g : FusedGate) (c t : FormalRV.QParamQEC.Syntax.LFactor) (a₀ a₁ a₂ : GExpr)
    (r₀ r₁ r₂ r₃ r₄ r₅ : CSite) :
    ∀ l ∈ fusedLeaves g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅, ∀ x ∈ l.fv,
      x ∈ (VLeaf.fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅).fv := by
  cases g <;> simp [fusedLeaves, injectLeaves, VLeaf.fv, opsFv, Operand.fv] <;> tauto

/-- The names one injection's leaves read. -/
theorem injectLeaves_fv (ops : List Operand) (a : GExpr) (ra rb : CSite) (u : Bool) :
    ∀ l ∈ injectLeaves ops a ra rb u, ∀ x ∈ l.fv,
      x ∈ opsFv ops ∨ x ∈ a.freeVars [] ∨ x ∈ ra.idx.freeVars [] ∨ x ∈ rb.idx.freeVars [] := by
  intro l hl x hx
  have hz : opsFv (ops ++ [.port a .z]) = opsFv ops ++ a.freeVars [] := by
    simp [opsFv, Operand.fv]
  have hxa : opsFv [.port a .x] = a.freeVars [] := by simp [opsFv, Operand.fv]
  cases u
  · simp only [injectLeaves, Bool.false_eq_true, if_false, List.append_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl <;>
      simp only [VLeaf.fv, hz, hxa, List.mem_append] at hx <;> tauto
  · simp only [injectLeaves, if_true, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [VLeaf.fv, hz, hxa, List.mem_append] at hx <;> tauto

/-- The names three injections of a `Trio` read. -/
theorem trio_fv (ops₁ ops₂ ops₃ : List Operand) (u₁ u₂ u₃ : Bool) (h : Trio) :
    ∀ l ∈ injectLeaves ops₁ h.a₀ h.r₀ h.r₁ u₁ ++ (injectLeaves ops₂ h.a₁ h.r₂ h.r₃ u₂ ++
        injectLeaves ops₃ h.a₂ h.r₄ h.r₅ u₃), ∀ x ∈ l.fv,
      x ∈ opsFv ops₁ ∨ x ∈ opsFv ops₂ ∨ x ∈ opsFv ops₃ ∨ x ∈ h.ports.flatMap (·.freeVars []) ∨
        x ∈ h.records.flatMap (·.idx.freeVars []) := by
  intro l hl x hx
  simp only [List.mem_append] at hl
  rcases hl with hl | hl | hl
  · rcases injectLeaves_fv _ _ _ _ _ l hl x hx with h' | h' | h' | h' <;>
      simp [Trio.ports, Trio.records, h']
  · rcases injectLeaves_fv _ _ _ _ _ l hl x hx with h' | h' | h' | h' <;>
      simp [Trio.ports, Trio.records, h']
  · rcases injectLeaves_fv _ _ _ _ _ l hl x hx with h' | h' | h' | h' <;>
      simp [Trio.ports, Trio.records, h']

/-- The names `H CX H`'s forty-seven leaves read are the fused leaf's. -/
theorem fusedHLeaves_fv (c t : FormalRV.QParamQEC.Syntax.LFactor) (h₁ p h₂ : Trio) :
    ∀ l ∈ fusedHLeaves c t h₁ p h₂, ∀ x ∈ l.fv, x ∈ (VLeaf.fusedH c t h₁ p h₂).fv := by
  have hc : ∀ x, x ∈ opsFv [.data c] → x ∈ opsFv [.data c, .data t] := fun x hx ↦ by
    simp only [opsFv, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx ⊢
    exact Or.inl hx
  have ht : ∀ x, x ∈ opsFv [.data t] → x ∈ opsFv [.data c, .data t] := fun x hx ↦ by
    simp only [opsFv, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at hx ⊢
    exact Or.inr hx
  have htx : ∀ x, x ∈ opsFv [.data t.asX] → x ∈ opsFv [.data c, .data t] := fun x hx ↦ by
    simp only [opsFv, Operand.fv, FormalRV.QParamQEC.Syntax.LFactor.asX, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_append] at hx ⊢
    exact Or.inr hx
  have hct : ∀ x, x ∈ opsFv [.data c, .data t.asX] → x ∈ opsFv [.data c, .data t] := fun x hx ↦ by
    simpa only [opsFv, Operand.fv, FormalRV.QParamQEC.Syntax.LFactor.asX] using hx
  intro l hl x hx
  show x ∈ opsFv [.data c, .data t] ++
    (h₁.ports ++ p.ports ++ h₂.ports).flatMap (·.freeVars []) ++
    (h₁.records ++ p.records ++ h₂.records).flatMap (·.idx.freeVars [])
  have gO : x ∈ opsFv [.data c, .data t] → x ∈ opsFv [.data c, .data t] ++
      (h₁.ports ++ p.ports ++ h₂.ports).flatMap (·.freeVars []) ++
      (h₁.records ++ p.records ++ h₂.records).flatMap (·.idx.freeVars []) :=
    fun h ↦ List.mem_append_left _ (List.mem_append_left _ h)
  have gP : ∀ q : Trio, q = h₁ ∨ q = p ∨ q = h₂ → x ∈ q.ports.flatMap (·.freeVars []) →
      x ∈ opsFv [.data c, .data t] ++
      (h₁.ports ++ p.ports ++ h₂.ports).flatMap (·.freeVars []) ++
      (h₁.records ++ p.records ++ h₂.records).flatMap (·.idx.freeVars []) := by
    intro q hq h
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp h
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ?_, hxa⟩))
    rcases hq with rfl | rfl | rfl <;> simp [ha]
  have gR : ∀ q : Trio, q = h₁ ∨ q = p ∨ q = h₂ → x ∈ q.records.flatMap (·.idx.freeVars []) →
      x ∈ opsFv [.data c, .data t] ++
      (h₁.ports ++ p.ports ++ h₂.ports).flatMap (·.freeVars []) ++
      (h₁.records ++ p.records ++ h₂.records).flatMap (·.idx.freeVars []) := by
    intro q hq h
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.mp h
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ?_, hxa⟩)
    rcases hq with rfl | rfl | rfl <;> simp [ha]
  simp only [fusedHLeaves, hLeaves, fusedLeaves] at hl
  rcases List.mem_append.mp hl with hl | hl
  · rcases trio_fv [.data t] [.data t.asX] [.data t] false false false h₁ l hl x hx with
      h' | h' | h' | h' | h'
    · exact gO (ht x h')
    · exact gO (htx x h')
    · exact gO (ht x h')
    · exact gP h₁ (Or.inl rfl) h'
    · exact gR h₁ (Or.inl rfl) h'
  rcases List.mem_append.mp hl with hl | hl
  · rcases trio_fv [.data c, .data t.asX] [.data c] [.data t.asX] false true true p l hl x hx with
      h' | h' | h' | h' | h'
    · exact gO (hct x h')
    · exact gO (hc x h')
    · exact gO (htx x h')
    · exact gP p (Or.inr (Or.inl rfl)) h'
    · exact gR p (Or.inr (Or.inl rfl)) h'
  · rcases trio_fv [.data t] [.data t.asX] [.data t] false false false h₂ l hl x hx with
      h' | h' | h' | h' | h'
    · exact gO (ht x h')
    · exact gO (htx x h')
    · exact gO (ht x h')
    · exact gP h₂ (Or.inr (Or.inr rfl)) h'
    · exact gR h₂ (Or.inr (Or.inr rfl)) h'

/-- The names `H`'s fifteen leaves read are the fused leaf's. -/
theorem hadLeaves_fv (q : FormalRV.QParamQEC.Syntax.LFactor) (xFirst : Bool) (h : Trio) :
    ∀ l ∈ hadLeaves q xFirst h, ∀ x ∈ l.fv, x ∈ (VLeaf.hadamard q xFirst h).fv := by
  have hq : ∀ x, x ∈ opsFv [.data q] → x ∈ opsFv [.data q] := fun _ h ↦ h
  have hqx : ∀ x, x ∈ opsFv [.data q.asX] → x ∈ opsFv [.data q] := fun x hx ↦ by
    simpa only [opsFv, Operand.fv, FormalRV.QParamQEC.Syntax.LFactor.asX] using hx
  intro l hl x hx
  show x ∈ opsFv [.data q] ++ h.ports.flatMap (·.freeVars []) ++
    h.records.flatMap (·.idx.freeVars [])
  have key : x ∈ opsFv [.data q] ∨ x ∈ h.ports.flatMap (·.freeVars []) ∨
      x ∈ h.records.flatMap (·.idx.freeVars []) := by
    unfold hadLeaves hLeavesOn at hl
    split at hl
    · rcases trio_fv [.data q.asX] [.data q] [.data q.asX] false false false h l hl x hx with
        h' | h' | h' | h' | h'
      · exact Or.inl (hqx x h')
      · exact Or.inl h'
      · exact Or.inl (hqx x h')
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
    · rcases trio_fv [.data q] [.data q.asX] [.data q] false false false h l hl x hx with
        h' | h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inl (hqx x h')
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')
  rcases key with h' | h' | h'
  · exact List.mem_append_left _ (List.mem_append_left _ h')
  · exact List.mem_append_left _ (List.mem_append_right _ h')
  · exact List.mem_append_right _ h'

/-- The names the pair's twenty-three leaves read are the fused leaf's. -/
theorem pairLeaves_fv (c t u : FormalRV.QParamQEC.Syntax.LFactor) (p : Trio) (a₃ : GExpr)
    (r₆ r₇ : CSite) :
    ∀ l ∈ pairLeaves c t u p a₃ r₆ r₇, ∀ x ∈ l.fv, x ∈ (VLeaf.fusedPair c t u p a₃ r₆ r₇).fv := by
  intro l hl x hx
  show x ∈ opsFv [.data c, .data t, .data u] ++ (p.ports ++ [a₃]).flatMap (·.freeVars []) ++
    (p.records ++ [r₆, r₇]).flatMap (·.idx.freeVars [])
  have gO : ∀ o ∈ [Operand.data c, .data t, .data u], x ∈ o.fv →
      x ∈ opsFv [.data c, .data t, .data u] ++ (p.ports ++ [a₃]).flatMap (·.freeVars []) ++
        (p.records ++ [r₆, r₇]).flatMap (·.idx.freeVars []) := fun o ho hxo ↦
    List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨o, ho, hxo⟩))
  have gOs : ∀ ops : List Operand, (∀ o ∈ ops, o ∈ [Operand.data c, .data t, .data u]) →
      x ∈ opsFv ops →
      x ∈ opsFv [.data c, .data t, .data u] ++ (p.ports ++ [a₃]).flatMap (·.freeVars []) ++
        (p.records ++ [r₆, r₇]).flatMap (·.idx.freeVars []) := fun ops hops hx' ↦ by
    obtain ⟨o, ho, hxo⟩ := List.mem_flatMap.mp hx'
    exact gO o (hops o ho) hxo
  have gP : ∀ a ∈ p.ports ++ [a₃], x ∈ a.freeVars [] →
      x ∈ opsFv [.data c, .data t, .data u] ++ (p.ports ++ [a₃]).flatMap (·.freeVars []) ++
        (p.records ++ [r₆, r₇]).flatMap (·.idx.freeVars []) := fun a ha hxa ↦
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, hxa⟩))
  have gR : ∀ r ∈ p.records ++ [r₆, r₇], x ∈ r.idx.freeVars [] →
      x ∈ opsFv [.data c, .data t, .data u] ++ (p.ports ++ [a₃]).flatMap (·.freeVars []) ++
        (p.records ++ [r₆, r₇]).flatMap (·.idx.freeVars []) := fun r hr hxr ↦
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hxr⟩)
  have hinj : ∀ (ops : List Operand) (a : GExpr) (ra rb : CSite) (u' : Bool),
      (∀ o ∈ ops, o ∈ [Operand.data c, .data t, .data u]) → a ∈ p.ports ++ [a₃] →
      ra ∈ p.records ++ [r₆, r₇] → rb ∈ p.records ++ [r₆, r₇] →
      l ∈ injectLeaves ops a ra rb u' →
      x ∈ opsFv [.data c, .data t, .data u] ++ (p.ports ++ [a₃]).flatMap (·.freeVars []) ++
        (p.records ++ [r₆, r₇]).flatMap (·.idx.freeVars []) := by
    intro ops a ra rb u' hops ha hra hrb hl'
    rcases injectLeaves_fv ops a ra rb u' l hl' x hx with h' | h' | h' | h'
    · exact gOs ops hops h'
    · exact gP a ha h'
    · exact gR ra hra h'
    · exact gR rb hrb h'
  simp only [pairLeaves, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hl
  rcases hl with hl | hl | hl | hl | hl
  · exact hinj _ _ _ _ _ (by simp) (by simp [Trio.ports]) (by simp [Trio.records])
      (by simp [Trio.records]) hl
  · subst hl
    simp only [VLeaf.fv] at hx
    exact gOs _ (by simp) hx
  · exact hinj _ _ _ _ _ (by simp) (by simp [Trio.ports]) (by simp [Trio.records])
      (by simp [Trio.records]) hl
  · exact hinj _ _ _ _ _ (by simp) (by simp [Trio.ports]) (by simp [Trio.records])
      (by simp [Trio.records]) hl
  · exact hinj _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) hl

/-- The names an item reads. -/
def GItem.fv : GItem → List String
  | .leaf l => l.fv
  | .guard site ls => site.idx.freeVars [] ++ ls.flatMap VLeaf.fv

theorem runGItems_congr {xs : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2) :
    ∀ items : List GItem, (∀ it ∈ items, ∀ x ∈ it.fv, x ∈ xs) →
      runGItems dataCapacity logicalWidth k c1 items = runGItems dataCapacity logicalWidth k c2 items
  | [], _ => rfl
  | .leaf l :: rest, hl => by
      funext s
      simp only [runGItems]
      rw [vBase_congr h l (fun x hx ↦ hl _ (List.mem_cons_self ..) x hx),
        runGItems_congr h rest (fun it hit ↦ hl it (List.mem_cons_of_mem _ hit))]
  | .guard site ls :: rest, hl => by
      funext s
      have hs := hl _ (List.mem_cons_self ..)
      have he := h.eval (e := site.idx) (fun x hx ↦ hs x (by simp [GItem.fv, hx]))
      simp only [runGItems]
      rw [he, runBase_congr h ls (fun l hl' x hx ↦ hs x (by
          simp only [GItem.fv, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨l, hl', hx⟩)),
        runGItems_congr h rest (fun it hit ↦ hl it (List.mem_cons_of_mem _ hit))]

/-- The names the `CCZ` pattern's items read are the fused leaf's. -/
theorem cczGItems_fv (a b c : FormalRV.QParamQEC.Syntax.LFactor) (us : List TUnit)
    (ns : List Quart) :
    ∀ it ∈ cczGItems a b c us ns, ∀ x ∈ it.fv, x ∈ (VLeaf.ccz a b c us ns).fv := by
  intro it hit x hx
  show x ∈ opsFv [.data a, .data b, .data c] ++ (cczPorts us ns).flatMap (·.freeVars []) ++
    (cczRecords us ns).flatMap (·.idx.freeVars [])
  have gOs : ∀ ops : List Operand, (∀ o ∈ ops, o ∈ [Operand.data a, .data b, .data c]) →
      x ∈ opsFv ops →
      x ∈ opsFv [.data a, .data b, .data c] ++ (cczPorts us ns).flatMap (·.freeVars []) ++
        (cczRecords us ns).flatMap (·.idx.freeVars []) := fun ops hops hx' ↦ by
    obtain ⟨o, ho, hxo⟩ := List.mem_flatMap.mp hx'
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨o, hops o ho, hxo⟩))
  have gP : ∀ e ∈ cczPorts us ns, x ∈ e.freeVars [] →
      x ∈ opsFv [.data a, .data b, .data c] ++ (cczPorts us ns).flatMap (·.freeVars []) ++
        (cczRecords us ns).flatMap (·.idx.freeVars []) := fun e he hxe ↦
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hxe⟩))
  have gR : ∀ r ∈ cczRecords us ns, x ∈ r.idx.freeVars [] →
      x ∈ opsFv [.data a, .data b, .data c] ++ (cczPorts us ns).flatMap (·.freeVars []) ++
        (cczRecords us ns).flatMap (·.idx.freeVars []) := fun r hr hxr ↦
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hxr⟩)
  have hinj : ∀ (ops : List Operand) (e : GExpr) (ra rb : CSite) (u' : Bool) (l : VLeaf),
      (∀ o ∈ ops, o ∈ [Operand.data a, .data b, .data c]) → e ∈ cczPorts us ns →
      ra ∈ cczRecords us ns → rb ∈ cczRecords us ns → l ∈ injectLeaves ops e ra rb u' →
      x ∈ l.fv →
      x ∈ opsFv [.data a, .data b, .data c] ++ (cczPorts us ns).flatMap (·.freeVars []) ++
        (cczRecords us ns).flatMap (·.idx.freeVars []) := by
    intro ops e ra rb u' l hops he hra hrb hl' hxl
    rcases injectLeaves_fv ops e ra rb u' l hl' x hxl with h' | h' | h' | h'
    · exact gOs ops hops h'
    · exact gP e he h'
    · exact gR ra hra h'
    · exact gR rb hrb h'
  obtain ⟨⟨ops, u, n⟩, hp, hit⟩ := List.mem_flatMap.mp hit
  have hops : ∀ o ∈ ops, o ∈ [Operand.data a, .data b, .data c] := by
    have := (List.of_mem_zip hp).1
    simp only [cczAxes, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro o ho <;> simp at ho ⊢ <;>
      tauto
  have hu : u ∈ us := (List.of_mem_zip (List.of_mem_zip hp).2).1
  have hn : ∀ q, n = some q → q ∈ ns := by
    intro q hq
    have := (List.of_mem_zip (List.of_mem_zip hp).2).2
    simp only [cczNegs, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h | h | h | h | h <;> rw [hq] at h <;> first
      | cases h
      | exact List.mem_of_getElem? h.symm
  have hPu : ∀ e ∈ u.ports, e ∈ cczPorts us ns := fun e he ↦
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, hu, he⟩)
  have hRu : ∀ r ∈ u.records, r ∈ cczRecords us ns := fun r hr ↦
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨u, hu, hr⟩)
  simp only [tItems, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with (rfl | rfl | rfl | rfl | rfl) | hit
  · simp only [GItem.fv, VLeaf.fv] at hx
    exact gP _ (hPu _ (by simp [TUnit.ports])) hx
  · simp only [GItem.fv, VLeaf.fv, opsFv, List.flatMap_append, List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact gOs ops hops hx
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Operand.fv] at hx
      exact gP _ (hPu _ (by simp [TUnit.ports])) hx
    · exact gR _ (hRu _ (by simp [TUnit.records])) hx
  · simp only [GItem.fv, VLeaf.fv, opsFv, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Operand.fv, List.mem_append] at hx
    rcases hx with hx | hx
    · exact gP _ (hPu _ (by simp [TUnit.ports])) hx
    · exact gR _ (hRu _ (by simp [TUnit.records])) hx
  · simp only [GItem.fv, VLeaf.fv, List.mem_append] at hx
    rcases hx with hx | hx
    · exact gR _ (hRu _ (by simp [TUnit.records])) hx
    · exact gOs ops hops hx
  · simp only [GItem.fv, List.mem_append, List.mem_flatMap] at hx
    rcases hx with hx | ⟨l, hl, hx⟩
    · exact gR _ (hRu _ (by simp [TUnit.records])) hx
    · exact hinj ops u.q u.q₀ u.q₁ false l hops (hPu _ (by simp [TUnit.ports]))
        (hRu _ (by simp [TUnit.records])) (hRu _ (by simp [TUnit.records])) hl hx
  · cases n with
    | none => simp at hit
    | some q =>
        simp only [List.mem_map] at hit
        obtain ⟨l, hl, rfl⟩ := hit
        have hq := hn q rfl
        exact hinj ops q.a q.r₀ q.r₁ true l hops
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp [Quart.ports]⟩))
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp [Quart.records]⟩))
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, hq, by simp [Quart.records]⟩)) hl hx

/-- The names the `CCX` pattern’s items read are the fused leaf’s. -/
theorem toffGItems_fv (a b t : FormalRV.QParamQEC.Syntax.LFactor) (pre : Option Quart) (x₁ : Quart)
    (us : List TUnit) (ns : List Quart) (x₂ : Quart) (post : Option Quart) :
    ∀ it ∈ toffGItems a b t pre x₁ us ns x₂ post, ∀ x ∈ it.fv,
      x ∈ (VLeaf.toffoli a b t pre x₁ us ns x₂ post).fv := by
  intro it hit x hx
  show x ∈ opsFv [.data a, .data b, .data t] ++
    (toffPorts pre x₁ us ns x₂ post).flatMap (·.freeVars []) ++
    (toffRecords pre x₁ us ns x₂ post).flatMap (·.idx.freeVars [])
  have gOs : ∀ ops : List Operand,
      (∀ o ∈ ops, o ∈ [Operand.data a, .data b, .data t, .data t.asX]) → x ∈ opsFv ops →
      x ∈ opsFv [.data a, .data b, .data t] ++
        (toffPorts pre x₁ us ns x₂ post).flatMap (·.freeVars []) ++
        (toffRecords pre x₁ us ns x₂ post).flatMap (·.idx.freeVars []) := fun ops hops hx₁ ↦ by
    obtain ⟨o, ho, hxo⟩ := List.mem_flatMap.mp hx₁
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ?_))
    rcases List.mem_cons.mp (hops o ho) with rfl | h
    · exact ⟨_, by simp, hxo⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, by simp, hxo⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, by simp, hxo⟩
    · simp only [List.mem_singleton] at h
      subst h
      exact ⟨.data t, by simp, by simpa [Operand.fv] using hxo⟩
  have gP : ∀ e ∈ toffPorts pre x₁ us ns x₂ post, x ∈ e.freeVars [] →
      x ∈ opsFv [.data a, .data b, .data t] ++
        (toffPorts pre x₁ us ns x₂ post).flatMap (·.freeVars []) ++
        (toffRecords pre x₁ us ns x₂ post).flatMap (·.idx.freeVars []) := fun e he hxe ↦
    List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hxe⟩))
  have gR : ∀ r ∈ toffRecords pre x₁ us ns x₂ post, x ∈ r.idx.freeVars [] →
      x ∈ opsFv [.data a, .data b, .data t] ++
        (toffPorts pre x₁ us ns x₂ post).flatMap (·.freeVars []) ++
        (toffRecords pre x₁ us ns x₂ post).flatMap (·.idx.freeVars []) := fun r hr hxr ↦
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, hr, hxr⟩)
  have hq : ∀ (ops : List Operand) (q : Quart) (u₀ : Bool) (l : VLeaf),
      (∀ o ∈ ops, o ∈ [Operand.data a, .data b, .data t, .data t.asX]) →
      q.a ∈ toffPorts pre x₁ us ns x₂ post → q.r₀ ∈ toffRecords pre x₁ us ns x₂ post →
      q.r₁ ∈ toffRecords pre x₁ us ns x₂ post → l ∈ injectLeaves ops q.a q.r₀ q.r₁ u₀ →
      x ∈ l.fv →
      x ∈ opsFv [.data a, .data b, .data t] ++
        (toffPorts pre x₁ us ns x₂ post).flatMap (·.freeVars []) ++
        (toffRecords pre x₁ us ns x₂ post).flatMap (·.idx.freeVars []) := by
    intro ops q u₀ l hops ha hr₀ hr₁ hl hxl
    rcases injectLeaves_fv ops q.a q.r₀ q.r₁ u₀ l hl x hxl with h | h | h | h
    · exact gOs ops hops h
    · exact gP _ ha h
    · exact gR _ hr₀ h
    · exact gR _ hr₁ h
  have hZ : ∀ o ∈ [Operand.data t], o ∈ [Operand.data a, .data b, .data t, .data t.asX] := by
    intro o ho; simp only [List.mem_singleton] at ho; subst ho; simp
  have hX : ∀ o ∈ [Operand.data t.asX], o ∈ [Operand.data a, .data b, .data t, .data t.asX] := by
    intro o ho; simp only [List.mem_singleton] at ho; subst ho; simp
  have hopt : ∀ (q : Option Quart), (∀ q₀ ∈ q, q₀.a ∈ toffPorts pre x₁ us ns x₂ post ∧
      q₀.r₀ ∈ toffRecords pre x₁ us ns x₂ post ∧ q₀.r₁ ∈ toffRecords pre x₁ us ns x₂ post) →
      ∀ l ∈ optLeaves [.data t] false q, x ∈ l.fv →
      x ∈ opsFv [.data a, .data b, .data t] ++
        (toffPorts pre x₁ us ns x₂ post).flatMap (·.freeVars []) ++
        (toffRecords pre x₁ us ns x₂ post).flatMap (·.idx.freeVars []) := by
    intro q hmem l hl hxl
    cases q with
    | none => simp [optLeaves] at hl
    | some q₀ =>
        obtain ⟨ha, hr₀, hr₁⟩ := hmem q₀ rfl
        exact hq [.data t] q₀ false l hZ ha hr₀ hr₁ hl hxl
  have hP : ∀ q₀ ∈ pre, q₀.a ∈ toffPorts pre x₁ us ns x₂ post ∧
      q₀.r₀ ∈ toffRecords pre x₁ us ns x₂ post ∧ q₀.r₁ ∈ toffRecords pre x₁ us ns x₂ post := by
    intro q₀ hq₀; simp only [Option.mem_def] at hq₀; subst hq₀
    simp [toffPorts, toffRecords, optPorts, optRecords, Quart.ports, Quart.records]
  have hQ : ∀ q₀ ∈ post, q₀.a ∈ toffPorts pre x₁ us ns x₂ post ∧
      q₀.r₀ ∈ toffRecords pre x₁ us ns x₂ post ∧ q₀.r₁ ∈ toffRecords pre x₁ us ns x₂ post := by
    intro q₀ hq₀; simp only [Option.mem_def] at hq₀; subst hq₀
    simp [toffPorts, toffRecords, optPorts, optRecords, Quart.ports, Quart.records]
  have h₁ : x₁.a ∈ toffPorts pre x₁ us ns x₂ post ∧ x₁.r₀ ∈ toffRecords pre x₁ us ns x₂ post ∧
      x₁.r₁ ∈ toffRecords pre x₁ us ns x₂ post := by
    simp [toffPorts, toffRecords, Quart.ports, Quart.records]
  have h₂ : x₂.a ∈ toffPorts pre x₁ us ns x₂ post ∧ x₂.r₀ ∈ toffRecords pre x₁ us ns x₂ post ∧
      x₂.r₁ ∈ toffRecords pre x₁ us ns x₂ post := by
    simp [toffPorts, toffRecords, Quart.ports, Quart.records]
  simp only [toffGItems, List.mem_append, List.mem_map] at hit
  rcases hit with (⟨l, hl, rfl⟩ | hit) | ⟨l, hl, rfl⟩
  · simp only [GItem.fv] at hx
    simp only [List.mem_append, List.mem_singleton] at hl
    rcases hl with (hl | hl) | rfl
    · exact hopt pre hP l hl hx
    · exact hq [.data t.asX] x₁ false l hX h₁.1 h₁.2.1 h₁.2.2 hl hx
    · simp only [VLeaf.fv] at hx
      exact gOs [.data t] hZ hx
  · have h := cczGItems_fv a b t us ns it hit x hx
    simp only [VLeaf.fv, List.mem_append, List.mem_flatMap] at h
    rcases h with (h | ⟨e, he, hxe⟩) | ⟨r, hr, hxr⟩
    · exact gOs _ (by intro o ho; simp at ho ⊢; tauto) h
    · exact gP e (by simp [toffPorts, he]) hxe
    · exact gR r (by simp [toffRecords, hr]) hxr
  · simp only [GItem.fv] at hx
    rcases hl with hl | hl
    · exact hq [.data t.asX] x₂ false l hX h₂.1 h₂.2.1 h₂.2.2 hl hx
    · exact hopt post hQ l hl hx

theorem vLeaf_congr {xs : List String} {c1 c2 : VContext} (h : CtxAgree xs c1 c2) (l : VLeaf)
    (hl : ∀ x ∈ l.fv, x ∈ xs) :
    vLeaf dataCapacity logicalWidth k c1 l = vLeaf dataCapacity logicalWidth k c2 l := by
  funext s
  cases l with
  | measure ops dst =>
      have hw := vWords_congr (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        (k := k) h ops (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      have hd := h.eval (e := dst.idx) (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      simp only [vLeaf, hw, hd]
  | prepare sp slot =>
      have hd := h.eval (e := slot) (fun x hx ↦ hl x (by simpa [VLeaf.fv] using hx))
      simp only [vLeaf, hd]
  | rotate ng axis exp magic al ah cl ch =>
      have hw := vWords_congr (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        (k := k) h axis (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      have hd := h.eval (e := exp) (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      simp only [vLeaf, hw, hd]
  | frame ops =>
      have hw := vWords_congr (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        (k := k) h ops (fun x hx ↦ hl x (by simpa [VLeaf.fv] using hx))
      simp only [vLeaf, vFrame, hw]
  | condFrame site ops =>
      have hw := vWords_congr (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        (k := k) h ops (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      have hd := h.eval (e := site.idx) (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      simp only [vLeaf, vFrame, hw, hd]
  | readout slot kind dst =>
      have hw := vWords_congr (dataCapacity := dataCapacity) (logicalWidth := logicalWidth)
        (k := k) h [.port slot kind] (fun x hx ↦ hl x (by
          simp only [opsFv, Operand.fv, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx
          simp [VLeaf.fv, hx]))
      have hd := h.eval (e := dst.idx) (fun x hx ↦ hl x (by simp [VLeaf.fv, hx]))
      simp only [vLeaf, hw, hd]
  | fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =>
      simp only [vLeaf]
      rw [runBase_congr h _ (fun l hl' x hx ↦ hl x (fusedLeaves_fv g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅
        l hl' x hx))]
  | fusedH c t h₁ p h₂ =>
      simp only [vLeaf]
      rw [runBase_congr h _ (fun l hl' x hx ↦ hl x (fusedHLeaves_fv c t h₁ p h₂ l hl' x hx))]
  | hadamard q xFirst h' =>
      simp only [vLeaf]
      rw [runBase_congr h _ (fun l hl' x hx ↦ hl x (hadLeaves_fv q xFirst h' l hl' x hx))]
  | fusedPair c t u p a₃ r₆ r₇ =>
      simp only [vLeaf]
      rw [runBase_congr h _ (fun l hl' x hx ↦ hl x (pairLeaves_fv c t u p a₃ r₆ r₇ l hl' x hx))]
  | ccz a b c us ns =>
      simp only [vLeaf]
      rw [runGItems_congr h _ (fun it hit x hx ↦ hl x (cczGItems_fv a b c us ns it hit x hx))]
  | toffoli a b t pre x₁ us ns x₂ post =>
      simp only [vLeaf]
      rw [runGItems_congr h _ (fun it hit x hx ↦
        hl x (toffGItems_fv a b t pre x₁ us ns x₂ post it hit x hx))]

/-! ## §4. Runs read only their own names -/

/-- **Structural congruence**, for call algebras that read only their arguments and what
the callee's cone reads. -/
theorem vevalBody_congr (R : String → List String) (call1 call2 : VCallAlgebra (Density logicalWidth))
    (hcall : ∀ c1 c2 g args base, CtxAgree (args.flatMap (·.freeVars []) ++ base.freeVars [] ++ R g)
      c1 c2 → call1 c1 g args base = call2 c2 g args base) :
    ∀ (v : VProg) (c1 c2 : VContext), CtxAgree (vfv v ++ vbelow R v) c1 c2 →
      vevalBody (vLeaf dataCapacity logicalWidth k) call1 c1 v =
        vevalBody (vLeaf dataCapacity logicalWidth k) call2 c2 v
  | .skip, _, _, _ => rfl
  | .leaf l, c1, c2, h => by
      funext s
      exact congrFun (vLeaf_congr h l (fun x hx ↦ by simp [vfv, hx])) s
  | .seq a b, c1, c2, h => by
      funext s
      have ha := vevalBody_congr R call1 call2 hcall a c1 c2
        (h.mono (fun x hx ↦ by simp only [vfv, vbelow, vcalls, List.flatMap_append, List.mem_append] at hx ⊢; tauto))
      have hb := vevalBody_congr R call1 call2 hcall b c1 c2
        (h.mono (fun x hx ↦ by simp only [vfv, vbelow, vcalls, List.flatMap_append, List.mem_append] at hx ⊢; tauto))
      simp only [vevalBody, ha, hb]
  | .forRange v lo hi b, c1, c2, h => by
      funext s
      have hlo := h.eval (e := lo) (fun x hx ↦ by simp [vfv, hx])
      have hhi := h.eval (e := hi) (fun x hx ↦ by simp [vfv, hx])
      simp only [vevalBody, hlo, hhi]
      congr 1
      funext i
      exact vevalBody_congr R call1 call2 hcall b _ _ (h.bind v _ _ (fun x hx hv ↦ by
        simp only [List.mem_append, vfv, vbelow, vcalls, List.mem_filter, bne_iff_ne, ne_eq] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl (Or.inr ⟨hx, hv⟩)
        · exact Or.inr hx))
  | .forDown v hi b, c1, c2, h => by
      funext s
      have hhi := h.eval (e := hi) (fun x hx ↦ by simp [vfv, hx])
      simp only [vevalBody, hhi]
      congr 1
      funext i
      exact vevalBody_congr R call1 call2 hcall b _ _ (h.bind v _ _ (fun x hx hv ↦ by
        simp only [List.mem_append, vfv, vbelow, vcalls, List.mem_filter, bne_iff_ne, ne_eq] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inl (Or.inr ⟨hx, hv⟩)
        · exact Or.inr hx))
  | .ite p a b, c1, c2, h => by
      funext s
      have hp := h.pred (p := p) (fun x hx ↦ by simp [vfv, hx])
      have ha := vevalBody_congr R call1 call2 hcall a c1 c2
        (h.mono (fun x hx ↦ by simp only [vfv, vbelow, vcalls, List.flatMap_append, List.mem_append] at hx ⊢; tauto))
      have hb := vevalBody_congr R call1 call2 hcall b c1 c2
        (h.mono (fun x hx ↦ by simp only [vfv, vbelow, vcalls, List.flatMap_append, List.mem_append] at hx ⊢; tauto))
      simp only [vevalBody, hp, ha, hb]
  | .guard site b, c1, c2, h => by
      funext s
      have hs := h.eval (e := site.idx) (fun x hx ↦ by simp [vfv, hx])
      have hb := vevalBody_congr R call1 call2 hcall b c1 c2
        (h.mono (fun x hx ↦ by simp only [vfv, vbelow, vcalls, List.flatMap_append, List.mem_append] at hx ⊢; tauto))
      simp only [vevalBody, hs, hb]
  | .call g args base, c1, c2, h => by
      funext s
      exact congrFun (hcall c1 c2 g args base (h.mono (fun x hx ↦ by
        simp only [vfv, vbelow_call, List.mem_append] at hx ⊢; tauto))) s

theorem get_append_notKey (x : String) :
    ∀ (pre e : VarEnv), x ∉ pre.map Prod.fst → ScalarEnv.get (pre ++ e) x = ScalarEnv.get e x
  | [], _, _ => rfl
  | p :: pre, e, h => by
      simp only [List.map_cons, List.mem_cons, not_or] at h
      rw [List.cons_append, Symbolic.ScalarEnv.get_cons, if_neg (fun hp ↦ h.1 hp.symm)]
      exact get_append_notKey x pre e h.2

theorem get_append_key (x : String) :
    ∀ (pre e1 e2 : VarEnv), x ∈ pre.map Prod.fst →
      ScalarEnv.get (pre ++ e1) x = ScalarEnv.get (pre ++ e2) x
  | [], _, _, h => by simp at h
  | p :: pre, e1, e2, h => by
      rw [List.cons_append, List.cons_append, Symbolic.ScalarEnv.get_cons, Symbolic.ScalarEnv.get_cons]
      split_ifs with hp
      · rfl
      · simp only [List.map_cons, List.mem_cons] at h
        exact get_append_key x pre e1 e2 (h.resolve_left (fun h' ↦ hp h'.symm))

/-- The callee contexts of agreeing callers agree on the callee's names and on what its calls
read, when the read map covers the callee. -/
theorem called_agree (R : String → List String) {c1 c2 : VContext} (vg : VGadget)
    (args : List GExpr) (base : GExpr)
    (h : CtxAgree (args.flatMap (·.freeVars []) ++ base.freeVars [] ++ R vg.name) c1 c2)
    (hclosed : (∀ x ∈ vfv vg.body, x ∈ vg.params ∨ x = rvDatabase ∨ x ∈ R vg.name) ∧
      ∀ x ∈ vbelow R vg.body, x ∈ R vg.name)
    (hlen : vg.params.length = args.length) :
    CtxAgree (vfv vg.body ++ vbelow R vg.body) (c1.called vg args base) (c2.called vg args base) := by
  have hargs : args.map c1.eval = args.map c2.eval := by
    apply List.map_congr_left
    intro e he
    exact h.eval (fun x hx ↦ List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨e, he, hx⟩)))
  refine ⟨h.aenv, ?_, fun x hx hd ↦ ?_⟩
  · exact h.eval (fun x hx ↦ by simp [hx])
  · simp only [VContext.called, hargs]
    have hkeys : (vg.params.zip (args.map c2.eval)).map Prod.fst = vg.params :=
      List.map_fst_zip (by simp [hlen])
    by_cases hk : x ∈ vg.params
    · exact get_append_key x _ _ _ (by rw [hkeys]; exact hk)
    · have hk' : x ∉ (vg.params.zip (args.map c2.eval)).map Prod.fst := by rw [hkeys]; exact hk
      rw [get_append_notKey x _ _ hk', get_append_notKey x _ _ hk']
      apply h.env x ?_ hd
      rcases List.mem_append.mp hx with hx | hx
      · rcases hclosed.1 x hx with hp | hp | hp
        · exact absurd hp hk
        · exact absurd hp hd
        · simp [hp]
      · simp [hclosed.2 x hx]

theorem find_name {vgs : List VGadget} {g : String} {vg : VGadget}
    (h : vgs.find? (fun vg ↦ vg.name == g) = some vg) : vg.name = g := by
  simpa using List.find?_some h

/-- **Congruence of runs**, for a read map covering the gadgets. -/
theorem veval_congr (R : String → List String) {vgs : List VGadget} (hclosed : VClosed R vgs) :
    ∀ (n : Nat) (v : VProg) (c1 c2 : VContext), CtxAgree (vfv v ++ vbelow R v) c1 c2 →
      veval (vLeaf dataCapacity logicalWidth k) vgs n c1 v =
        veval (vLeaf dataCapacity logicalWidth k) vgs n c2 v := by
  intro n
  induction n with
  | zero =>
      intro v c1 c2 h
      simp only [veval]
      exact vevalBody_congr R (fun _ name _ _ _ ↦ .error (.callFuel name))
        (fun _ name _ _ _ ↦ .error (.callFuel name)) (fun _ _ _ _ _ _ ↦ rfl) v c1 c2 h
  | succ n ih =>
      intro v c1 c2 h
      simp only [veval]
      apply vevalBody_congr R _ _ ?_ v c1 c2 h
      intro d1 d2 g args base hd
      funext s
      cases hf : vgs.find? (fun vg ↦ vg.name == g) with
      | none => simp only
      | some vg =>
          simp only
          have hname := find_name hf
          split
          · rename_i hlen
            exact congrFun (ih vg.body _ _ (called_agree R vg args base (hname ▸ hd)
              (hclosed vg (List.mem_of_find?_eq_some hf)) hlen)) s
          · rfl

/-! ## §5. The static callee context -/

/-- The context a callee runs in under the target's static scope: its formals over the
program's globals `P`. -/
def staticCtx (P : VarEnv) (vctx : VContext) (vg : VGadget) (args : List GExpr) (base : GExpr) :
    VContext :=
  { env := vg.params.zip (args.map vctx.eval) ++ P, aenv := vctx.aenv, base := vctx.eval base }

theorem zip_keys (vg : VGadget) (vals : List Nat) (hlen : vg.params.length = vals.length) :
    (vg.params.zip vals).map Prod.fst = vg.params :=
  List.map_fst_zip (by simp [hlen])

/-- **A closed callee runs the same under dynamic and static scope**, from a caller that
still shows the globals its cone reads. -/
theorem called_static (R : String → List String) {vgs : List VGadget} (hclosed : VClosed R vgs)
    {vg : VGadget} (hvg : vg ∈ vgs) {P : VarEnv} {vctx : VContext}
    (hvis : Visible (R vg.name) P vctx)
    (args : List GExpr) (base : GExpr) (hlen : vg.params.length = args.length) (n : Nat) :
    veval (vLeaf dataCapacity logicalWidth k) vgs n (vctx.called vg args base) vg.body =
      veval (vLeaf dataCapacity logicalWidth k) vgs n (staticCtx P vctx vg args base) vg.body := by
  apply veval_congr R hclosed
  refine ⟨rfl, rfl, fun x hx hd ↦ ?_⟩
  have hkeys := zip_keys vg (args.map vctx.eval) (by simp [hlen])
  simp only [VContext.called, staticCtx]
  by_cases hk : x ∈ vg.params
  · exact get_append_key x _ _ _ (by rw [hkeys]; exact hk)
  · have hk' : x ∉ (vg.params.zip (args.map vctx.eval)).map Prod.fst := by rw [hkeys]; exact hk
    rw [get_append_notKey x _ _ hk', get_append_notKey x _ _ hk']
    apply hvis x ?_ hd
    rcases List.mem_append.mp hx with hx | hx
    · rcases (hclosed vg hvg).1 x hx with hp | hp | hp
      · exact absurd hp hk
      · exact absurd hp hd
      · exact hp
    · exact (hclosed vg hvg).2 x hx

/-- The static context shows the globals the callee's calls read, when no formal is one. -/
theorem static_visible (R : String → List String) (P : VarEnv) (vctx : VContext) (vg : VGadget)
    (args : List GExpr) (base : GExpr) (hlen : vg.params.length = args.length)
    (hK : ∀ x ∈ vg.params, x ∉ vbelow R vg.body) :
    Visible (vbelow R vg.body) P (staticCtx P vctx vg args base) := by
  intro x hx _
  have hkeys := zip_keys vg (args.map vctx.eval) (by simp [hlen])
  have hk' : x ∉ (vg.params.zip (args.map vctx.eval)).map Prod.fst := by
    rw [hkeys]; exact fun hp ↦ hK x hp hx
  exact get_append_notKey x _ _ hk'

theorem Visible.mono {K K' : List String} {P : VarEnv} {vctx : VContext} (h : Visible K P vctx)
    (hsub : ∀ x ∈ K', x ∈ K) : Visible K' P vctx :=
  fun x hx hd ↦ h x (hsub x hx) hd

/-- Binding a name outside `K` keeps the globals visible. -/
theorem visible_bind {K : List String} {P : VarEnv} {vctx : VContext} (h : Visible K P vctx)
    {v : String} (hv : v ∉ K) (n : Nat) : Visible K P { vctx with env := (v, n) :: vctx.env } := by
  intro x hx hd
  show ScalarEnv.get ((v, n) :: vctx.env) x = _
  have hne : v ≠ x := by rintro rfl; exact hv hx
  rw [Symbolic.ScalarEnv.get_cons, if_neg hne]
  exact h x hx hd

end FormalRV.Compile.Passes.Select
