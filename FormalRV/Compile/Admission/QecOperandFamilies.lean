import FormalRV.Compile.Admission.QecFamilyScope

/-! Resolve statement operand families before the system ABI erases their names.
A unit has one data register and one encoded-ancilla register. An explicit data-family
declaration replaces the inherited name; it does not add a second physical register.
This checks all syntactic bodies, independent of loops, guards and reachability. Address
bounds, allocation liveness, extraction-address bindings and quantum actions are separate.
-/
namespace FormalRV.Compile.QecOperandFamilies
open FormalRV.QParamQEC.Syntax

inductive Role where
  | data | logicalAncilla
  deriving DecidableEq, Repr

def resolve (data family : String) : Option Role :=
  if family = "LogicalAncilla" then some .logicalAncilla
  else if family = data then some .data else none

/-- The historical R2 dispatch is sound only after the family has been admitted. -/
def loweredRole (family : String) : Role :=
  if family = "LogicalAncilla" then .logicalAncilla else .data

theorem admitted_role {data family : String} {role : Role}
    (accepted : resolve data family = some role) : loweredRole family = role := by
  unfold resolve at accepted
  split_ifs at accepted <;> simp_all [loweredRole]

/-- Successful names for the same register role cannot silently alias distinct families. -/
theorem resolve_injective {data a b : String} {role : Role}
    (ha : resolve data a = some role) (hb : resolve data b = some role) : a = b := by
  cases role <;> simp_all [resolve]
  split_ifs at ha hb <;> simp_all

def dataNames (fs : List Formal) : List String :=
  fs.filterMap fun f ↦ match f with
    | .fam _ _ name => if name = "LogicalAncilla" then none else some name
    | .idx _ => none

def dataName (fallback : String) (fs : List Formal) : Option String :=
  match dataNames fs with
  | [] => some fallback
  | [name] => some name
  | _ => none

theorem declared_data_unique {fallback name : String} {fs : List Formal}
    (accepted : dataName fallback fs = some name) {code : String}
    {count : FormalRV.QEC.Parametric.IdxExpr} {family : String}
    (member : .fam code count family ∈ fs) (isData : family ≠ "LogicalAncilla") :
    family = name := by
  have mem : family ∈ dataNames fs := by
    exact List.mem_filterMap.mpr ⟨_, member, by simp [isData]⟩
  unfold dataName at accepted
  split at accepted
  · simp_all
  · simp_all
  · contradiction

def factors : Stmt → List LFactor
  | .mergeOp t _ | .frame t | .condFrame _ t => t
  | .condMerge _ a b => a ++ b
  | .mergeBatch ts => ts.flatten
  | .extract _ (some s) => s.eparents.getD []
  | .split (some s) => s.yields
  | .measLogical f _ => [f]
  | .ppmRot r => r.raxis
  | .alloc _ _ | .prepPlus _ | .prepState _ _ | .request _ | .extract _ none
  | .split none | .release | .decode _ _ | .magic _ _ _ | .storeSrc _ _ _ => []

def checkBody (data : String) : Prog → Bool
  | .skip | .call _ _ => true
  | .stmt s => (factors s).all (fun f ↦ (resolve data f.lfam).isSome)
  | .seq a b => checkBody data a && checkBody data b
  | .forRange _ _ _ body | .guard _ body => checkBody data body

inductive Occurs (f : LFactor) : Prog → Prop
  | statement {s} : f ∈ factors s → Occurs f (.stmt s)
  | left {a b} : Occurs f a → Occurs f (.seq a b)
  | right {a b} : Occurs f b → Occurs f (.seq a b)
  | loop {binder lo hi body} : Occurs f body → Occurs f (.forRange binder lo hi body)
  | guard {selectors body} : Occurs f body → Occurs f (.guard selectors body)

theorem checkBody_sound {data : String} {p : Prog} (accepted : checkBody data p = true)
    {f : LFactor} (occurs : Occurs f p) : (resolve data f.lfam).isSome = true := by
  induction occurs with
  | statement member => exact List.all_eq_true.mp accepted f member
  | left _ ih => exact ih (Bool.and_eq_true_iff.mp accepted).1
  | right _ ih => exact ih (Bool.and_eq_true_iff.mp accepted).2
  | loop _ ih | guard _ ih => exact ih accepted

theorem checkBody_complete {data : String} {p : Prog}
    (valid : ∀ f, Occurs f p → (resolve data f.lfam).isSome = true) :
    checkBody data p = true := by
  induction p with
  | skip | call => rfl
  | stmt s => exact List.all_eq_true.mpr (fun f hf ↦ valid f (.statement hf))
  | seq a b ihA ihB =>
      exact Bool.and_eq_true_iff.mpr ⟨ihA (fun f h ↦ valid f (.left h)),
        ihB (fun f h ↦ valid f (.right h))⟩
  | forRange v lo hi body ih => exact ih (fun f h ↦ valid f (.loop h))
  | guard s body ih => exact ih (fun f h ↦ valid f (.guard h))

def checkGadget (root : String) (g : Gadget) : Bool :=
  match dataName root g.gformals with
  | none => false
  | some data => checkBody data g.gbody

def checkFile (file : File) : Bool :=
  match dataName "LogicData" file.progFormals with
  | none => false
  | some root => checkBody root file.body && file.gadgets.all (checkGadget root)

theorem checked_program {file : File} (accepted : checkFile file = true) :
    ∃ data, dataName "LogicData" file.progFormals = some data ∧
      ∀ f, Occurs f file.body → (resolve data f.lfam).isSome = true := by
  cases scope : dataName "LogicData" file.progFormals with
  | none => simp [checkFile, scope] at accepted
  | some data =>
      simp only [checkFile, scope, Bool.and_eq_true] at accepted
      exact ⟨data, rfl, fun f occurs ↦ checkBody_sound accepted.1 occurs⟩

theorem checked_gadget {file : File} (accepted : checkFile file = true)
    {g : Gadget} (member : g ∈ file.gadgets) :
    ∃ root data, dataName "LogicData" file.progFormals = some root ∧
      dataName root g.gformals = some data ∧
        ∀ f, Occurs f g.gbody → (resolve data f.lfam).isSome = true := by
  cases scope : dataName "LogicData" file.progFormals with
  | none => simp [checkFile, scope] at accepted
  | some root =>
      simp only [checkFile, scope, Bool.and_eq_true] at accepted
      have localAccepted := List.all_eq_true.mp accepted.2 g member
      cases localScope : dataName root g.gformals with
      | none => simp [checkGadget, localScope] at localAccepted
      | some data =>
          exact ⟨root, data, rfl, localScope, fun f occurs ↦
            checkBody_sound (by simpa [checkGadget, localScope] using localAccepted) occurs⟩

#verify_clean admitted_role
#verify_clean resolve_injective
#verify_clean declared_data_unique
#verify_clean checkBody_sound
#verify_clean checkBody_complete
#verify_clean checked_program
#verify_clean checked_gadget
end FormalRV.Compile.QecOperandFamilies
