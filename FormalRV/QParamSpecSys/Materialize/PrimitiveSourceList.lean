import FormalRV.QParamSpecSys.Materialize.Materialize
import FormalRV.QParamSys.FromSys

/-! A source-linked rule for a primitive instruction list, using the parser's existing
right-spine constructor and the canonical materializer. The proof traverses an abstract
list once; clients check local closure/normalization instead of reducing the whole expansion. -/
namespace FormalRV.QParamSpecSys.PrimitiveSourceList
open FormalRV.System.SysProg FormalRV.QParamSys.Parser Materialize
set_option autoImplicit false

theorem spine_cons (first next : SysProg) (rest : List SysProg) :
    spine (first :: next :: rest) = .seq first (spine (next :: rest)) := by
  unfold spine
  rw [List.reverse_cons]
  cases reverse : (next :: rest).reverse with
  | nil =>
    have impossible := congrArg List.reverse reverse
    simp only [List.reverse_reverse, List.reverse_nil] at impossible
    cases impossible
  | cons last before =>
    simp only [List.cons_append, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem expand_spine (gadgets : List SysGadget) (globals locals : Bindings)
    (active : List String) (offset : Nat) (ops : List SysOp)
    (closed : ∀ op ∈ ops, opClosed (locals ++ globals) op = true) :
    expand gadgets globals (ops.length + 1) locals active offset
      (spine (ops.map SysProg.op)) =
        some (ops.map (instantiateOp (locals ++ globals) offset)) := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    have head := closed op (List.mem_cons_self ..)
    have tail : ∀ other ∈ rest, opClosed (locals ++ globals) other = true :=
      fun other member ↦ closed other (List.mem_cons_of_mem _ member)
    cases rest with
    | nil => simp [spine, expand, head]
    | cons next remaining =>
      simp only [List.map_cons, List.length_cons]
      rw [spine_cons]
      rw [expand, expand]
      simp only [head, ↓reduceIte, bind, pure, Option.bind]
      have expanded := ih tail
      simp only [List.length_cons, List.map_cons, Nat.add_assoc] at expanded
      rw [expanded]
      rfl

def normalized (globals : Bindings) (op : SysOp) : Bool :=
  opClosed globals op && decide (instantiateOp globals 0 op = op)

theorem materialize_spine (globals : Bindings) (ops : List SysOp)
    (declarations : declarationsOK globals [] = true)
    (checked : ops.all (normalized globals) = true) :
    materialize (ops.length + 1) globals [] (spine (ops.map SysProg.op)) = some ops := by
  have facts : ∀ op ∈ ops, opClosed globals op = true ∧ instantiateOp globals 0 op = op := by
    intro op member
    simpa only [normalized, Bool.and_eq_true, decide_eq_true_eq] using
      List.all_eq_true.mp checked op member
  rw [materialize, declarations]
  simp only [↓reduceIte]
  rw [expand_spine [] globals [] [] 0 ops (fun op member ↦ (facts op member).1)]
  congr 1
  calc
    _ = ops.map id := List.map_congr_left (fun op member ↦ (facts op member).2)
    _ = ops := List.map_id ops

/-- Transport the source rule through an equality of whole files, so clients need not
normalize a large instruction spine while comparing projected theorem arguments. -/
theorem file_source (file : SysFile) (ops : List SysOp)
    (shape : file = { file with gadgets := [], body := spine (ops.map SysProg.op) })
    (declarations : declarationsOK file.witness [] = true)
    (checked : ops.all (normalized file.witness) = true) :
    Expands file.gadgets file.witness [] [] 0 file.body ops := by
  have source := (materialize_sound (materialize_spine file.witness ops declarations checked)).2
  have installed : Expands
      ({ file with gadgets := [], body := spine (ops.map SysProg.op) } : SysFile).gadgets
      file.witness [] [] 0 (spine (ops.map SysProg.op)) ops := source
  have lifted :
      (fun input : SysFile ↦ Expands input.gadgets input.witness [] [] 0 input.body ops)
        { file with gadgets := [], body := spine (ops.map SysProg.op) } := installed
  exact shape.symm ▸ lifted

#verify_clean spine_cons
#verify_clean expand_spine
#verify_clean materialize_spine
#verify_clean file_source
end FormalRV.QParamSpecSys.PrimitiveSourceList
