import FormalRV.Compile.Lowering.Walk.Local.LocalLoweringResources

/-!
# Standalone QEC file from the local walk

This module builds a standalone QEC file from the local reference walk (`Result.file`), including explicit
code, merged declarations (`Result.declarations`), family declarations and generated allocation capacities
(`classicalCapacity`). `InputHeader` states the source header conditions, and `generated_header` proves that
the generated header agrees with them.
-/

namespace FormalRV.Compile.LocalLowering

open FormalRV.QParamPPM
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation ValidationTraversal

def Result.declarations (cfg : Config) (result : Result) : List (String × String × Nat) :=
  (result.items.filterMap fun item ↦ match item.op with
    | .measure factors _ _ => some (typeName factors, cfg.code.name, factors.length)
    | _ => none).eraseDups

theorem declaration_generated (cfg : Config) (result : Result) (item : Item) (factors : LTarget)
    (member : item ∈ result.items) (measured : item.op = .measure factors reg source) :
    (typeName factors, cfg.code.name, factors.length) ∈ result.declarations cfg := by
  apply List.mem_eraseDups.mpr
  exact List.mem_filterMap.mpr ⟨item, member, by simp [measured]⟩

def Result.program (cfg : Config) (result : Result) : Prog :=
  (result.instructions cfg).foldr Prog.seq .skip

theorem program_spine (cfg : Config) (result : Result) :
    (result.program cfg).spine = result.instructions cfg := by
  have fold (xs : List Prog) : (xs.foldr Prog.seq .skip).spine = xs.flatMap Prog.spine := by
    induction xs <;> simp_all [Prog.spine]
  have localSpine (state : State) (op : Op) :
      (instructions cfg state op).flatMap Prog.spine = instructions cfg state op := by
    cases op <;> rfl
  simp only [Result.program, fold, Result.instructions, List.flatMap_assoc, localSpine]

def blocks (code : CodeBlock) (width : IdxExpr) : IdxExpr :=
  .div (.sub (.add width (.lit code.k)) (.lit 1)) (.lit code.k)

def classicalCapacity (state : State) : IdxExpr :=
  .add state.record (.sub state.syndrome state.record)

theorem classical_capacity (env : Environment) (state : State) :
    env.eval (classicalCapacity state) = max (env.eval state.record) (env.eval state.syndrome) := by
  simp only [classicalCapacity, Environment.eval, nexpr_eval]
  omega

def Result.file (cfg : Config) (source : SourceFile) (width : IdxExpr) (result : Result) : File :=
  { params := source.params, witness := source.witnessDecl.getD [], codes := [cfg.code]
    mergedDecls := result.declarations cfg, gadgets := []
    progFormals := [.fam cfg.code.name (blocks cfg.code width) cfg.dataFamily,
      .fam cfg.code.name result.after.bindings.next cfg.ancillaFamily]
    progQ := some (blocks cfg.code width), progC := some (classicalCapacity result.after)
    progAnc := some result.after.physical, body := result.program cfg
    -- Unprinted file metadata uses a declared-block ceiling. Production's touched-patch
    -- statistic is different; the structural and quantum checks do not read this field.
    ftotals := ⟨classicalCapacity result.after, result.after.physical,
      .add (blocks cfg.code width) result.after.bindings.next⟩ }

def CodeSelected (source : SourceFile) (code : CodeBlock) : Prop :=
  match source.codeDecl with
  | none => source.codes = []
  | some (name, distance) =>
      if source.codes.isEmpty then codeSelectionMatches name distance code = true
      else source.codes = [code] ∧ normalizeCodeName code.name = normalizeCodeName name ∧
        code.d = distance

structure InputHeader (cfg : Config) (source : SourceFile) (env : Environment) : Prop where
  names : sourceNamespaceValid source = true
  noGadgets : source.gadgets = []
  parameters : ∀ name ∈ source.params, (env.vars.lookup name).isSome = true
  physical : 0 < cfg.code.n
  logical : 0 < cfg.code.k
  distance : 0 < cfg.code.d
  selected : CodeSelected source cfg.code
  dataFamily : cfg.dataFamily = env.dataFamily
  ancillaFamily : cfg.ancillaFamily = "LogicalAncilla"

theorem generated_header (cfg : Config) (source : SourceFile) (env : Environment)
    (width : IdxExpr) (result : Result) (input : InputHeader cfg source env)
    (body : source.progBody = some program) (size : source.progQubits = some sourceWidth)
    (indexed : sourceWidth.eval env.vars env.arrays = env.eval width) :
    validateHeader source (result.file cfg source width) env =
      .ok ⟨cfg.code, program, env.eval width, env.eval result.after.bindings.next⟩ := by
  have parameters := List.all_eq_true.mpr input.parameters
  have hn := Nat.ne_of_gt input.physical
  have hk := Nat.ne_of_gt input.logical
  have hd := Nat.ne_of_gt input.distance
  have hnB := beq_eq_false_iff_ne.mpr hn
  have hkB := beq_eq_false_iff_ne.mpr hk
  have hdB := beq_eq_false_iff_ne.mpr hd
  have selected := input.selected
  cases hc : source.codeDecl with
  | none =>
      have empty : source.codes = [] := by simpa [CodeSelected, hc] using! selected
      simp [validateHeader, Result.file, input.names, input.noGadgets, parameters,
        bne, hnB, hkB, hdB, hc, empty, body, size, indexed, blocks, Environment.eval, nexpr_eval,
        input.dataFamily, input.ancillaFamily, Except.bind, Bind.bind, Except.pure, Pure.pure]
      rfl
  | some choice =>
      rcases choice with ⟨name, distance⟩
      by_cases empty : source.codes.isEmpty = true
      · have selection : codeSelectionMatches name distance cfg.code = true := by
          simpa [CodeSelected, hc, empty] using! selected
        simp [validateHeader, Result.file, input.names, input.noGadgets, parameters,
          bne, hnB, hkB, hdB, hc, empty, selection, body, size, indexed,
          blocks, Environment.eval, nexpr_eval,
          input.dataFamily, input.ancillaFamily, Except.bind, Bind.bind, Except.pure, Pure.pure]
        rfl
      · have selection : source.codes = [cfg.code] ∧
            normalizeCodeName cfg.code.name = normalizeCodeName name ∧ cfg.code.d = distance := by
          simpa [CodeSelected, hc, empty] using! selected
        rcases selection with ⟨declared, names, rfl⟩
        simp [validateHeader, Result.file, input.names, input.noGadgets, parameters,
          bne, hnB, hkB, hdB, hc, declared, names, body, size, indexed, blocks,
          Environment.eval, nexpr_eval, input.dataFamily, input.ancillaFamily,
          Except.bind, Bind.bind, Except.pure, Pure.pure]
        rfl

#verify_clean declaration_generated
#verify_clean program_spine
#verify_clean classical_capacity
#verify_clean generated_header

end FormalRV.Compile.LocalLowering
