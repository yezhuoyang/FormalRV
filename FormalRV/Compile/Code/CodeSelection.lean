import FormalRV.Compile.Validation.ValidationTraversal
import FormalRV.Compile.Code.CodeInterpretation
import FormalRV.QEC.Codes.Surface.RotatedSurface
import FormalRV.QEC.Instances
import FormalRV.QEC.Codes.LiftedProduct.LP20BasisImport
import FormalRV.QEC.Codes.LiftedProduct.LPProcBasisImport

/-!
# Source-to-code association

This module associates a source with its QEC code, including every signed check and logical
representative. Registry names (`registry`: surface, hex and lifted-product codes) denote the
existing code constructions and data, not merely their `[[n,k,d]]`. Source declarations override
registry entries, and headerless CLI input selects Surface `d = 3` (`resolve`). `check` is sound
(`check_sound`: the target declares exactly the resolved code), with `merged_unique`,
`declared_exact`, `declared_preserved` and `checked_declared_unique`. This is identity
certification; code validity, distance and basis validity are separate claims.
-/

namespace FormalRV.Compile.CodeSelection
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Codes.Surface
open ValidationTraversal (normalizeCodeName)

def surface (d : Nat) : CodeBlock :=
  { name := "Surface", n := d * d, k := 1, d := d
    stabs := (colourFaces d true).map (fun p ↦ .uniform .x (faceSupp d p.1 p.2)) ++
      (colourFaces d false).map (fun p ↦ .uniform .z (faceSupp d p.1 p.2))
    logX := [.uniform .x ((List.range d).map (fun r ↦ r * d))]
    logZ := [.uniform .z (List.range d)] }

def support (row : List Bool) : List Nat :=
  (row.zipIdx).filterMap fun (bit, i) ↦ if bit then some i else none

-- Preserve the native hex reader's written order: descending nibbles, ascending
-- sites within each nibble. Different-site factors commute; signs are retained.
def hexSupport (width bits : Nat) : List Nat :=
  ((List.range ((width + 3) / 4)).reverse.flatMap fun nibble ↦
    (List.range 4).map fun bit ↦ 4 * nibble + bit).filter bits.testBit

def lifted (name : String) (code : FormalRV.QEC.CSSCode) (k : Nat)
    (xs zs : List Nat) : CodeBlock :=
  { name := name, n := code.n, k := k, d := 20
    stabs := code.hx.map (fun row ↦ .uniform .x (support row)) ++
      code.hz.map (fun row ↦ .uniform .z (support row))
    logX := xs.map (fun bits ↦ .uniform .x (hexSupport code.n bits))
    logZ := zs.map (fun bits ↦ .uniform .z (hexSupport code.n bits)) }

def registry (name : String) (distance : Nat) : Option CodeBlock :=
  match normalizeCodeName name with
  | "surface" => some (surface distance)
  | "steane" => some CodeInterpretation.steane
  | "lp" | "lp2" => some CodeInterpretation.lp2
  | "fivequbit" => some CodeInterpretation.fiveQubit
  | "lp20" => some (lifted "LP20" FormalRV.QEC.Instances.lp20 1224
      FormalRV.QEC.Codes.LP.lp20Imported_lxBits FormalRV.QEC.Codes.LP.lp20Imported_lzBits)
  | "lpproc" => some (lifted "LPProc" FormalRV.QEC.Instances.lpproc 148
      FormalRV.QEC.Codes.LP.lpprocImported_lxBits FormalRV.QEC.Codes.LP.lpprocImported_lzBits)
  | _ => none

def declared (source : SourceFile) (name : String) : Option CodeBlock :=
  source.codes.find? fun code ↦ normalizeCodeName code.name == normalizeCodeName name

def resolve (source : SourceFile) : Option CodeBlock := do
  let (name, distance) := source.codeDecl.getD ("surface", 3)
  match declared source name with
  | some code => if code.d == distance then some code else none
  | none => registry name distance

def mergedCheck (code : CodeBlock) (decls : List (String × String × Nat)) : Bool :=
  decide (code.name :: decls.map Prod.fst).Nodup &&
    decls.all (fun declaration ↦ declaration.2.1 == code.name && 0 < declaration.2.2)

def check (source : SourceFile) (target : File) : Bool :=
  decide ((source.codes.map fun code ↦ normalizeCodeName code.name).Nodup) &&
    (resolve source).any fun code ↦ target.codes == [code] && mergedCheck code target.mergedDecls

theorem check_sound (accepted : check source target = true) :
    ∃ code, resolve source = some code ∧ target.codes = [code] := by
  simp only [check, Bool.and_eq_true] at accepted
  cases found : resolve source with
  | none => simp [found] at accepted
  | some code =>
    have h := accepted.2
    simp only [found, Option.any_some, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨code, rfl, h.1⟩

variable {code : CodeBlock}

theorem merged_unique (accepted : check source target = true)
    (resolved : resolve source = some code) :
    (code.name :: target.mergedDecls.map Prod.fst).Nodup ∧
      ∀ declaration ∈ target.mergedDecls,
        declaration.2.1 = code.name ∧ 0 < declaration.2.2 := by
  simp only [check, resolved, Option.any_some, Bool.and_eq_true] at accepted
  simpa only [mergedCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] using accepted.2.2

theorem declared_exact (selection : source.codeDecl = some (name, distance))
    (found : declared source name = some code) (distance_eq : code.d = distance) :
    resolve source = some code := by
  simp [resolve, selection, found, distance_eq]

theorem declared_preserved (accepted : check source target = true)
    (selection : source.codeDecl = some (name, distance))
    (found : declared source name = some code) (distance_eq : code.d = distance) :
    target.codes = [code] := by
  obtain ⟨actual, resolved, emitted⟩ := check_sound accepted
  have same := (declared_exact selection found distance_eq).symm.trans resolved
  cases Option.some.inj same
  exact emitted

theorem checked_declared_unique (accepted : check source target = true) :
    (source.codes.map fun code ↦ normalizeCodeName code.name).Nodup := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at accepted
  exact accepted.1

#verify_clean check_sound
#verify_clean merged_unique
#verify_clean declared_exact
#verify_clean declared_preserved
#verify_clean checked_declared_unique
end FormalRV.Compile.CodeSelection
