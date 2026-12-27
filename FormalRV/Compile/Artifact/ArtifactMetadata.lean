import FormalRV.Compile.Artifact.ArtifactIndexParse

/-!
# Compatibility of the QEC AST metadata with its printed surface

This module checks the information-bearing QEC AST against its printed surface. The accepted fragment
reconstructs data-factor binding depths, selector depths and extraction parent metadata deterministically
from printed declarations and lexical scope (`statement`, `program`, `file`, `sourceFile`), and refuses
metadata that cannot be recovered this way: passing a text equality never licenses an arbitrary unprinted
parent list or a captured selector from a different loop level. `validation_ignores_file_totals`,
`expansion_ignores_file_totals` and `quantum_check_ignores_file_totals` show that the checks do not read
the file totals.

This is deliberately conservative for prepared ancilla bindings and inherited selectors; their general
surface-to-binding reconstruction is a separate extension, not an assumption here.
-/

namespace FormalRV.Compile.ArtifactMetadata

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)

def name (s : String) : Bool :=
  let first (c : Char) := c.isAlpha && c.toNat < 128 || c == '_'
  match s.toList with
  | [] => false
  | c :: cs => first c && cs.all (fun d ↦ first d || d.isDigit || d == '\'')

def calledName (s : String) : Bool :=
  if s.startsWith "!rev!" then name (s.drop 5).toString else name s

def expressionNames : IdxExpr → Bool
  | .lit _ => true
  | .var n => name n
  | .arr n i | .tableMax n i => name n && expressionNames i
  | .ifLt x y a b => expressionNames x && expressionNames y && expressionNames a && expressionNames b
  | .recBand lo hi st => expressionNames lo && expressionNames hi && expressionNames st
  | .add a b | .sub a b | .mul a b | .pow a b | .div a b | .mod a b =>
      expressionNames a && expressionNames b

def expression (e : IdxExpr) : Bool := expressionNames e && ArtifactIndexParse.check e
def rawExpression (e : IdxExpr) : Bool := expressionNames e && ArtifactIndexParse.checkRaw e

def band (b : Band) : Bool := expression b.lo && expression b.hi
def factor (f : LFactor) : Bool :=
  name f.lfam && expression f.patch && expression f.logical && f.boundDepth == 0
def target (t : LTarget) : Bool := t.all factor
def selector (depth : Nat) : CSel → Bool
  | .seam => true
  | .bits _ b actual => band b && actual == depth
  | .src _ i => expression i
  | .not s => selector depth s
def selectors (depth : Nat) (xs : List CSel) : Bool := xs.all (selector depth)
def address (a : SAddr) : Bool := name a.fam && expression a.blk && expression a.log
def totals (t : Totals) : Bool := expression t.tBits && expression t.tAnc && expression t.tQubits
def formal : Formal → Bool
  | .idx n => name n
  | .fam c n f => name c && rawExpression n && name f

abbrev Parents := List (String × LTarget)

/-- Check all erased fields, and record the printed parent target of each named merge. -/
def statement (depth : Nat) (parents : Parents) (s : Stmt) : Option Parents := do
  let plain (ok : Bool) : Option Parents := if ok then some parents else none
  match s with
  | .alloc _ b | .prepPlus b => plain (band b)
  | .request (.cells xs) => plain (xs.all fun (a, b) ↦ rawExpression a && rawExpression b)
  | .request (.rect a b c) => plain (rawExpression a && rawExpression b && rawExpression c)
  | .mergeOp t none => plain (target t)
  | .mergeOp t (some m) =>
      if target t && name m.mty && name m.mname && band m.manc && band m.mcheckAnc && band m.mout then
        some ((m.mname, t) :: parents) else none
  | .condMerge sels a b => plain (selectors depth sels && target a && target b)
  | .mergeBatch ts => plain (ts.all target)
  | .extract r none => plain (expression r)
  | .extract r (some s) => do
      let t ← parents.lookup s.eblk.fam
      plain (expression r && address s.eblk && band s.edst && s.eanc.all band &&
        s.eparents == some t && s.eblocks == t.length)
  | .split none | .release => some parents
  | .split (some s) => plain (name s.sblk && target s.yields)
  | .decode r dst => plain (expression r && dst.all (fun (_, b) ↦ band b))
  | .magic _ n dst => plain (expression n && dst.all band)
  | .prepState _ b => plain (band b)
  | .frame t => plain (target t)
  | .condFrame sels t => plain (selectors depth sels && target t)
  | .measLogical f b => plain (factor f && band b)
  | .ppmRot r => plain (target r.raxis && expression r.rexp && expression r.rmagic &&
      band r.ranc && band r.rbits && expression r.rrounds)
  | .storeSrc _ i sel => plain (expression i && selector depth sel)
  | .transversal g bs => plain (name g && target bs)

def program (depth : Nat) (parents : Parents) : Prog → Option Parents
  | .skip => some parents
  | .stmt s => statement depth parents s
  | .seq a b => do program depth (← program depth parents a) b
  | .forRange v lo hi body => do
      if !(name v && expression lo && expression hi) then none else do
        let _ ← program (depth + 1) parents body
        some parents
  | .guard sels body => do
      if !(selectors depth sels) then none else do
        let _ ← program depth parents body
        some parents
  | .call n args => if calledName n && args.all expression then some parents else none

def file (f : File) : Bool :=
  f.params.all name && f.witness.all (fun (n, _) ↦ name n) && f.codes.all (fun c ↦ name c.name) &&
  f.mergedDecls.all (fun (n, b, _) ↦ name n && name b) && f.progFormals.all formal &&
  f.progQ.all expression && f.progC.all expression && f.progAnc.all expression &&
  f.gadgets.all (fun g ↦ name g.gname && g.gformals.all formal && totals g.gtotals &&
    (program 0 [] g.gbody).isSome) && (program 0 [] f.body).isSome

def sourceExpression (e : FormalRV.Shor.Program.GateLang.GExpr) : Bool :=
  (ArtifactSurface.sourceIndex e).any (fun i ↦ expressionNames i && ArtifactIndexParse.checkRaw i)

def sourceProgram : FormalRV.QParamPPM.QParamPPMAST → Bool
  | .nop => false
  | .meas q c => sourceExpression q && sourceExpression c
  | .measP p c => p.all (fun f ↦ sourceExpression f.qubit) && sourceExpression c.idx
  | .frameP p => p.all (fun f ↦ sourceExpression f.qubit)
  | .app a b => sourceProgram a && sourceProgram b
  | .cond c body => sourceExpression c.idx && sourceProgram body
  | .forRange v lo hi body | .forRangeH v lo hi body =>
      name v && sourceExpression lo && sourceExpression hi && sourceProgram body
  | .forRangeDown v hi body => name v && sourceExpression hi && sourceProgram body
  | .embed off body => sourceExpression off && sourceProgram body
  | .call n args map => calledName n && args.all sourceExpression &&
      (match map with
      | .gen (.var "#i") => true
      | .gen (.add e (.var "#i")) => sourceExpression e
      | _ => false)
  | .prepMagic _ dst => sourceExpression dst
  | _ => false

def sourceFile (f : SourceFile) : Bool :=
  f.params.all name && f.codeDecl.all (fun (n, _) ↦ name n) && f.codes.all (fun c ↦ name c.name) &&
  f.witnessDecl.all (fun xs ↦ xs.all (fun (n, _) ↦ name n)) &&
  f.progQubits.all sourceExpression && f.progBits.all sourceExpression &&
  f.gadgets.all (fun g ↦ name g.name && g.params.all name && sourceProgram g.body) &&
  f.progBody.all sourceProgram

/-- Unprinted file totals do not affect acceptance; printed header bounds are checked instead. -/
theorem validation_ignores_file_totals (source : SourceFile) (target : File) (t : Totals)
    (env : TranslationValidation.Environment) (loopBudget callFuel : Nat) :
    ValidationTraversal.checkFile source { target with ftotals := t } env loopBudget callFuel =
      ValidationTraversal.checkFile source target env loopBudget callFuel := rfl

/-- Unprinted file totals do not affect the independent actual target execution expansion. -/
theorem expansion_ignores_file_totals (target : File) (t : Totals)
    (context : TargetExecution.Context) (syntaxBudget callFuel : Nat) :
    TargetExecution.expand ({ target with ftotals := t } : File).gadgets syntaxBudget callFuel context
        ({ target with ftotals := t } : File).body.spine =
      TargetExecution.expand target.gadgets syntaxBudget callFuel context target.body.spine := rfl

set_option maxHeartbeats 2000000 in
/-- The complete public quantum acceptance check never reads unprinted file totals. -/
theorem quantum_check_ignores_file_totals (source : SourceFile) (target : File) (t : Totals)
    (env : TranslationValidation.Environment) (width : Nat) (place : AddressedPauliMatrix.Placement)
    (inventory : List TranslationValidation.GroundFactor) (loopBudget callFuel syntaxBudget : Nat) :
    CheckedExecution.check source { target with ftotals := t } env width place inventory
        loopBudget callFuel syntaxBudget =
      CheckedExecution.check source target env width place inventory loopBudget callFuel syntaxBudget := by
  have hpure {α : Type} (value : α) : (pure value : Except String α) = .ok value := rfl
  have hthrow {α : Type} (message : String) : (throw message : Except String α) = .error message := rfl
  have hv : ValidationTraversal.checkFile source { target with ftotals := t }
      env loopBudget callFuel = ValidationTraversal.checkFile source target env loopBudget callFuel := rfl
  by_cases hshape : ValidationTraversal.checkFile source target env loopBudget callFuel = true
  · rcases target with ⟨params, witness, codes, declarations, gadgets, formals, q, c, a, program, totals⟩
    rcases source with ⟨sourceParams, sourceGadgets, sourceQ, sourceC, sourceBody, sourceCode, sourceWitness⟩
    cases codes with
    | nil => simp only [CheckedExecution.check, CheckedExecution.certify, hv, hshape, ↓reduceDIte, hthrow]
    | cons code rest =>
      cases rest with
      | cons other rest =>
          simp only [CheckedExecution.check, CheckedExecution.certify, hv, hshape, ↓reduceDIte, hthrow]
      | nil =>
        cases sourceBody with
        | none => simp only [CheckedExecution.check, CheckedExecution.certify, hv, hshape, ↓reduceDIte, hthrow]
        | some body =>
          cases he : TargetExecution.expand gadgets syntaxBudget callFuel
              (CheckedExecution.targetContext env) program.spine with
          | error message =>
              simp only [CheckedExecution.check, CheckedExecution.certify, hv, hshape, ↓reduceDIte, he]
              repeat' (split at * <;> simp_all [hpure, hthrow])
          | ok instructions =>
            by_cases hm : ExecutionMatch.check code declarations (CheckedExecution.addressing env) {}
                (SourceExecution.expand sourceGadgets callFuel
                  (CheckedExecution.sourceContext env) body) instructions = true
            · by_cases ho : instructions.all
                (AddressedExecution.checkExecutionAction code width place inventory) = true
              all_goals simp only [CheckedExecution.check, CheckedExecution.certify,
                hv, hshape, ↓reduceDIte, he, hm, ho]
              all_goals repeat' (split at * <;> simp_all [hpure, hthrow])
              all_goals aesop
            · simp only [CheckedExecution.check, CheckedExecution.certify,
                hv, hshape, ↓reduceDIte, he, hm]
              repeat' (split at * <;> simp_all [hpure, hthrow])
  · simp [CheckedExecution.check, CheckedExecution.certify, hv, hshape, hpure, hthrow]

#verify_clean validation_ignores_file_totals
#verify_clean expansion_ignores_file_totals
#verify_clean quantum_check_ignores_file_totals

end FormalRV.Compile.ArtifactMetadata
