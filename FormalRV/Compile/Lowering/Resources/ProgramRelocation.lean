import FormalRV.Compile.Lowering.Resources.LogicalRelocation

/-!
# Relocation of the four resource namespaces in QEC syntax

This module relocates all four resource namespaces (`Offsets`) in retained QEC syntax: `band`, `selector`,
`statement`, `protocol` and `program` shift each construct. Logical operands and classical selectors move only
when their producers belong to the relocated scope (`selector_imported`, `selector_local`). Calls retain their
positional ABI (`callArgs`, `call_length`), and loops, guards, preparation states and code names remain
explicit; `band_at`, `band_width`, `spine`, `protocol_instructions` and `protocol_read` give the semantics of
the relocated syntax.
-/

namespace FormalRV.Compile.ProgramRelocation

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open TranslationValidation (Environment Protocol)

structure Offsets where
  physical : IdxExpr
  logical : IdxExpr
  syndrome : IdxExpr
  record : IdxExpr

def band (base : IdxExpr) (b : Band) : Band := ⟨.add base b.lo, .add base b.hi⟩

def Offsets.classical (offset : Offsets) : CReg → IdxExpr
  | .cSyn => offset.syndrome
  | .cRec => offset.record

def selector (offset : Offsets) (above : Nat) : CSel → CSel
  | .bits reg b depth =>
      .bits reg (if above < depth then band (offset.classical reg) b else b) depth
  | .seam => .seam
  | .src reg i => .src reg i
  | .not s => .not (selector offset above s)

def merged (offset : Offsets) (m : MergedBlock) : MergedBlock :=
  { m with manc := band offset.physical m.manc
           mcheckAnc := band offset.physical m.mcheckAnc
           mout := band offset.record m.mout }

def extraction (offset : Offsets) (above : Nat) (e : ExtractSite) : ExtractSite :=
  { e with edst := band offset.syndrome e.edst
           eanc := e.eanc.map (band offset.physical)
           eparents := e.eparents.map (LogicalRelocation.target offset.logical above) }

def splitting (offset : Offsets) (above : Nat) (s : SplitSite) : SplitSite :=
  { s with yields := LogicalRelocation.target offset.logical above s.yields }

def statement (offset : Offsets) (above : Nat) : Stmt → Stmt
  | .alloc .phys b => .alloc .phys (band offset.physical b)
  | .alloc .logical b => .alloc .logical (band offset.logical b)
  | .prepPlus b => .prepPlus (band offset.physical b)
  | .prepState state b => .prepState state (band offset.logical b)
  | .magic kind count dst => .magic kind count (dst.map (band offset.logical))
  | .mergeOp target site =>
      .mergeOp (LogicalRelocation.target offset.logical above target) (site.map (merged offset))
  | .condMerge selectors left right => .condMerge (selectors.map (selector offset above))
      (LogicalRelocation.target offset.logical above left)
      (LogicalRelocation.target offset.logical above right)
  | .mergeBatch targets => .mergeBatch (targets.map (LogicalRelocation.target offset.logical above))
  | .extract rounds site => .extract rounds (site.map (extraction offset above))
  | .split site => .split (site.map (splitting offset above))
  | .decode rounds record =>
      .decode rounds (record.map (fun p ↦ (p.1, band (offset.classical p.1) p.2)))
  | .frame target => .frame (LogicalRelocation.target offset.logical above target)
  | .condFrame selectors target => .condFrame (selectors.map (selector offset above))
      (LogicalRelocation.target offset.logical above target)
  | .measLogical target dst =>
      .measLogical (LogicalRelocation.factor offset.logical above target) (band offset.record dst)
  | .ppmRot spec => .ppmRot { spec with
      raxis := LogicalRelocation.target offset.logical above spec.raxis
      ranc := band offset.physical spec.ranc
      rbits := band offset.record spec.rbits }
  | .request region => .request region
  | .release => .release
  | .storeSrc reg i sel => .storeSrc reg i (selector offset above sel)
  | .transversal g bs => .transversal g (LogicalRelocation.target offset.logical above bs)

def callArgs (offset : Offsets) (args : List IdxExpr) : List IdxExpr :=
  (args.reverse.mapIdx (fun i arg ↦ match i with
    | 2 => .add offset.record arg
    | 3 => .add offset.syndrome arg
    | 4 => .add offset.logical arg
    | 5 => .add offset.physical arg
    | _ => arg)).reverse

def program (offset : Offsets) (above : Nat) : Prog → Prog
  | .skip => .skip
  | .stmt s => .stmt (statement offset above s)
  | .seq a b => .seq (program offset above a) (program offset above b)
  | .forRange name lo hi body => .forRange name lo hi (program offset above body)
  | .guard selectors body =>
      .guard (selectors.map (selector offset above)) (program offset above body)
  | .call name args => .call name (callArgs offset args)

def protocol (offset : Offsets) (above : Nat) (p : Protocol) : Protocol :=
  { p with allocatedData := band offset.physical p.allocatedData
           preparedData := band offset.physical p.preparedData
           allocatedChecks := band offset.physical p.allocatedChecks
           target := LogicalRelocation.target offset.logical above p.target
           merged := merged offset p.merged
           extraction := extraction offset above p.extraction
           parentDecodeBand := band (offset.classical p.parentDecodeReg) p.parentDecodeBand
           outcomeDecodeBand := band (offset.classical p.outcomeDecodeReg) p.outcomeDecodeBand
           split := splitting offset above p.split }

theorem band_at (env : Environment) (base : IdxExpr) (b : Band) :
    (band base b).at env = (env.eval base + env.eval b.lo, env.eval base + env.eval b.hi) := rfl

theorem band_width (env : Environment) (base : IdxExpr) (b : Band) :
    env.eval (band base b).hi - env.eval (band base b).lo = env.eval b.hi - env.eval b.lo := by
  change env.eval base + env.eval b.hi - (env.eval base + env.eval b.lo) = _
  omega

theorem selector_imported (offset : Offsets) (above depth : Nat) (reg : CReg) (b : Band)
    (old : depth ≤ above) : selector offset above (.bits reg b depth) = .bits reg b depth := by
  simp [selector, show ¬ above < depth by omega]

theorem selector_local (offset : Offsets) (above depth : Nat) (reg : CReg) (b : Band)
    (fresh : above < depth) :
    selector offset above (.bits reg b depth) =
      .bits reg (band (offset.classical reg) b) depth := by
  simp [selector, fresh]

theorem spine (offset : Offsets) (above : Nat) (p : Prog) :
    (program offset above p).spine = p.spine.map (program offset above) := by
  induction p <;> simp_all [program, Prog.spine]

theorem protocol_instructions (offset : Offsets) (above : Nat) (p : Protocol) :
    p.instructions.map (program offset above) = (protocol offset above p).instructions := rfl

theorem protocol_read (offset : Offsets) (above : Nat) (p : Protocol) (rest : List Prog) :
    TranslationValidation.readPrefix
      ((p.instructions ++ rest).map (program offset above)) =
        some (protocol offset above p, rest.map (program offset above)) := by
  rw [List.map_append, protocol_instructions]
  exact TranslationValidation.readPrefix_instructions _ _

theorem call_length (offset : Offsets) (args : List IdxExpr) :
    (callArgs offset args).length = args.length := by simp [callArgs]

#verify_clean band_at
#verify_clean band_width
#verify_clean selector_imported
#verify_clean selector_local
#verify_clean spine
#verify_clean protocol_instructions
#verify_clean protocol_read
#verify_clean call_length

end FormalRV.Compile.ProgramRelocation
