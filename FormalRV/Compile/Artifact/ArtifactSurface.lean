import FormalRV.Compile.Execution.CheckedExecution
import FormalRV.Compile.Index.IndexNormalization

/-!
# Total renderers for the compiler's `.qppm` and `.qec` surface

This module gives total renderers for the executable compiler's `.qppm` and `.qec` surface (`sourceLines`,
`targetLines`) and the association checks `checkSource`, `checkTarget` and `checkTargetWithoutSummary`,
with soundness theorems `checkSource_sound`, `checkTarget_sound` and `checkTargetWithoutSummary_sound`.
They provide a kernel-reducible association check between exported ASTs and actual artifact text, without
invoking the older partial readers or their resource-only QEC projection. The index printer folds constants
(`foldIndex`, `foldIndex_correct`, `normalizedIndex_correct`). Unsupported source spelling is an explicit
refusal.

## What the comparison covers

The QEC renderer preserves every printed instruction, code support, merged declaration, call, loop and
header. Compiler-only depth/parent-count metadata is checked separately by `CheckedExecution`; this renderer
does not claim it occurs in the surface. Only blank lines, trailing whitespace and `#` comments are
ignored, and indentation is retained. No line, resource statement, declaration, instruction, parameter or
specification is skipped, so an additional non-comment line always needs a corresponding renderer
production.
-/

namespace FormalRV.Compile.ArtifactSurface

open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.QParamPPM
open FormalRV.Shor.Program.GateLang (GExpr MapExpr)
open FormalRV.PPM.Prog (PKind)

def coefficient : IdxExpr → IdxExpr × Nat
  | .mul a (.lit k) => (a, k)
  | .mul (.lit k) a => (a, k)
  | a => (a, 1)

theorem coefficient_correct (a : IdxExpr) (env : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) :
    a.eval env arrays = (coefficient a).1.eval env arrays * (coefficient a).2 := by
  unfold coefficient
  split <;> simp [nexpr_eval, Nat.mul_comm]

/-- Reassociate addition only, matching the executable printer without moving monus terms. -/
def appendSum (a : IdxExpr) : IdxExpr → IdxExpr
  | .add b c => appendSum (appendSum a b) c
  | b => .add a b

theorem appendSum_correct (a b : IdxExpr) (env : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) :
    (appendSum a b).eval env arrays = a.eval env arrays + b.eval env arrays := by
  induction b generalizing a <;> simp_all [appendSum, nexpr_eval, Nat.add_assoc]

def combineSum (a b : IdxExpr) : IdxExpr :=
  let x := coefficient a
  let y := coefficient b
  if x.1 = y.1 then .mul x.1 (.lit (x.2 + y.2)) else appendSum a b

theorem combineSum_correct (a b : IdxExpr) (env : String → Nat) (arrays : FormalRV.Symbolic.ArrEnv) :
    (combineSum a b).eval env arrays = a.eval env arrays + b.eval env arrays := by
  simp only [combineSum]
  split
  · rename_i h
    rw [coefficient_correct a, coefficient_correct b]
    simp only [nexpr_eval, h, Nat.mul_add]
  · exact appendSum_correct a b env arrays

/-- A deliberately small printer normalization. It never reassociates monus or symbolic terms. -/
def foldIndex : IdxExpr → IdxExpr
  | .lit n => .lit n
  | .var name => .var name
  | .arr name i => .arr name (foldIndex i)
  | .ifLt x y a b => .ifLt (foldIndex x) (foldIndex y) (foldIndex a) (foldIndex b)
  | .recBand lo hi st => .recBand (foldIndex lo) (foldIndex hi) (foldIndex st)
  | .tableMax name i => match foldIndex i with
    | .lit 0 => .lit 0
    | bound => .tableMax name bound
  | .add a b => match foldIndex a, foldIndex b with
    | .lit x, .lit y => .lit (x + y)
    | .lit 0, y => y
    | x, .lit 0 => x
    | x, y => combineSum x y
  | .sub a b => match foldIndex a, foldIndex b with
    | .lit x, .lit y => .lit (x - y)
    | x, .lit 0 => x
    | .add x (.lit m), .lit n =>
        if n ≤ m then
          if m = n then x else .add x (.lit (m - n))
        else .sub (.add x (.lit m)) (.lit n)
    | .lit 0, _ => .lit 0
    | .lit 1, .sub (.lit 1) (.sub (.lit 1) (.sub (.lit 1) x)) =>
        .sub (.lit 1) (.sub (.lit 1) x)
    | .add x (.lit m), .add y (.lit n) =>
        if x == y then .lit (m - n) else .sub (.add x (.lit m)) (.add y (.lit n))
    | .add x (.lit m), y =>
        if x == y then .lit m else .sub (.add x (.lit m)) y
    | x, y => if x == y then .lit 0 else .sub x y
  | .mul a b => match foldIndex a, foldIndex b with
    | .lit x, .lit y => .lit (x * y)
    | .lit 0, _ | _, .lit 0 => .lit 0
    | .lit 1, y => y
    | x, .lit 1 => x
    | x, y => .mul x y
  | .pow a b => match foldIndex a, foldIndex b with
    | .lit x, .lit y => .lit (x ^ y)
    | _, .lit 0 => .lit 1
    | x, .lit 1 => x
    | x, y => .pow x y
  | .div a b => match foldIndex a, foldIndex b with
    | .lit x, .lit y => if y = 0 then .div (.lit x) (.lit y) else .lit (x / y)
    | x, .lit 1 => x
    | x, y => .div x y
  | .mod a b => match foldIndex a, foldIndex b with
    | .lit x, .lit y => if y = 0 then .mod (.lit x) (.lit y) else .lit (x % y)
    | _, .lit 1 => .lit 0
    | x, y => .mod x y

private theorem powerZero (a b : Nat) (h : 0 = b) : 1 = a ^ b := by simp [← h]
private theorem powerOne (a b : Nat) (h : 1 = b) : a = a ^ b := by simp [← h]

private theorem maximumZero (table : Nat → Nat) (n : Nat) (h : 0 = n) :
    n = FormalRV.Symbolic.tableMaximum table n := by simp [← h, FormalRV.Symbolic.tableMaximum]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- Printer folding preserves every index value for arbitrary scalar and array environments. -/
theorem foldIndex_correct (e : IdxExpr) (env : String → Nat) (aenv : FormalRV.Symbolic.ArrEnv) :
    (foldIndex e).eval env aenv = e.eval env aenv := by
  induction e <;> simp only [foldIndex]
  all_goals repeat' split
  all_goals simp_all [nexpr_eval, combineSum_correct]
  all_goals first
    | exact powerZero _ _ (by assumption)
    | exact powerOne _ _ (by assumption)
    | exact maximumZero _ _ (by assumption)
    | grind

def index (e : IdxExpr) : String := (IndexNormalization.normalize (foldIndex e)).pretty

theorem normalizedIndex_correct (e : IdxExpr) (env : String → Nat)
    (arrays : FormalRV.Symbolic.ArrEnv) :
    (IndexNormalization.normalize (foldIndex e)).eval env arrays = e.eval env arrays := by
  rw [IndexNormalization.normalize_correct, foldIndex_correct]

#verify_clean normalizedIndex_correct
def comma (xs : List String) : String := String.intercalate ", " xs
def indent (level : Nat) : String := String.ofList (List.replicate (2 * level) ' ')
def kind : PKind → String | .x => "X" | .y => "Y" | .z => "Z"
def band (b : Band) : String := "[" ++ index b.lo ++ "," ++ index b.hi ++ ")"
def factor (f : LFactor) : String :=
  kind f.lkind ++ "[" ++ f.lfam ++ "[" ++ index f.patch ++ "][" ++ index f.logical ++ "]]"
def target (t : LTarget) : String := String.intercalate " " (t.map factor)
def address (a : SAddr) : String := a.fam ++ "[" ++ index a.blk ++ "][" ++ index a.log ++ "]"
def creg : FormalRV.QParamQEC.Syntax.CReg → String | .cSyn => "syndrome" | .cRec => "c"
def selector : CSel → String
  | .seam => "seam"
  | .bits r b _ => creg r ++ band b
  | .src r i => "source " ++ r.pretty ++ "[" ++ index i ++ "]"
  | .not s => "¬" ++ selector s
def selectors (xs : List CSel) : String := comma (xs.map selector)
def proven (b : Bool) : String := if b then "proved" else "required"
def magic : MagicKind → String
  | .tState => "|T>" | .cczState => "|CCZ>" | .autoCczState => "|AutoCCZ>"
def callName (name : String) : String :=
  if name.startsWith "!rev!" && name.length > 5 then
    "uncompute " ++ (name.drop 5).toString else name
def region : Region → String
  | .cells xs => "{" ++ comma (xs.map fun (a, b) ↦
      "(" ++ a.pretty ++ "," ++ b.pretty ++ ")") ++ "}"
  | .rect a b c => "{row " ++ a.pretty ++ ", cols " ++ b.pretty ++ " +" ++ c.pretty ++ "}"

def statement : Stmt → String
  | .alloc r b => "alloc " ++ (match r with | .logical => "LogicalAncilla" | .phys => "ancilla") ++ band b
  | .prepPlus b => "prepare |+> -> ancilla" ++ band b
  | .request r => "syscall request " ++ region r
  | .mergeOp t none => "merge " ++ target t
  | .mergeOp t (some m) => m.mty ++ " " ++ m.mname ++ " = merge " ++ target t ++
      " with ancilla" ++ band m.manc ++ " checks ancilla" ++ band m.mcheckAnc ++
      " -> c" ++ band m.mout ++ " commuting=" ++ proven m.mcommuting
  | .condMerge sels a b => "condmerge on " ++ selectors sels ++ " ? " ++ target a ++ " : " ++ target b
  | .mergeBatch ts => "mergebatch " ++ String.intercalate " & " (ts.map target)
  | .extract r none => "extract rounds=" ++ index r
  | .extract r (some s) => "extract " ++ address s.eblk ++ " rounds=" ++ index r ++
      (s.eanc.map (fun b ↦ " using ancilla" ++ band b)).getD "" ++ " -> syndrome" ++ band s.edst
  | .split none => "split"
  | .split (some s) => target s.yields ++ " = split " ++ s.sblk
  | .release => "syscall release"
  | .decode r none => "decode rounds=" ++ index r
  | .decode r (some (reg, b)) => "decode rounds=" ++ index r ++ " " ++ creg reg ++ band b
  | .magic k count dst => index count ++ " magic " ++ magic k ++
      (dst.map (fun b ↦ " -> LogicalAncilla" ++ band b)).getD ""
  | .prepState .yPlus b => "prepare |Y+> -> LogicalAncilla" ++ band b
  | .prepState .plus b => "prepare |+> -> LogicalAncilla" ++ band b
  | .frame t => "frame " ++ target t
  | .condFrame sels t => "frame on " ++ selectors sels ++ " " ++ target t
  | .measLogical f b => "measure " ++ factor f ++ " -> c" ++ band b
  | .ppmRot r => "ppmrot(" ++ (if r.rneg then "-" else "") ++ "pi/2^" ++ index r.rexp ++
      ") " ++ target r.raxis ++ " with " ++ index r.rmagic ++ " magic states rounds=" ++
      index r.rrounds ++ " ancilla" ++ band r.ranc ++ " c" ++ band r.rbits ++
      " requires=commuting_factors(P) commuting=" ++ proven r.rcommuting
  | .storeSrc r i sel => "source " ++ r.pretty ++ "[" ++ index i ++ "] <- " ++ selector sel
  | .transversal g bs => "transversal " ++ g ++ String.join (bs.map fun f ↦ " " ++ f.lfam ++ "[" ++ index f.patch ++ "]")

def program (level : Nat) : Prog → List String
  | .skip => [indent level ++ "skip"]
  | .stmt s => [indent level ++ statement s]
  | .seq a b => program level a ++ program level b
  | .forRange v lo hi body =>
      (indent level ++ "for " ++ index lo ++ " <= " ++ v ++ " < " ++ index hi ++ ":") ::
        program (level + 1) body
  | .guard sels body => (indent level ++ "when " ++ selectors sels ++ ":") :: program (level + 1) body
  | .call name args => [indent level ++ callName name ++ "(" ++ comma (args.map index) ++ ")"]

def formal : Formal → String
  | .idx name => name
  | .fam code count name => code ++ "[" ++ count.pretty ++ "] " ++ name
def codeOperator (o : CodeOper) : String :=
  (if o.negative then "-" else "") ++
    String.join (o.sites.map fun site ↦ kind site.2 ++ "[" ++ toString site.1 ++ "]")
def codeLines (c : CodeBlock) : List String :=
  ["  " ++ c.name ++ " [[" ++ toString c.n ++ "," ++ toString c.k ++ "," ++ toString c.d ++ "]]:"] ++
    c.stabs.map (fun o ↦ "    stab    " ++ codeOperator o) ++
    (c.logX.zipIdx.map fun (o, i) ↦ "    logX[" ++ toString i ++ "] " ++ codeOperator o) ++
    (c.logZ.zipIdx.map fun (o, i) ↦ "    logZ[" ++ toString i ++ "] " ++ codeOperator o) ++
    (c.phases.map fun ph ↦ "    phase " ++ ph.name ++ " every " ++ ph.period.pretty ++
      " checks [" ++ toString ph.lo ++ "," ++ toString ph.hi ++ ")") ++
    (c.gates.map fun g ↦ "    gate " ++ g.name ++ " layer " ++
      String.intercalate " " (g.ops.map fun (o, qs) ↦
        o ++ "[" ++ String.intercalate "," (qs.map toString) ++ "]") ++
      (match g.relabel with
       | none => ""
       | some r => " relabel " ++ String.intercalate "," (r.map toString)))
def mergedLine (d : String × String × Nat) : String :=
  "  " ++ d.1 ++ " = canonical_product base=" ++ d.2.1 ++ " factors=" ++ toString d.2.2 ++
  " requires=commuting_factors(P) blocks=distinct(family,block) n=sum(n)+1" ++
  " k=sum(k)-rank(P_mod_base_checks) distance=unclaimed ancillas=1 checks=(base_checks,P*X[a],X[a])" ++
  " check_signs=decoded_outcomes check_scope=(P*X[a],X[a]) check_prepare=|+> check_read=X split=Z"
def gadgetLines (g : Gadget) : List String :=
  ["gadget " ++ g.gname ++ "[LogicData: " ++ index g.gtotals.tQubits ++ ", c: " ++ index g.gtotals.tBits ++
    ", ancilla: " ++ index g.gtotals.tAnc ++ "](" ++ comma (g.gformals.map formal) ++ "):"] ++
    program 1 g.gbody
def namedNats (xs : List (String × Nat)) : String :=
  comma (xs.map fun (name, value) ↦ name ++ "=" ++ toString value)

def countStatement (tag : String) : Stmt → Nat
  | .mergeOp .. | .condMerge .. | .mergeBatch .. => if tag = "merges" then 1 else 0
  | .extract .. => if tag = "extracts" then 1 else 0
  | .decode .. => if tag = "decodes" then 1 else 0
  | .alloc .. => if tag = "allocs" then 1 else 0
  | .magic .. => if tag = "magic" then 1 else 0
  | .frame .. | .condFrame .. => if tag = "frames" then 1 else 0
  | .ppmRot .. => if tag = "ppmrots" then 1 else 0
  | .measLogical .. => if tag = "log_meas" then 1 else 0
  | .prepState .. => if tag = "preps" then 1 else 0
  | .transversal .. => if tag = "transversals" then 1 else 0
  | _ => 0
def count (tag : String) : Prog → Nat
  | .skip => 0
  | .stmt s => countStatement tag s
  | .seq a b => count tag a + count tag b
  | .forRange _ _ _ body => (if tag = "loops" then 1 else 0) + count tag body
  | .guard _ body => (if tag = "guards" then 1 else 0) + count tag body
  | .call .. => if tag = "calls" then 1 else 0
/-- The count line; `transversals` is printed only when nonzero, as `Qec_print.counts_pretty`
does, so a file without a transversal gate prints as before. -/
def resourceLine (f : File) : String :=
  let total (tag : String) := count tag f.body + (f.gadgets.map fun g ↦ count tag g.gbody).sum
  "resource { " ++ comma ((["merges", "extracts", "decodes", "allocs", "magic", "frames", "ppmrots",
    "log_meas", "calls", "loops", "guards", "preps"] ++
      (if total "transversals" > 0 then ["transversals"] else [])).map fun tag ↦
      tag ++ ": " ++ toString (total tag)) ++ " }"
def targetLines (f : File) : List String :=
  (if f.params.isEmpty then [] else ["params  " ++ comma f.params]) ++
  (if f.witness.isEmpty then [] else ["witness " ++ namedNats f.witness]) ++ ["codes:"] ++
  f.codes.flatMap codeLines ++ f.mergedDecls.map mergedLine ++ f.gadgets.flatMap gadgetLines ++
  ["program[" ++ comma ([f.progQ.map (fun e ↦ "LogicData: " ++ index e),
    f.progC.map (fun e ↦ "c: " ++ index e), f.progAnc.map (fun e ↦ "ancilla: " ++ index e)].filterMap id) ++
    "] (" ++ comma (f.progFormals.map formal) ++ "):"] ++ program 1 f.body ++ [resourceLine f]

def splitLines (cs : List Char) : List (List Char) :=
  List.rec (motive := fun _ ↦ List (List Char)) [[]]
    (fun c _ rows ↦ if c == '\n' then [] :: rows else
      match rows with
      | [] => [[c]]
      | line :: rest => (c :: line) :: rest) cs

/-- `splitLines` as a right fold.  The kernel reduces `splitLines`; compiled code runs this, which
`List.foldr_eq_foldrTR` makes tail-recursive, so a large artifact does not exhaust the stack. -/
def splitLinesFold (cs : List Char) : List (List Char) :=
  cs.foldr (fun c rows ↦ if c == '\n' then [] :: rows else
      match rows with
      | [] => [[c]]
      | line :: rest => (c :: line) :: rest) [[]]

@[csimp] theorem splitLines_eq_fold : @splitLines = @splitLinesFold := by
  funext cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      show (fun rows : List (List Char) ↦ if c == '\n' then [] :: rows else
          match rows with
          | [] => [[c]]
          | line :: rest => (c :: line) :: rest) (splitLines cs) = _
      rw [ih]
      rfl

def whitespace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- Total character-list normalization, retaining all non-comment content and indentation. -/
def significantChars (text : String) : List (List Char) :=
  (splitLines text.toList).filterMap fun line ↦
    let content := ((line.takeWhile (· != '#')).reverse.dropWhile whitespace).reverse
    if content.all whitespace then none else some content

/-- Preserve executable line content and indentation; strip comments and trailing whitespace only. -/
def significantLines (text : String) : List String :=
  (significantChars text).map String.ofList

/-- A total first-occurrence text mutation used by the kernel-checked negative controls. -/
def replaceChars (needle replacement : List Char) (cs : List Char) : List Char :=
  List.rec (motive := fun _ ↦ List Char) []
    (fun c rest result ↦ if needle.isPrefixOf (c :: rest) then
      replacement ++ (c :: rest).drop needle.length else c :: result) cs

def replaceText (text needle replacement : String) : String :=
  String.ofList (replaceChars needle.toList replacement.toList text.toList)

def checkTarget (text : String) (f : File) : Bool :=
  significantChars text == (targetLines f).map String.toList

/-- R2 fixtures may omit the final derived instruction-count summary. All executable
lines, declarations and parameters still match exactly; no program line is omitted. -/
def checkTargetWithoutSummary (text : String) (f : File) : Bool :=
  significantChars text == (targetLines f).dropLast.map String.toList

/-- Source expressions in the common arithmetic fragment; extra expression forms are refused. -/
def sourceIndex : GExpr → Option IdxExpr
  | .lit n => some (.lit n)
  | .var name => some (.var name)
  | .add a b => return .add (← sourceIndex a) (← sourceIndex b)
  | .sub a b => return .sub (← sourceIndex a) (← sourceIndex b)
  | .mul a b => return .mul (← sourceIndex a) (← sourceIndex b)
  | .pow a b => return .pow (← sourceIndex a) (← sourceIndex b)
  | .div a b => return .div (← sourceIndex a) (← sourceIndex b)
  | .mod a b => return .mod (← sourceIndex a) (← sourceIndex b)
  | .idx name i => return .arr name (← sourceIndex i)
  -- the one carrier: a table maximum is in the `.qec` grammar (`tablemax(name, bound)`)
  | .tableMax name i => return .tableMax name (← sourceIndex i)
  | .ifLt .. | .recBand .. => none

def sourceExpr (e : GExpr) : Option String := (sourceIndex e).map IdxExpr.pretty
def sourceFactor (f : PFactorS) : Option String := do
  return kind f.kind ++ (match f.reg with | .q => " data[" | .anc => " ancilla[") ++
    (← sourceExpr f.qubit) ++ "]"
def sourceTarget (p : List PFactorS) : Option String :=
  (p.mapM sourceFactor).map (String.intercalate " ")
def sourceSlot (s : CSite) : Option String := do
  return (match s.reg with | .c => "c[" | .m => "m[") ++ (← sourceExpr s.idx) ++ "]"
def sourcePlacement : MapExpr → Option String
  | .gen (.var "#i") => some "@ id()"
  | .gen (.add e (.var "#i")) => return "@ shift(" ++ (← sourceExpr e) ++ ")"
  | _ => none

/-- Conservative source surface: unsupported nodes refuse instead of disappearing. -/
def sourceProgram (level : Nat) : QParamPPMAST → Option (List String)
  | .nop => none
  | .meas q c => return [indent level ++ "measure Z data[" ++ (← sourceExpr q) ++
      "] -> c[" ++ (← sourceExpr c) ++ "]"]
  | .measP p c => return [indent level ++ "measure " ++ (← sourceTarget p) ++ " -> " ++ (← sourceSlot c)]
  | .frameP p => return [indent level ++ "frame " ++ (← sourceTarget p)]
  | .app a b => return (← sourceProgram level a) ++ (← sourceProgram level b)
  | .cond c body => return (indent level ++ "when " ++ (← sourceSlot c) ++ ":") ::
      (← sourceProgram (level + 1) body)
  | .forRange v lo hi body => do
      return (indent level ++ "for " ++ (← sourceExpr lo) ++ " <= " ++ v ++ " < " ++
        (← sourceExpr hi) ++ ":") :: (← sourceProgram (level + 1) body)
  | .forRangeH v lo hi body => do
      return (indent level ++ "for " ++ (← sourceExpr lo) ++ " <= " ++ v ++ " < " ++
        (← sourceExpr hi) ++ " headfirst:") :: (← sourceProgram (level + 1) body)
  | .forRangeDown v hi body => do
      return (indent level ++ "for " ++ (← sourceExpr hi) ++ " > " ++ v ++ " >= 0:") ::
        (← sourceProgram (level + 1) body)
  | .embed offset body => do
      return (indent level ++ "@ shift(" ++ (← sourceExpr offset) ++ "):") ::
        (← sourceProgram (level + 1) body)
  | .call name args placement => return [indent level ++ callName name ++ "(" ++
      comma (← args.mapM sourceExpr) ++ ") " ++ (← sourcePlacement placement)]
  | .prepMagic species dst => return [indent level ++ "prepare " ++
      (match species with | .tState => "|T>" | .cczState => "|CCZ>" | .yState => "|Y+>") ++
      " -> ancilla[" ++ (← sourceExpr dst) ++ "]"]
  | .ite (.isZero value) first second => do
      return (indent level ++ "if " ++ (← sourceExpr value) ++ " = 0:") ::
        ((← sourceProgram (level + 1) first) ++ [indent level ++ "else:"] ++
          (← sourceProgram (level + 1) second))
  | .ite .. | .gate .. | .rot .. | .frameC .. | .ppmRot .. | .parityC .. => none
  -- stage 2: this conservative source surface has no `|AutoCCZ>` / `when !` spelling yet; refuse
  | .prepAutoCcz .. | .condNot .. => none

def sourceGadget (g : PPMGadget) : Option (List String) := do
  return ("gadget " ++ g.name ++ "(" ++ comma g.params ++ "):") :: (← sourceProgram 1 g.body)

def sourceLines (f : SourceFile) : Option (List String) := do
  let code := match f.codeDecl with
    | none => []
    | some (name, distance) => ["code " ++ name ++ " d=" ++ toString distance]
  let codes := if f.codes.isEmpty then [] else "codes:" :: f.codes.flatMap codeLines
  let params := if f.params.isEmpty then [] else ["params " ++ comma f.params]
  let witness := match f.witnessDecl with
    | none => []
    | some values => ["witness " ++ namedNats values]
  let gadgets ← f.gadgets.mapM sourceGadget
  let body ← match f.progBody, f.progQubits, f.progBits with
    | none, none, none => some []
    | some body, some q, some c => do
      let q ← sourceExpr q
      let c ← sourceExpr c
      let body ← sourceProgram 1 body
      pure (("program[q: " ++ q ++ ", c: " ++ c ++ "]:") :: body)
    | _, _, _ => none
  return code ++ codes ++ params ++ witness ++ gadgets.flatten ++ body

def checkSource (text : String) (f : SourceFile) : Bool :=
  (sourceLines f).map (List.map String.toList) == some (significantChars text)

theorem checkSource_sound (text : String) (f : SourceFile) (h : checkSource text f = true) :
    sourceLines f = some (significantLines text) := by
  have he : (sourceLines f).map (List.map String.toList) = some (significantChars text) := by
    simpa [checkSource] using! h
  have mapped := congrArg (Option.map (List.map String.ofList)) he
  simpa [significantLines, Option.map_map, List.map_map, Function.comp_def, String.ofList_toList] using! mapped

theorem checkTarget_sound (text : String) (f : File) (h : checkTarget text f = true) :
    significantLines text = targetLines f := by
  have he : significantChars text = (targetLines f).map String.toList := by
    simpa [checkTarget] using! h
  have mapped := congrArg (List.map String.ofList) he
  simpa [significantLines, List.map_map, Function.comp_def, String.ofList_toList] using! mapped

#verify_clean checkTarget_sound

theorem checkTargetWithoutSummary_sound (text : String) (f : File)
    (h : checkTargetWithoutSummary text f = true) :
    significantLines text = (targetLines f).dropLast := by
  have he : significantChars text = (targetLines f).dropLast.map String.toList := by
    simpa [checkTargetWithoutSummary] using! h
  have mapped := congrArg (List.map String.ofList) he
  simpa [significantLines, List.map_map, Function.comp_def, String.ofList_toList] using! mapped

#verify_clean checkTargetWithoutSummary_sound
#verify_clean checkSource_sound
#verify_clean appendSum_correct
#verify_clean combineSum_correct
#verify_clean foldIndex_correct

end FormalRV.Compile.ArtifactSurface
