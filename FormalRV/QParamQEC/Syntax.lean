import FormalRV.QParamPPM.Ast
import FormalRV.QParamQEC.IdxExpr

/-!
# Executable QEC syntax

This module defines the executable QEC syntax, the information-bearing image of
`compiler/lib/syntax/qec/qec_ast.ml`: bands and logical factors (`Band`, `LFactor`, `LTarget`),
classical registers and selectors (`CReg`, `CSel`), merged blocks, splits and extractions
(`MergedBlock`, `SplitSite`, `ExtractSite`), statements and programs (`Stmt`, `Prog`, with
`Prog.spine`), gadgets (`Gadget`, `Formal`, `Totals`), signed code rows and code declarations
(`CodeOper`, `CodePhase`, `CodeGate`, `CodeBlock`), noise declarations (`NoiseDecl`), and the target
and source files `File` and `SourceFile`. The `QEC.Kernel` syntax is a resource projection and
cannot describe the preparations, record selectors, or dependent merged-code declarations needed for
quantum correctness. Indices, loops and calls remain symbolic. Depth fields are compiler binding
metadata.
-/

namespace FormalRV.QParamQEC.Syntax

open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.PPM.Prog (PKind)
open FormalRV.QParamPPM
open FormalRV.QParam.GateLang (GExpr)

structure Band where
  lo : IdxExpr
  hi : IdxExpr
  deriving DecidableEq, Repr

structure LFactor where
  lfam : String
  patch : IdxExpr
  logical : IdxExpr
  lkind : PKind
  boundDepth : Nat
  deriving DecidableEq, Repr

abbrev LTarget := List LFactor

inductive CReg where
  | cSyn | cRec
  deriving DecidableEq, Repr

inductive CSel where
  | bits (reg : CReg) (band : Band) (depth : Nat)
  | seam
  /-- A cell of the source record register: source register `reg` at source index `idx`, in
  source coordinates, so no loop or call relocates it. -/
  | src (reg : FormalRV.QParamPPM.CReg) (idx : IdxExpr)
  /-- The negation of a selector, printed `¬s` (`when ¬c[..]:`, `frame on ¬c[..]`): the compiler's
  `Qec_ast.SelNot`, written for a `when !m` arm and the other arm of a readout pair.  Never nested:
  the readers refuse `¬¬`.  Appended at the end, never in the middle (see `MagicKind`). -/
  | not (s : CSel)
  deriving DecidableEq, Repr

structure SAddr where
  fam : String
  blk : IdxExpr
  log : IdxExpr
  deriving DecidableEq, Repr

inductive AllocReg where
  | logical | phys
  deriving DecidableEq, Repr

/-- A parametric family of factors of a merge target (`fuse-fanout`; the compiler's
`Qec_ast.fan`, printed `* PROD binder from lo to hi if mask . factor`): for `binder` in `[lo, hi)`
where `mask` is not 0, the factor `factor`; `mask` and `factor` may mention `binder`, which takes
its own value (not an offset from `lo`). -/
structure Fan where
  binder : String
  lo : IdxExpr
  hi : IdxExpr
  mask : IdxExpr
  factor : LFactor
  deriving DecidableEq, Repr

structure MergedBlock where
  mty : String
  mname : String
  manc : Band
  mcheckAnc : Band
  mout : Band
  mcommuting : Bool
  /-- The family the merge's target also ranges over, after its fixed factors. -/
  fan : Option Fan := none
  deriving DecidableEq, Repr

structure SplitSite where
  sblk : String
  yields : LTarget
  deriving DecidableEq, Repr

structure ExtractSite where
  eblk : SAddr
  edst : Band
  eblocks : Nat
  eanc : Option Band
  eparents : Option LTarget
  /-- The family range the extraction also covers, every member of `[lo, hi)` whatever the
  mask: the extraction of a `fuse-fanout` merge (`QecSemantics.Env.extractParents`). The reader
  copies the paired merge's `fan`. -/
  efan : Option Fan := none
  deriving DecidableEq, Repr

inductive Region where
  | cells (sites : List (IdxExpr × IdxExpr))
  | rect (row col width : IdxExpr)
  deriving DecidableEq, Repr

inductive MagicKind where
  | tState | cczState
  /-- `|AutoCCZ>` (S-ACCX, docs/design/CCZ_SELECTION_PASS.md §8): nine logical-ancilla blocks,
  the `|CCZ>` state on the first three and three routing pairs linked from them
  (`QParamPPM/CczTeleport/AutoAlgebra.autoPrepW`, `auto_prep`).  The compiler's
  `Qec_ast.MAutoCczState`, printed `magic |AutoCCZ>`.  Appended at the end, never in the
  Middle: a module compiled against the older inductive must not misread a constructor. -/
  | autoCczState
  deriving DecidableEq, Repr

inductive PrepState where
  | yPlus
  /-- `|+⟩` on a fresh logical-ancilla block: the lattice-surgery CNOT's ancilla (the fusions,
  docs/design/QPPM_TO_QEC_PASSES.md §8.11). -/
  | plus
  deriving DecidableEq, Repr

structure PpmRotSpec where
  rneg : Bool
  /-- Source factors commute pairwise; this does not certify rotation synthesis. -/
  rcommuting : Bool := false
  raxis : LTarget
  rexp : IdxExpr
  rmagic : IdxExpr
  ranc : Band
  rbits : Band
  rrounds : IdxExpr
  deriving DecidableEq, Repr

inductive Stmt where
  | alloc (reg : AllocReg) (band : Band)
  | prepPlus (band : Band)
  | request (region : Region)
  | mergeOp (target : LTarget) (merged : Option MergedBlock)
  | condMerge (selectors : List CSel) (left right : LTarget)
  | mergeBatch (targets : List LTarget)
  | extract (rounds : IdxExpr) (site : Option ExtractSite)
  | split (site : Option SplitSite)
  | release
  | decode (rounds : IdxExpr) (record : Option (CReg × Band))
  | magic (kind : MagicKind) (count : IdxExpr) (dst : Option Band)
  | prepState (state : PrepState) (dst : Band)
  | frame (target : LTarget)
  | condFrame (selectors : List CSel) (target : LTarget)
  | measLogical (target : LFactor) (dst : Band)
  | ppmRot (spec : PpmRotSpec)
  /-- Store a selector's value into the source record register cell `reg[idx]`, overwriting
  it: every write of a register the program reads this way is followed by one. -/
  | storeSrc (reg : FormalRV.QParamPPM.CReg) (idx : IdxExpr) (sel : CSel)
  /-- `transversal G F[e1] F[e2]` (two blocks of one code, control first) or `transversal G F[e]`:
  the physical layer of `G` on the blocks' corresponding qubits, a logical gate on every logical of
  the blocks at once (docs/design/TRANSVERSAL_GATES.md). A unitary: it writes and reads no record.
  A block is a factor naming its family and patch (logical 0, kind Z, printed `F[e]`), so a
  `LogicalAncilla` block keeps the depth it was bound at and relocates as every other use. -/
  | transversal (gate : String) (blocks : LTarget)
  deriving DecidableEq, Repr

inductive Prog where
  | skip
  | stmt (instruction : Stmt)
  | seq (left right : Prog)
  | forRange (var : String) (lo hi : IdxExpr) (body : Prog)
  | call (name : String) (args : List IdxExpr)
  | guard (selectors : List CSel) (body : Prog)
  deriving DecidableEq, Repr

/-- Ignore only sequencing parentheses and explicit no-ops. Never expand a loop or a call. -/
def Prog.spine : Prog → List Prog
  | .skip => []
  | .seq a b => a.spine ++ b.spine
  | p => [p]

inductive Formal where
  | idx (name : String)
  | fam (code : String) (count : IdxExpr) (name : String)
  deriving DecidableEq, Repr

structure Totals where
  tBits : IdxExpr
  tAnc : IdxExpr
  tQubits : IdxExpr
  deriving DecidableEq, Repr

structure Gadget where
  gname : String
  gformals : List Formal
  gbody : Prog
  gtotals : Totals
  /-- The header clauses `magic_in |K> -> LogicalAncilla[lo, hi)`: on entry, these blocks of the
  gadget's own logical-ancilla frame hold the state a `magic K` statement delivers there, written
  by the caller (the `prefetch-magic` pass, docs/design/QEC_TO_SYS_PASSES.md).  R1 prints none;
  the semantics does not read the field (`QecSemantics.magicInBands` locates the blocks). -/
  gmagicIn : List (MagicKind × Band) := []
  deriving DecidableEq, Repr

/-- One signed Pauli row of a code declaration, exactly as written: `-X[0]Z[1]Y[2]` is
`negative := true` with sites `[(0, .x), (1, .z), (2, .y)]`. A CSS row is the special
case `CodeOper.uniform`; nothing in the syntax assumes it. The sign is part of the
code: the codespace is the `-1` eigenspace of a negative row. -/
structure CodeOper where
  negative : Bool
  sites : List (Nat × PKind)
  deriving DecidableEq, Repr

namespace CodeOper

/-- A positive row with one letter on every site: every row the CSS frontend could write. -/
def uniform (kind : PKind) (support : List Nat) : CodeOper :=
  ⟨false, support.map fun i ↦ (i, kind)⟩

/-- The data qubits the row acts on, in the written order. -/
def support (o : CodeOper) : List Nat := o.sites.map Prod.fst

/-- The letter on data qubit `i`, if the row acts there. -/
def letter (o : CodeOper) (i : Nat) : Option PKind :=
  (o.sites.find? fun site ↦ site.1 == i).map Prod.snd

/-- `some k` when the row is nonempty and every site carries `k`. A consumer that needs a
CSS row asks this and refuses on `none`; it does not pick a letter. -/
def uniformKind (o : CodeOper) : Option PKind :=
  match o.sites with
  | [] => none
  | (_, k) :: rest => if rest.all (fun site ↦ site.2 == k) then some k else none

theorem uniform_support (kind : PKind) (support : List Nat) :
    (uniform kind support).support = support := by
  induction support with
  | nil => rfl
  | cons a t ih => exact congrArg (a :: ·) ih

theorem uniform_negative (kind : PKind) (support : List Nat) :
    (uniform kind support).negative = false := rfl

end CodeOper

/-- A named check phase of a code block (docs/design/YOKED_COLD_STORAGE_PROPOSAL.md, P1): the
checks `stabs[lo, hi)`, extracted once every `period` rounds. The period is an expression over
the program's parameters. The mirror of `Code.phase` in `compiler/lib/syntax/code/code.ml`. -/
structure CodePhase where
  name : String
  period : IdxExpr
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- A declared transversal gate of one block (docs/design/TRANSVERSAL_GATES.md): physical ops on
the block's qubits, in order, then an optional relabelling (the qubit at `q` is afterwards the qubit
at `relabel[q]`). Carried as declared; the OCaml `Sysc_transversal` certifies it before any use. -/
structure CodeGate where
  name : String
  ops : List (String × List Nat)
  relabel : Option (List Nat)
  deriving DecidableEq, Repr

structure CodeBlock where
  name : String
  n : Nat
  k : Nat
  d : Nat
  stabs : List CodeOper
  logX : List CodeOper
  logZ : List CodeOper
  /-- The declared check phases, in order. `[]` is the single phase every block had before
  phases existed: every check, every round. -/
  phases : List CodePhase := []
  /-- The declared single-block transversal gates (`gate` rows); `[]` prints as before. -/
  gates : List CodeGate := []
  deriving DecidableEq, Repr

structure File where
  params : List String
  witness : List (String × Nat)
  codes : List CodeBlock
  mergedDecls : List (String × String × Nat)
  gadgets : List Gadget
  progFormals : List Formal
  progQ : Option IdxExpr
  progC : Option IdxExpr
  progAnc : Option IdxExpr
  body : Prog
  ftotals : Totals
  deriving DecidableEq, Repr

/-! ### The `noise` block of a source

A paper artifact states, once for all its gadgets, the logical error of each kind of PPM
instruction and the step counts its program is charged for
(`FormalRV/QParamSpecPPM/Surface/NoiseSurface.lean` is its semantic reader). The printer is
`compiler/lib/prog_to_qppm/noise_count.ml`; these types are its `sx` tree, one constructor per
printed form. -/

/-- The comparison of a count conditional. -/
inductive NoiseCmp where
  | eq | ne | lt
  deriving DecidableEq, Repr

mutual
/-- A step-count expression: `noise_count.ml`'s `sx`. `fdiv` is `//`, and `sum v n e` is
`Σ v < n . e`. -/
inductive NoiseExpr where
  | lit (n : Nat)
  | var (x : String)
  | add (a b : NoiseExpr)
  | sub (a b : NoiseExpr)
  | mul (a b : NoiseExpr)
  | fdiv (a b : NoiseExpr)
  | mod (a b : NoiseExpr)
  | pow (a b : NoiseExpr)
  | max (a b : NoiseExpr)
  | idx (table : String) (i : NoiseExpr)
  | ite (op : NoiseCmp) (l r a b : NoiseExpr)
  | sum (v : String) (bound body : NoiseExpr)
  | app (f : String) (args : NoiseArgs)
/-- The arguments of a count function's call. -/
inductive NoiseArgs where
  | nil
  | cons (a : NoiseExpr) (rest : NoiseArgs)
end
deriving instance DecidableEq for NoiseExpr, NoiseArgs
deriving instance Repr for NoiseExpr, NoiseArgs

/-- A rate's bound: `||(Φ~ - Φ)(ρ)||_1 <= p·tr(ρ)`, or `Φ~ = Φ`. -/
inductive NoiseBound where
  | rate (p : String)
  | exact
  deriving DecidableEq, Repr

/-- One rate line: the instructions it covers and their bound. -/
structure NoiseRate where
  kinds : List String
  bound : NoiseBound
  deriving DecidableEq, Repr

/-- A count function `name(params) = body`. -/
structure NoiseCount where
  name : String
  params : List String
  body : NoiseExpr
  deriving DecidableEq, Repr

/-- A parsed `noise` block: its rates, the program's counts `N_L` and `N_T`, and the count
functions they call. -/
structure NoiseDecl where
  rates : List NoiseRate
  nL : NoiseExpr
  nT : NoiseExpr
  counts : List NoiseCount
  deriving DecidableEq, Repr

/-- Preserve the executable parser's optional fields without inventing a new source program IR.
Specification prose ignored by the OCaml parser is not asserted to have been exported. -/
structure SourceFile where
  params : List String
  gadgets : List PPMGadget
  progQubits : Option GExpr
  progBits : Option GExpr
  progBody : Option QParamPPMAST
  codeDecl : Option (String × Nat)
  witnessDecl : Option (List (String × Nat))
  /-- The source's own `codes:` block, in the `.qec` grammar; empty when the source names a
  registry code. The target's `codes:` must repeat it exactly. -/
  codes : List CodeBlock
  /-- The source's `noise` block; `none` when it has none. The executable program does not
  read it. -/
  noise : Option NoiseDecl := none

end FormalRV.QParamQEC.Syntax
