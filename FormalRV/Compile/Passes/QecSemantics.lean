import FormalRV.QParamQEC.Syntax
import FormalRV.QEC.Semantics.CanonicalSurgery
import FormalRV.Compile.Code.RotationPrimitive

/-!
# A per-statement ideal semantics for the executable `.qec` language

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §4.

Every statement R1 can emit has its own meaning here.  The eight-statement lattice-surgery
block is not recognised as a unit: its behaviour is a theorem about the composition of its
statements (`SurgeryTemplate.lean`).

**State.**  A branch holds
* the unnormalised density matrix of the data and logical-ancilla blocks (`d`) tensored with the
  one surgery helper qubit (`Fin 2`) — the language has at most one open seam;
* the two classical registers, `c` (records) and `syndrome`;
* the seam status: idle, helper prepared in `|+⟩`, or merged;
* the source record register: one mutable cell per source register and source index, which
  `storeSrc` writes and a `src` selector reads.

**Stabilizer formalism.**  The code enters only through a `Model`: the matrix of a product of
logical operators (the code's logical representatives on the addressed blocks) and the list of
stabilizers of one block.  `Model.Laws` states what the stabilizer formalism guarantees —
Hermitian involutive logical products, Hermitian stabilizers commuting with them.

**Ideal.**  Measurements are projective (the check-ancilla protocol `extractCheck`, which the
existing `extractCheck_eq` identifies with the projector); `decode` applies no correction.
Noise, decoder accuracy and magic-state fidelity are out of scope.

**Calling convention**, as R1 emits it: a callee body's resource bands are 0-based; the caller
passes the hidden bases `rv_ancillabase`, `rv_logicalancillabase`, `rv_synbase`, `rv_recbase`,
which offset the callee's frame, and `rv_database`, which the body uses symbolically.  Callee
scope is static: its formals and the program's global parameters.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.QecSemantics

open Matrix FormalRV.QParamQEC.Syntax FormalRV.QEC.Semantics.CanonicalSurgery
open FormalRV.QEC.Semantics.Instr FormalRV.PauliRotation
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.PPM.Prog (PKind)
open scoped Kronecker

/-! ## §1. Parameter points and frames -/

/-- Offsets of a callee's four resource namespaces. -/
structure Frame where
  physical : Nat := 0
  logical : Nat := 0
  syndrome : Nat := 0
  record : Nat := 0
  deriving DecidableEq, Repr

structure Env where
  /-- Scalars in scope: loop binders, then formals, then `globals`. First match wins. -/
  vars : List (String × Nat) := []
  /-- The program's global parameters: the only scalars a callee inherits. -/
  globals : List (String × Nat) := []
  arrays : FormalRV.Core.Symbolic.ArrEnv := []
  frame : Frame := {}
  logicalFamily : String := "LogicalAncilla"

def Env.eval (e : Env) (i : IdxExpr) : Nat := i.eval (e.vars ++ e.globals) e.arrays
def Env.bind (e : Env) (v : String) (n : Nat) : Env := { e with vars := (v, n) :: e.vars }
def Env.recAt (e : Env) (i : IdxExpr) : Nat := e.frame.record + e.eval i
def Env.synAt (e : Env) (i : IdxExpr) : Nat := e.frame.syndrome + e.eval i
def Env.physAt (e : Env) (i : IdxExpr) : Nat := e.frame.physical + e.eval i

/-- A logical factor at a parameter point: family, absolute block, logical index, Pauli kind.
Logical-ancilla blocks are frame-relative; data blocks are absolute (through `rv_database`). -/
abbrev GroundFactor := String × Nat × Nat × PKind

def Env.ground (e : Env) (f : LFactor) : GroundFactor :=
  (f.lfam, (if f.lfam = e.logicalFamily then e.frame.logical else 0) + e.eval f.patch,
    e.eval f.logical, f.lkind)

def Env.target (e : Env) (t : LTarget) : List GroundFactor := t.map e.ground

/-- The distinct parent blocks of a ground target, in order of first occurrence. -/
def parentBlocks (t : List GroundFactor) : List (String × Nat) :=
  (t.map fun f ↦ (f.1, f.2.1)).eraseDups

/-- The points of a fan's range: the environment with the binder bound to each of its own values
`v ∈ [lo, hi)`, in order. -/
def Fan.points (e : Env) (f : Fan) : List Env :=
  (List.range (e.eval f.hi - e.eval f.lo)).map fun j ↦ e.bind f.binder (e.eval f.lo + j)

/-- **The selected members of a fan** (`fuse-fanout`): the factor at every point of the range
where the mask, read with the binder at its own value, is not `0`. For the printed
`if X/2^v%2` this is bit `v` of `X`; it is the condition under which the printed frame loop
`for 0 <= g < mask` runs its body. -/
def fanGround (e : Env) : Option Fan → List GroundFactor
  | none => []
  | some f => ((Fan.points e f).filter fun e' ↦ e'.eval f.mask != 0).map fun e' ↦ e'.ground f.factor

/-- Every member of a fan's range, whatever the mask: the blocks its extraction covers. -/
def fanRange (e : Env) : Option Fan → List GroundFactor
  | none => []
  | some f => (Fan.points e f).map fun e' ↦ e'.ground f.factor

/-- The target a merge measures: its fixed factors, then the fan's selected members. -/
def Env.mergedTarget (e : Env) (t : LTarget) (fan : Option Fan) : List GroundFactor :=
  e.target t ++ fanGround e fan

/-- The blocks an extraction covers: its printed parents, then every member of its fan range. -/
def Env.extractParents (e : Env) (parents : LTarget) (fan : Option Fan) : List GroundFactor :=
  e.target parents ++ fanRange e fan

@[simp] theorem fanGround_none (e : Env) : fanGround e none = [] := rfl
@[simp] theorem fanRange_none (e : Env) : fanRange e none = [] := rfl
@[simp] theorem Env.mergedTarget_none (e : Env) (t : LTarget) :
    e.mergedTarget t none = e.target t := List.append_nil _
@[simp] theorem Env.extractParents_none (e : Env) (t : LTarget) :
    e.extractParents t none = e.target t := List.append_nil _

/-! ## §2. The code model -/

/-- What an encoded logical preparation delivers. -/
inductive Delivery where
  | magic (kind : MagicKind)
  | state (state : PrepState)
  deriving DecidableEq, Repr

variable (d : Type*) [Fintype d] [DecidableEq d]

/-- The interpretation of a code in the stabilizer formalism, on the block Hilbert space `d`. -/
structure Model where
  /-- The product of the code's logical representatives on the addressed blocks. -/
  logical : List GroundFactor → Option (Matrix d d ℂ)
  /-- The declared stabilizers of one block. -/
  checks : String × Nat → List (Matrix d d ℂ)
  /-- The channel an encoded preparation applies to the blocks it names (family, first, last+1). -/
  deliver : Delivery → String × Nat × Nat → Option (Matrix d d ℂ → Matrix d d ℂ)

variable {d}

/-- The laws the stabilizer formalism supplies for a well-formed code: logical products are
Hermitian involutions, stabilizers are Hermitian, and the stabilizers of the blocks a product
addresses commute with it (logical operators lie in the normaliser). -/
structure Model.Laws (M : Model d) : Prop where
  logical_hermitian : ∀ t P, M.logical t = some P → P.conjTranspose = P
  logical_involution : ∀ t P, M.logical t = some P → P * P = 1
  check_hermitian : ∀ b S, S ∈ M.checks b → S.conjTranspose = S
  check_commutes : ∀ t P, M.logical t = some P →
    ∀ S ∈ (parentBlocks t).flatMap M.checks, S * P = P * S

/-- The codespace of a set of blocks: every declared stabilizer fixes the state on both sides. -/
def Model.InCodespace (M : Model d) (blocks : List (String × Nat)) (ρ : Matrix d d ℂ) : Prop :=
  ∀ b ∈ blocks, ∀ S ∈ M.checks b, S * ρ = ρ ∧ ρ * S = ρ

/-! ## §3. States and the branching combinators -/

inductive Seam where
  | idle
  | prepared (helper : Nat)
  | merged (name : String) (target : List GroundFactor) (helper : Nat)
  deriving DecidableEq, Repr

variable (d) in
structure State where
  quantum : Matrix (d × Fin 2) (d × Fin 2) ℂ
  records : Nat → Bool
  syndrome : Nat → Bool
  seam : Seam
  /-- The source record register, in source coordinates. -/
  source : FormalRV.QParamPPM.CReg → Nat → Bool

inductive Error where
  | unsupported (what : String)
  | protocol (what : String)
  | callFuel (name : String)
  | missingGadget (name : String)
  | callArity (name : String)
  deriving DecidableEq, Repr

variable (d) in
abbrev Result := Except Error (List (State d))
variable (d) in
abbrev Step := State d → Result d

def pureStep (s : State d) : Result d := .ok [s]

def collect (f : Step d) : List (State d) → Result d
  | [] => .ok []
  | s :: ss => match f s with
    | .error e => .error e
    | .ok out => match collect f ss with
      | .error e => .error e
      | .ok rest => .ok (out ++ rest)

def follow (xs : Result d) (f : Step d) : Result d :=
  match xs with
  | .error e => .error e
  | .ok ss => collect f ss

def runIndices (body : Nat → Step d) : List Nat → Step d
  | [], s => pureStep s
  | i :: is, s => follow (body i s) (runIndices body is)

/-- The classical part of a branch. -/
structure Config where
  records : Nat → Bool
  syndrome : Nat → Bool
  seam : Seam
  source : FormalRV.QParamPPM.CReg → Nat → Bool

def State.config (s : State d) : Config := ⟨s.records, s.syndrome, s.seam, s.source⟩

/-- A branch with a given configuration and quantum part. -/
def Config.with (c : Config) (q : Matrix (d × Fin 2) (d × Fin 2) ℂ) : State d :=
  ⟨q, c.records, c.syndrome, c.seam, c.source⟩

def Config.writeRec (i : Nat) (b : Bool) (c : Config) : Config :=
  { c with records := Function.update c.records i b }

def Config.writeSyn (i : Nat) (b : Bool) (c : Config) : Config :=
  { c with syndrome := Function.update c.syndrome i b }

/-- Overwrite one cell of the source record register. -/
def writeSource (src : FormalRV.QParamPPM.CReg → Nat → Bool) (r : FormalRV.QParamPPM.CReg)
    (i : Nat) (b : Bool) : FormalRV.QParamPPM.CReg → Nat → Bool :=
  Function.update src r (Function.update (src r) i b)

/-- XOR of a register over `[lo, hi)`. -/
def parity (r : Nat → Bool) (lo hi : Nat) : Bool :=
  (List.range (hi - lo)).foldl (fun acc j ↦ xor acc (r (lo + j))) false

/-- A readout band written canonically: bit `lo` is the outcome and the rest of the band
`[lo, lo + w)` is `0`, so the band's parity is the outcome. -/
def readoutRecords (r : Nat → Bool) (lo w : Nat) (b : Bool) : Nat → Bool :=
  fun j ↦ if j = lo then b else if lo < j ∧ j < lo + w then false else r j

/-- The fresh `|0⟩` a discarded helper is reset to. -/
noncomputable def zeroState : Matrix (Fin 2) (Fin 2) ℂ := fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Conjugate the blocks by `U`, leaving the helper alone. -/
noncomputable def conj (U : Matrix d d ℂ) (s : State d) : State d :=
  { s with quantum := (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * s.quantum *
      (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)).conjTranspose }

/-- One ideal measurement of `O` through a fresh check ancilla read in X; the outcome selects the
new configuration.  Two branches, in outcome order. -/
noncomputable def measureInto (O : Matrix (d × Fin 2) (d × Fin 2) ℂ)
    (σ : Bool → Config → Config) : Step d := fun s ↦
  .ok [(σ false s.config).with (extractCheck O s.quantum false),
       (σ true s.config).with (extractCheck O s.quantum true)]

/-- A schedule of measurements, each with its own outcome destination. -/
noncomputable def measureSeq :
    List (Matrix (d × Fin 2) (d × Fin 2) ℂ × (Bool → Config → Config)) → Step d
  | [] => pureStep
  | (O, σ) :: rest => fun s ↦ follow (measureInto O σ s) (measureSeq rest)

/-- Round `r` of a merge: the connection check `P̄ ⊗ X_a`, then the bare check `X_a`, into
`c[o + 2r]` and `c[o + 2r + 1]`. -/
noncomputable def mergeSchedule (P : Matrix d d ℂ) (o : Nat) (rounds : Nat) :
    List (Matrix (d × Fin 2) (d × Fin 2) ℂ × (Bool → Config → Config)) :=
  (List.range rounds).flatMap fun r ↦
    [(P ⊗ₖ X1, Config.writeRec (o + 2 * r)),
     ((1 : Matrix d d ℂ) ⊗ₖ X1, Config.writeRec (o + 2 * r + 1))]

/-- Syndrome bit `y + i` records check `i mod |checks|`: rounds of every parent stabilizer,
round-major. -/
noncomputable def extractSchedule (checks : List (Matrix d d ℂ)) (y : Nat) (bits : Nat) :
    List (Matrix (d × Fin 2) (d × Fin 2) ℂ × (Bool → Config → Config)) :=
  (List.range bits).map fun i ↦
    ((checks.getD (i % checks.length) 0) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ),
      Config.writeSyn (y + i))

/-! ## §4. Statements -/

/-- A guard selector's value: the XOR of its band, or one cell of the source record register at
its source index (not frame-relative: source record indices are global), or the negation of a
selector's value.  A seam selector names bits this layer does not own and is refused. -/
def selector (env : Env) (s : State d) : CSel → Except Error Bool
  | .bits .cRec band _ => .ok (parity s.records (env.recAt band.lo) (env.recAt band.hi))
  | .bits .cSyn band _ => .ok (parity s.syndrome (env.synAt band.lo) (env.synAt band.hi))
  | .seam => .error (.unsupported "seam selector")
  | .src r i => .ok (s.source r (env.eval i))
  | .not c => do let b ← selector env s c; pure (!b)

/-- A guard holds when every selector does (nested `when`s conjoin). -/
def selectors (env : Env) (s : State d) : List CSel → Except Error Bool
  | [] => .ok true
  | c :: cs => do
      let b ← selector env s c
      if b then selectors env s cs else pure false

variable (M : Model d)

noncomputable def logicalOf (env : Env) (t : LTarget) : Except Error (Matrix d d ℂ) :=
  match M.logical (env.target t) with
  | some P => .ok P
  | none => .error (.protocol "operand has no logical representative in this model")

/-- The meaning of one statement at a parameter point. -/
noncomputable def stmt (env : Env) : Stmt → Step d
  | .alloc _ _, s => pureStep s
  | .decode _ _, s => pureStep s
  | .prepPlus band, s =>
      match s.seam with
      | .idle =>
          if env.eval band.hi = env.eval band.lo + 1 then
            pureStep { s with quantum := discardAncilla s.quantum ⊗ₖ plusState
                              seam := .prepared (env.physAt band.lo) }
          else .error (.protocol "prepare |+>: a surgery helper is one qubit")
      | _ => .error (.protocol "prepare |+>: a surgery helper is already live")
  | .mergeOp target (some m), s =>
      match s.seam with
      | .prepared h =>
          if h = env.physAt m.manc.lo then
            -- the fixed factors and, for a `fuse-fanout` merge, the fan's selected members
            match M.logical (env.mergedTarget target m.fan) with
            | none => .error (.protocol "operand has no logical representative in this model")
            | some P =>
                let width := env.eval m.mout.hi - env.eval m.mout.lo
                if width % 2 = 0 ∧ 0 < width then
                  measureSeq (mergeSchedule P (env.recAt m.mout.lo) (width / 2))
                    { s with seam := .merged m.mname (env.mergedTarget target m.fan) h }
                else .error (.protocol "merge: outcome band is not a positive number of rounds")
          else .error (.protocol "merge: the helper is not the prepared qubit")
      | _ => .error (.protocol "merge: no prepared helper")
  | .extract rounds (some site), s =>
      match s.seam, site.eparents with
      | .merged name tgt _, some parents =>
          -- the extraction may cover more blocks than the merge (a fan's whole range): its
          -- parents must contain the seam's, and their checks are measured
          if name = site.eblk.fam ∧
              parentBlocks tgt ⊆ parentBlocks (env.extractParents parents site.efan) then
            let checks := (parentBlocks (env.extractParents parents site.efan)).flatMap M.checks
            let r := env.eval rounds
            if env.eval site.edst.hi - env.eval site.edst.lo = r * checks.length then
              measureSeq (extractSchedule checks (env.synAt site.edst.lo) (r * checks.length)) s
            else .error (.protocol "extract: syndrome band width differs from rounds × checks")
          else .error (.protocol "extract: not the open seam's parents")
      | _, _ => .error (.protocol "extract: no open seam")
  | .split (some site), s =>
      match s.seam with
      | .merged name tgt _ =>
          -- the printed yields are the fixed factors; a fan's members follow them in the seam
          if name = site.sblk ∧ env.target site.yields <+: tgt then
            .ok [ { s with quantum := splitBranch false s.quantum ⊗ₖ zeroState, seam := .idle },
                  { s with quantum := splitBranch true s.quantum ⊗ₖ zeroState, seam := .idle } ]
          else .error (.protocol "split: does not yield what was merged")
      | _ => .error (.protocol "split: no open seam")
  | .frame target, s =>
      match logicalOf M env target with
      | .error e => .error e
      | .ok P => pureStep (conj P s)
  | .condFrame sels target, s =>
      match selectors env s sels with
      | .error e => .error e
      | .ok false => pureStep s
      | .ok true => match logicalOf M env target with
        | .error e => .error e
        | .ok P => pureStep (conj P s)
  | .ppmRot spec, s =>
      match logicalOf M env spec.raxis with
      | .error e => .error e
      | .ok P => pureStep (conj (rotOf
          (FormalRV.Compile.RotationPrimitive.angle spec.rneg (env.eval spec.rexp)) P) s)
  | .storeSrc r i sel, s =>
      match selector env s sel with
      | .error e => .error e
      | .ok b => pureStep { s with source := writeSource s.source r (env.eval i) b }
  | .magic kind _ (some band), s =>
      match s.seam, M.deliver (.magic kind)
          (env.logicalFamily, env.frame.logical + env.eval band.lo,
            env.frame.logical + env.eval band.hi) with
      | .idle, some channel =>
          pureStep { s with quantum := channel (discardAncilla s.quantum) ⊗ₖ zeroState }
      | _, _ => .error (.protocol "magic: no delivery, or a seam is open")
  | .measLogical f band, s =>
      -- The ideal destructive readout of one logical factor: the projective measurement of its
      -- logical, one branch per outcome, the band written canonically (`readoutRecords`).  The
      -- block's physical state is destroyed, which this logical model does not represent: the
      -- layout rule (`Lays.readout`) puts a barrier on the port, so no validated program
      -- addresses the block again.  `ReadoutTemplate.readout_observes` relates this branch to the
      -- per-qubit readout.
      match s.seam, logicalOf M env [f] with
      | .idle, .ok P =>
          let lo := env.recAt band.lo
          let w := env.eval band.hi - env.eval band.lo
          if 0 < w then
            .ok ([false, true].map fun b ↦
              { s with quantum := (projHalf P b * discardAncilla s.quantum * projHalf P b) ⊗ₖ zeroState
                       records := readoutRecords s.records lo w b })
          else .error (.protocol "measure: an empty readout band")
      | .idle, .error e => .error e
      | _, _ => .error (.protocol "measure: a seam is open")
  | .prepState state band, s =>
      match s.seam, M.deliver (.state state)
          (env.logicalFamily, env.frame.logical + env.eval band.lo,
            env.frame.logical + env.eval band.hi) with
      | .idle, some channel =>
          pureStep { s with quantum := channel (discardAncilla s.quantum) ⊗ₖ zeroState }
      | _, _ => .error (.protocol "prepare state: no delivery, or a seam is open")
  | _, _ => .error (.unsupported "statement outside the R1 fragment")

/-! ## §4b. Without a fan, the extended statements are the strict ones

`mergeOp`, `extract` and `split` read the `fuse-fanout` fields (`MergedBlock.fan`,
`ExtractSite.efan`) and accept an extraction over more blocks than the merge. On a program without
a fan, whose extraction names exactly the merge's target, each is the statement as it was before
the extension: proofs that unfold them need at most `Env.mergedTarget_none`,
`Env.extractParents_none`, `List.Subset.refl` or `List.prefix_refl`. -/

/-- A merge without a fan opens the seam on its printed target and measures that target's
logical. -/
theorem stmt_mergeOp_seam (env : Env) (target : LTarget) (m : MergedBlock) (s : State d)
    (P : Matrix d d ℂ) (hP : M.logical (env.mergedTarget target m.fan) = some P) (h : Nat)
    (hs : s.seam = .prepared h) (hh : h = env.physAt m.manc.lo)
    (hw : (env.eval m.mout.hi - env.eval m.mout.lo) % 2 = 0 ∧
      0 < env.eval m.mout.hi - env.eval m.mout.lo) :
    stmt M env (.mergeOp target (some m)) s =
      measureSeq (mergeSchedule P (env.recAt m.mout.lo)
          ((env.eval m.mout.hi - env.eval m.mout.lo) / 2))
        { s with seam := .merged m.mname (env.mergedTarget target m.fan) h } := by
  subst hh
  simp only [stmt, hs, ite_true, hP, hw, and_self]

/-- An extraction without a fan range, whose parents ground to the seam's target, is the strict
extraction: the seam's own blocks, the name checked. -/
theorem stmt_extract_strict (env : Env) (rounds : IdxExpr) (site : ExtractSite) (s : State d)
    {name : String} {tgt : List GroundFactor} {h : Nat} {parents : LTarget}
    (hs : s.seam = .merged name tgt h) (hp : site.eparents = some parents)
    (hfan : site.efan = none) (heq : env.target parents = tgt) :
    stmt M env (.extract rounds (some site)) s =
      if name = site.eblk.fam then
        if env.eval site.edst.hi - env.eval site.edst.lo =
            env.eval rounds * ((parentBlocks tgt).flatMap M.checks).length then
          measureSeq (extractSchedule ((parentBlocks tgt).flatMap M.checks)
            (env.synAt site.edst.lo)
            (env.eval rounds * ((parentBlocks tgt).flatMap M.checks).length)) s
        else .error (.protocol "extract: syndrome band width differs from rounds × checks")
      else .error (.protocol "extract: not the open seam's parents") := by
  subst heq
  simp only [stmt, hs, hp, hfan, Env.extractParents_none, List.Subset.refl, and_true]

/-- A split whose yields ground to the seam's target is the strict split. -/
theorem stmt_split_strict (env : Env) (site : SplitSite) (s : State d) {name : String}
    {tgt : List GroundFactor} {h : Nat} (hs : s.seam = .merged name tgt h)
    (heq : env.target site.yields = tgt) :
    stmt M env (.split (some site)) s =
      if name = site.sblk then
        .ok [ { s with quantum := splitBranch false s.quantum ⊗ₖ zeroState, seam := .idle },
              { s with quantum := splitBranch true s.quantum ⊗ₖ zeroState, seam := .idle } ]
      else .error (.protocol "split: does not yield what was merged") := by
  subst heq
  simp only [stmt, hs, List.prefix_refl, and_true]

/-! ## §5. Programs -/

variable (d) in
abbrev CallAlgebra := Env → String → List IdxExpr → Step d

/-- Structure; calls delegate to the call algebra. -/
noncomputable def runBody (call : CallAlgebra d) (env : Env) : Prog → Step d
  | .skip, s => pureStep s
  | .stmt i, s => stmt M env i s
  | .seq a b, s => follow (runBody call env a s) (runBody call env b)
  | .forRange v lo hi body, s =>
      runIndices (fun j ↦ runBody call (env.bind v (env.eval lo + j)) body)
        (List.range (env.eval hi - env.eval lo)) s
  | .guard sels body, s =>
      match selectors env s sels with
      | .error e => .error e
      | .ok true => runBody call env body s
      | .ok false => pureStep s
  | .call name args, s => call env name args s

/-- A formal paired with its value, as a callee keeps it: family formals name blocks, not
scalars. -/
def scalarOf : Formal × Nat → Option (String × Nat)
  | (.idx name, v) => some (name, v)
  | (.fam _ _ _, _) => none

/-- Enter a callee: bind scalar formals to the evaluated actuals (static scope: the callee sees
its formals and the globals only) and offset the frame by the hidden bases. -/
def enter (env : Env) (g : Gadget) (args : List IdxExpr) : Option Env :=
  if g.gformals.length = args.length then
    let scalars := (g.gformals.zip (args.map env.eval)).filterMap scalarOf
    let base (name : String) := (scalars.lookup name).getD 0
    some { env with
      vars := scalars
      frame := { physical := env.frame.physical + base "rv_ancillabase"
                 logical := env.frame.logical + base "rv_logicalancillabase"
                 syndrome := env.frame.syndrome + base "rv_synbase"
                 record := env.frame.record + base "rv_recbase" } }
  else none

/-- The blocks a callee's `magic_in` clauses name, at a call: (kind, family, first, last+1), read
with the callee's frame logical base exactly as `enter` computes it, so that a caller's
`magic K -> LogicalAncilla[base + lo, base + hi)` and the callee's
`magic K -> LogicalAncilla[lo, hi)` name the same blocks.  The semantics does not consult the
clauses: a call runs the callee's body on the state it is given, and the `prefetch-magic` pass is
sound when the state given is the one the removed leading `magic` statements would have produced. -/
def magicInBands (env : Env) (g : Gadget) (args : List IdxExpr) :
    Option (List (MagicKind × String × Nat × Nat)) :=
  (enter env g args).map fun callee ↦
    g.gmagicIn.map fun (k, b) ↦
      (k, callee.logicalFamily, callee.frame.logical + callee.eval b.lo,
        callee.frame.logical + callee.eval b.hi)

/-- The callee's frame logical base is the caller's plus the `rv_logicalancillabase` actual. -/
theorem enter_logical (env : Env) (g : Gadget) (args : List IdxExpr) (callee : Env)
    (h : enter env g args = some callee) :
    callee.frame.logical = env.frame.logical
      + (((g.gformals.zip (args.map env.eval)).filterMap scalarOf).lookup
          "rv_logicalancillabase").getD 0 := by
  unfold enter at h
  split at h
  · cases h; rfl
  · cases h

/-- Whole programs, with a call-depth budget; exhaustion and missing gadgets are errors. -/
noncomputable def run (gadgets : List Gadget) : Nat → Env → Prog → Step d
  | 0, env, p => runBody M (fun _ name _ _ ↦ .error (.callFuel name)) env p
  | fuel + 1, env, p => runBody M (fun caller name args s ↦
      match gadgets.find? (fun g ↦ g.gname == name) with
      | none => .error (.missingGadget name)
      | some g => match enter caller g args with
        | none => .error (.callArity name)
        | some callee => run gadgets fuel callee g.gbody s) env p

end FormalRV.Compile.Passes.QecSemantics
