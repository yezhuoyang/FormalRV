import FormalRV.Compile.NativePlan.Resource.NativeResourceContract
import FormalRV.Compile.NativePlan.Resource.NativeResourceLoops
import FormalRV.Compile.Lowering.Loops.LoopReservation
import FormalRV.Compile.NativePlan.QecPhysicalCapacity

/-!
# Finite resource contracts for native regions

This module constructs finite resource contracts for native regions, checking the actual placed syntax. A
`Region` is an environment-independent region proof with a certified continuation, and `Region.resources`
shows that every successful decoding respects all four reservations; `empty`, `join`, `seams`, `measured`,
`prepared`, `rotated`, `framed`, `guarded`, `optional`, `ranged` and `leaf` build regions, and `generate`
walks the native regions once. The native plan supplies relative cursors and loop pitches. The checker
accumulates symbolic placement in the four spaces and checks leaf bands after placement, so nested relocation
does not require a second instruction-tree equivalence proof. Calls are left for graph assembly. `FileRegion`,
built by `file`, carries the declared register capacities, with `FileRegion.resources` and
`FileRegion.physical_storage`.
-/

namespace FormalRV.Compile.NativeResourceRegions

open FormalRV.QParamQEC.Syntax TranslationValidation NativeLoweringPlan
open NativePlanReservations NativePlanWindows
open ResourceContract (Body)
open ReservationTraversal (Ordered)
open FormalRV.QEC.Parametric (IdxExpr)

def plus (a b : Resources) : Resources :=
  ⟨.add a.syndrome b.syndrome, .add a.physical b.physical,
    .add a.logical b.logical, .add a.records b.records⟩

theorem plus_bases (env : Environment) (frame : ValidationTraversal.CallFrame) (a b : Resources) :
    bases env frame (plus a b) =
      bases env (NativeResourceRelocation.frame env frame (offsets a)) b := by
  simp [bases, plus, NativeResourceRelocation.frame, offsets, Environment.eval, nexpr_eval,
    Nat.add_assoc]

theorem plus_zero (env : Environment) (frame : ValidationTraversal.CallFrame) (a : Resources) :
    bases env frame (plus zero a) = bases env frame a := by
  simp [bases, plus, zero, Environment.eval, nexpr_eval]

/-- A finite, environment-independent region proof, with a certified continuation. -/
structure Region (input : List Prog) (start stop : Resources) : Type where
  append : ∀ (calls : ResourceContract.Calls) (gadgets : List Gadget)
    (ctx : TargetExecution.Context) {rest finish},
    Body calls gadgets ctx rest (bases ctx.environment ctx.frame stop) finish →
    Body calls gadgets ctx (input ++ rest) (bases ctx.environment ctx.frame start) finish

theorem Region.body (c : Region input start stop) (calls : ResourceContract.Calls)
    (gadgets : List Gadget) (ctx : TargetExecution.Context) :
    Body calls gadgets ctx input (bases ctx.environment ctx.frame start)
      (bases ctx.environment ctx.frame stop) := by
  simpa only [List.append_nil] using! c.append calls gadgets ctx Body.nil

/-- Every successful decoding of an accepted region respects all four reservations. -/
theorem Region.resources (c : Region input start stop)
    (result : TargetDerivationProducer.Certificate gadgets budget fuel ctx input) :
    ReservationTraversal.Derivation (bases ctx.environment ctx.frame start) result.tree
      (bases ctx.environment ctx.frame stop) :=
  ResourceContract.sound (calls := fun _ _ _ _ ↦ False) (fun _ _ _ _ h ↦ h.elim)
    (c.body _ gadgets ctx) result.derivation

def empty (unchanged : sameResources start stop = true) : Region [] start stop :=
  ⟨fun _ _ ctx {_ _} tail ↦ by
    have equal := same_bases unchanged ctx.environment ctx.frame
    simpa only [List.nil_append, equal] using! tail⟩

def join (first : Region left start middle) (second : Region right middle finish) :
    Region (left ++ right) start finish :=
  ⟨fun calls gadgets ctx {_ _} tail ↦ by
    simpa only [List.append_assoc] using! first.append calls gadgets ctx
      (second.append calls gadgets ctx tail)⟩

def seams (first : sameResources start initial = true)
    (last : sameResources stop final = true) (inside : Region input initial final) :
    Region input start stop := by
  refine ⟨fun calls gadgets ctx {_ _} tail ↦ ?_⟩
  have result := inside.append calls gadgets ctx
    (by simpa only [same_bases last ctx.environment ctx.frame] using! tail)
  simpa only [same_bases first ctx.environment ctx.frame] using! result

variable {code : CodeBlock}

def measured (certificate : NativePlanMeasurements.Certificate code decls start stop protocol) :
    Region protocol.instructions start stop :=
  ⟨fun _ _ ctx {_ _} tail ↦ .protocol protocol
    (measurement_windows certificate ctx.environment ctx.frame ctx.logicalFamily) tail⟩

def prepared (s : Step) (species : FormalRV.QParamPPM.MagicSpecies) (band : Band)
    (actual : s.target.spine = NativeResourceComposition.preparationInstructions species band)
    (reserved : preparationCheck s (match species with | .cczState => 3 | _ => 1) = true) :
    Region s.target.spine s.before.resources s.after.resources := by
  refine ⟨fun calls gadgets ctx {rest finish} tail ↦ ?_⟩
  rw [actual]
  have window := preparation_windows _ reserved actual ctx.environment ctx.frame species
    ctx.logicalFamily
  cases species <;> exact Body.preparation _ band window tail

def rotated (spec : PpmRotSpec)
    (ordered : NativePlanAllocation.monotone start stop = true)
    (physical : NativePlanAllocation.interval start.physical stop.physical spec.ranc = true)
    (records : NativePlanAllocation.interval start.records stop.records spec.rbits = true) :
    Region [.stmt (.ppmRot spec)] start stop :=
  ⟨fun _ _ ctx {_ _} tail ↦ .primitive (.rotation spec)
    (rotation_windows spec ordered physical records ctx.environment ctx.frame ctx.logicalFamily)
    tail⟩

def framed (spec : PrimitiveSyntaxComparison.Data)
    (noResources : ∀ ctx, DynamicFileScope.collect [spec.action ctx] = {})
    (unchanged : sameResources start stop = true) :
    Region [.stmt spec.statement] start stop := by
  refine ⟨fun _ _ ctx {_ _} tail ↦ Body.primitive spec ?_ tail⟩
  rw [noResources, same_bases unchanged ctx.environment ctx.frame]
  exact ReservationTraversal.Windows.empty _

def guarded (band : Band) (depth : Nat) (inside : Region body.spine start stop) :
    Region [.guard [.bits .cRec band depth] body] start stop := by
  refine ⟨fun calls gadgets ctx {_ _} tail ↦ ?_⟩
  apply Body.guard (inside := inside.body calls gadgets ctx) (tail := tail)
  simp [TargetExecution.Context.selector]
  rfl

def optional (v : String) (lo hi : IdxExpr) (body : Prog)
    (single : LoopReservation.singleton true lo hi = true)
    (ordered : NativePlanAllocation.monotone start stop = true)
    (startFree : NativeResourceLoops.free v start = true)
    (stopFree : NativeResourceLoops.free v stop = true)
    (inside : Region body.spine start stop) :
    Region [.forRange v lo hi body] start stop := by
  refine ⟨fun calls gadgets ctx {_ _} tail ↦ ?_⟩
  apply ResourceContract.optional
    (LoopReservation.singleton_bound single _ _)
    (monotone_bases ordered ctx.environment ctx.frame)
    (tail := tail)
  intro i active
  let env := EnvironmentTransport.bind ctx.environment v (ctx.environment.eval lo + i)
  have child := inside.body calls gadgets { ctx with environment := env }
  simpa only [env, NativeResourceLoops.free_eval startFree,
    NativeResourceLoops.free_eval stopFree] using! child

/-- Check one actual loop body under its complete accumulated placement. -/
def ranged (v : String) (lo hi : IdxExpr) (body : Prog)
    (initial : sameResources childStart zero = true)
    (bounded : pitches v lo hi childStop pitch = true)
    (returned : sameResources stop (advance start pitch (.sub hi lo)) = true)
    (baseFree : NativeResourceLoops.free v start = true)
    (loFree : IndexScope.absent v lo = true)
    (inside : Region body.spine
      (plus (advance start pitch (.sub (.var v) lo)) childStart)
      (plus (advance start pitch (.sub (.var v) lo)) childStop)) :
    Region [.forRange v lo hi body] start stop := by
  refine ⟨fun calls gadgets ctx {_ _} tail ↦ ?_⟩
  have last : bases ctx.environment ctx.frame stop =
      NativeResourceLoops.cursor ctx.environment ctx.frame start pitch
        (ctx.environment.eval hi - ctx.environment.eval lo) := by
    rw [same_bases returned]
    simp [bases, advance, NativeResourceLoops.cursor, NativePlanLoopWindows.advance,
      Environment.eval, ArtifactSurface.foldIndex_correct, nexpr_eval, Nat.add_assoc]
  have first : NativeResourceLoops.cursor ctx.environment ctx.frame start pitch 0 =
      bases ctx.environment ctx.frame start := by
    simp [NativeResourceLoops.cursor, NativePlanLoopWindows.advance]
  rw [List.singleton_append, ← first]
  apply Body.range (NativeResourceLoops.cursor ctx.environment ctx.frame start pitch)
    (tail := by simpa only [last] using! tail)
  intro i active
  let env := EnvironmentTransport.bind ctx.environment v (ctx.environment.eval lo + i)
  have child := inside.body calls gadgets { ctx with environment := env }
  apply Body.reserve child
  · rw [plus_bases, same_bases initial]
    change Ordered _ (bases env (NativeResourceRelocation.frame env ctx.frame
      (NativeResourceLoops.placement start pitch v lo)) zero)
    rw [NativeResourceLoops.placement_eval baseFree loFree bounded]
    exact Ordered.refl _
  · rw [plus_bases]
    exact NativeResourceLoops.placement_room baseFree loFree bounded ctx.environment ctx.frame i
      active

#verify_clean plus_bases
#verify_clean Region.body
#verify_clean ranged

def assemble (input : List Prog) : Prog := input.foldr Prog.seq .skip

def placed (s : Step) (offset : Resources) (input : List Prog) : Step :=
  { s with target := assemble input
           before := { s.before with resources := plus offset s.before.resources }
           after := { s.after with resources := plus offset s.after.resources } }

def optionalCheck (v : String) (lo hi : IdxExpr) (body : Prog)
    (inside : Region body.spine start stop) :
    Option (Region [.forRange v lo hi body] start stop) :=
  if single : LoopReservation.singleton true lo hi = true then
    if ordered : NativePlanAllocation.monotone start stop = true then
      if startFree : NativeResourceLoops.free v start = true then
        if stopFree : NativeResourceLoops.free v stop = true then
          some (optional v lo hi body single ordered startFree stopFree inside)
        else none
      else none
    else none
  else none

/-- Leaf validation reads the emitted bands, including every enclosing loop offset. -/
noncomputable def leaf (code : CodeBlock) (decls : List (String × String × Nat))
    (s : Step) (input : List Prog) : Option (Region input s.before.resources s.after.resources) := by
  if actual : s.target.spine = input then
    match parsed : read s.target with
    | some protocol =>
      exact (NativePlanMeasurements.generate code decls s.before.resources s.after.resources
        protocol).map fun certificate ↦ by
          rw [← actual, read_sound s.target protocol parsed]
          exact measured certificate
    | none =>
      match shape : input with
      | [] =>
        if unchanged : sameResources s.before.resources s.after.resources = true then
          exact some (empty unchanged)
        else exact none
      | [.stmt (.alloc .logical band), .stmt delivery] =>
        match FlatBodyComparison.preparation band delivery with
        | none => exact none
        | some species =>
          rcases species with ⟨species, ⟨deliveryEq⟩⟩
          if reserved : preparationCheck s
              (match species with | .cczState => 3 | _ => 1) = true then
            have emitted : s.target.spine =
                NativeResourceComposition.preparationInstructions species band := by
              rw [actual, deliveryEq]
              cases species <;> rfl
            apply some
            rw [← actual]
            cases species <;> exact prepared s _ band emitted reserved
          else exact none
      | [.stmt (.ppmRot spec)] =>
        if ordered : NativePlanAllocation.monotone s.before.resources s.after.resources = true then
          if physical : NativePlanAllocation.interval s.before.resources.physical
              s.after.resources.physical spec.ranc = true then
            if records : NativePlanAllocation.interval s.before.resources.records
                s.after.resources.records spec.rbits = true then
              exact some (rotated spec ordered physical records)
            else exact none
          else exact none
        else exact none
      | [.stmt (.frame factors)] =>
        if unchanged : sameResources s.before.resources s.after.resources = true then
          exact some (framed (.frame factors) (fun _ ↦ rfl) unchanged)
        else exact none
      | [.stmt (.condFrame [.bits .cRec band depth] factors)] =>
        if unchanged : sameResources s.before.resources s.after.resources = true then
          exact some (framed (.conditional band depth factors) (fun _ ↦ rfl) unchanged)
        else exact none
      | _ => exact none
  else exact none

/-- Walk finite native regions once. No parameter sampling, expansion tree, child allocation
proof or caller-supplied resource inequality is an input. Unsupported nodes fail closed. -/
noncomputable def generate (code : CodeBlock) (decls : List (String × String × Nat))
    (p : Plan) (offset : Resources) (input : List Prog) :
    Option (Region input (plus offset p.step.before.resources)
      (plus offset p.step.after.resources)) := by
  cases p with
  | node s children =>
    let start := plus offset s.before.resources
    let stop := plus offset s.after.resources
    match source : s.source, kids : children with
    | .app _ _, [a, b] =>
      let left := input.take a.step.target.spine.length
      let right := input.drop a.step.target.spine.length
      if first : sameResources start (plus offset a.step.before.resources) = true then
        if middle : sameResources (plus offset a.step.after.resources)
            (plus offset b.step.before.resources) = true then
          if last : sameResources stop (plus offset b.step.after.resources) = true then
            exact do
              let x ← generate code decls a offset left
              let y ← generate code decls b offset right
              let y := seams (stop := plus offset b.step.after.resources)
                middle (by simp [sameResources, equalIndex]) y
              let joined := seams first last (join x y)
              return (by simpa only [left, right, List.take_append_drop] using! joined)
          else exact none
        else exact none
      else exact none
    | .forRange _ _ _ _, [child] | .forRangeH _ _ _ _, [child] =>
      match input, s.loopPitch with
      | [.forRange v lo hi body], some pitch =>
        if initial : sameResources child.step.before.resources zero = true then
          if bounded : pitches v lo hi child.step.after.resources pitch = true then
            if returned : sameResources stop (advance start pitch (.sub hi lo)) = true then
              if baseFree : NativeResourceLoops.free v start = true then
                if loFree : IndexScope.absent v lo = true then
                  exact (generate code decls child
                    (advance start pitch (.sub (.var v) lo)) body.spine).map fun inside ↦
                    ranged v lo hi body initial bounded returned baseFree loFree inside
                else exact none
              else exact none
            else exact none
          else exact none
        else exact none
      | _, _ => exact none
    | .ite _ _ _, [a, b] =>
      match input with
      | [.forRange v lo hi left, .forRange w low high right] =>
        if first : sameResources start (plus offset a.step.before.resources) = true then
          if middle : sameResources (plus offset a.step.after.resources)
              (plus offset b.step.before.resources) = true then
            if last : sameResources stop (plus offset b.step.after.resources) = true then
              exact do
                let x ← generate code decls a offset left.spine
                let y ← generate code decls b offset right.spine
                let x ← optionalCheck v lo hi left x
                let y ← optionalCheck w low high right y
                let y := seams (stop := plus offset b.step.after.resources)
                  middle (by simp [sameResources, equalIndex]) y
                return seams first last (join x y)
            else exact none
          else exact none
        else exact none
      | _ => exact none
    | .embed _ _, [child] | .ite _ _ _, [child] =>
      if first : sameResources start (plus offset child.step.before.resources) = true then
        if last : sameResources stop (plus offset child.step.after.resources) = true then
          exact (generate code decls child offset input).map (seams first last)
        else exact none
      else exact none
    | .cond _ _, [child] =>
      match input with
      | [.guard [.bits .cRec band depth] body] =>
        if first : sameResources start (plus offset child.step.before.resources) = true then
          if last : sameResources stop (plus offset child.step.after.resources) = true then
            exact (generate code decls child offset body.spine).map fun inside ↦
              guarded band depth (seams first last inside)
          else exact none
        else exact none
      | _ => exact none
    | _, [] =>
      match input with
      | [.guard [.bits .cRec band depth] body] =>
        exact (leaf code decls (placed s offset body.spine) body.spine).map
          (guarded band depth)
      | other => exact leaf code decls (placed s offset other) other
    | _, _ => exact none
termination_by structural p

/-- An automatically constructed region with the actual declared register capacities.
Original-source/protocol association is supplied separately by artifact admission. -/
structure FileRegion (source : SourceFile) (target : File) (code : CodeBlock) (root : Plan) :
    Type where
  selected : target.codes = [code]
  physical : IdxExpr
  classical : IdxExpr
  logical : IdxExpr
  blocks : IdxExpr
  width : IdxExpr
  physicalDeclared : target.progAnc = some physical
  classicalDeclared : target.progC = some classical
  blocksDeclared : target.progQ = some blocks
  families : ∃ dc dw df lc lf,
    target.progFormals = [.fam dc dw df, .fam lc logical lf]
  sourceWidth : source.progQubits.bind SourceIndex.lower = some width
  dataCapacity : ∀ env : Environment, env.eval width ≤ env.eval blocks * code.k
  initial : sameResources root.step.before.resources zero = true
  capacity : ∀ env, Ordered (bases env {} root.step.after.resources)
    ⟨env.eval physical, env.eval classical, env.eval classical, env.eval logical⟩
  region : Region target.body.spine (plus zero root.step.before.resources)
    (plus zero root.step.after.resources)

theorem FileRegion.resources (c : FileRegion source target code root) (env : Environment)
    (result : TargetDerivationProducer.Certificate target.gadgets budget fuel
      { environment := env } target.body.spine) :
    ReservationTraversal.Derivation {} result.tree
      ⟨env.eval c.physical, env.eval c.classical, env.eval c.classical, env.eval c.logical⟩ := by
  have derived := c.region.resources result
  simp only [plus_zero, same_bases c.initial] at derived
  apply ReservationTraversal.Derivation.reserve derived _ (c.capacity env)
  exact Ordered.refl _

/-- Packed data and every encoded ancilla block are charged their full physical size. -/
theorem FileRegion.physical_storage (c : FileRegion source target code root) (env : Environment)
    (result : TargetDerivationProducer.Certificate target.gadgets budget fuel
      { environment := env } target.body.spine) :
    let data := code.n * env.eval c.blocks
    let encoded := code.n * env.eval c.logical
    let bands := DynamicFileScope.collect (GuardedTargetExecution.atoms result.tree)
    ReservationTraversal.Window 0 (data + encoded + env.eval c.physical)
      ([(0, data)] ++ bands.logical.map (QecPhysicalCapacity.expandBand data code.n) ++
        bands.physical.map (QecPhysicalCapacity.expandBand (data + encoded) 1)) := by
  dsimp only
  have windows := (c.resources env result).windows
  have data : ReservationTraversal.Window 0 (code.n * env.eval c.blocks)
      [(0, code.n * env.eval c.blocks)] := by simp [ReservationTraversal.Window]
  have logical := QecPhysicalCapacity.expand_window windows.logical
    (code.n * env.eval c.blocks) code.n
  have physical := QecPhysicalCapacity.expand_window windows.physical
    (code.n * env.eval c.blocks + code.n * env.eval c.logical) 1
  simp only [Nat.mul_zero, Nat.add_zero] at logical
  simp only [Nat.mul_zero, Nat.add_zero, Nat.one_mul] at physical
  exact (data.append logical (Nat.zero_le _) (Nat.le_add_right _ _)).append physical
    (Nat.zero_le _) (Nat.le_add_right _ _)

/-- The file endpoint takes only original objects and derives the header inequalities. -/
noncomputable def file (source : SourceFile) (target : File) (code : CodeBlock) (root : Plan) :
    Option (FileRegion source target code root) := by
  match sq : source.progQubits.bind SourceIndex.lower,
      sc : source.progBits.bind SourceIndex.lower,
      tq : target.progQ, tc : target.progC, ta : target.progAnc,
      tf : target.progFormals with
  | some width, some bits, some blocks, some classical, some physical,
      [.fam dc dw df, .fam lc logical lf] =>
    if checked : NativePlanHeaders.rootCheck source target code root = true then
      if initial : sameResources root.step.before.resources zero = true then
       if selected : target.codes = [code] then
        exact (generate code target.mergedDecls root zero target.body.spine).map fun region ↦
          { selected := selected, physical := physical, classical := classical, logical := logical,
            blocks := blocks, width := width, physicalDeclared := ta,
            classicalDeclared := tc, blocksDeclared := tq,
            families := ⟨dc, dw, df, lc, lf, tf⟩, sourceWidth := sq,
            initial := initial, region := region,
            dataCapacity := fun env ↦
              (NativePlanHeaders.root_bound checked sq sc tq tc ta tf env).1,
            capacity := fun env ↦ by
              obtain ⟨_, logicalEq, physicalEq, _, syndromeLe, recordsLe⟩ :=
                NativePlanHeaders.root_bound checked sq sc tq tc ta tf env
              simpa only [bases, Nat.zero_add, ← logicalEq, ← physicalEq] using!
                (show Ordered
                  ⟨env.eval physical, env.eval root.step.after.resources.records,
                    env.eval root.step.after.resources.syndrome, env.eval logical⟩
                  ⟨env.eval physical, env.eval classical, env.eval classical,
                    env.eval logical⟩ from ⟨le_rfl, recordsLe, syndromeLe, le_rfl⟩) }
       else exact none
      else exact none
    else exact none
  | _, _, _, _, _, _ => exact none

#verify_clean leaf
#verify_clean Region.resources
#verify_clean optionalCheck
#verify_clean generate
#verify_clean file
#verify_clean FileRegion.resources
#verify_clean FileRegion.physical_storage
end FormalRV.Compile.NativeResourceRegions
