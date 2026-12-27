import FormalRV.Compile.NativePlan.Resource.NativeResourceRegions

/-!
# Finite native call graphs

This module builds finite native call graphs. A `Contract` for a region uses declared body references (`lift`,
`join`, `seams`, `guarded`, `optional`, `ranged`, `descending`), and `graph`, `call` and `generate` produce
the call obligations from native summaries and the actual enclosing loops. The file constructor must close
every reference (`ClosedGraph`, `close`) before the generic decoder induction supplies resource bounds
(`Certificate`, `certify`, `Certificate.resources`). Positive recursive ranks are propagated from checked loop
bounds (`Enabled`, `loop_enabled`), never supplied by callers. `FileCertificate` with `certifyFile`,
`FileCertificate.resources` and `FileCertificate.physical_storage` is the file endpoint.
-/

namespace FormalRV.Compile.NativeResourceGraph
open FormalRV.QParamQEC.Syntax TranslationValidation NativeLoweringPlan
open NativePlanReservations NativePlanWindows
open NativeResourceRegions (plus plus_bases plus_zero)
open ResourceContract (Body Calls)
open ReservationTraversal (Ordered)
open FormalRV.QEC.Parametric (IdxExpr)

def Enabled (names : List String) (ctx : TargetExecution.Context) : Prop :=
  ∀ name ∈ names, 0 < ctx.environment.eval (.var name)

def loopNames (candidates known : List String) (v : String) (hi : IdxExpr) : List String :=
  known.filter (· != v) ++
    candidates.filter (fun name ↦ name != v && QecRecursiveScope.zeroAtZero name hi)

theorem loop_enabled (enabled : Enabled known ctx)
    (active : i < ctx.environment.eval hi - ctx.environment.eval lo) :
    Enabled (loopNames candidates known v hi)
      { ctx with environment := (EnvironmentTransport.bind ctx.environment v
          (ctx.environment.eval lo + i)) } := by
  intro name member
  rcases List.mem_append.mp member with old | fresh
  · obtain ⟨member, different⟩ := List.mem_filter.mp old
    have different : name ≠ v := by simpa using! different
    simpa [EnvironmentTransport.bind, Environment.eval, nexpr_eval, List.lookup,
      beq_eq_false_iff_ne.mpr different] using! enabled name member
  · obtain ⟨_, checked⟩ := List.mem_filter.mp fresh
    obtain ⟨different, vanishes⟩ := Bool.and_eq_true_iff.mp checked
    have different : name ≠ v := by simpa using! different
    have positive : 0 < ctx.environment.eval (.var name) := by
      by_contra h
      have vanished := QecRecursiveScope.zeroAtZero_sound vanishes ctx.environment
        (by omega)
      omega
    simpa [EnvironmentTransport.bind, Environment.eval, nexpr_eval, List.lookup,
      beq_eq_false_iff_ne.mpr different] using! positive

structure Contract (calls : Calls) (gadgets : List Gadget) (df lf : String)
    (positive : List String) (input : List Prog) (start stop : Resources) : Type where
  append : ∀ (ctx : TargetExecution.Context), ctx.environment.dataFamily = df →
    ctx.logicalFamily = lf → Enabled positive ctx → ∀ {rest finish},
    Body calls gadgets ctx rest (bases ctx.environment ctx.frame stop) finish →
    Body calls gadgets ctx (input ++ rest) (bases ctx.environment ctx.frame start) finish

theorem Contract.body (c : Contract calls gadgets df lf positive input start stop)
    (ctx : TargetExecution.Context) (dataFamily : ctx.environment.dataFamily = df)
    (logicalFamily : ctx.logicalFamily = lf) (enabled : Enabled positive ctx) :
    Body calls gadgets ctx input (bases ctx.environment ctx.frame start)
      (bases ctx.environment ctx.frame stop) := by
  simpa only [List.append_nil] using! c.append ctx dataFamily logicalFamily enabled Body.nil

def lift (r : NativeResourceRegions.Region input start stop) :
    Contract calls gadgets df lf positive input start stop :=
  ⟨fun ctx _ _ _ {_ _} tail ↦ r.append calls gadgets ctx tail⟩

def join (a : Contract calls gadgets df lf positive left start middle)
    (b : Contract calls gadgets df lf positive right middle stop) :
    Contract calls gadgets df lf positive (left ++ right) start stop :=
  ⟨fun ctx hd hl enabled {_ _} tail ↦ by
    simpa only [List.append_assoc] using! a.append ctx hd hl enabled
      (b.append ctx hd hl enabled tail)⟩

def seams (first : sameResources start initial = true)
    (last : sameResources stop final = true)
    (inside : Contract calls gadgets df lf positive input initial final) :
    Contract calls gadgets df lf positive input start stop := by
  refine ⟨fun ctx hd hl enabled {_ _} tail ↦ ?_⟩
  have result := inside.append ctx hd hl enabled
    (by simpa only [same_bases last ctx.environment ctx.frame] using! tail)
  simpa only [same_bases first ctx.environment ctx.frame] using! result

def guarded (band : Band) (depth : Nat)
    (inside : Contract calls gadgets df lf positive body.spine start stop) :
    Contract calls gadgets df lf positive [.guard [.bits .cRec band depth] body] start stop := by
  refine ⟨fun ctx hd hl enabled {_ _} tail ↦ ?_⟩
  apply Body.guard (inside := inside.body ctx hd hl enabled) (tail := tail)
  simp [TargetExecution.Context.selector]
  rfl

def optional (v : String) (lo hi : IdxExpr) (body : Prog)
    (single : LoopReservation.singleton true lo hi = true)
    (ordered : NativePlanAllocation.monotone start stop = true)
    (startFree : NativeResourceLoops.free v start = true)
    (stopFree : NativeResourceLoops.free v stop = true)
    (inside : Contract calls gadgets df lf (loopNames candidates positive v hi)
      body.spine start stop) :
    Contract calls gadgets df lf positive [.forRange v lo hi body] start stop := by
  refine ⟨fun ctx hd hl enabled {_ _} tail ↦ ?_⟩
  apply ResourceContract.optional (LoopReservation.singleton_bound single _ _)
    (monotone_bases ordered ctx.environment ctx.frame) (tail := tail)
  intro i active
  let env := EnvironmentTransport.bind ctx.environment v (ctx.environment.eval lo + i)
  have child := inside.body { ctx with environment := env } hd hl
    (loop_enabled enabled active)
  simpa only [env, NativeResourceLoops.free_eval startFree,
    NativeResourceLoops.free_eval stopFree] using! child

def ranged (v : String) (lo hi : IdxExpr) (body : Prog)
    (initial : sameResources childStart zero = true)
    (bounded : pitches v lo hi childStop pitch = true)
    (returned : sameResources stop (advance start pitch (.sub hi lo)) = true)
    (baseFree : NativeResourceLoops.free v start = true)
    (loFree : IndexScope.absent v lo = true)
    (inside : Contract calls gadgets df lf (loopNames candidates positive v hi) body.spine
      (plus (advance start pitch (.sub (.var v) lo)) childStart)
      (plus (advance start pitch (.sub (.var v) lo)) childStop)) :
    Contract calls gadgets df lf positive [.forRange v lo hi body] start stop := by
  refine ⟨fun ctx hd hl enabled {_ _} tail ↦ ?_⟩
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
  have child := inside.body { ctx with environment := env } hd hl
    (loop_enabled enabled active)
  apply Body.reserve child
  · rw [plus_bases, same_bases initial]
    change Ordered _ (bases env (NativeResourceRelocation.frame env ctx.frame
      (NativeResourceLoops.placement start pitch v lo)) zero)
    rw [NativeResourceLoops.placement_eval baseFree loFree bounded]
    exact Ordered.refl _
  · rw [plus_bases]
    exact NativeResourceLoops.placement_room baseFree loFree bounded ctx.environment ctx.frame i
      active

theorem ordinal_eval (baseFree : NativeResourceLoops.free v start = true)
    (pitchFree : NativeResourceLoops.free v pitch = true)
    (env : Environment) (frame : ValidationTraversal.CallFrame) (i : Nat) :
    bases (EnvironmentTransport.bind env v i) frame (advance start pitch (.var v)) =
      NativeResourceLoops.cursor env frame start pitch i := by
  have hs := NativeResourceLoops.free_eval baseFree env i frame
  have hp := NativeResourceLoops.free_eval pitchFree env i {}
  have hv : (EnvironmentTransport.bind env v i).eval (.var v) = i := by
    simp [EnvironmentTransport.bind, Environment.eval, nexpr_eval]
  simp only [bases, ReservationTraversal.Bases.mk.injEq, Nat.zero_add] at hs hp
  simp only [bases, advance, NativeResourceLoops.cursor, NativePlanLoopWindows.advance,
    Environment.eval, ArtifactSurface.foldIndex_correct, nexpr_eval, Nat.zero_add]
  simp only [Environment.eval] at hs hp
  simp only [Environment.eval, nexpr_eval] at hv
  simp only [hv, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, ← Nat.add_assoc,
    hs.1, hs.2.1, hs.2.2.1, hs.2.2.2]

def descending (counter v : String) (hi low high : IdxExpr) (body : Prog)
    (initial : sameResources childStart zero = true)
    (bounded : pitches v (.lit 0) hi childStop pitch = true)
    (returned : sameResources stop (advance start pitch hi) = true)
    (baseFree : NativeResourceLoops.free counter start = true)
    (pitchFree : NativeResourceLoops.free counter pitch = true)
    (hiFree : IndexScope.absent counter hi = true)
    (slotFree : NativeResourceLoops.free v (advance start pitch (.var counter)) = true)
    (lower : equalIndex low (.sub (.sub hi (.lit 1)) (.var counter)) = true)
    (upper : equalIndex high (.add low (.lit 1)) = true)
    (inside : Contract calls gadgets df lf
      (loopNames candidates (loopNames candidates positive counter hi) v high) body.spine
      (plus (advance start pitch (.var counter)) childStart)
      (plus (advance start pitch (.var counter)) childStop)) :
    Contract calls gadgets df lf positive
      [.forRange counter (.lit 0) hi (.forRange v low high body)] start stop := by
  refine ⟨fun ctx hd hl enabled {_ _} tail ↦ ?_⟩
  let cursor := NativeResourceLoops.cursor ctx.environment ctx.frame start pitch
  have last : bases ctx.environment ctx.frame stop = cursor (ctx.environment.eval hi) := by
    rw [same_bases returned]
    simp [cursor, bases, advance, NativeResourceLoops.cursor, NativePlanLoopWindows.advance,
      Environment.eval, ArtifactSurface.foldIndex_correct, nexpr_eval, Nat.add_assoc]
  have first : cursor 0 = bases ctx.environment ctx.frame start := by
    simp [cursor, NativeResourceLoops.cursor, NativePlanLoopWindows.advance]
  rw [List.singleton_append, ← first]
  apply Body.range cursor (tail := by simpa only [Environment.eval, nexpr_eval,
    Nat.sub_zero, last] using! tail)
  intro i active
  have active : i < ctx.environment.eval hi := by simpa [Environment.eval, nexpr_eval] using! active
  let outer := EnvironmentTransport.bind ctx.environment counter i
  let value := outer.eval low
  let inner := EnvironmentTransport.bind outer v value
  have hiKept := LoopBinderContext.eval_free ctx.environment counter i hi hiFree
  have lowEq : value = ctx.environment.eval hi - 1 - i := by
    have same := equalIndex_eval lower
      (fun name ↦ (outer.vars.lookup name).getD 0) outer.arrays
    change value = outer.eval hi - 1 - outer.eval (.var counter) at same
    rw [hiKept] at same
    simpa [outer, EnvironmentTransport.bind, Environment.eval, nexpr_eval] using! same
  have highEq : outer.eval high = value + 1 := equalIndex_eval upper _ _
  have trips : outer.eval high - outer.eval low = 1 := by dsimp only [value] at highEq; omega
  have ordinal := ordinal_eval baseFree pitchFree ctx.environment ctx.frame i
  have slot : bases inner ctx.frame (advance start pitch (.var counter)) = cursor i := by
    rw [NativeResourceLoops.free_eval slotFree]
    exact ordinal
  have room : Ordered (bases inner {} childStop) (bases ctx.environment {} pitch) := by
    have room := NativePlanLoopWindows.pitch_room bounded outer value (by
      simp only [Environment.eval, nexpr_eval, Nat.sub_zero]
      change value < outer.eval hi
      rw [hiKept]
      omega)
    simp only [Environment.eval, nexpr_eval, Nat.zero_add] at room
    rw [show bases outer {} pitch = bases ctx.environment {} pitch from
      NativeResourceLoops.free_eval pitchFree ctx.environment i {}] at room
    exact room
  have ordered : Ordered (cursor i) (cursor (i + 1)) := by
    simp only [Ordered, cursor, NativeResourceLoops.cursor, NativePlanLoopWindows.advance,
      Nat.add_mul, Nat.one_mul]
    omega
  simp only [Environment.eval, nexpr_eval, Nat.zero_add, Prog.spine]
  change Body calls gadgets { ctx with environment := outer }
    [.forRange v low high body] (cursor i) (cursor (i + 1))
  apply ResourceContract.optional (by
    change outer.eval high - outer.eval low ≤ 1
    omega) ordered (tail := Body.nil)
  intro j hj
  change j < outer.eval high - outer.eval low at hj
  have jzero : j = 0 := by omega
  subst j
  have outerEnabled : Enabled (loopNames candidates positive counter hi)
      { ctx with environment := outer } := by
    simpa only [Environment.eval, nexpr_eval, Nat.zero_add] using!
      (loop_enabled (lo := .lit 0) enabled (by
        simpa [Environment.eval, nexpr_eval] using! active))
  have child := inside.body { ctx with environment := inner } hd hl
    (by simpa only [Nat.add_zero] using! loop_enabled outerEnabled hj)
  apply Body.reserve (by simpa only [Nat.add_zero] using! child)
  · rw [plus_bases, same_bases initial]
    have same : bases inner (NativeResourceRelocation.frame inner ctx.frame
        (offsets (advance start pitch (.var counter)))) zero = cursor i := by
      simpa [bases, NativeResourceRelocation.frame, offsets, zero, Environment.eval,
        nexpr_eval] using! slot
    rw [same]
    exact Ordered.refl _
  · simp only [cursor, NativeResourceLoops.cursor, NativePlanLoopWindows.advance,
      bases, ReservationTraversal.Bases.mk.injEq, Nat.zero_add] at slot
    simp only [Ordered, bases, Nat.zero_add] at room
    simp only [Ordered, bases, plus, Environment.eval, nexpr_eval,
      cursor, NativeResourceLoops.cursor, NativePlanLoopWindows.advance,
      Nat.add_mul, Nat.one_mul, Nat.zero_add]
    simp only [Environment.eval] at slot room
    omega

def graph (roots : List (Option String × Plan)) (target : File) (df lf : String) : Calls :=
  fun ctx gadget start stop ↦ ctx.environment.dataFamily = df ∧ ctx.logicalFamily = lf ∧
    gadget ∈ target.gadgets ∧ ∃ owner root,
      roots.find? (fun entry ↦ entry.1 == some gadget.gname) = some (owner, root) ∧
      start = bases ctx.environment ctx.frame root.step.before.resources ∧
      stop = bases ctx.environment ctx.frame root.step.after.resources

noncomputable def call (source : SourceFile) (target : File)
    (roots : List (Option String × Plan)) (owner : Option String) (df lf : String)
    (positive : List String) (s : Step) (emitted : String) (args : List IdxExpr) :
    Option (Contract (graph roots target df lf) target.gadgets df lf positive
      [.call emitted args] s.before.resources s.after.resources) := by
  match hs : s.source, hc : s.callee,
      families : target.progFormals with
  | .call name sourceArgs placement, some c, [.fam code dw actualDf, .fam code' lw actualLf] =>
    if familyEq : actualDf = df ∧ actualLf = lf then
      rcases familyEq with ⟨rfl, rfl⟩
      match sf : source.gadgets.find? (fun g ↦ g.name == name),
          tf : target.gadgets.find? (fun g ↦ g.gname == name) with
      | some sg, some tg =>
        let p := Plan.node { s with target := .call emitted args } []
        if named : c.name = name then
          if accepted : NativePlanCalls.localCheck source target roots owner p = true then
            if ranks : c.selfRank.toList.all (positive.contains ·) = true then
              let summary := NativePlanCalls.summaryRoot
                (NativePlanCalls.checked_summary accepted hs rfl hc sf tf families)
              have targetName : tg.gname = name := by simpa using! List.find?_some tf
              refine some ⟨fun ctx hd hl enabled {_ _} tail ↦ ?_⟩
              apply NativeResourceContract.call (p := p) accepted hs rfl hc sf tf families hd hl
                summary (tail := tail)
              · cases rank : c.selfRank with
                | none => rfl
                | some name =>
                    have member : name ∈ positive := by simpa [rank] using! ranks
                    have h := enabled name member
                    simpa using! (show ctx.environment.eval (.var name) ≠ 0 by omega)
              · refine ⟨hd, hl, List.mem_of_find?_eq_some tf,
                  summary.owner, summary.root, ?_, rfl, rfl⟩
                simpa only [targetName, named] using! summary.found
            else exact none
          else exact none
        else exact none
      | _, _ => exact none
    else exact none
  | _, _, _ => exact none

structure Config where
  source : SourceFile
  target : File
  roots : List (Option String × Plan)
  owner : Option String
  dataFamily : String
  logicalFamily : String
  code : CodeBlock
  candidates : List String

abbrev Config.Contract (cfg : Config) (positive : List String) (input : List Prog)
    (start stop : Resources) :=
  NativeResourceGraph.Contract
    (graph cfg.roots cfg.target cfg.dataFamily cfg.logicalFamily) cfg.target.gadgets
    cfg.dataFamily cfg.logicalFamily positive input start stop

def optionalCheck (v : String) (lo hi : IdxExpr) (body : Prog)
    (inside : Contract calls gadgets df lf (loopNames candidates positive v hi)
      body.spine start stop) :
    Option (Contract calls gadgets df lf positive [.forRange v lo hi body] start stop) :=
  if single : LoopReservation.singleton true lo hi = true then
    if ordered : NativePlanAllocation.monotone start stop = true then
      if startFree : NativeResourceLoops.free v start = true then
        if stopFree : NativeResourceLoops.free v stop = true then
          some (optional v lo hi body single ordered startFree stopFree inside)
        else none
      else none
    else none
  else none

/-- All call obligations are generated from native summaries and the actual enclosing loops. -/
noncomputable def generate (cfg : Config) (positive : List String) (p : Plan)
    (offset : Resources) (input : List Prog) :
    Option (cfg.Contract positive input (plus offset p.step.before.resources)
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
              let x ← generate cfg positive a offset left
              let y ← generate cfg positive b offset right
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
                  exact (generate cfg (loopNames cfg.candidates positive v hi) child
                    (advance start pitch (.sub (.var v) lo)) body.spine).map fun inside ↦
                    ranged v lo hi body initial bounded returned baseFree loFree inside
                else exact none
              else exact none
            else exact none
          else exact none
        else exact none
      | _, _ => exact none
    | .forRangeDown _ _ _, [child] =>
      match input, s.loopPitch with
      | [.forRange counter (.lit 0) hi (.forRange v low high body)], some pitch =>
        if checked : sameResources child.step.before.resources zero = true ∧
            pitches v (.lit 0) hi child.step.after.resources pitch = true ∧
            sameResources stop (advance start pitch hi) = true ∧
            NativeResourceLoops.free counter start = true ∧
            NativeResourceLoops.free counter pitch = true ∧
            IndexScope.absent counter hi = true ∧
            NativeResourceLoops.free v (advance start pitch (.var counter)) = true ∧
            equalIndex low (.sub (.sub hi (.lit 1)) (.var counter)) = true ∧
            equalIndex high (.add low (.lit 1)) = true then
          rcases checked with ⟨initial, bounded, returned, baseFree, pitchFree, hiFree,
            slotFree, lower, upper⟩
          exact (generate cfg
            (loopNames cfg.candidates (loopNames cfg.candidates positive counter hi) v high)
            child (advance start pitch (.var counter)) body.spine).map fun inside ↦
              descending counter v hi low high body initial bounded returned baseFree pitchFree
                hiFree slotFree lower upper inside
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
                let x ← generate cfg (loopNames cfg.candidates positive v hi) a offset left.spine
                let y ← generate cfg (loopNames cfg.candidates positive w high) b offset right.spine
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
          exact (generate cfg positive child offset input).map (seams first last)
        else exact none
      else exact none
    | .cond _ _, [child] =>
      match input with
      | [.guard [.bits .cRec band depth] body] =>
        if first : sameResources start (plus offset child.step.before.resources) = true then
          if last : sameResources stop (plus offset child.step.after.resources) = true then
            exact (generate cfg positive child offset body.spine).map fun inside ↦
              guarded band depth (seams first last inside)
          else exact none
        else exact none
      | _ => exact none
    | _, [] =>
      match input with
      | [.call name args] =>
        exact call cfg.source cfg.target cfg.roots cfg.owner cfg.dataFamily cfg.logicalFamily
          positive (NativeResourceRegions.placed s offset input) name args
      | [.guard [.bits .cRec band depth] body] =>
        exact (NativeResourceRegions.leaf cfg.code cfg.target.mergedDecls
          (NativeResourceRegions.placed s offset body.spine) body.spine).map fun inside ↦
            guarded band depth (lift inside)
      | other =>
        exact (NativeResourceRegions.leaf cfg.code cfg.target.mergedDecls
          (NativeResourceRegions.placed s offset other) other).map lift
    | _, _ => exact none
termination_by structural p

structure GadgetContract (cfg : Config) (gadget : Gadget) : Type where
  owner : Option String
  root : Plan
  found : cfg.roots.find? (fun entry ↦ entry.1 == some gadget.gname) = some (owner, root)
  body : cfg.Contract [] gadget.gbody.spine (plus zero root.step.before.resources)
    (plus zero root.step.after.resources)

noncomputable def gadget (cfg : Config) (g : Gadget) : Option (GadgetContract cfg g) := by
  match found : cfg.roots.find? (fun entry ↦ entry.1 == some g.gname) with
  | none => exact none
  | some (owner, root) =>
    exact (generate { cfg with owner := owner } [] root zero g.gbody.spine).map fun body ↦
      ⟨owner, root, found, body⟩

noncomputable def bodies (cfg : Config) (gs : List Gadget) :
    Option (∀ g ∈ gs, GadgetContract cfg g) := by
  cases gs with
  | nil => exact some (fun _ member ↦ False.elim (List.not_mem_nil member))
  | cons g rest =>
    exact do
      let head ← gadget cfg g
      let tail ← bodies cfg rest
      return fun other member ↦ by
        if same : other = g then
          exact same ▸ head
        else exact tail other ((List.mem_cons.mp member).resolve_left same)

structure ClosedGraph (cfg : Config) : Type where
  bodies : ∀ g ∈ cfg.target.gadgets, GadgetContract cfg g

theorem ClosedGraph.closed (c : ClosedGraph cfg) :
    ResourceContract.Closed (graph cfg.roots cfg.target cfg.dataFamily cfg.logicalFamily)
      cfg.target.gadgets := by
  intro ctx g start stop reference
  obtain ⟨hd, hl, member, owner, root, found, rfl, rfl⟩ := reference
  let body := c.bodies g member
  have rootEq : body.root = root :=
    congrArg Prod.snd (Option.some.inj (body.found.symm.trans found))
  simpa only [plus_zero, rootEq] using! body.body.body ctx hd hl (by simp [Enabled])

noncomputable def close (cfg : Config) : Option (ClosedGraph cfg) :=
  (bodies cfg cfg.target.gadgets).map ClosedGraph.mk

structure Certificate (cfg : Config) : Type where
  closedGraph : ClosedGraph cfg
  root : Plan
  found : cfg.roots.find? (fun entry ↦ entry.1 == none) = some (none, root)
  program : cfg.Contract [] cfg.target.body.spine (plus zero root.step.before.resources)
    (plus zero root.step.after.resources)

noncomputable def certify (cfg : Config) : Option (Certificate cfg) := do
  let closed ← close cfg
  match found : cfg.roots.find? (fun entry ↦ entry.1 == none) with
  | some (none, root) =>
    let program ← generate { cfg with owner := none } [] root zero cfg.target.body.spine
    return ⟨closed, root, found, program⟩
  | _ => none

theorem Certificate.resources (c : Certificate cfg) (ctx : TargetExecution.Context)
    (dataFamily : ctx.environment.dataFamily = cfg.dataFamily)
    (logicalFamily : ctx.logicalFamily = cfg.logicalFamily)
    (result : TargetDerivationProducer.Certificate cfg.target.gadgets budget fuel ctx
      cfg.target.body.spine) :
    ReservationTraversal.Derivation (bases ctx.environment ctx.frame c.root.step.before.resources)
      result.tree (bases ctx.environment ctx.frame c.root.step.after.resources) := by
  have contract := c.program.body ctx dataFamily logicalFamily (by simp [Enabled])
  simpa only [plus_zero] using!
    ResourceContract.sound c.closedGraph.closed contract result.derivation

structure FileCertificate (cfg : Config) : Type where
  certificate : Certificate cfg
  selected : cfg.target.codes = [cfg.code]
  physical : IdxExpr
  classical : IdxExpr
  logical : IdxExpr
  blocks : IdxExpr
  width : IdxExpr
  physicalDeclared : cfg.target.progAnc = some physical
  classicalDeclared : cfg.target.progC = some classical
  blocksDeclared : cfg.target.progQ = some blocks
  families : ∃ dc dw lc,
    cfg.target.progFormals = [.fam dc dw cfg.dataFamily, .fam lc logical cfg.logicalFamily]
  sourceWidth : cfg.source.progQubits.bind SourceIndex.lower = some width
  dataCapacity : ∀ env : Environment, env.eval width ≤ env.eval blocks * cfg.code.k
  initial : sameResources certificate.root.step.before.resources zero = true
  capacity : ∀ env, Ordered (bases env {} certificate.root.step.after.resources)
    ⟨env.eval physical, env.eval classical, env.eval classical, env.eval logical⟩

noncomputable def certifyFile (cfg : Config) : Option (FileCertificate cfg) := by
  exact do
    let c ← certify cfg
    match sq : cfg.source.progQubits.bind SourceIndex.lower,
        sc : cfg.source.progBits.bind SourceIndex.lower,
        tq : cfg.target.progQ, tc : cfg.target.progC, ta : cfg.target.progAnc,
        tf : cfg.target.progFormals with
    | some width, some bits, some blocks, some classical, some physical,
        [.fam dc dw df, .fam lc logical lf] =>
      if names : df = cfg.dataFamily ∧ lf = cfg.logicalFamily then
        if checked : NativePlanHeaders.rootCheck cfg.source cfg.target cfg.code c.root = true then
          if initial : sameResources c.root.step.before.resources zero = true then
            if selected : cfg.target.codes = [cfg.code] then
              return {
                certificate := c, selected := selected, physical := physical,
                classical := classical, logical := logical, blocks := blocks, width := width,
                physicalDeclared := ta, classicalDeclared := tc, blocksDeclared := tq,
                families := ⟨dc, dw, lc, by simpa only [names.1, names.2] using! tf⟩,
                sourceWidth := sq, initial := initial,
                dataCapacity := fun env ↦
                  (NativePlanHeaders.root_bound checked sq sc tq tc ta tf env).1,
                capacity := fun env ↦ by
                  obtain ⟨_, logicalEq, physicalEq, _, syndromeLe, recordsLe⟩ :=
                    NativePlanHeaders.root_bound checked sq sc tq tc ta tf env
                  simpa only [bases, Nat.zero_add, ← logicalEq, ← physicalEq] using!
                    (show Ordered
                      ⟨env.eval physical, env.eval c.root.step.after.resources.records,
                        env.eval c.root.step.after.resources.syndrome, env.eval logical⟩
                      ⟨env.eval physical, env.eval classical, env.eval classical,
                        env.eval logical⟩ from ⟨le_rfl, recordsLe, syndromeLe, le_rfl⟩) }
            else none
          else none
        else none
      else none
    | _, _, _, _, _, _ => none

theorem FileCertificate.resources (c : FileCertificate cfg) (env : Environment)
    (family : env.dataFamily = cfg.dataFamily)
    (result : TargetDerivationProducer.Certificate cfg.target.gadgets budget fuel
      { environment := env, logicalFamily := cfg.logicalFamily } cfg.target.body.spine) :
    ReservationTraversal.Derivation {} result.tree
      ⟨env.eval c.physical, env.eval c.classical, env.eval c.classical, env.eval c.logical⟩ := by
  have derived := c.certificate.resources _ family rfl result
  rw [same_bases c.initial] at derived
  exact .reserve derived (Ordered.refl _) (c.capacity env)

theorem FileCertificate.physical_storage (c : FileCertificate cfg) (env : Environment)
    (family : env.dataFamily = cfg.dataFamily)
    (result : TargetDerivationProducer.Certificate cfg.target.gadgets budget fuel
      { environment := env, logicalFamily := cfg.logicalFamily } cfg.target.body.spine) :
    let data := cfg.code.n * env.eval c.blocks
    let encoded := cfg.code.n * env.eval c.logical
    let bands := DynamicFileScope.collect (GuardedTargetExecution.atoms result.tree)
    ReservationTraversal.Window 0 (data + encoded + env.eval c.physical)
      ([(0, data)] ++ bands.logical.map (QecPhysicalCapacity.expandBand data cfg.code.n) ++
        bands.physical.map (QecPhysicalCapacity.expandBand (data + encoded) 1)) := by
  dsimp only
  have windows := (c.resources env family result).windows
  have data : ReservationTraversal.Window 0 (cfg.code.n * env.eval c.blocks)
      [(0, cfg.code.n * env.eval c.blocks)] := by simp [ReservationTraversal.Window]
  have logical := QecPhysicalCapacity.expand_window windows.logical
    (cfg.code.n * env.eval c.blocks) cfg.code.n
  have physical := QecPhysicalCapacity.expand_window windows.physical
    (cfg.code.n * env.eval c.blocks + cfg.code.n * env.eval c.logical) 1
  simp only [Nat.mul_zero, Nat.add_zero] at logical
  simp only [Nat.mul_zero, Nat.add_zero, Nat.one_mul] at physical
  exact (data.append logical (Nat.zero_le _) (Nat.le_add_right _ _)).append physical
    (Nat.zero_le _) (Nat.le_add_right _ _)

#verify_clean certifyFile
#verify_clean FileCertificate.resources
#verify_clean FileCertificate.physical_storage
#verify_clean ClosedGraph.closed
#verify_clean close
#verify_clean certify
#verify_clean Certificate.resources

#verify_clean loop_enabled
#verify_clean Contract.body
#verify_clean ranged
#verify_clean ordinal_eval
#verify_clean descending
#verify_clean call
#verify_clean generate
end FormalRV.Compile.NativeResourceGraph
