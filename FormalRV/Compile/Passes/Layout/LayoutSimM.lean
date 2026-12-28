import FormalRV.Compile.Passes.Layout.LayoutSim
import FormalRV.Compile.Passes.Layout.LayoutRulesM

/-!
# L5 over a family table: agreement, the encoding, the branch relation

Every declaration of `LayoutSim` whose statement mentions neither the rules, the agreement, the
encoding nor a data wire is used from there unchanged (`Holds`, `Fresh`, `PHolds`, `PortsOK`,
`SimR`, `SimKR`, …).  The rest is here, over `LayoutM.Lays`:

* `Agrees fams`: no data family is the logical-ancilla family;
* `groundWord N dc lw k`: a data factor of family `F` is wire `LO_F + b·k_F + l`, the map of
  `Select.vWordL`; `k` is the logical-ancilla family's logicals per block;
* `Encoding M N dc lw k`: the representative of every target with words intertwines them;
* `portTarget_words`, the structural facts about derivations, `Rel`, `Sim`, `SimK`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open Matrix Classical
open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Core.Symbolic (ScalarEnv)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand VContext
  vWordL vWordsL PLayout PFam rvDatabase)
open FormalRV.Compile.Passes.QecSemantics
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.EncodingIsometry (encodeDensity)
open FormalRV.Compile.Passes.WireView (Wiring prepW bits)
open FormalRV.Compile.PreparationExecution (arity ket)
open FormalRV.Compile.Passes.Layout
open scoped Kronecker

/-! ## §1. Environments -/

/-- The QEC environment agrees with the VQEC context: same tables, no data family is the
logical-ancilla family, and every name that is not reserved has the same value. -/
structure Agrees (fams : List String) (vctx : VContext) (env : Env) : Prop where
  arrays : env.arrays = vctx.aenv
  family : ∀ F ∈ fams, F ≠ env.logicalFamily
  lfam : env.logicalFamily = "LogicalAncilla"
  scalars : ∀ x, reserved x = false →
    ScalarEnv.get (env.vars ++ env.globals) x = ScalarEnv.get vctx.scope x

variable {fams : List String}

theorem Agrees.eval {vctx : VContext} {env : Env} (h : Agrees fams vctx env) {e : IdxExpr}
    (he : srcFree e = true) : env.eval e = vctx.eval e := by
  simp only [Env.eval, VContext.eval, h.arrays]
  refine Select.eval_congr_on _ e _ _ (fun x hx ↦ h.scalars x ?_)
  have := List.all_eq_true.mp he x hx
  simpa using this

/-- Binding a reserved name keeps the agreement. -/
theorem agrees_bind_reserved {vctx : VContext} {env : Env} (h : Agrees fams vctx env) {x : String}
    (hx : reserved x = true) (n : Nat) : Agrees fams vctx (env.bind x n) := by
  refine ⟨h.arrays, h.family, h.lfam, fun y hy ↦ ?_⟩
  have hne : x ≠ y := by rintro rfl; simp [hx] at hy
  rw [Env.bind_scope, Core.Symbolic.ScalarEnv.get_cons, ite_eq_right hne]
  exact h.scalars y hy

/-- Binding a source name to the same value on both sides keeps the agreement. -/
theorem agrees_bind_source {vctx : VContext} {env : Env} (h : Agrees fams vctx env) {v : String}
    (hvd : v ≠ rvDatabase) (n : Nat) :
    Agrees fams { vctx with env := (v, n) :: vctx.env } (env.bind v n) := by
  refine ⟨h.arrays, h.family, h.lfam, fun y hy ↦ ?_⟩
  have hs := h.scalars y hy
  simp only [VContext.scope] at hs ⊢
  rw [Env.bind_scope]
  simp only [Core.Symbolic.ScalarEnv.get_cons] at hs ⊢
  by_cases h1 : v = y
  · subst h1
    have h2 : rvDatabase ≠ v := fun h ↦ hvd h.symm
    simp [h2]
  · simp only [ite_eq_right h1, hs]

/-! ## §2. Logical wires of a target, and the encoding -/

/-- The logical wire of a ground factor.  A logical-ancilla block's wires lie past the data
capacity, `k` per block.  A data factor of family `F` is wire `LO_F + b·k_F + l`, refused outside
`[LO_F, HI_F)`: the map of `Select.vWordL`. -/
def groundWord (N : PLayout) (dc lw k : Nat) (f : GroundFactor) : Option Word :=
  if f.1 = "LogicalAncilla" then
    if ancWire dc k f.2.1 f.2.2.1 < lw then some (f.2.2.2, ancWire dc k f.2.1 f.2.2.1) else none
  else
    match N.lookup f.1 with
    | none => none
    | some nf =>
        if nf.lo + f.2.1 * nf.k + f.2.2.1 < nf.hi ∧ nf.lo + f.2.1 * nf.k + f.2.2.1 < lw ∧
            nf.lo + f.2.1 * nf.k + f.2.2.1 < dc then
          some (f.2.2.2, nf.lo + f.2.1 * nf.k + f.2.2.1)
        else none

def groundWords (N : PLayout) (dc lw k : Nat) (t : List GroundFactor) : Option (List Word) :=
  t.mapM (groundWord N dc lw k)

variable {width : Nat}

/-- An encoding of the logical register into the blocks of several codes.  For every target
whose factors name wires of the layout, the representative intertwines the logical product, and
the stabilizers of the addressed blocks fix the image. -/
structure Encoding (M : Model (Fin (2 ^ width))) (N : PLayout) (dc lw k : Nat) where
  V : Matrix (Fin (2 ^ width)) (Fin (2 ^ lw)) ℂ
  isometry : V.conjTranspose * V = 1
  logical : ∀ (t : List GroundFactor) (words : List Word) (P : Matrix (Fin (2 ^ width))
      (Fin (2 ^ width)) ℂ), groundWords N dc lw k t = some words → M.logical t = some P →
      P * V = V * product lw words ∧ ∀ S ∈ (parentBlocks t).flatMap M.checks, S * V = V
  /-- A delivery on logical-ancilla blocks `[b, b + arity)` is on encoded blocks, and prepares
  the resource state on their first logical wires. -/
  deliver : ∀ (sp : FormalRV.QParamPPM.MagicSpecies) (b : Nat) (ch : Matrix (Fin (2 ^ width))
      (Fin (2 ^ width)) ℂ → Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ),
    M.deliver (deliveryOf sp) ("LogicalAncilla", b, b + arity sp) = some ch →
      ∃ hb : ∀ t : Fin (arity sp), ancWire dc k (b + t) 0 < lw,
        (∀ x y, ch (x + y) = ch x + ch y) ∧ ∀ R, ch (encodeDensity V R) =
          encodeDensity V (prepW lw (fun t ↦ ⟨ancWire dc k (b + t) 0, hb t⟩)
            (fun p ↦ ket sp (bits.symm p)) R)
  /-- A `|+⟩` on logical-ancilla block `b` is on the encoded block, and prepares `|+⟩` on its
  first logical wire (the fusions' ancilla, docs §8.11). -/
  deliverPlus : ∀ (b : Nat) (ch : Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ →
      Matrix (Fin (2 ^ width)) (Fin (2 ^ width)) ℂ),
    M.deliver (.state .plus) ("LogicalAncilla", b, b + 1) = some ch →
      ∃ hb : ancWire dc k b 0 < lw,
        (∀ x y, ch (x + y) = ch x + ch y) ∧ ∀ R, ch (encodeDensity V R) =
          encodeDensity V (prepW lw (fun _ : Fin 1 ↦ ⟨ancWire dc k b 0, hb⟩) WireView.plusKet R)

/-- A reserved-free data target grounds alike in agreeing environments. -/
theorem Agrees.target {vctx : VContext} {env : Env} (h : Agrees fams vctx env) {target : LTarget}
    (hfree : targetFree target = true) (hfam : ∀ f ∈ target, f.lfam ∈ fams) :
    env.target target = vtarget vctx target := by
  simp only [Env.target, vtarget]
  apply List.map_congr_left
  intro f hf
  have hff := List.all_eq_true.mp hfree f hf
  simp only [Bool.and_eq_true] at hff
  have hne : ¬ f.lfam = env.logicalFamily := h.family _ (hfam f hf)
  simp only [Env.ground, vground, ite_eq_right hne, Nat.zero_add, h.eval hff.1, h.eval hff.2]

/-! ## §3b. Port bindings -/

variable {lw : Nat}

/-- **A request's words, both sides.**  The source words of a request resolved against the port
bindings, and the extended words of its target, are related by the wiring. -/
theorem portTarget_words {N : PLayout} {dc k : Nat} {vctx : VContext} {env : Env}
    (hA : Agrees fams vctx env) {Γ : LState} {ω : Wiring lw lw} (hP : PortsOK dc k env Γ ω) :
    ∀ (ops : List Operand) (target : LTarget) (words : List Word),
      portTargetM fams Γ.ports ops = some target → opsFree ops = true →
      vWordsL N dc lw vctx ops = some words →
      ∃ words2, groundWords N dc lw k (env.target target) = some words2 ∧
        ω.WordsRel words2 words
  | [], target, words, ht, _, hw => by
      cases ht
      obtain rfl : ([] : List Word) = words := by simpa [vWordsL] using hw
      exact ⟨[], rfl, .nil⟩
  | .data f :: ops, target, words, ht, hfree, hw => by
      simp only [portTargetM] at ht
      split at ht
      · rename_i hff
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp ht
        simp only [opsFree, Bool.and_eq_true] at hfree
        obtain ⟨⟨hp, hl⟩, hops⟩ := hfree
        simp only [vWordsL, List.mapM_cons] at hw
        cases hw1 : vWordL N dc lw vctx (.data f) with
        | none => simp [hw1] at hw
        | some u =>
          cases hw2 : (ops.mapM (vWordL N dc lw vctx)) with
          | none => simp [hw1, hw2] at hw
          | some us =>
            obtain rfl : u :: us = words := by simpa [hw1, hw2] using hw
            obtain ⟨ws2, hws2, hrel⟩ := portTarget_words hA hP ops rest us hrest hops hw2
            have hne : f.lfam ≠ "LogicalAncilla" := hP.lfam ▸ hA.family _ hff
            simp only [vWordL] at hw1
            cases hN : N.lookup f.lfam with
            | none => simp [hN] at hw1
            | some nf =>
              simp only [hN] at hw1
              split at hw1
              · rename_i hbound
                simp only [Option.some.injEq] at hw1
                subst hw1
                have hg : env.ground f =
                    (f.lfam, vctx.eval f.patch, vctx.eval f.logical, f.lkind) := by
                  simp only [Env.ground, ite_eq_right (hA.family _ hff), Nat.zero_add, hA.eval hp,
                    hA.eval hl]
                refine ⟨(f.lkind, nf.lo + vctx.eval f.patch * nf.k + vctx.eval f.logical) :: ws2,
                  ?_, .cons ⟨rfl, hbound.2.1, hbound.2.1, hP.data _ hbound.2.1 hbound.2.2⟩ hrel⟩
                simp only [Env.target, List.map_cons, groundWords, List.mapM_cons, hg]
                simp only [Env.target, groundWords] at hws2
                rw [hws2]
                simp [groundWord, hne, hN, hbound]
              · cases hw1
      · cases ht
  | .port e kind :: ops, target, words, ht, hfree, hw => by
      simp only [portTargetM] at ht
      split at ht
      · rename_i patch hpl
        obtain ⟨rest, hrest, rfl⟩ := Option.map_eq_some_iff.mp ht
        simp only [opsFree, Bool.and_eq_true] at hfree
        obtain ⟨he, hops⟩ := hfree
        simp only [vWordsL, List.mapM_cons] at hw
        cases hw1 : vWordL N dc lw vctx (.port e kind) with
        | none => simp [hw1] at hw
        | some u =>
          cases hw2 : (ops.mapM (vWordL N dc lw vctx)) with
          | none => simp [hw1, hw2] at hw
          | some us =>
            obtain rfl : u :: us = words := by simpa [hw1, hw2] using hw
            obtain ⟨ws2, hws2, hrel⟩ := portTarget_words hA hP ops rest us hrest hops hw2
            obtain ⟨hanc, hsw, hsrc⟩ := plookup_holds env dc k ω e Γ.ports _ patch hpl
              (fun h ↦ h) hP.holds
            simp only [vWordL] at hw1
            split at hw1
            · simp only [Option.some.injEq] at hw1
              subst hw1
              have hev : env.eval e = vctx.eval e := hA.eval he
              have hg : env.ground ⟨"LogicalAncilla", patch, .lit 0, kind, 0⟩ =
                  ("LogicalAncilla", env.frame.logical + env.eval patch, 0, kind) := by
                simp [Env.ground, hP.lfam]
              have hsw' : dc + vctx.eval e < lw := hev ▸ hsw
              have hsrc' : ω.src ⟨ancWire dc k (env.frame.logical + env.eval patch) 0, hanc⟩ =
                  some ⟨dc + vctx.eval e, hsw'⟩ := by
                rw [hsrc]; exact congrArg some (Fin.ext (by simp [hev]))
              refine ⟨(kind, ancWire dc k (env.frame.logical + env.eval patch) 0) :: ws2, ?_,
                .cons ⟨rfl, hanc, hsw', hsrc'⟩ hrel⟩
              simp only [Env.target, List.map_cons, groundWords, List.mapM_cons, hg]
              simp only [Env.target, groundWords] at hws2
              rw [hws2]
              simp [groundWord, hanc]
            · cases hw1
      · cases ht

/-! ## §4. Structural facts about derivations -/

variable {π : Protocol} {ck : String → Nat} {πm : ProtocolM} {sums : String → Option GSum}
    {C : IdxExpr} {F : List Fact}

theorem lays_recs {Γ Γ' : LState} {v : VProg} {q : Prog} (h : Lays fams πm ck sums C F Γ v q Γ') :
    ∃ pre, Γ'.recs = pre ++ Γ.recs ∧ CoveredBy pre (written sums v) := by
  induction h with
  | skip => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | seq _ _ iha ihb =>
      obtain ⟨p1, h1, s1⟩ := iha
      obtain ⟨p2, h2, s2⟩ := ihb
      refine ⟨p2 ++ p1, by rw [h2, h1, List.append_assoc], ?_⟩
      exact (s2.mono (fun w hw ↦ by simp [written, writtenBy, hw])).append
        (s1.mono (fun w hw ↦ by simp [written, writtenBy, hw]))
  | measure | measureStore | readout | readoutStore =>
      refine ⟨[.bound _ _], rfl, fun e he r i hc ↦ ?_⟩
      simp only [List.mem_singleton] at he
      subst he
      exact ⟨_, by simp [written, writtenBy, Entry.slot], hc⟩
  | fused => exact ⟨_, rfl, coveredBy_barriers _⟩
  | fusedH => exact ⟨_, rfl, coveredBy_barriers _⟩
  | hadamard => exact ⟨_, rfl, coveredBy_barriers _⟩
  | fusedPair => exact ⟨_, rfl, coveredBy_barriers _⟩
  | ccz => exact ⟨_, rfl, coveredBy_barriers _⟩
  | toffoli => exact ⟨_, rfl, coveredBy_barriers _⟩
  | frame => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | condFrame => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | condFrameSrc => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | @guard _ Γ Γ₁ s b q band _ _ _ _ => exact ⟨_, rfl, coveredBy_barriers (written sums b)⟩
  | @guardSrc _ Γ Γ₁ s b q _ _ _ _ => exact ⟨_, rfl, coveredBy_barriers (written sums b)⟩
  | @ite _ Γ Γ₁ Γ₂ p a b qa qb _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨_, rfl, coveredBy_barriers (written sums a ++ written sums b)⟩
  | iteTrue _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, s1.mono (fun w hw ↦ by simp [written, writtenBy, hw])⟩
  | iteFalse _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, s1.mono (fun w hw ↦ by simp [written, writtenBy, hw])⟩
  | @forRange _ Γ Γb v lo hi b qb W ex _ _ _ _ _ _ _ _ _ _ hex _ _ last _ ih =>
      obtain ⟨pre, hpre, hcov⟩ := ih
      exact ⟨ex.map (·.entry lo hi) ++ (lastIf last v (.sub hi (.lit 1))
          (Γ.tripX sums b (.sub (.var v) lo) W (ex.map (·.entry lo (.var v)))) Γb ++
          (written sums b).map .barrier),
        by simp only [LState.afterLoopX, LState.afterLoop, List.append_assoc],
        (coveredBy_exports lo hi hex).append ((coveredBy_lastIf hpre hcov).append
          (coveredBy_barriers (written sums b)))⟩
  | @forDown _ Γ Γb v kv hi b qb W _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ last _ ih =>
      obtain ⟨pre, hpre, hcov⟩ := ih
      exact ⟨(lastIf last v (.lit 0) (Γ.trip sums b (.var kv) W) Γb).map
          (Entry.last kv (.sub hi (.lit 1))) ++ (written sums b).map .barrier,
        by simp only [LState.afterLoopX, LState.afterLoop, List.append_assoc],
        (coveredBy_last _ _ (coveredBy_lastIf hpre hcov)).append
          (coveredBy_barriers (written sums b))⟩
  | @call _ Γ g args δ sg hfind _ _ _ _ =>
      refine ⟨sg.finish.recs.map (Entry.inst (callSubst sg.params args δ) Γ.cur.records),
        by simp only [LState.afterCall], ?_⟩
      intro e he r i hc
      show Covered (callSlots sums g args δ) r i
      simp only [callSlots, hfind]
      split
      · exact covered_callWrites r i
      · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
        exact ⟨_, List.mem_map_of_mem he₀, covers_coverSite hc⟩
  | prepare => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | rotate => exact ⟨[], rfl, by simp [CoveredBy]⟩
  | selfCall hfind hrec =>
      refine ⟨callWrites.map Entry.barrier, rfl, ?_⟩
      intro e _ r i _
      show Covered (callSlots sums _ _ _) r i
      simp only [callSlots, hfind, hrec, Option.isSome_some, ↓reduceIte]
      exact covered_callWrites r i
  | @fanArm _ _ v lo hi g c t a₀ a₁ a₂ s₀ s₁ s₂ s₃ s₄ s₅ =>
      have hw : written sums (fanV v lo hi g c t a₀ a₁ a₂ s₀ s₁ s₂ s₃ s₄ s₅) =
          [s₀, s₁, s₂, s₃, s₄, s₅] := by simp [written, writtenBy, fanV]
      exact ⟨_, rfl, hw ▸ coveredBy_barriers _⟩
  | fan _ _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, s1.mono (fun w hw ↦ by simpa [written, writtenBy] using hw)⟩
  | conv _ _ ih => exact ih

/-! ### Appending inert bindings -/

theorem Lays.out_eq {F : List Fact} {Γ Γ₁ Γ₂ : LState} {v : VProg} {q : Prog}
    (h : Lays fams πm ck sums C F Γ v q Γ₁) (e : Γ₁ = Γ₂) : Lays fams πm ck sums C F Γ v q Γ₂ :=
  e ▸ h

theorem Lays.in_eq {F : List Fact} {Γ Γ' Γ₁ : LState} {v : VProg} {q : Prog}
    (h : Lays fams πm ck sums C F Γ v q Γ₁) (e : Γ = Γ') : Lays fams πm ck sums C F Γ' v q Γ₁ :=
  e ▸ h

/-- **Weakening**: bindings appended below every entry, naming nothing, change no derivation:
every rule prepends, and every read a derivation makes is answered above them. -/
theorem lays_addRecs {X : List Entry} (hX : X.flatMap Entry.freeVars = []) {F : List Fact}
    {Γ Γ' : LState} {v : VProg} {q : Prog} (h : Lays fams πm ck sums C F Γ v q Γ') :
    Lays fams πm ck sums C F (Γ.addRecs X) v q (Γ'.addRecs X) := by
  have hfv := LState.freeVars_addRecs hX
  induction h with
  | skip => exact .skip
  | seq _ _ iha ihb => exact .seq iha ihb
  | measure width reserve ht hfree hdst hwidth hreserve hmir =>
      exact .measure width reserve ht hfree hdst hwidth hreserve (by exact hmir)
  | measureStore width reserve ht hfree hdst hwidth hreserve hmir =>
      exact .measureStore width reserve ht hfree hdst hwidth hreserve (by exact hmir)
  | readout ht hfree hdst hw hw0 hmir => exact .readout ht hfree hdst hw hw0 (by exact hmir)
  | readoutStore ht hfree hdst hw hw0 hmir =>
      exact .readoutStore ht hfree hdst hw hw0 (by exact hmir)
  | @fused F Γ g c t a₀ a₁ a₂ s₀ s₁ s₂ s₃ s₄ s₅ w w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind
      hw₁ hw₂ hr₁ hr₂ hw hw0 hmir =>
      exact (Lays.fused (Γ := Γ.addRecs X) w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind hw₁ hw₂
        hr₁ hr₂ hw hw0 (by exact hmir)).out_eq (by simp [LState.addRecs, LState.afterFusedM])
  | @fusedH F Γ c t h₁ p h₂ w w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind hw₁ hw₂ hr₁
      hr₂ hw hw0 hmir =>
      exact (Lays.fusedH (Γ := Γ.addRecs X) w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind
        hw₁ hw₂ hr₁ hr₂ hw hw0 (by exact hmir)).out_eq
        (by simp [LState.addRecs, LState.afterFusedM])
  | @hadamard F Γ q xFirst h w w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree hrec hdist hports hkind hw₁ hw₂ hw₃
      hr₁ hr₂ hr₃ hw hw0 hmir =>
      exact (Lays.hadamard (Γ := Γ.addRecs X) (xFirst := xFirst) w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree
        hrec hdist hports hkind hw₁ hw₂ hw₃ hr₁ hr₂ hr₃ hw hw0 (by exact hmir)).out_eq
        (by simp [LState.addRecs, LState.afterHadM])
  | @fusedPair F Γ c t u p a₃ r₆ r₇ w w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind hw₁ hw₂
      hr₁ hr₂ hw hw0 hmir =>
      exact (Lays.fusedPair (Γ := Γ.addRecs X) w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind
        hw₁ hw₂ hr₁ hr₂ hw hw0 (by exact hmir)).out_eq
        (by simp [LState.addRecs, LState.afterFusedM])
  | @ccz F Γ a b c us ns wx wz wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres hwx hwz hwx0
      hwz0 hmir =>
      exact (Lays.ccz (Γ := Γ.addRecs X) wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres
        hwx hwz hwx0 hwz0 (by exact hmir)).out_eq (by simp [LState.addRecs, LState.afterCczM])
  | toffoli ha hb ht hfree hpfree hrec hdist hkind hlen hmir _ ih =>
      exact (Lays.toffoli ha hb ht hfree hpfree hrec hdist hkind hlen (by exact hmir) ih).out_eq
        (by simp [LState.addRecs, List.append_assoc])
  | frame ht hfree => exact .frame ht hfree
  | condFrame ht hfree hs hread => exact .condFrame ht hfree hs (lookup_append _ _ X _ _ hread)
  | condFrameSrc ht hfree hs hmir => exact .condFrameSrc ht hfree hs (by exact hmir)
  | guard hs hread _ ih =>
      exact (Lays.guard hs (lookup_append _ _ X _ _ hread) ih).out_eq
        (by simp [LState.addRecs, List.append_assoc])
  | guardSrc hs hmir _ ih =>
      exact (Lays.guardSrc hs (by exact hmir) ih).out_eq
        (by simp [LState.addRecs, List.append_assoc])
  | @ite F Γ Γ₁ Γ₂ p a b qa qb g gv ev hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC _ _ hgv₁
      hev₂ iha ihb =>
      have hev' : ev ∉ (⟨(Γ₁.addRecs X).cur, (Γ.addRecs X).recs, (Γ.addRecs X).ports,
          (Γ₁.addRecs X).blk, (Γ.addRecs X).mirror⟩ : LState).freeVars := by
        have := hfv ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩
        simp only [LState.addRecs] at this ⊢
        rw [this]; exact hevΓ
      exact (Lays.ite g gv ev hg hgfree hgv hev (by rw [hfv]; exact hgvΓ) hev' hgvF hevF hgvC
        hevC iha ihb hgv₁ hev₂).out_eq (by simp [LState.addRecs, List.append_assoc])
  | iteTrue hp _ ih => exact .iteTrue hp ih
  | iteFalse hp _ ih => exact .iteFalse hp ih
  | @forRange F Γ Γb v lo hi b qb W ex hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC hbody hex hexn
      hpitch last hlast ih =>
      obtain ⟨pre, hpre, _⟩ := lays_recs hbody
      rw [← tripX_addRecs] at ih
      refine (Lays.forRange W ex hvd hlo hhi (by rw [hfv]; exact hvΓ) hvlo hvhi hvW hvF hvC ih
        (fun e he ↦ ?_) hexn hpitch last hlast).out_eq
        (by rw [tripX_addRecs, lastIf_addRecs X hpre]; exact afterLoopX_addRecs X Γ b _ W _ _)
      rw [tripX_addRecs]
      exact exportOK_addRecs X hpre (hex e he)
  | @forDown F Γ Γb v kv hi b qb W hvd hk hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC
      hbody hpitch last hlast ih =>
      obtain ⟨pre, hpre, _⟩ := lays_recs hbody
      rw [← trip_addRecs] at ih
      exact (Lays.forDown W hvd hk hhi hkhi hvhi hvk (by rw [hfv]; exact hvΓ)
        (by rw [hfv]; exact hkΓ) hvW hkW hvF hkF hvC hkC ih hpitch last hlast).out_eq
        (by rw [trip_addRecs, lastIf_addRecs X hpre]; exact afterLoopX_addRecs X Γ b _ W _ _)
  | rotate ht hfree hexp => exact .rotate ht hfree hexp
  | prepare hslot => exact .prepare hslot
  | call hfind hlen hargs hδ hrank hmir =>
      exact (Lays.call hfind hlen hargs hδ hrank (by exact hmir)).out_eq
        (afterCall_addRecs X _ _ _ _)
  | selfCall hfind hrec hlen hargs hδ hrank hpos hmir =>
      exact (Lays.selfCall hfind hrec hlen hargs hδ hrank hpos (by exact hmir)).out_eq
        (afterSelfCall_addRecs X _ _ _ _ _)
  | @fanArm F Γ v lo hi g c t a₀ a₁ a₂ s₀ s₁ s₂ s₃ s₄ s₅ w G mask gname w₁ r₁ w₂ r₂ hc ht hfree
      hkind hvd hsrc hG hselG hmask hcv hdist hgt hband hw₁ hw₂ hr₁ hr₂ hw hw0 hmir =>
      exact (Lays.fanArm (Γ := Γ.addRecs X) G mask gname w₁ r₁ w₂ r₂ hc ht hfree hkind hvd hsrc hG
        hselG hmask hcv hdist hgt hband hw₁ hw₂ hr₁ hr₂ hw hw0 (by exact hmir)).out_eq
        (by simp [LState.addRecs, LState.afterFanM])
  | fan p hp _ ih => exact .fan p hp ih
  | conv _ hc ih => exact Lays.out_eq (.conv ih hc) rfl

/-! ### Appending inert port bindings -/

theorem portTarget_append (fams : List String) (X : List PEntry) (R : List PEntry) :
    ∀ (ops : List Operand) (t : LTarget), portTargetM fams R ops = some t →
      portTargetM fams (R ++ X) ops = some t
  | [], _, h => h
  | .data f :: ops, t, h => by
      simp only [portTargetM] at h ⊢
      split at h
      · rename_i hf
        rw [ite_eq_left hf]
        obtain ⟨t2, ht2, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [portTarget_append fams X R ops t2 ht2]
        rfl
      · cases h
  | .port e kind :: ops, t, h => by
      simp only [portTargetM] at h ⊢
      split at h
      · rename_i patch hp
        obtain ⟨t2, ht2, rfl⟩ := Option.map_eq_some_iff.mp h
        rw [plookup_append e X R patch hp]
        simp only [portTarget_append fams X R ops t2 ht2, Option.map_some]
      · cases h

/-- **Weakening for ports**: port entries appended below every entry, naming nothing, change no
derivation: every rule prepends, and every port a derivation resolves is resolved above them. -/
theorem lays_addPorts {X : List PEntry} (hX : X.flatMap PEntry.freeVars = []) {F : List Fact}
    {Γ Γ' : LState} {v : VProg} {q : Prog} (h : Lays fams πm ck sums C F Γ v q Γ') :
    Lays fams πm ck sums C F (Γ.addPorts X) v q (Γ'.addPorts X) := by
  have hfv := LState.freeVars_addPorts hX
  induction h with
  | skip => exact .skip
  | seq _ _ iha ihb => exact .seq iha ihb
  | measure width reserve ht hfree hdst hwidth hreserve hmir =>
      exact (Lays.measure width reserve (portTarget_append _ X _ _ _ ht) hfree hdst hwidth
        hreserve (by exact hmir)).out_eq (by simp [LState.addPorts])
  | measureStore width reserve ht hfree hdst hwidth hreserve hmir =>
      exact (Lays.measureStore width reserve (portTarget_append _ X _ _ _ ht) hfree hdst hwidth
        hreserve (by exact hmir)).out_eq (by simp [LState.addPorts])
  | readout ht hfree hdst hw hw0 hmir =>
      exact (Lays.readout (portTarget_append _ X _ _ _ ht) hfree hdst hw hw0
        (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterReadout])
  | readoutStore ht hfree hdst hw hw0 hmir =>
      exact (Lays.readoutStore (portTarget_append _ X _ _ _ ht) hfree hdst hw hw0
        (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterReadout])
  | @fused F Γ g c t a₀ a₁ a₂ s₀ s₁ s₂ s₃ s₄ s₅ w w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind
      hw₁ hw₂ hr₁ hr₂ hw hw0 hmir =>
      exact (Lays.fused (Γ := Γ.addPorts X) w₁ r₁ w₂ r₂ hc ht hfree hrec hdist hports hkind hw₁ hw₂
        hr₁ hr₂ hw hw0 (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterFusedM])
  | @fusedH F Γ c t h₁ p h₂ w w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind hw₁ hw₂ hr₁
      hr₂ hw hw0 hmir =>
      exact (Lays.fusedH (Γ := Γ.addPorts X) w₁ r₁ w₂ r₂ hc ht hfree hpfree hrec hdist hports hkind
        hw₁ hw₂ hr₁ hr₂ hw hw0 (by exact hmir)).out_eq
        (by simp [LState.addPorts, LState.afterFusedM])
  | @hadamard F Γ q xFirst h w w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree hrec hdist hports hkind hw₁ hw₂ hw₃
      hr₁ hr₂ hr₃ hw hw0 hmir =>
      exact (Lays.hadamard (Γ := Γ.addPorts X) (xFirst := xFirst) w₁ r₁ w₂ r₂ w₃ r₃ hq hfree hpfree
        hrec hdist hports hkind hw₁ hw₂ hw₃ hr₁ hr₂ hr₃ hw hw0 (by exact hmir)).out_eq
        (by simp [LState.addPorts, LState.afterHadM])
  | @fusedPair F Γ c t u p a₃ r₆ r₇ w w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind hw₁ hw₂
      hr₁ hr₂ hw hw0 hmir =>
      exact (Lays.fusedPair (Γ := Γ.addPorts X) w₁ r₁ w₂ r₂ hc ht hu hfree hpfree hrec hdist hkind
        hw₁ hw₂ hr₁ hr₂ hw hw0 (by exact hmir)).out_eq
        (by simp [LState.addPorts, LState.afterFusedM])
  | @ccz F Γ a b c us ns wx wz wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres hwx hwz hwx0
      hwz0 hmir =>
      exact (Lays.ccz (Γ := Γ.addPorts X) wd ha hb hc hfree hpfree hrec hdist hkind hlen hwd hres
        hwx hwz hwx0 hwz0 (by exact hmir)).out_eq (by simp [LState.addPorts, LState.afterCczM])
  | toffoli ha hb ht hfree hpfree hrec hdist hkind hlen hmir _ ih =>
      exact (Lays.toffoli ha hb ht hfree hpfree hrec hdist hkind hlen (by exact hmir) ih).out_eq
        (by simp [LState.addPorts, List.append_assoc])
  | frame ht hfree => exact .frame (portTarget_append _ X _ _ _ ht) hfree
  | condFrame ht hfree hs hread => exact .condFrame (portTarget_append _ X _ _ _ ht) hfree hs hread
  | condFrameSrc ht hfree hs hmir =>
      exact .condFrameSrc (portTarget_append _ X _ _ _ ht) hfree hs (by exact hmir)
  | @guard F Γ Γ₁ s b q band hs hread _ ih =>
      exact (Lays.guard (Γ := Γ.addPorts X) (Γ₁ := Γ₁.addPorts X) hs hread ih).out_eq
        (by simp [LState.addPorts, List.append_assoc])
  | @guardSrc F Γ Γ₁ s b q hs hmir _ ih =>
      exact (Lays.guardSrc (Γ := Γ.addPorts X) (Γ₁ := Γ₁.addPorts X) hs (by exact hmir) ih).out_eq
        (by simp [LState.addPorts, List.append_assoc])
  | @ite F Γ Γ₁ Γ₂ p a b qa qb g gv ev hg hgfree hgv hev hgvΓ hevΓ hgvF hevF hgvC hevC _ _ hgv₁
      hev₂ iha ihb =>
      have hev2 : ev ∉ (⟨(Γ₁.addPorts X).cur, (Γ.addPorts X).recs, (Γ.addPorts X).ports,
          (Γ₁.addPorts X).blk, (Γ.addPorts X).mirror⟩ : LState).freeVars := by
        have := hfv ⟨Γ₁.cur, Γ.recs, Γ.ports, Γ₁.blk, Γ.mirror⟩
        simp only [LState.addPorts] at this ⊢
        rw [this]; exact hevΓ
      exact (Lays.ite g gv ev hg hgfree hgv hev (by rw [hfv]; exact hgvΓ) hev2 hgvF hevF hgvC
        hevC iha ihb hgv₁ hev₂).out_eq (by simp [LState.addPorts, List.append_assoc])
  | iteTrue hp _ ih => exact .iteTrue hp ih
  | iteFalse hp _ ih => exact .iteFalse hp ih
  | @forRange F Γ Γb v lo hi b qb W ex hvd hlo hhi hvΓ hvlo hvhi hvW hvF hvC hbody hex hexn
      hpitch last hlast ih =>
      rw [← tripX_addPorts] at ih
      refine (Lays.forRange W ex hvd hlo hhi (by rw [hfv]; exact hvΓ) hvlo hvhi hvW hvF hvC ih
        (fun e he ↦ ?_) hexn hpitch last hlast).out_eq
        (by rw [tripX_addPorts, lastIf_addPorts]; exact afterLoopX_addPorts X Γ b _ W _ _)
      rw [tripX_addPorts]
      exact hex e he
  | @forDown F Γ Γb v kv hi b qb W hvd hk hhi hkhi hvhi hvk hvΓ hkΓ hvW hkW hvF hkF hvC hkC
      hbody hpitch last hlast ih =>
      rw [← trip_addPorts] at ih
      exact (Lays.forDown W hvd hk hhi hkhi hvhi hvk (by rw [hfv]; exact hvΓ)
        (by rw [hfv]; exact hkΓ) hvW hkW hvF hkF hvC hkC ih hpitch last hlast).out_eq
        (by rw [trip_addPorts, lastIf_addPorts]; exact afterLoopX_addPorts X Γ b _ W _ _)
  | rotate ht hfree hexp =>
      exact (Lays.rotate (portTarget_append _ X _ _ _ ht) hfree hexp).out_eq
        (by simp [LState.addPorts, LState.afterRot])
  | prepare hslot =>
      exact (Lays.prepare hslot).out_eq
        (by simp [LState.addPorts, LState.afterPrep, List.append_assoc])
  | call hfind hlen hargs hδ hrank hmir =>
      exact (Lays.call hfind hlen hargs hδ hrank (by exact hmir)).out_eq
        (afterCall_addPorts X _ _ _ _)
  | selfCall hfind hrec hlen hargs hδ hrank hpos hmir =>
      exact (Lays.selfCall hfind hrec hlen hargs hδ hrank hpos (by exact hmir)).out_eq
        (afterSelfCall_addPorts X _ _ _ _ _)
  | @fanArm F Γ v lo hi g c t a₀ a₁ a₂ s₀ s₁ s₂ s₃ s₄ s₅ w G mask gname w₁ r₁ w₂ r₂ hc ht hfree
      hkind hvd hsrc hG hselG hmask hcv hdist hgt hband hw₁ hw₂ hr₁ hr₂ hw hw0 hmir =>
      exact (Lays.fanArm (Γ := Γ.addPorts X) G mask gname w₁ r₁ w₂ r₂ hc ht hfree hkind hvd hsrc hG
        hselG hmask hcv hdist hgt hband hw₁ hw₂ hr₁ hr₂ hw hw0 (by exact hmir)).out_eq
        (by simp [LState.addPorts, LState.afterFanM])
  | fan p hp _ ih => exact .fan p hp ih
  | conv _ hc ih => exact Lays.out_eq (.conv ih hc) rfl

theorem lays_ports {Γ Γ' : LState} {v : VProg} {q : Prog} (h : Lays fams πm ck sums C F Γ v q Γ') :
    ∃ pre, Γ'.ports = pre ++ Γ.ports ∧ PCoveredBy pre (pwritten sums v) := by
  induction h with
  | skip => exact ⟨[], rfl, by simp [PCoveredBy]⟩
  | seq _ _ iha ihb =>
      obtain ⟨p1, h1, s1⟩ := iha
      obtain ⟨p2, h2, s2⟩ := ihb
      refine ⟨p2 ++ p1, by rw [h2, h1, List.append_assoc], ?_⟩
      exact (s2.mono (fun w hw ↦ by simp [pwritten, pwrittenBy, hw])).append
        (s1.mono (fun w hw ↦ by simp [pwritten, pwrittenBy, hw]))
  | measure | measureStore => exact ⟨[], rfl, by simp [PCoveredBy]⟩
  | readout | readoutStore =>
      refine ⟨[.mask _], rfl, fun m hm i hc ↦ ?_⟩
      simp only [List.mem_singleton] at hm
      subst hm
      exact ⟨_, by simp [pwritten, pwrittenBy, PEntry.slot], hc⟩
  | fused =>
      refine ⟨_, rfl, fun m hm i hc ↦ ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;>
        exact ⟨_, by simp [pwritten, pwrittenBy, PEntry.slot], hc⟩
  | fusedH | hadamard | fusedPair | ccz | toffoli =>
      refine ⟨_, rfl, fun m hm i hc ↦ ?_⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
      exact ⟨a, by simpa only [pwritten, pwrittenBy, PEntry.slot] using ha, hc⟩
  | frame => exact ⟨[], rfl, by simp [PCoveredBy]⟩
  | condFrame | condFrameSrc => exact ⟨[], rfl, by simp [PCoveredBy]⟩
  | @guard _ Γ Γ₁ s b q band _ _ _ _ => exact ⟨_, rfl, pmasks_pcovered _ b⟩
  | @guardSrc _ Γ Γ₁ s b q _ _ _ _ => exact ⟨_, rfl, pmasks_pcovered _ b⟩
  | @ite _ Γ Γ₁ Γ₂ p a b qa qb _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨_, rfl, ((pmasks_pcovered _ a).mono fun w hw ↦ List.mem_append_left _ hw).append
        ((pmasks_pcovered _ b).mono fun w hw ↦ List.mem_append_right _ hw)⟩
  | iteTrue _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, s1.mono (fun w hw ↦ by simp [pwritten, pwrittenBy, hw])⟩
  | iteFalse _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, s1.mono (fun w hw ↦ by simp [pwritten, pwrittenBy, hw])⟩
  | @forRange _ Γ Γb v lo hi b qb W _ _ _ _ _ _ _ _ _ =>
      exact ⟨_, rfl, pcoveredBy_barriers (pwritten sums b)⟩
  | @forDown _ Γ Γb v kv hi b qb W _ _ _ _ _ _ _ _ _ _ _ =>
      exact ⟨_, rfl, pcoveredBy_barriers (pwritten sums b)⟩
  | @call _ Γ g args δ sg hfind _ _ _ _ =>
      refine ⟨sg.finish.ports.map (PEntry.inst (callSubst sg.params args δ) Γ.cur.logical), rfl, ?_⟩
      intro e he i hc
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
      cases hr : sg.recur with
      | none =>
          refine ⟨x.pcover (callSubst sg.params args δ), ?_, ?_⟩
          · rw [show pwritten sums (.call g args δ) =
                sg.finish.ports.map (PEntry.pcover (callSubst sg.params args δ)) by
              simp [pwritten, pwrittenBy, pcallSlots, hfind, hr]]
            exact List.mem_map_of_mem hx
          · cases x <;> exact hc
      | some ri =>
          by_cases hok : pbarOK ri.pbar sg.finish.ports = true
          · rw [show pwritten sums (.call g args δ) = ri.pbar by
              simp [pwritten, pwrittenBy, pcallSlots, hfind, hr, hok]]
            exact pbar_pcovers hok _ _ x hx i hc
          · exact ⟨.var "*", by simp [pwritten, pwrittenBy, pcallSlots, hfind, hr, hok],
              fun n hn ↦ by cases hn⟩
  | @prepare _ Γ sp slot _ =>
      refine ⟨_, rfl, ?_⟩
      intro e he i hc
      simp only [List.mem_map, List.mem_range] at he
      obtain ⟨j, hj, rfl⟩ := he
      exact ⟨portSlot slot j, by simp [pwritten, pwrittenBy]; exact ⟨j, hj, rfl⟩, hc⟩
  | rotate => exact ⟨[], rfl, by simp [PCoveredBy]⟩
  | @selfCall _ Γ g args δ sg ri hfind hrec _ _ _ _ _ =>
      refine ⟨ri.pbar.map .barrier, rfl, ?_⟩
      intro e he i hc
      by_cases hok : pbarOK ri.pbar sg.finish.ports = true
      · rw [show pwritten sums (.call g args δ) = ri.pbar by
          simp [pwritten, pwrittenBy, pcallSlots, hfind, hrec, hok]]
        exact pcoveredBy_barriers ri.pbar e he i hc
      · exact ⟨.var "*", by simp [pwritten, pwrittenBy, pcallSlots, hfind, hrec, hok],
          fun n hn ↦ by cases hn⟩
  | @fanArm _ _ v lo hi g c t a₀ a₁ a₂ s₀ s₁ s₂ s₃ s₄ s₅ =>
      have hw : pwritten sums (fanV v lo hi g c t a₀ a₁ a₂ s₀ s₁ s₂ s₃ s₄ s₅) = [a₀, a₁, a₂] := by
        simp [pwritten, pwrittenBy, fanV]
      exact ⟨_, rfl, hw ▸ pcoveredBy_barriers _⟩
  | fan _ _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, s1.mono (fun w hw ↦ by simpa [pwritten, pwrittenBy] using hw)⟩
  | conv _ _ ih => exact ih

/-- **A body's new port entries are masked by its `pmasks`**, at every parameter point. -/
theorem lays_pmasks {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fams πm ck sums C F Γ v q Γ') :
    ∃ pre, Γ'.ports = pre ++ Γ.ports ∧ ∀ env, PMaskedBy env pre (pmasks sums v) := by
  induction h with
  | skip => exact ⟨[], rfl, fun _ ↦ by simp [PMaskedBy]⟩
  | seq _ _ iha ihb =>
      obtain ⟨p1, h1, s1⟩ := iha
      obtain ⟨p2, h2, s2⟩ := ihb
      refine ⟨p2 ++ p1, by rw [h2, h1, List.append_assoc], fun env ↦ ?_⟩
      exact ((s2 env).mono fun m hm ↦ List.mem_append_right _ hm).append
        ((s1 env).mono fun m hm ↦ List.mem_append_left _ hm)
  | measure | measureStore => exact ⟨[], rfl, fun _ ↦ by simp [PMaskedBy]⟩
  | readout _ hfree =>
      refine ⟨[.mask _], rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy, hfree, ite_true]
      exact pmaskedBy_self env _
  | readoutStore _ hfree =>
      refine ⟨[.mask _], rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy, hfree, ite_true]
      exact pmaskedBy_self env _
  | fused _ _ _ _ _ _ hfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [opsFree, Bool.and_eq_true] at hfree
      simp only [pmasks, pmasksBy, List.map_cons, List.map_nil, hfree, ite_true]
      exact pmaskedBy_self env _
  | fusedH _ _ _ _ _ _ _ hpfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy]
      rw [List.map_congr_left (fun a ha ↦ ite_eq_left (List.all_eq_true.mp hpfree a ha))]
      exact pmaskedBy_self env _
  | hadamard _ _ _ _ _ _ _ _ hpfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy]
      rw [List.map_congr_left (fun a ha ↦ ite_eq_left (List.all_eq_true.mp hpfree a ha))]
      exact pmaskedBy_self env _
  | fusedPair _ _ _ _ _ _ _ _ hpfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy]
      rw [List.map_congr_left (fun a ha ↦ ite_eq_left (List.all_eq_true.mp hpfree a ha))]
      exact pmaskedBy_self env _
  | ccz _ _ _ _ _ hpfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy]
      rw [List.map_congr_left (fun a ha ↦ ite_eq_left (List.all_eq_true.mp hpfree a ha))]
      exact pmaskedBy_self env _
  | toffoli _ _ _ _ hpfree =>
      refine ⟨_, rfl, fun env ↦ ?_⟩
      simp only [pmasks, pmasksBy]
      rw [List.map_congr_left (fun a ha ↦ ite_eq_left (List.all_eq_true.mp hpfree a ha))]
      exact pmaskedBy_self env _
  | frame => exact ⟨[], rfl, fun _ ↦ by simp [PMaskedBy]⟩
  | condFrame | condFrameSrc => exact ⟨[], rfl, fun _ ↦ by simp [PMaskedBy]⟩
  | guard | guardSrc => exact ⟨_, rfl, fun env ↦ pmaskedBy_self env _⟩
  | ite => exact ⟨_, rfl, fun env ↦ pmaskedBy_self env _⟩
  | iteTrue _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, fun env ↦ (s1 env).mono fun m hm ↦ List.mem_append_left _ hm⟩
  | iteFalse _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, fun env ↦ (s1 env).mono fun m hm ↦ List.mem_append_right _ hm⟩
  | forRange => exact ⟨_, rfl, fun env ↦ pmaskedBy_self env _⟩
  | forDown => exact ⟨_, rfl, fun env ↦ pmaskedBy_self env _⟩
  | @call F Γ g args δ sg hfind hlen hargs hδ hrank hmir =>
      obtain ⟨pre, h1, s1⟩ := lays_ports (Lays.call (fams := fams) (π := πm) (ck := ck)
        (C := C) (F := F) (Γ := Γ) hfind hlen hargs hδ hrank hmir)
      exact ⟨pre, h1, fun env ↦ pmaskedBy_barriers env s1⟩
  | @prepare F Γ sp slot hslot =>
      refine ⟨_, rfl, fun env e he i hh ↦ ?_⟩
      simp only [List.mem_map, List.mem_range] at he
      obtain ⟨j, hj, rfl⟩ := he
      refine ⟨.mask (portSlot slot j), ?_, hh⟩
      simp only [pmasks, pmasksBy, hslot, ite_true, List.mem_map, List.mem_range]
      exact ⟨j, hj, rfl⟩
  | rotate => exact ⟨[], rfl, fun _ ↦ by simp [PMaskedBy]⟩
  | @selfCall F Γ g args δ sg ri hfind hrec hlen hargs hδ hrank hpos hmir =>
      obtain ⟨pre, h1, s1⟩ := lays_ports (Lays.selfCall (fams := fams) (π := πm)
        (ck := ck) (C := C) (F := F) (Γ := Γ) hfind hrec hlen hargs hδ hrank hpos hmir)
      exact ⟨pre, h1, fun env ↦ pmaskedBy_barriers env s1⟩
  | @fanArm _ _ v lo hi g c t a₀ a₁ a₂ s₀ s₁ s₂ s₃ s₄ s₅ =>
      have hw : pmasks sums (fanV v lo hi g c t a₀ a₁ a₂ s₀ s₁ s₂ s₃ s₄ s₅) =
          [a₀, a₁, a₂].map PEntry.barrier := by
        simp [pmasks, pmasksBy, pwrittenBy, fanV]
      exact ⟨_, rfl, fun env ↦ hw ▸ pmaskedBy_self env _⟩
  | fan _ _ _ ih =>
      obtain ⟨pre, h1, s1⟩ := ih
      exact ⟨pre, h1, fun env ↦ (s1 env).mono fun m hm ↦ by simpa [pmasks, pmasksBy] using hm⟩
  | conv _ _ ih => exact ih

theorem lays_cursor (env : Env) {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fams πm ck sums C F Γ v q Γ') : env.eval Γ.cur.records ≤ env.eval Γ'.cur.records := by
  induction h with
  | skip => exact le_refl _
  | seq _ _ iha ihb => exact le_trans iha ihb
  | measure | measureStore =>
      simp only [Cursors.advance, Env.eval_add]
      exact Nat.le_add_right _ _
  | readout | readoutStore =>
      simp only [LState.afterReadout, Env.eval_add]
      exact Nat.le_add_right _ _
  | fused | fusedH | fusedPair =>
      simp only [LState.afterFusedM, Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add]
      omega
  | ccz =>
      simp only [LState.afterCczM, cczPlanM, Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | toffoli _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | hadamard =>
      simp only [LState.afterHadM, Cursors.had₅M, Cursors.had₄M, Cursors.had₃M, Cursors.had₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add]
      omega
  | frame => exact le_refl _
  | condFrame | condFrameSrc => exact le_refl _
  | guard _ _ _ ih => exact ih
  | guardSrc _ _ _ ih => exact ih
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha ihb => exact le_trans iha ihb
  | iteTrue _ _ ih => exact ih
  | iteFalse _ _ ih => exact ih
  | forRange =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_records]
      exact Nat.le_add_right _ _
  | forDown =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_records]
      exact Nat.le_add_right _ _
  | call =>
      simp only [LState.afterCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | prepare => exact le_refl _
  | rotate =>
      simp only [LState.afterRot, Env.eval_add]
      exact Nat.le_add_right _ _
  | selfCall =>
      simp only [LState.afterSelfCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | fanArm =>
      simp only [LState.afterFanM, Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | fan _ _ _ ih => exact ih
  | conv _ hc ih => exact le_of_le_of_eq ih (hc env).2.2.2

theorem lays_logical (env : Env) {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fams πm ck sums C F Γ v q Γ') : env.eval Γ.cur.logical ≤ env.eval Γ'.cur.logical := by
  induction h with
  | skip => exact le_refl _
  | seq _ _ iha ihb => exact le_trans iha ihb
  | measure | measureStore | readout | readoutStore => exact le_refl _
  | fused | fusedH | fusedPair =>
      simp only [LState.afterFusedM, Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | ccz =>
      simp only [LState.afterCczM, cczPlanM, Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | toffoli _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | hadamard =>
      simp only [LState.afterHadM, Cursors.had₅M, Cursors.had₄M, Cursors.had₃M, Cursors.had₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | frame => exact le_refl _
  | condFrame | condFrameSrc => exact le_refl _
  | guard _ _ _ ih => exact ih
  | guardSrc _ _ _ ih => exact ih
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha ihb => exact le_trans iha ihb
  | iteTrue _ _ ih => exact ih
  | iteFalse _ _ ih => exact ih
  | forRange =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_logical]
      exact Nat.le_add_right _ _
  | forDown =>
      simp only [LState.afterLoopX, LState.afterLoop, shift_logical]
      exact Nat.le_add_right _ _
  | call =>
      simp only [LState.afterCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | prepare =>
      simp only [LState.afterPrep, Env.eval_add]
      exact Nat.le_add_right _ _
  | rotate => exact le_refl _
  | selfCall =>
      simp only [LState.afterSelfCall, Cursors.plus, Env.eval_add]
      exact Nat.le_add_right _ _
  | fanArm =>
      simp only [LState.afterFanM, Cursors.fused₄M, Cursors.fused₃M, Cursors.fused₂,
        Cursors.fused₁, Cursors.advance, Env.eval_add, Env.eval_lit]
      omega
  | fan _ _ _ ih => exact ih
  | conv _ hc ih => exact le_of_le_of_eq ih (hc env).2.2.1

/-- No rule changes the registers kept in the source record register. -/
theorem lays_mirror {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fams πm ck sums C F Γ v q Γ') : Γ'.mirror = Γ.mirror := by
  induction h with
  | seq _ _ iha ihb => exact ihb.trans iha
  | guard _ _ _ ih | guardSrc _ _ _ ih => exact ih
  | toffoli _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | ite _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ihb => exact ihb
  | iteTrue _ _ ih | iteFalse _ _ ih => exact ih
  | conv _ _ ih => exact ih
  | fan _ _ _ ih => exact ih
  | _ => rfl

theorem lays_recAt (env : Env) {Γ Γ' : LState} {v : VProg} {q : Prog}
    (h : Lays fams πm ck sums C F Γ v q Γ') : env.recAt Γ.cur.records ≤ env.recAt Γ'.cur.records :=
  Nat.add_le_add_left (lays_cursor env h) _

/-! ## §5. The branch relation and simulation of branch lists -/

variable {M : Model (Fin (2 ^ width))} {N : PLayout} {dc lw k : Nat}

/-- The encoded QEC state of a logical density matrix. -/
noncomputable def encoded (E : Encoding M N dc lw k) (ρ : Density lw) : Q (Fin (2 ^ width)) :=
  encodeDensity E.V ρ ⊗ₖ zeroState

/-- **The branch relation.**  The target state encodes a logical state whose view through the
branch's wiring is the source state, once every source wire the wiring does not carry (a dead
port) is reset: `ω.clean`.  No validated program reads a dead wire again. -/
structure Rel (E : Encoding M N dc lw k) (env : Env) (Γ : LState) (s : SState lw)
    (t : TState width) : Prop where
  quantum : ∃ (ω : Wiring lw lw) (R : Density lw), PortsOK dc k env Γ ω ∧
    t.quantum = encoded E R ∧ ω.clean s.quantum = ω.view R
  seam : t.seam = .idle
  holds : Holds env s.records t.records (fun _ _ ↦ False) Γ.recs
  fresh : Fresh env (env.recAt Γ.cur.records) Γ.recs
  /-- A register the program keeps in the source record register reads as the source's records. -/
  mirror : ∀ r ∈ Γ.mirror, t.source r = s.records r

/-- `Rel`, with the source record register claimed only off the one cell `x`: the state between
a measurement and the store that follows it. -/
structure RelAt (E : Encoding M N dc lw k) (env : Env) (Γ : LState)
    (x : FormalRV.QParamPPM.CReg × Nat) (s : SState lw) (t : TState width) : Prop where
  quantum : ∃ (ω : Wiring lw lw) (R : Density lw), PortsOK dc k env Γ ω ∧
    t.quantum = encoded E R ∧ ω.clean s.quantum = ω.view R
  seam : t.seam = .idle
  holds : Holds env s.records t.records (fun _ _ ↦ False) Γ.recs
  fresh : Fresh env (env.recAt Γ.cur.records) Γ.recs
  mirror : ∀ r ∈ Γ.mirror, ∀ j, (r, j) ≠ x → t.source r j = s.records r j

/-- Off the registers the program keeps, the exempted cell exempts nothing. -/
theorem RelAt.rel {E : Encoding M N dc lw k} {env : Env} {Γ : LState}
    {x : FormalRV.QParamPPM.CReg × Nat} (hx : x.1 ∉ Γ.mirror) {s : SState lw} {t : TState width}
    (h : RelAt E env Γ x s t) : Rel E env Γ s t :=
  ⟨h.quantum, h.seam, h.holds, h.fresh, fun r hr ↦ funext fun j ↦
    h.mirror r hr j (fun he ↦ hx (by rw [← he]; exact hr))⟩

/-- The relation reads the cursors only through their values. -/
theorem Rel.conv {E : Encoding M N dc lw k} {env : Env} {Γ : LState} {c : Cursors}
    (hc : Cursors.EvalEq env Γ.cur c) {s : SState lw} {t : TState width} (h : Rel E env Γ s t) :
    Rel E env { Γ with cur := c } s t := by
  obtain ⟨ω, R, hP, hq, hs⟩ := h.quantum
  refine ⟨⟨ω, R, ⟨hP.lfam, hP.data, hP.holds, ?_⟩, hq, hs⟩, h.seam, h.holds, ?_, h.mirror⟩
  · show LiveBelow dc k ω (env.frame.logical + env.eval c.logical)
    rw [← hc.2.2.1]
    exact hP.below
  · show Fresh env (env.frame.record + env.eval c.records) Γ.recs
    rw [← hc.2.2.2]
    exact h.fresh

abbrev Sim (E : Encoding M N dc lw k) (env : Env) (Γ : LState) := SimR (Rel E env Γ)

abbrev SimK (E : Encoding M N dc lw k) (env : Env) (Γ Γ' : LState) :=
  SimKR (Rel E env Γ) (Rel E env Γ')

/-! ## §6. Moving the relation between layout states and environments -/

variable (E : Encoding M N dc lw k)

/-- The same bindings, read in an environment agreeing on their names, from later cursors. -/
theorem rel_move {env env' : Env} {Γ Γ' : LState} (hrecs : Γ'.recs = Γ.recs)
    (hports : Γ'.ports = Γ.ports) (hmirror : Γ'.mirror = Γ.mirror)
    (hag : EnvAgreeOn (Γ.recs.flatMap Entry.freeVars) env env')
    (hagp : EnvAgreeOn (Γ.ports.flatMap PEntry.freeVars) env env')
    (hcur : env.recAt Γ.cur.records ≤ env'.recAt Γ'.cur.records)
    (hlog : env.eval Γ.cur.logical ≤ env'.eval Γ'.cur.logical)
    {s : SState lw} {t : TState width} (hr : Rel E env Γ s t) : Rel E env' Γ' s t := by
  obtain ⟨ω, R, hP, hq, hs⟩ := hr.quantum
  refine ⟨⟨ω, R, ⟨hag.lfam.trans hP.lfam, hP.data, ?_, ?_⟩, hq, hs⟩, hr.seam, ?_, ?_, ?_⟩
  · rw [hports]; exact pholds_congr dc k ω _ _ hagp hP.holds
  · rw [hag.frame]; exact hP.below.mono (Nat.add_le_add_left hlog _)
  · rw [hrecs]; exact holds_congr _ _ _ _ hag hr.holds
  · rw [hrecs]; exact fresh_mono env' hcur _ (fresh_congr _ _ hag hr.fresh)
  · rw [hmirror]; exact hr.mirror

/-- Leaving a body that added `pre` over `recs`: its writes become barriers over `W`.  The
freshness of `recs` is the entry state's, which the body's run does not change. -/
theorem rel_exit {env env' : Env} {Γ₁ : LState} {recs pre : List Entry} {W : List CSite}
    {ports ppre : List PEntry} {Wp : List IdxExpr}
    {c0 : Nat} (cur : Cursors) (blk : Nat) (hrecs : Γ₁.recs = pre ++ recs)
    (hpre : CoveredBy pre W) (hag : EnvAgreeOn (recs.flatMap Entry.freeVars) env' env)
    (hfresh : Fresh env c0 recs) (hcur : c0 ≤ env.recAt cur.records)
    (hports : Γ₁.ports = ppre ++ ports) (hppre : PCoveredBy ppre Wp)
    (hagp : EnvAgreeOn (ports.flatMap PEntry.freeVars) env' env)
    (hlog : env'.eval Γ₁.cur.logical ≤ env.eval cur.logical)
    {mir : List FormalRV.QParamPPM.CReg} (hmir : Γ₁.mirror = mir)
    {s : SState lw} {t : TState width} (hr : Rel E env' Γ₁ s t) :
    Rel E env ⟨cur, W.map .barrier ++ recs, Wp.map .barrier ++ ports, blk, mir⟩ s t := by
  obtain ⟨ω, R, hP, hq, hs⟩ := hr.quantum
  have hholds : PHolds env dc k ω (fun _ ↦ False) (Wp.map .barrier ++ ports) := by
    have h1 := hP.holds
    rw [hports] at h1
    refine pholds_barriers env dc k ω ports Wp _ _ (fun i hi ↦ ?_)
      (pholds_congr dc k ω ports _ hagp (pholds_append env' dc k ω ports ppre _ h1))
    rcases hi with hF | ⟨e, he, hh⟩
    · exact hF.elim
    · exact Or.inr (hppre e he i (PEntry.hides_covers env' hh))
  refine ⟨⟨ω, R, ⟨hag.lfam.trans hP.lfam, hP.data, hholds, ?_⟩, hq, hs⟩, hr.seam, ?_,
    fresh_barriers _ _ _ _ (fresh_mono _ hcur _ hfresh),
    fun r h ↦ hr.mirror r (by rw [hmir]; exact h)⟩
  · show LiveBelow dc k ω (env.frame.logical + env.eval cur.logical)
    rw [hag.frame]; exact hP.below.mono (Nat.add_le_add_left hlog _)
  have h1 := hr.holds
  rw [hrecs] at h1
  refine holds_barriers env _ _ recs W _ _ (fun r i hri ↦ ?_)
    (holds_congr _ _ recs _ hag (holds_append env' _ _ recs pre _ h1))
  rcases hri with hF | ⟨e, he, hh⟩
  · exact hF.elim
  · exact Or.inr (hpre e he r i (hides_covers env' hh))

/-- Leaving a guard or branch body that added `ppre` over `ports`: its preparations become the
inert entries `Mp`, which hide in the exit environment every slot `ppre` hid in the body's. -/
theorem rel_exitM {env env' : Env} {Γ₁ : LState} {recs pre : List Entry} {W : List CSite}
    {ports ppre Mp : List PEntry} {c0 : Nat} (cur : Cursors) (blk : Nat)
    (hrecs : Γ₁.recs = pre ++ recs) (hpre : CoveredBy pre W)
    (hag : EnvAgreeOn (recs.flatMap Entry.freeVars) env' env)
    (hfresh : Fresh env c0 recs) (hcur : c0 ≤ env.recAt cur.records)
    (hports : Γ₁.ports = ppre ++ ports) (hin : ∀ m ∈ Mp, m.Inert)
    (hppre : ∀ e ∈ ppre, ∀ i, e.hides env' i → ∃ m ∈ Mp, m.hides env i)
    (hagp : EnvAgreeOn (ports.flatMap PEntry.freeVars) env' env)
    (hlog : env'.eval Γ₁.cur.logical ≤ env.eval cur.logical)
    {mir : List FormalRV.QParamPPM.CReg} (hmir : Γ₁.mirror = mir)
    {s : SState lw} {t : TState width} (hr : Rel E env' Γ₁ s t) :
    Rel E env ⟨cur, W.map .barrier ++ recs, Mp ++ ports, blk, mir⟩ s t := by
  obtain ⟨ω, R, hP, hq, hs⟩ := hr.quantum
  have hholds : PHolds env dc k ω (fun _ ↦ False) (Mp ++ ports) := by
    have h1 := hP.holds
    rw [hports] at h1
    refine pholds_inert env dc k ω ports Mp _ _ hin (fun i hi ↦ ?_)
      (pholds_congr dc k ω ports _ hagp (pholds_append env' dc k ω ports ppre _ h1))
    rcases hi with hF | ⟨e, he, hh⟩
    · exact hF.elim
    · exact Or.inr (hppre e he i hh)
  refine ⟨⟨ω, R, ⟨hag.lfam.trans hP.lfam, hP.data, hholds, ?_⟩, hq, hs⟩, hr.seam, ?_,
    fresh_barriers _ _ _ _ (fresh_mono _ hcur _ hfresh),
    fun r h ↦ hr.mirror r (by rw [hmir]; exact h)⟩
  · show LiveBelow dc k ω (env.frame.logical + env.eval cur.logical)
    rw [hag.frame]; exact hP.below.mono (Nat.add_le_add_left hlog _)
  have h1 := hr.holds
  rw [hrecs] at h1
  refine holds_barriers env _ _ recs W _ _ (fun r i hri ↦ ?_)
    (holds_congr _ _ recs _ hag (holds_append env' _ _ recs pre _ h1))
  rcases hri with hF | ⟨e, he, hh⟩
  · exact hF.elim
  · exact Or.inr (hpre e he r i (hides_covers env' hh))

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean portTarget_words
open FormalRV.Compile.Passes.LayoutM in
#verify_clean lays_recs
open FormalRV.Compile.Passes.LayoutM in
#verify_clean lays_addRecs
open FormalRV.Compile.Passes.LayoutM in
#verify_clean lays_addPorts
open FormalRV.Compile.Passes.LayoutM in
#verify_clean lays_ports
open FormalRV.Compile.Passes.LayoutM in
#verify_clean lays_pmasks
open FormalRV.Compile.Passes.LayoutM in
#verify_clean lays_cursor
open FormalRV.Compile.Passes.LayoutM in
#verify_clean lays_logical
open FormalRV.Compile.Passes.LayoutM in
#verify_clean Rel.conv
open FormalRV.Compile.Passes.LayoutM in
#verify_clean rel_move
open FormalRV.Compile.Passes.LayoutM in
#verify_clean rel_exit
open FormalRV.Compile.Passes.LayoutM in
#verify_clean rel_exitM
