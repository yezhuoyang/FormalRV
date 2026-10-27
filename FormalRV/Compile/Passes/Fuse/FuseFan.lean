import FormalRV.Compile.Passes.Fuse.FuseSteps
import FormalRV.Verifier.ProofGate

/-!
# `fuse-fanout` on the source side: a loop of `CX` patterns sharing a control

Design: `docs/design/QPPM_TO_QEC_PASSES.md` §8.5 (`fuse-fanout`).

The loop `for v in [lo, hi): if g: <ppmc's CX(c, t(v))>` runs one `CX` pattern per selected trip,
each in its own context.  `FuseSteps` runs a pattern in one context; this file composes runs.

* `Acts dc f n G ys cells`: from any state that cleans to the view of `R`, the step `f` runs into
  `n` branches; each, the carriers `ys` killed, cleans to the view of `1/n · G R G†` and keeps every
  record cell outside `cells`.
* `acts_steps` (a pattern of steps acts as its operator), `acts_follow` (sequence: the counts and
  the operators multiply), `acts_runIndices` (a loop whose trips act), `runIndices_filter` (trips
  that do nothing are dropped).
* `cxSteps`, `cx_stepsOp`: ppmc's `CX` as steps, and its operator `Π₊(A) + Π₋(A) B`
  (`injections_cx`).
* `fan_revProd`: the trips' operators multiply to `Π₊(A) + Π₋(A) ∏ B` (`fan_op`), in either
  order when the `B`s commute (`prod_reverse_of_commute`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Fusion

open Matrix
open FormalRV.Compile.Passes.Select
open FormalRV.Compile.Passes.WireView
open FormalRV.QParamPPM
open FormalRV.QParamPPM.Instrument
open FormalRV.Compile.CanonicalSourceExecution (Word product)
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.PPM.Prog (PKind)
open FormalRV.Shor.Program.GateLang (GExpr)
open FormalRV.QParamQEC.Syntax (LFactor)

variable {dc lw k : Nat}

/-! ## Steps that act as an operator -/

/-- From any state that cleans to the view of `R` through a wiring that fixes the data wires, `f`
runs into `n` branches; each, the carriers `ys` killed, cleans to the view of `1/n · G R G†` and
keeps every record cell outside `cells`. -/
def Acts (dc : Nat) (f : Step (Density lw)) (n : Nat) (G : Density lw) (ys : List (Fin lw))
    (cells : List (Nat × CReg)) : Prop :=
  (∀ y ∈ ys, dc ≤ y.val) ∧
  ∀ (ω : Wiring lw lw) (s : State (Density lw)) (R : Density lw), DataFixed dc ω →
    ω.clean s.quantum = ω.view R →
    ∃ S, f s = .ok S ∧ S.length = n ∧
      (∀ s' ∈ S, (ω.killSrcs ys).clean s'.quantum =
        (ω.killSrcs ys).view ((1 / (n : ℂ)) • (G * R * Gᴴ))) ∧
      ∀ s' ∈ S, ∀ (reg : CReg) (i : Nat), (i, reg) ∉ cells → s'.records reg i = s.records reg i

theorem acts_pure : Acts (lw := lw) dc pureStep 1 1 [] [] := by
  refine ⟨fun y hy ↦ by simp at hy, fun ω s R _ hq ↦
    ⟨[s], rfl, rfl, fun s' hs' ↦ ?_, fun s' hs' reg i _ ↦ ?_⟩⟩
  · rw [List.mem_singleton.mp hs']
    simp [Wiring.killSrcs, hq]
  · rw [List.mem_singleton.mp hs']

/-- **A pattern of steps acts as its operator.** -/
theorem acts_steps (ctx : VContext) (steps : List PStep)
    (hok : ∀ st ∈ steps, st.OK dc lw k ctx) :
    Acts dc (runBase dc lw k ctx (stepsLeaves steps)) (4 ^ injCount steps)
      (stepsOp dc lw k ctx steps) (stepsPorts dc lw ctx steps)
      (steps.flatMap (PStep.cells ctx)) := by
  refine ⟨stepsPorts_ge ctx steps, fun ω s R hfix hq ↦
    ⟨_, steps_run ctx steps hok s, stepsBranches_length ctx steps hok s, fun s' hs' ↦ ?_,
      fun s' hs' reg i hi ↦ ?_⟩⟩
  · rw [stepsBranches_view ctx steps hok ω s R hfix hq s' hs']
    simp only [Nat.cast_pow, Nat.cast_ofNat]
  · exact stepsBranches_records ctx steps s reg i
      (fun st hst hc ↦ hi (List.mem_flatMap.mpr ⟨st, hst, hc⟩)) s' hs'

/-- A continuation that succeeds on every branch, with `n` outputs each. -/
theorem collect_all {α : Type*} (f : Step α) (n : Nat) (Q : State α → State α → Prop) :
    ∀ L : List (State α), (∀ s ∈ L, ∃ T, f s = .ok T ∧ T.length = n ∧ ∀ s' ∈ T, Q s s') →
      ∃ T, collect f L = .ok T ∧ T.length = L.length * n ∧ ∀ s' ∈ T, ∃ s ∈ L, Q s s'
  | [], _ => ⟨[], rfl, by simp, fun s' hs' ↦ by simp at hs'⟩
  | s :: L, h => by
      obtain ⟨T, hT, hlen, hQ⟩ := h s (List.mem_cons_self ..)
      obtain ⟨T', hT', hlen', hQ'⟩ :=
        collect_all f n Q L (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
      refine ⟨T ++ T', by simp [collect, hT, hT'], ?_, fun s' hs' ↦ ?_⟩
      · rw [List.length_append, hlen, hlen', List.length_cons]
        ring
      · rcases List.mem_append.mp hs' with h1 | h1
        · exact ⟨s, List.mem_cons_self .., hQ s' h1⟩
        · obtain ⟨x, hx, hq⟩ := hQ' s' h1
          exact ⟨x, List.mem_cons_of_mem _ hx, hq⟩

/-- **Sequence**: the branch counts and the operators multiply, the later step's on the left. -/
theorem acts_follow {f g : Step (Density lw)} {n n' : Nat} {G G' : Density lw}
    {ys ys' : List (Fin lw)} {cells cells' : List (Nat × CReg)}
    (hf : Acts dc f n G ys cells) (hg : Acts dc g n' G' ys' cells') :
    Acts dc (fun s ↦ follow (f s) g) (n * n') (G' * G) (ys' ++ ys) (cells ++ cells') := by
  refine ⟨fun y hy ↦ ?_, fun ω s R hfix hq ↦ ?_⟩
  · rcases List.mem_append.mp hy with h | h
    · exact hg.1 y h
    · exact hf.1 y h
  obtain ⟨S, hS, hlen, hview, hrec⟩ := hf.2 ω s R hfix hq
  have hfix₁ : DataFixed dc (ω.killSrcs ys) := hfix.killSrcs hf.1
  obtain ⟨T, hT, hTlen, hTQ⟩ := collect_all g n'
    (fun s₁ s' ↦ ((ω.killSrcs ys).killSrcs ys').clean s'.quantum =
        ((ω.killSrcs ys).killSrcs ys').view
          ((1 / (n' : ℂ)) • (G' * ((1 / (n : ℂ)) • (G * R * Gᴴ)) * G'ᴴ)) ∧
      ∀ (reg : CReg) (i : Nat), (i, reg) ∉ cells' → s'.records reg i = s₁.records reg i) S
    (fun s₁ hs₁ ↦ by
      obtain ⟨S₁, h1, h2, h3, h4⟩ := hg.2 (ω.killSrcs ys) s₁ _ hfix₁ (hview s₁ hs₁)
      exact ⟨S₁, h1, h2, fun s' hs' ↦ ⟨h3 s' hs', h4 s' hs'⟩⟩)
  refine ⟨T, ?_, by rw [hTlen, hlen], fun s' hs' ↦ ?_, fun s' hs' reg i hi ↦ ?_⟩
  · simp only [hS, follow]
    exact hT
  · obtain ⟨s₁, -, hq', -⟩ := hTQ s' hs'
    rw [Wiring.killSrcs_append, hq']
    congr 1
    simp only [Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.mul_assoc, Nat.cast_mul]
    congr 1
    rw [one_div_mul_one_div, mul_comm]
  · obtain ⟨s₁, hs₁, -, hr⟩ := hTQ s' hs'
    rw [hr reg i (fun h ↦ hi (List.mem_append_right _ h)),
      hrec s₁ hs₁ reg i (fun h ↦ hi (List.mem_append_left _ h))]

/-- **A loop whose trips act**: `n` branches per trip, the trips' operators multiplied, the last
trip's on the left. -/
theorem acts_runIndices {body : Nat → Step (Density lw)} {n : Nat} {G : Nat → Density lw}
    {ys : Nat → List (Fin lw)} {cells : Nat → List (Nat × CReg)} :
    ∀ is : List Nat, (∀ i ∈ is, Acts dc (body i) n (G i) (ys i) (cells i)) →
      Acts dc (runIndices body is) (n ^ is.length) (is.map G).reverse.prod
        (is.map ys).reverse.flatten (is.flatMap cells)
  | [], _ => by
      have e : runIndices body [] = pureStep := funext fun s ↦ rfl
      rw [e]
      exact acts_pure
  | i :: is, h => by
      have h1 := h i (List.mem_cons_self ..)
      have ih := acts_runIndices is (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
      have e : runIndices body (i :: is) = fun s ↦ follow (body i s) (runIndices body is) :=
        funext fun s ↦ rfl
      have e1 : n ^ (i :: is).length = n * n ^ is.length := by
        rw [List.length_cons, pow_succ, mul_comm]
      have e2 : ((i :: is).map G).reverse.prod = (is.map G).reverse.prod * G i := by
        simp [List.prod_append]
      have e3 : ((i :: is).map ys).reverse.flatten = (is.map ys).reverse.flatten ++ ys i := by
        simp
      have e4 : (i :: is).flatMap cells = cells i ++ is.flatMap cells := by simp
      rw [e, e1, e2, e3, e4]
      exact acts_follow h1 ih

/-- Trips that do nothing are dropped. -/
theorem runIndices_filter {α : Type*} (body : Nat → Step α) (sel : Nat → Bool)
    (h : ∀ i, sel i = false → body i = pureStep) :
    ∀ is : List Nat, runIndices body is = runIndices body (is.filter sel)
  | [] => rfl
  | i :: is => by
      funext s
      have ih := runIndices_filter body sel h is
      cases hs : sel i
      · rw [List.filter_cons_of_neg (by simp [hs])]
        show follow (body i s) (runIndices body is) = _
        rw [h i hs, ← ih]
        exact follow_single s _
      · rw [List.filter_cons_of_pos (by simp [hs])]
        show follow (body i s) (runIndices body is) =
          follow (body i s) (runIndices body (is.filter sel))
        rw [ih]

/-! ## ppmc's `CX` as steps -/

/-- ppmc's `CX(c, t)` as steps: `R(Z_c X_t)`, `R(Z_c)` and `Z_c`, `R(X_t)` and `X_t`. -/
def cxSteps (c t : LFactor) (a₀ a₁ a₂ : GExpr) (r₀ r₁ r₂ r₃ r₄ r₅ : CSite) : List PStep :=
  [.inj [.data c, .data t] a₀ r₀ r₁ false, .inj [.data c] a₁ r₂ r₃ true,
    .inj [.data t] a₂ r₄ r₅ true]

theorem fusedLeaves_cx (c t : LFactor) (a₀ a₁ a₂ : GExpr) (r₀ r₁ r₂ r₃ r₄ r₅ : CSite) :
    fusedLeaves .cx c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =
      stepsLeaves (cxSteps c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) := by
  simp [fusedLeaves, stepsLeaves, cxSteps, PStep.leaves]

/-- **The `CX` pattern's operator**: `Π₊(A) + Π₋(A) B`, `A` the control's word and `B` the
target's (`injections_cx`). -/
theorem cx_stepsOp {ctx : VContext} {c t : LFactor} {wc wt : Word} (a₀ a₁ a₂ : GExpr)
    (r₀ r₁ r₂ r₃ r₄ r₅ : CSite) (hc : vWord dc lw k ctx (.data c) = some wc)
    (ht : vWord dc lw k ctx (.data t) = some wt)
    (hA : product lw [wc] * product lw [wc] = 1) (hB : product lw [wt] * product lw [wt] = 1)
    (hAB : product lw [wt] * product lw [wc] = product lw [wc] * product lw [wt]) :
    stepsOp dc lw k ctx (cxSteps c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅) =
      eigP (product lw [wc]) + eigM (product lw [wc]) * product lw [wt] := by
  rw [← injections_cx hA hB hAB]
  simp only [stepsOp, PStep.op, cxSteps, vWords_one hc, vWords_one ht, vWords_two hc ht,
    Option.getD_some, product_pair, Matrix.one_mul, Matrix.mul_assoc]

/-! ## The trips' operators -/

theorem prod_reverse_of_commute {M : Type*} [Monoid M] :
    ∀ l : List M, (∀ a ∈ l, ∀ b ∈ l, a * b = b * a) → l.reverse.prod = l.prod
  | [], _ => rfl
  | a :: l, h => by
      rw [List.reverse_cons, List.prod_append, List.prod_singleton, List.prod_cons,
        prod_reverse_of_commute l (fun x hx y hy ↦
          h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]
      exact ((Commute.list_prod_right l a (fun b hb ↦
        h a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb))).eq).symm

/-- **The trips of a fan-out multiply to one controlled product** (`fan_op`): the operators
`Π₊(A) + Π₋(A) B i`, the last trip's on the left, are `Π₊(A) + Π₋(A) ∏ B i` in trip order, for
`B`s that commute with `A` and with each other. -/
theorem fan_revProd {A : Density lw} (hA : A * A = 1) (B : Nat → Density lw) (is : List Nat)
    (hBA : ∀ i ∈ is, B i * A = A * B i) (hBB : ∀ i ∈ is, ∀ j ∈ is, B i * B j = B j * B i) :
    (is.map fun i ↦ eigP A + eigM A * B i).reverse.prod = eigP A + eigM A * (is.map B).prod := by
  have e : (is.map fun i ↦ eigP A + eigM A * B i).reverse =
      (is.map B).reverse.map fun C ↦ eigP A + eigM A * C := by
    rw [← List.map_reverse, ← List.map_reverse, List.map_map]
    rfl
  rw [e, fan_op hA _ (fun C hC ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hC)
      exact hBA i hi),
    prod_reverse_of_commute _ (fun a ha b hb ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      exact hBB i hi j hj)]

/-- Commuting involutions multiply to an involution. -/
theorem prod_sq_of_commute {M : Type*} [Monoid M] :
    ∀ l : List M, (∀ a ∈ l, a * a = 1) → (∀ a ∈ l, ∀ b ∈ l, a * b = b * a) →
      l.prod * l.prod = 1
  | [], _, _ => by simp
  | a :: l, h1, h2 => by
      have ih := prod_sq_of_commute l (fun x hx ↦ h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy ↦ h2 x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      have hc : a * l.prod = l.prod * a := (Commute.list_prod_right l a (fun b hb ↦
        h2 a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb))).eq
      rw [List.prod_cons, mul_assoc, ← mul_assoc l.prod, ← hc, mul_assoc, ih, mul_one,
        h1 a (List.mem_cons_self ..)]

/-- Commuting Hermitian operators multiply to a Hermitian operator. -/
theorem prod_conjTranspose_of_commute :
    ∀ l : List (Density lw), (∀ a ∈ l, aᴴ = a) → (∀ a ∈ l, ∀ b ∈ l, a * b = b * a) →
      (l.prod)ᴴ = l.prod
  | [], _, _ => by simp
  | a :: l, h1, h2 => by
      have ih := prod_conjTranspose_of_commute l (fun x hx ↦ h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy ↦ h2 x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
      have hc : a * l.prod = l.prod * a := (Commute.list_prod_right l a (fun b hb ↦
        h2 a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb))).eq
      rw [List.prod_cons, Matrix.conjTranspose_mul, ih, h1 a (List.mem_cons_self ..), hc]

/-- A product of words is the product of its words' operators. -/
theorem product_map (ws : List Word) : product lw ws = (ws.map fun w ↦ product lw [w]).prod := by
  induction ws with
  | nil => simp [product]
  | cons w ws ih => rw [product_cons, ih, List.map_cons, List.prod_cons]

end FormalRV.Compile.Passes.Fusion

open FormalRV.Compile.Passes.Fusion in
#verify_clean fan_op
open FormalRV.Compile.Passes.Fusion in
#verify_clean acts_runIndices
open FormalRV.Compile.Passes.Fusion in
#verify_clean cx_stepsOp
open FormalRV.Compile.Passes.Fusion in
#verify_clean fan_revProd
