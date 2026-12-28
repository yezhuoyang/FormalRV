import FormalRV.Compile.Passes.Fuse.FuseSource

/-!
# Fused patterns as steps

A fused pattern's source side is a list of steps (`PStep`): `|Y+⟩` injections on data axes, as ppmc
writes a quarter rotation, and frames.  `steps_run` runs any such list into its branches
(`stepsBranches`); on each, with the ports' carriers killed, the state cleans to the view of
`4⁻ⁿ · Q R Q†` (`stepsBranches_view`), `Q` the steps' operator (`stepsOp`), every other record cell
unchanged (`stepsBranches_records`).  The fusions then only need `Q`: `pair_op` for
`fuse-cx-pair`.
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
open FormalRV.PauliRotation (projHalf)
open FormalRV.PPM.Prog (PKind)
open FormalRV.Shor.Program.GateLang (GExpr)
open FormalRV.QParamQEC.Syntax (LFactor)

variable {dc lw k : Nat}

/-! ## One injection and one frame under the branch relation -/

/-- **One injection under the branch relation**: if the state cleans to the view of `R`, each of
its four branches, the port's carrier killed, cleans to the view of `¼ · Q R Q†`. -/
theorem inj_view {P : Density lw} (hP : P * P = 1) (hPh : Pᴴ = P) {y : Fin lw}
    (hPy : OffWire lw y P) (W : Fin 1 → Fin lw) (hW : W 0 = y) (u : Bool) (ra rb : Nat × CReg)
    {ω : Wiring lw lw} (hd : ∀ w, ¬ ω.Live w → OffWire lw w P)
    (hlift : (ω.killSrcs [y]).Lifts (injQ P u) (injQ P u))
    {s : State (Density lw)} {R : Density lw} (hq : ω.clean s.quantum = ω.view R) (x z : Bool) :
    (ω.killSrcs [y]).clean (injOut P y W ra rb u s x z).quantum =
      (ω.killSrcs [y]).view ((1 / 4 : ℂ) • (injQ P u * R * (injQ P u)ᴴ)) := by
  have hQ : ∀ w, ¬ ω.Live w → OffWire lw w (injQ P u) := fun w hw ↦ offWire_Q w (hd w hw) _
  rw [injOut_quantum hP hPh hPy W, Wiring.clean_killSrcs]
  change ω.clean (reset0 lw y (List.foldr (reset0 lw) _ [])) = _
  rw [List.foldr_nil, inject_density' y hP hPy W hW x z u, Wiring.clean_smul,
    ω.clean_conj hQ (fun w hw ↦ OffWire.conjTranspose (hQ w hw)),
    show ω.clean (reset0 lw y s.quantum) = _ from ω.clean_resets_view [y] hq, Wiring.view_smul,
    (ω.killSrcs _).lifts_conj hlift ((ω.killSrcs _).lifts_conjTranspose hlift)]

/-- **A frame under the branch relation.** -/
theorem frame_view {F : Density lw} {ω : Wiring lw lw} (hd : ∀ w, ¬ ω.Live w → OffWire lw w F)
    (hlift : ω.Lifts F F) {ρ : Density lw} {R : Density lw} (hq : ω.clean ρ = ω.view R) :
    ω.clean (F * ρ * Fᴴ) = ω.view (F * R * Fᴴ) := by
  rw [ω.clean_conj hd (fun w hw ↦ OffWire.conjTranspose (hd w hw)), hq,
    ω.lifts_conj hlift (ω.lifts_conjTranspose hlift)]

/-! ## Data words -/

/-- Words on data wires. -/
def DataWords (dc lw : Nat) (words : List Word) : Prop := ∀ w ∈ words, w.2 < dc ∧ w.2 < lw

/-- The data wires carry themselves. -/
def DataFixed (dc : Nat) (ω : Wiring lw lw) : Prop :=
  ∀ (v : Nat) (hv : v < lw), v < dc → ω.src ⟨v, hv⟩ = some ⟨v, hv⟩

theorem offWire_product {y : Fin lw} :
    ∀ {words : List Word}, (∀ w ∈ words, w.2 < lw ∧ w.2 ≠ y.val) → OffWire lw y (product lw words)
  | [], _ => by simpa [product] using OffWire.one
  | v :: vs, h => by
      simp only [product, List.map_cons, List.prod_cons]
      refine OffWire.mul ?_ (offWire_product (fun w hw ↦ h w (List.mem_cons_of_mem _ hw)))
      obtain ⟨hv, hne⟩ := h v (List.mem_cons_self ..)
      have e := signedMatrix_logicalWord lw v.1 ⟨v.2, hv⟩
      simp only at e
      rw [e]
      exact WireView.offWire_wireOp (fun hh ↦ hne (congrArg Fin.val hh)) _

theorem DataFixed.killSrcs {ω : Wiring lw lw} (h : DataFixed dc ω) {ys : List (Fin lw)}
    (hys : ∀ y ∈ ys, dc ≤ y.val) : DataFixed dc (ω.killSrcs ys) := by
  intro v hv hvd
  rw [Wiring.killSrcs_src, h v hv hvd]
  simp only
  rw [ite_eq_right]
  intro hm
  have := hys _ hm
  simp only at this
  omega

theorem DataFixed.lifts {ω : Wiring lw lw} (h : DataFixed dc ω) {words : List Word}
    (hw : DataWords dc lw words) : ω.Lifts (product lw words) (product lw words) := by
  refine ω.lifts_product ?_
  induction words with
  | nil => exact .nil
  | cons v vs ih =>
      obtain ⟨hvd, hvl⟩ := hw v (List.mem_cons_self ..)
      exact .cons ⟨rfl, hvl, hvl, h v.2 hvl hvd⟩
        (ih (fun w hw' ↦ hw w (List.mem_cons_of_mem _ hw')))

theorem DataFixed.dead {ω : Wiring lw lw} (h : DataFixed dc ω) {words : List Word}
    (hw : DataWords dc lw words) : ∀ w, ¬ ω.Live w → OffWire lw w (product lw words) := by
  intro w hlive
  refine offWire_product (fun v hv ↦ ⟨(hw v hv).2, fun e ↦ hlive ?_⟩)
  obtain ⟨hvd, hvl⟩ := hw v hv
  refine ⟨⟨v.2, hvl⟩, ?_⟩
  rw [h v.2 hvl hvd]
  exact congrArg some (Fin.ext e)

theorem offWire_product_port {words : List Word} (hw : DataWords dc lw words) {y : Fin lw}
    (hy : dc ≤ y.val) : OffWire lw y (product lw words) :=
  offWire_product (fun v hv ↦ ⟨(hw v hv).2, by have := (hw v hv).1; omega⟩)

/-! ## Patterns of injections and frames -/

/-- One step of a fused pattern on the source side: a `|Y+⟩` injection on the axis `ops` at the
port `a`, writing `ra rb`, with an unconditional frame when `u` (a quarter, as ppmc writes it);
or a frame. -/
inductive PStep where
  | inj (ops : List Operand) (a : GExpr) (ra rb : CSite) (u : Bool)
  | frame (ops : List Operand)

def PStep.leaves : PStep → List VLeaf
  | .inj ops a ra rb u => injectLeaves ops a ra rb u
  | .frame ops => [.frame ops]

def stepsLeaves (steps : List PStep) : List VLeaf := steps.flatMap PStep.leaves

def PStep.injs : PStep → Nat
  | .inj .. => 1
  | .frame _ => 0

def injCount : List PStep → Nat
  | [] => 0
  | st :: rest => st.injs + injCount rest

variable (dc lw k) in
/-- The step's operator on the data. -/
noncomputable def PStep.op (ctx : VContext) : PStep → Density lw
  | .inj ops _ _ _ u => injQ (product lw ((vWords dc lw k ctx ops).getD [])) u
  | .frame ops => product lw ((vWords dc lw k ctx ops).getD [])

variable (dc lw k) in
/-- The steps' operator on the data, the first step rightmost. -/
noncomputable def stepsOp (ctx : VContext) : List PStep → Density lw
  | [] => 1
  | st :: rest => stepsOp ctx rest * st.op dc lw k ctx

variable (dc lw k) in
/-- What a step needs: data words, an involution for an injection, its port in the register, its
two records apart. -/
def PStep.OK (ctx : VContext) : PStep → Prop
  | .inj ops a ra rb _ => ∃ words, vWords dc lw k ctx ops = some words ∧ DataWords dc lw words ∧
      product lw words * product lw words = 1 ∧ (product lw words)ᴴ = product lw words ∧
      dc + ctx.eval a + 1 ≤ lw ∧ ¬ (rb.reg = ra.reg ∧ ctx.eval rb.idx = ctx.eval ra.idx)
  | .frame ops => ∃ words, vWords dc lw k ctx ops = some words ∧ DataWords dc lw words

/-- The cells a step writes. -/
def PStep.cells (ctx : VContext) : PStep → List (Nat × CReg)
  | .inj _ _ ra rb _ => [(ctx.eval ra.idx, ra.reg), (ctx.eval rb.idx, rb.reg)]
  | .frame _ => []

variable (dc lw k) in
/-- A step's branches. -/
noncomputable def PStep.branches (ctx : VContext) :
    PStep → State (Density lw) → List (State (Density lw))
  | .inj ops a ra rb u, s =>
      if h : dc + ctx.eval a + 1 ≤ lw then
        [false, true].flatMap fun x ↦ [false, true].map fun z ↦
          injOut (product lw ((vWords dc lw k ctx ops).getD [])) ⟨dc + ctx.eval a, by omega⟩
            (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval a) _ h)
            (ctx.eval ra.idx, ra.reg) (ctx.eval rb.idx, rb.reg) u s x z
      else []
  | .frame ops, s =>
      [{ s with quantum := frameIf (product lw ((vWords dc lw k ctx ops).getD [])) true s.quantum }]

variable (dc lw k) in
/-- The steps' branches. -/
noncomputable def stepsBranches (ctx : VContext) :
    List PStep → State (Density lw) → List (State (Density lw))
  | [], s => [s]
  | st :: rest, s => (st.branches dc lw k ctx s).flatMap (stepsBranches ctx rest)

variable (dc lw) in
/-- The steps' ports, the last one first. -/
def stepsPorts (ctx : VContext) : List PStep → List (Fin lw)
  | [] => []
  | .inj _ a _ _ _ :: rest =>
      if h : dc + ctx.eval a < lw then stepsPorts ctx rest ++ [⟨dc + ctx.eval a, h⟩]
      else stepsPorts ctx rest
  | .frame _ :: rest => stepsPorts ctx rest

/-- **Steps, run.** -/
theorem steps_run (ctx : VContext) :
    ∀ (steps : List PStep), (∀ st ∈ steps, st.OK dc lw k ctx) → ∀ s : State (Density lw),
      runBase dc lw k ctx (stepsLeaves steps) s = .ok (stepsBranches dc lw k ctx steps s)
  | [], _, s => rfl
  | .inj ops a ra rb u :: rest, hok, s => by
      obtain ⟨words, hw, -, -, -, ha, hab⟩ := hok _ (List.mem_cons_self ..)
      have ih := steps_run ctx rest (fun st hst ↦ hok st (List.mem_cons_of_mem _ hst))
      simp only [stepsLeaves, List.flatMap_cons, PStep.leaves] at ih ⊢
      rw [runBase_inject ctx ops words a ra rb u _ hw ha hab s, collect_map_ok _ _ ih]
      simp only [stepsBranches, PStep.branches, dite_eq_left ha, hw, Option.getD_some]
  | .frame ops :: rest, hok, s => by
      obtain ⟨words, hw, -⟩ := hok _ (List.mem_cons_self ..)
      have ih := steps_run ctx rest (fun st hst ↦ hok st (List.mem_cons_of_mem _ hst))
      simp only [stepsLeaves, List.flatMap_cons, PStep.leaves, List.cons_append,
        List.nil_append] at ih ⊢
      simp only [runBase, vBase, frame_step ctx ops words hw, follow_single, ih, stepsBranches,
        PStep.branches, hw, Option.getD_some, List.flatMap_cons, List.flatMap_nil,
        List.append_nil]

theorem stepsBranches_length (ctx : VContext) :
    ∀ (steps : List PStep), (∀ st ∈ steps, st.OK dc lw k ctx) → ∀ s : State (Density lw),
      (stepsBranches dc lw k ctx steps s).length = 4 ^ injCount steps
  | [], _, s => rfl
  | .inj ops a ra rb u :: rest, hok, s => by
      obtain ⟨words, hw, -, -, -, ha, -⟩ := hok _ (List.mem_cons_self ..)
      have ih := stepsBranches_length ctx rest (fun st hst ↦ hok st (List.mem_cons_of_mem _ hst))
      simp only [stepsBranches, PStep.branches, dite_eq_left ha]
      rw [length_flatMap_const _ _ (4 ^ injCount rest) (fun s' _ ↦ ih s')]
      simp only [injCount, PStep.injs, List.flatMap_cons, List.flatMap_nil, List.map_cons,
        List.map_nil, List.cons_append, List.nil_append, List.append_nil, List.length_cons,
        List.length_nil]
      ring
  | .frame ops :: rest, hok, s => by
      have ih := stepsBranches_length ctx rest (fun st hst ↦ hok st (List.mem_cons_of_mem _ hst))
      simp only [stepsBranches, PStep.branches, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ih, injCount, PStep.injs, Nat.zero_add]

theorem stepsBranches_records (ctx : VContext) :
    ∀ (steps : List PStep) (s : State (Density lw)) (reg : CReg) (i : Nat),
      (∀ st ∈ steps, (i, reg) ∉ st.cells ctx) →
      ∀ s' ∈ stepsBranches dc lw k ctx steps s, s'.records reg i = s.records reg i
  | [], s, reg, i, _, s', hs' => by
      simp only [stepsBranches, List.mem_singleton] at hs'
      rw [hs']
  | .inj ops a ra rb u :: rest, s, reg, i, hi, s', hs' => by
      simp only [stepsBranches, PStep.branches] at hs'
      split at hs'
      · obtain ⟨s₁, hs₁, hs'⟩ := List.mem_flatMap.mp hs'
        rw [mem_quad] at hs₁
        obtain ⟨x, z, rfl⟩ := hs₁
        have hc := hi _ (List.mem_cons_self ..)
        simp only [PStep.cells, List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
        rw [stepsBranches_records ctx rest _ reg i
            (fun st hst ↦ hi st (List.mem_cons_of_mem _ hst)) s' hs',
          injOut_records _ _ _ _ _ _ _ _ _ _ _ hc]
      · simp at hs'
  | .frame ops :: rest, s, reg, i, hi, s', hs' => by
      simp only [stepsBranches, PStep.branches, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at hs'
      rw [stepsBranches_records ctx rest _ reg i
        (fun st hst ↦ hi st (List.mem_cons_of_mem _ hst)) s' hs']

theorem stepsPorts_ge (ctx : VContext) :
    ∀ (steps : List PStep), ∀ y ∈ stepsPorts dc lw ctx steps, dc ≤ y.val
  | [], y, hy => by simp [stepsPorts] at hy
  | .inj _ a _ _ _ :: rest, y, hy => by
      simp only [stepsPorts] at hy
      split at hy
      · rcases List.mem_append.mp hy with hy | hy
        · exact stepsPorts_ge ctx rest y hy
        · simp only [List.mem_singleton] at hy
          rw [hy]
          exact Nat.le_add_right _ _
      · exact stepsPorts_ge ctx rest y hy
  | .frame _ :: rest, y, hy => stepsPorts_ge ctx rest y hy

/-- Every port of the steps is some injection's `dc + a`. -/
theorem stepsPorts_mem (ctx : VContext) :
    ∀ (steps : List PStep), ∀ y ∈ stepsPorts dc lw ctx steps,
      ∃ ops a ra rb u, PStep.inj ops a ra rb u ∈ steps ∧ y.val = dc + ctx.eval a
  | [], y, hy => by simp [stepsPorts] at hy
  | .inj ops a ra rb u :: rest, y, hy => by
      simp only [stepsPorts] at hy
      split at hy
      · rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨ops', a', ra', rb', u', hm, hv⟩ := stepsPorts_mem ctx rest y hy
          exact ⟨ops', a', ra', rb', u', List.mem_cons_of_mem _ hm, hv⟩
        · simp only [List.mem_singleton] at hy
          exact ⟨ops, a, ra, rb, u, List.mem_cons_self .., by rw [hy]⟩
      · obtain ⟨ops', a', ra', rb', u', hm, hv⟩ := stepsPorts_mem ctx rest y hy
        exact ⟨ops', a', ra', rb', u', List.mem_cons_of_mem _ hm, hv⟩
  | .frame _ :: rest, y, hy => by
      obtain ⟨ops', a', ra', rb', u', hm, hv⟩ := stepsPorts_mem ctx rest y hy
      exact ⟨ops', a', ra', rb', u', List.mem_cons_of_mem _ hm, hv⟩

/-- **Steps under the branch relation**: every branch, with the ports' carriers killed, cleans to
the view of `4⁻ⁿ · Q R Q†`, `n` the injections and `Q` the steps' operator. -/
theorem stepsBranches_view (ctx : VContext) :
    ∀ (steps : List PStep), (∀ st ∈ steps, st.OK dc lw k ctx) →
    ∀ (ω : Wiring lw lw) (s : State (Density lw)) (R : Density lw), DataFixed dc ω →
      ω.clean s.quantum = ω.view R →
      ∀ s' ∈ stepsBranches dc lw k ctx steps s,
        (ω.killSrcs (stepsPorts dc lw ctx steps)).clean s'.quantum =
          (ω.killSrcs (stepsPorts dc lw ctx steps)).view ((1 / 4 ^ injCount steps : ℂ) •
            (stepsOp dc lw k ctx steps * R * (stepsOp dc lw k ctx steps)ᴴ))
  | [], _, ω, s, R, _, hq, s', hs' => by
      simp only [stepsBranches, List.mem_singleton] at hs'
      subst hs'
      simp [stepsPorts, Wiring.killSrcs, injCount, stepsOp, hq]
  | .inj ops a ra rb u :: rest, hok, ω, s, R, hfix, hq, s', hs' => by
      obtain ⟨words, hw, hdw, hsq, hh, ha, hab⟩ := hok _ (List.mem_cons_self ..)
      have hrest := fun st hst ↦ hok st (List.mem_cons_of_mem _ hst)
      simp only [stepsBranches, PStep.branches, dite_eq_left ha, hw, Option.getD_some] at hs'
      obtain ⟨s₁, hs₁, hs'⟩ := List.mem_flatMap.mp hs'
      rw [mem_quad] at hs₁
      obtain ⟨x, z, rfl⟩ := hs₁
      set y : Fin lw := ⟨dc + ctx.eval a, by omega⟩ with hy
      have hdy : dc ≤ y.val := Nat.le_add_right _ _
      have hfix₁ : DataFixed dc (ω.killSrcs [y]) :=
        hfix.killSrcs (fun y' hy' ↦ by simp only [List.mem_singleton] at hy'; rw [hy']; exact hdy)
      have hl := hfix₁.lifts hdw
      have hlift : (ω.killSrcs [y]).Lifts (injQ (product lw words) u) (injQ (product lw words) u) :=
        (ω.killSrcs [y]).lifts_add (lifts_eigP hl) ((ω.killSrcs [y]).lifts_smul _ (lifts_eigM hl))
      have h1 := inj_view hsq hh (offWire_product_port hdw hdy)
        (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval a) _ ha)
        (Fin.ext rfl) u (ctx.eval ra.idx, ra.reg) (ctx.eval rb.idx, rb.reg) (hfix.dead hdw) hlift
        hq x z
      have ih := stepsBranches_view ctx rest hrest (ω.killSrcs [y]) _ _ hfix₁ h1 s' hs'
      have hports : stepsPorts dc lw ctx (.inj ops a ra rb u :: rest) =
          stepsPorts dc lw ctx rest ++ [y] := by
        simp only [stepsPorts]
        rw [dite_eq_left (by omega)]
      rw [hports, Wiring.killSrcs_append, ih]
      congr 1
      simp only [stepsOp, PStep.op, hw, Option.getD_some, injCount, PStep.injs,
        Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      congr 1
      rw [pow_add, pow_one]
      field_simp
  | .frame ops :: rest, hok, ω, s, R, hfix, hq, s', hs' => by
      obtain ⟨words, hw, hdw⟩ := hok _ (List.mem_cons_self ..)
      have hrest := fun st hst ↦ hok st (List.mem_cons_of_mem _ hst)
      simp only [stepsBranches, PStep.branches, hw, Option.getD_some, List.flatMap_cons,
        List.flatMap_nil, List.append_nil] at hs'
      have h1 : ω.clean (frameIf (product lw words) true s.quantum) =
          ω.view (product lw words * R * (product lw words)ᴴ) :=
        frame_view (hfix.dead hdw) (hfix.lifts hdw) hq
      have ih := stepsBranches_view ctx rest hrest ω _ _ hfix h1 s' hs'
      rw [show stepsPorts dc lw ctx (.frame ops :: rest) = stepsPorts dc lw ctx rest from rfl, ih]
      simp only [stepsOp, PStep.op, hw, Option.getD_some, injCount, PStep.injs, Nat.zero_add,
        Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ## `fuse-cx-pair` -/

theorem product_cons (w : Word) (ws : List Word) :
    product lw (w :: ws) = product lw [w] * product lw ws := by
  simp [product]

/-- `fuse-cx-pair`'s steps: `R(Z_c X_t)`, the frame `Z_c`, `R(X_t)` and `X_t`, `R(Z_c X_u)`,
`R(X_u)` and `X_u`. -/
def pairSteps (c t u : LFactor) (p : Trio) (a₃ : GExpr) (r₆ r₇ : CSite) : List PStep :=
  [.inj [.data c, .data t] p.a₀ p.r₀ p.r₁ false, .frame [.data c],
    .inj [.data t] p.a₁ p.r₂ p.r₃ true, .inj [.data c, .data u] p.a₂ p.r₄ p.r₅ false,
    .inj [.data u] a₃ r₆ r₇ true]

theorem pairLeaves_eq (c t u : LFactor) (p : Trio) (a₃ : GExpr) (r₆ r₇ : CSite) :
    pairLeaves c t u p a₃ r₆ r₇ = stepsLeaves (pairSteps c t u p a₃ r₆ r₇) := rfl

section pairAlgebra

variable {n : Nat}

/-- `a · 1 + b · P`. -/
noncomputable def lin1 (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (a b : ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := a • 1 + b • P

theorem lin1_comm {P P' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : P * P' = P' * P)
    (a b c d : ℂ) : lin1 P a b * lin1 P' c d = lin1 P' c d * lin1 P a b := by
  simp only [lin1, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, h]
  module

theorem injQ_lin1 (P : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (u : Bool) :
    injQ P u = lin1 P ((1 + injPhase u) / 2) ((1 - injPhase u) / 2) := by
  simp only [injQ, eigP, eigM, lin1]
  module

theorem injQ_comm {P P' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (h : P * P' = P' * P)
    (u u' : Bool) : injQ P u * injQ P' u' = injQ P' u' * injQ P u := by
  rw [injQ_lin1, injQ_lin1]
  exact lin1_comm h _ _ _ _

theorem injQ_true_sq {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hA : A * A = 1) :
    injQ A true * injQ A true = A := by
  simp only [injQ, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    eigP_idem hA, eigM_idem hA, eigP_eigM hA, eigM_eigP hA, smul_zero, add_zero, zero_add,
    smul_smul, injPhase, ite_true]
  rw [show -Complex.I * -Complex.I = (-1 : ℂ) by rw [neg_mul_neg, Complex.I_mul_I],
    neg_one_smul, ← sub_eq_add_neg, eigP_sub_eigM]

/-- **ppmc's `CX(c,t) CX(c,u)` with the `Z_c` quarters merged**: the steps `R(A B)`, `A`,
`R(B)` + `B`, `R(A C)`, `R(C)` + `C` are `Π₊(A) + Π₋(A) B C`. -/
theorem pair_op {A B C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hA : A * A = 1) (hB : B * B = 1)
    (hC : C * C = 1) (hAB : B * A = A * B) (hAC : C * A = A * C) (hBC : C * B = B * C) :
    1 * injQ C true * injQ (A * C) false * injQ B true * A * injQ (A * B) false =
      eigP A + eigM A * (B * C) := by
  have e1 : injQ B true * injQ A true = injQ A true * injQ B true :=
    injQ_comm hAB true true
  have e2 : injQ (A * C) false * injQ A true = injQ A true * injQ (A * C) false :=
    injQ_comm (by rw [Matrix.mul_assoc, hAC]) false true
  have cxB := injections_cx hA hB hAB
  have cxC := injections_cx hA hC hAC
  calc 1 * injQ C true * injQ (A * C) false * injQ B true * A * injQ (A * B) false
      = injQ C true * (injQ (A * C) false * (injQ B true * (injQ A true * injQ A true) *
          injQ (A * B) false)) := by
        rw [injQ_true_sq hA]; simp only [Matrix.one_mul, Matrix.mul_assoc]
    _ = injQ C true * (injQ (A * C) false * (injQ A true * (injQ B true * (injQ A true *
          injQ (A * B) false)))) := by
        rw [← Matrix.mul_assoc (injQ B true) (injQ A true), e1]
        simp only [Matrix.mul_assoc]
    _ = injQ C true * (injQ A true * injQ (A * C) false) * (eigP A + eigM A * B) := by
        rw [cxB, ← Matrix.mul_assoc (injQ (A * C) false), e2]
        simp only [Matrix.mul_assoc]
    _ = (eigP A + eigM A * C) * (eigP A + eigM A * B) := by
        rw [cxC]
    _ = eigP A + eigM A * (B * C) := by
        have hCm : C * eigM A = eigM A * C := by
          simp only [eigM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
            Matrix.mul_one, Matrix.one_mul, hAC]
        have hCp : C * eigP A = eigP A * C := by
          simp only [eigP, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
            Matrix.mul_one, Matrix.one_mul, hAC]
        have t1 : eigP A * (eigM A * B) = 0 := by
          rw [← Matrix.mul_assoc, eigP_eigM hA, Matrix.zero_mul]
        have t2 : eigM A * C * eigP A = 0 := by
          rw [Matrix.mul_assoc, hCp, ← Matrix.mul_assoc, eigM_eigP hA, Matrix.zero_mul]
        have t3 : eigM A * C * (eigM A * B) = eigM A * (B * C) := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc C, hCm, Matrix.mul_assoc,
            ← Matrix.mul_assoc (eigM A) (eigM A), eigM_idem hA, hBC]
        rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, eigP_idem hA, t1, t2, t3, add_zero,
          zero_add]


end pairAlgebra

end FormalRV.Compile.Passes.Fusion
