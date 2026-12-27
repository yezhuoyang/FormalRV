import FormalRV.Compile.Passes.Fuse.FuseSteps
import FormalRV.Compile.Passes.Ccz.CczAlgebra
import FormalRV.Compile.Passes.Ccz.CczKind
import FormalRV.Compile.Passes.Fuse.FuseWeights

/-!
# `fuse-ccz` on the source side (docs §8.12)

The fused leaf `ccz a b c us ns` means ppmc's pattern (`Select.cczGItems`, run by
`SelectSound.runGItems`): seven `|T⟩` injections, each a head (prepare `|T⟩`, measure `P ⊗ Z` and
`X`, the frame on the second outcome) and the quarter its first outcome guards, the fourth to
sixth followed by a quarter and its frame.

* `runK`: leaves, then a continuation; `runK_thead`, `runK_inject`: a head and a quarter run into
  four branches each.
* `TBits`, `tbitsL`: a unit's outcomes, in the order a run lists them; `TUnitV.out`: its branch.
* `runGItems_tItems`: a unit runs into its branches; `runGItems_units`: units run into the
  tuples of their outcomes (`prodL`).
* `out_view`: under the branch relation, a unit's branch is `w · T R T†` (`T†` for a negative
  unit), `w = ¼`, `1/16` when the guarded quarter runs, and `¼` more for a trailing quarter;
  `units_view`: the units' branches.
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
open FormalRV.Compile.PreparationExecution (ket arity)
open FormalRV.Compile.Passes.Layout (prodL prodEval)

variable {dc lw k : Nat}

/-! ## Results of runs -/

theorem collect_append_ccz {α : Type*} (f : Step α) :
    ∀ (L₁ L₂ : List (State α)), collect f (L₁ ++ L₂) =
      match collect f L₁ with
      | .error e => .error e
      | .ok o₁ => match collect f L₂ with
        | .error e => .error e
        | .ok o₂ => .ok (o₁ ++ o₂)
  | [], L₂ => by
      simp only [List.nil_append, collect]
      cases collect f L₂ <;> rfl
  | s :: L₁, L₂ => by
      simp only [List.cons_append, collect]
      rw [collect_append_ccz f L₁ L₂]
      cases f s <;> cases collect f L₁ <;> cases collect f L₂ <;> simp

/-- A run over mapped states, each continued into a list, is a run over the lists. -/
theorem collect_bind_ccz {α β : Type*} (g h : Step α) (φ : β → State α)
    (F : β → List (State α)) (hg : ∀ b, g (φ b) = collect h (F b)) :
    ∀ A : List β, collect g (A.map φ) = collect h (A.flatMap F)
  | [] => rfl
  | b :: A => by
      rw [List.map_cons, List.flatMap_cons, collect_append_ccz, ← collect_bind_ccz g h φ F hg A,
        ← hg b]
      rfl

/-! ## Leaves, then a continuation -/

variable (dc lw k) in
/-- Leaves, then the continuation `g`. -/
noncomputable def runK (ctx : VContext) : List VLeaf → Step (Density lw) → Step (Density lw)
  | [], g => g
  | l :: ls, g => fun s ↦ follow (vBase dc lw k ctx l s) (runK ctx ls g)

theorem runGItems_leaves (ctx : VContext) :
    ∀ (ls : List VLeaf) (rest : List GItem),
      runGItems dc lw k ctx (ls.map .leaf ++ rest) = runK dc lw k ctx ls (runGItems dc lw k ctx rest)
  | [], _ => rfl
  | l :: ls, rest => by
      funext s
      simp only [List.map_cons, List.cons_append, runGItems, runK, runGItems_leaves ctx ls rest]

theorem runBase_runK (ctx : VContext) :
    ∀ ls : List VLeaf, runBase dc lw k ctx ls = runK dc lw k ctx ls pureStep
  | [] => rfl
  | l :: ls => by
      funext s
      simp only [runBase, runK, runBase_runK ctx ls]

theorem runGItems_guard (ctx : VContext) (site : CSite) (ls : List VLeaf) (rest : List GItem)
    (s : State (Density lw)) :
    runGItems dc lw k ctx (.guard site ls :: rest) s =
      follow (if s.records site.reg (ctx.eval site.idx) then runBase dc lw k ctx ls s
        else pureStep s) (runGItems dc lw k ctx rest) := rfl

/-! ## A `|T⟩` head and a `|Y+⟩` quarter, run -/

/-- A `|T⟩` injection's head: prepare the port, measure `ops ⊗ Z` and `X`, the frame on the
second outcome. -/
def tHeadLeaves (ops : List Operand) (a : GExpr) (ra rb : CSite) : List VLeaf :=
  [.prepare .tState a, .measure (ops ++ [.port a .z]) ra, .measure [.port a .x] rb,
    .condFrame rb ops]

/-- A branch of a `|T⟩` head: outcomes `x` of `P ⊗ Z_a` into `ra`, `z` of `X_a` into `rb`. -/
noncomputable def tOut (P : Density lw) (y : Fin lw) (W : Fin (arity .tState) → Fin lw)
    (ra rb : Nat × CReg) (s : State (Density lw)) (x z : Bool) : State (Density lw) :=
  { (s.write ra.2 ra.1 x).write rb.2 rb.1 z with
    quantum := frameIf P z
      (projHalf (wireOp lw y (FormalRV.BQCode.Pauli.X).toMatrix) z *
        (projHalf (P * wireOp lw y (FormalRV.BQCode.Pauli.Z).toMatrix) x *
          prepW lw W (fun p ↦ ket .tState (bits.symm p)) s.quantum *
          projHalf (P * wireOp lw y (FormalRV.BQCode.Pauli.Z).toMatrix) x) *
        projHalf (wireOp lw y (FormalRV.BQCode.Pauli.X).toMatrix) z) }

/-- **A `|T⟩` head, run.** -/
theorem runK_thead (ctx : VContext) (ops : List Operand) (words : List Word) (a : GExpr)
    (ra rb : CSite) (g : Step (Density lw))
    (hops : vWords dc lw k ctx ops = some words) (hy : dc + ctx.eval a + 1 ≤ lw)
    (hab : ¬ (rb.reg = ra.reg ∧ ctx.eval rb.idx = ctx.eval ra.idx)) (s : State (Density lw)) :
    runK dc lw k ctx (tHeadLeaves ops a ra rb) g s =
      collect g ([false, true].flatMap fun x ↦ [false, true].map fun z ↦
        tOut (product lw words) ⟨dc + ctx.eval a, by omega⟩
          (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval a)
            (arity .tState) hy)
          (ctx.eval ra.idx, ra.reg) (ctx.eval rb.idx, rb.reg) s x z) := by
  have hy' : dc + ctx.eval a < lw := by omega
  have hw1 : vWords dc lw k ctx (ops ++ [.port a .z]) =
      some (words ++ [(.z, dc + ctx.eval a)]) :=
    vWords_append ctx ops _ words _ hops (vWords_port ctx a .z hy')
  have hw2 := vWords_port (k := k) ctx a .x hy'
  have hcar : FormalRV.Compile.CanonicalPreparation.carrier dc lw .tState (ctx.eval a) =
      some ⟨_, FormalRV.Compile.CanonicalPreparation.partition lw (dc + ctx.eval a)
        (arity .tState) hy⟩ := by
    unfold FormalRV.Compile.CanonicalPreparation.carrier
    rw [dite_eq_left (show dc + ctx.eval a + arity .tState ≤ lw from hy)]
  have hP1 : product lw (words ++ [(.z, dc + ctx.eval a)]) =
      product lw words * wireOp lw ⟨dc + ctx.eval a, hy'⟩ (FormalRV.BQCode.Pauli.Z).toMatrix := by
    rw [product_append]
    exact congrArg _ (product_port (lw := lw) .z ⟨dc + ctx.eval a, hy'⟩)
  have hP2 : product lw [(.x, dc + ctx.eval a)] =
      wireOp lw ⟨dc + ctx.eval a, hy'⟩ (FormalRV.BQCode.Pauli.X).toMatrix := by
    exact product_port (lw := lw) .x ⟨dc + ctx.eval a, hy'⟩
  have hab' : ¬ (ra.reg = rb.reg ∧ ctx.eval ra.idx = ctx.eval rb.idx) :=
    fun h ↦ hab ⟨h.1.symm, h.2.symm⟩
  simp only [tHeadLeaves, runK, vBase, hcar, hw1, hw2,
    carrier_channel dc lw .tState (ctx.eval a) hy, follow_single, sourceMeasurement, sourcePlan,
    follow_ok_eq, hP1, hP2, condFrame_step ctx ops words hops]
  simp only [follow_single, collect_comp, ← collect_flatMap]
  congr 1
  simp [measuredState, State.write, tOut, hab', not_and_or.mp hab', frameIf]

/-- **A `|Y+⟩` quarter, run.** -/
theorem runK_inject (ctx : VContext) (ops : List Operand) (words : List Word) (a : GExpr)
    (ra rb : CSite) (u : Bool) (g : Step (Density lw))
    (hops : vWords dc lw k ctx ops = some words) (hy : dc + ctx.eval a + 1 ≤ lw)
    (hab : ¬ (rb.reg = ra.reg ∧ ctx.eval rb.idx = ctx.eval ra.idx)) (s : State (Density lw)) :
    runK dc lw k ctx (injectLeaves ops a ra rb u) g s =
      collect g ([false, true].flatMap fun x ↦ [false, true].map fun z ↦
        injOut (product lw words) ⟨dc + ctx.eval a, by omega⟩
          (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval a)
            (arity .yState) hy)
          (ctx.eval ra.idx, ra.reg) (ctx.eval rb.idx, rb.reg) u s x z) := by
  have hy' : dc + ctx.eval a < lw := by omega
  have hw1 : vWords dc lw k ctx (ops ++ [.port a .z]) =
      some (words ++ [(.z, dc + ctx.eval a)]) :=
    vWords_append ctx ops _ words _ hops (vWords_port ctx a .z hy')
  have hw2 := vWords_port (k := k) ctx a .x hy'
  have hcar : FormalRV.Compile.CanonicalPreparation.carrier dc lw .yState (ctx.eval a) =
      some ⟨_, FormalRV.Compile.CanonicalPreparation.partition lw (dc + ctx.eval a)
        (arity .yState) hy⟩ := by
    unfold FormalRV.Compile.CanonicalPreparation.carrier
    rw [dite_eq_left (show dc + ctx.eval a + arity .yState ≤ lw from hy)]
  have hP1 : product lw (words ++ [(.z, dc + ctx.eval a)]) =
      product lw words * wireOp lw ⟨dc + ctx.eval a, hy'⟩ (FormalRV.BQCode.Pauli.Z).toMatrix := by
    rw [product_append]
    exact congrArg _ (product_port (lw := lw) .z ⟨dc + ctx.eval a, hy'⟩)
  have hP2 : product lw [(.x, dc + ctx.eval a)] =
      wireOp lw ⟨dc + ctx.eval a, hy'⟩ (FormalRV.BQCode.Pauli.X).toMatrix := by
    exact product_port (lw := lw) .x ⟨dc + ctx.eval a, hy'⟩
  have hab' : ¬ (ra.reg = rb.reg ∧ ctx.eval ra.idx = ctx.eval rb.idx) :=
    fun h ↦ hab ⟨h.1.symm, h.2.symm⟩
  cases u <;>
  simp only [injectLeaves, List.cons_append, List.nil_append, List.append_nil, runK, vBase, hcar,
    hw1, hw2, carrier_channel dc lw .yState (ctx.eval a) hy, ite_true, ite_false,
    Bool.false_eq_true, follow_single, sourceMeasurement, sourcePlan, follow_ok_eq, hP1, hP2,
    condFrame_step ctx ops words hops] <;>
  simp only [frame_step ctx ops words hops, follow_single, collect_comp, ← collect_flatMap] <;>
  congr 1 <;>
  simp [measuredState, State.write, injOut, hab', not_and_or.mp hab', frameIf]

/-! ## A `|T⟩` head's branches -/

theorem tOut_quantum {P : Density lw} {y : Fin lw} (hPh : Pᴴ = P) (hPy : OffWire lw y P)
    (W : Fin (arity .tState) → Fin lw) (ra rb : Nat × CReg) (s : State (Density lw)) (x z : Bool) :
    (tOut P y W ra rb s x z).quantum =
      ((if z then P else 1) * (projHalf (wireOp lw y (FormalRV.BQCode.Pauli.X).toMatrix) z *
          projHalf (P * wireOp lw y (FormalRV.BQCode.Pauli.Z).toMatrix) x)) *
        prepW lw W (fun p ↦ ket .tState (bits.symm p)) s.quantum *
        ((if z then P else 1) * (projHalf (wireOp lw y (FormalRV.BQCode.Pauli.X).toMatrix) z *
          projHalf (P * wireOp lw y (FormalRV.BQCode.Pauli.Z).toMatrix) x))ᴴ := by
  have hZ : (wireOp lw y (FormalRV.BQCode.Pauli.Z).toMatrix)ᴴ =
      wireOp lw y (FormalRV.BQCode.Pauli.Z).toMatrix := wireOp_pauliZ_herm y
  have hX : (wireOp lw y (FormalRV.BQCode.Pauli.X).toMatrix)ᴴ =
      wireOp lw y (FormalRV.BQCode.Pauli.X).toMatrix := wireOp_pauliX_herm y
  have hPZ : (P * wireOp lw y (FormalRV.BQCode.Pauli.Z).toMatrix)ᴴ =
      P * wireOp lw y (FormalRV.BQCode.Pauli.Z).toMatrix := by
    rw [Matrix.conjTranspose_mul, hZ, hPh, hPy]
  cases z <;>
    simp [tOut, frameIf, Matrix.conjTranspose_mul, projHalf_conjTranspose hPZ,
      projHalf_conjTranspose hX, hPh, Matrix.mul_assoc]

theorem tOut_records (P : Density lw) (y : Fin lw) (W : Fin (arity .tState) → Fin lw)
    (ra rb : Nat × CReg) (s : State (Density lw)) (x z : Bool) (reg : CReg) (i : Nat)
    (h : (i, reg) ≠ ra ∧ (i, reg) ≠ rb) :
    (tOut P y W ra rb s x z).records reg i = s.records reg i := by
  obtain ⟨ha, hb⟩ := h
  simp only [tOut, State.write]
  rw [ite_eq_right (fun h' ↦ hb (Prod.ext h'.2 h'.1)), ite_eq_right (fun h' ↦ ha (Prod.ext h'.2 h'.1))]

theorem tOut_ra (P : Density lw) (y : Fin lw) (W : Fin (arity .tState) → Fin lw)
    (ra rb : Nat × CReg) (hab : ra ≠ rb) (s : State (Density lw)) (x z : Bool) :
    (tOut P y W ra rb s x z).records ra.2 ra.1 = x := by
  simp only [tOut, State.write]
  rw [ite_eq_right (fun h' ↦ hab (Prod.ext h'.2 h'.1))]
  simp

/-- The `T` a head leaves: `T` when its first outcome is `0`, `T†` when it is `1`; the unit's
operator, `T` or `T†`. -/
noncomputable abbrev tQ (P : Density lw) (x : Bool) : Density lw := eigP P + tPhase x • eigM P

/-- **A `|T⟩` head under the branch relation**: each of its four branches, the port's carrier
killed, cleans to the view of `¼ · T_x R T_x†`. -/
theorem t_view {P : Density lw} (hP : P * P = 1) (hPh : Pᴴ = P) {y : Fin lw}
    (hPy : OffWire lw y P) (W : Fin 1 → Fin lw) (hW : W 0 = y) (ra rb : Nat × CReg)
    {ω : Wiring lw lw} (hd : ∀ w, ¬ ω.Live w → OffWire lw w P)
    (hlift : ∀ x, (ω.killSrcs [y]).Lifts (tQ P x) (tQ P x))
    {s : State (Density lw)} {R : Density lw} (hq : ω.clean s.quantum = ω.view R) (x z : Bool) :
    (ω.killSrcs [y]).clean (tOut P y W ra rb s x z).quantum =
      (ω.killSrcs [y]).view ((1 / 4 : ℂ) • (tQ P x * R * (tQ P x)ᴴ)) := by
  have hQ : ∀ w, ¬ ω.Live w → OffWire lw w (tQ P x) := fun w hw ↦ offWire_Q w (hd w hw) _
  rw [tOut_quantum hPh hPy W, Wiring.clean_killSrcs]
  change ω.clean (reset0 lw y (List.foldr (reset0 lw) _ [])) = _
  rw [List.foldr_nil]
  erw [tinject_density y hP hPy W hW x z]
  rw [Wiring.clean_smul,
    ω.clean_conj hQ (fun w hw ↦ OffWire.conjTranspose (hQ w hw)),
    show ω.clean (reset0 lw y s.quantum) = _ from ω.clean_resets_view [y] hq, Wiring.view_smul,
    (ω.killSrcs _).lifts_conj (hlift x) ((ω.killSrcs _).lifts_conjTranspose (hlift x))]

/-- Killing more carriers keeps the branch relation. -/
theorem kill_view {ω : Wiring lw lw} {ρ R : Density lw} (h : ω.clean ρ = ω.view R)
    (ws : List (Fin lw)) : (ω.killSrcs ws).clean ρ = (ω.killSrcs ws).view R := by
  rw [Wiring.clean_killSrcs]
  exact ω.clean_resets_view ws h

/-! ## Units -/

/-- A `|T⟩` unit's outcomes: the head's `x z`; the guarded quarter's `q₀ q₁`, both `false` when
it does not run; the trailing quarter's `t₀ t₁`, both `false` when there is none. -/
structure TBits where
  x : Bool
  z : Bool
  q₀ : Bool
  q₁ : Bool
  t₀ : Bool
  t₁ : Bool
  deriving DecidableEq

/-- Two outcomes, in the order a run lists them. -/
def quadB : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

theorem quad_eq {γ : Type*} (F : Bool → Bool → γ) :
    ([false, true].flatMap fun x ↦ [false, true].map fun z ↦ F x z) =
      quadB.map fun p ↦ F p.1 p.2 := rfl

/-- A unit's outcomes, in the order a run lists them. -/
def tbitsL (neg : Bool) : List TBits :=
  quadB.flatMap fun h ↦ (if h.1 then quadB else [(false, false)]).flatMap fun q ↦
    (if neg then quadB else [(false, false)]).map fun t ↦ ⟨h.1, h.2, q.1, q.2, t.1, t.2⟩

/-- A branch's weight: `¼` for the head, `¼` for each quarter that runs. -/
noncomputable def tbWt (neg : Bool) (b : TBits) : ℂ :=
  (1 / 4) * (if b.x then 1 / 4 else 1) * (if neg then 1 / 4 else 1)

/-- A `|T⟩` unit, evaluated: its axis `P`; its head's port and records; its guarded quarter's;
its trailing quarter's, if any. -/
structure TUnitV (lw : Nat) where
  P : Density lw
  y : Fin lw
  W : Fin 1 → Fin lw
  ra : Nat × CReg
  rb : Nat × CReg
  yq : Fin lw
  Wq : Fin 1 → Fin lw
  qa : Nat × CReg
  qb : Nat × CReg
  tn : Option (Fin lw × (Fin 1 → Fin lw) × (Nat × CReg) × (Nat × CReg))

/-- The trailing quarter's branch `t`. -/
noncomputable def TUnitV.trail (U : TUnitV lw) (t : Bool × Bool) (s : State (Density lw)) :
    State (Density lw) :=
  match U.tn with
  | none => s
  | some (yn, Wn, na, nb) => injOut U.P yn Wn na nb true s t.1 t.2

/-- The unit's branch `b`. -/
noncomputable def TUnitV.out (U : TUnitV lw) (b : TBits) (s : State (Density lw)) :
    State (Density lw) :=
  U.trail (b.t₀, b.t₁) (if b.x then
      injOut U.P U.yq U.Wq U.qa U.qb false (tOut U.P U.y U.W U.ra U.rb s b.x b.z) b.q₀ b.q₁
    else tOut U.P U.y U.W U.ra U.rb s b.x b.z)

/-- The unit's ports, the last one first. -/
def TUnitV.ports (U : TUnitV lw) : List (Fin lw) :=
  (match U.tn with
   | none => []
   | some t => [t.1]) ++ [U.yq, U.y]

/-- The record cells the unit writes. -/
def TUnitV.cells (U : TUnitV lw) : List (Nat × CReg) :=
  [U.ra, U.rb, U.qa, U.qb] ++
  (match U.tn with
   | none => []
   | some t => [t.2.2.1, t.2.2.2])

variable (dc lw) in
/-- A unit of the pattern, evaluated. -/
noncomputable def unitV (ctx : VContext) (words : List Word) (u : TUnit) (n : Option Quart)
    (ha : dc + ctx.eval u.a + 1 ≤ lw) (hq : dc + ctx.eval u.q + 1 ≤ lw)
    (hn : ∀ q ∈ n, dc + ctx.eval q.a + 1 ≤ lw) : TUnitV lw where
  P := product lw words
  y := ⟨dc + ctx.eval u.a, by omega⟩
  W := FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval u.a)
    (arity .tState) ha
  ra := (ctx.eval u.r₀.idx, u.r₀.reg)
  rb := (ctx.eval u.r₁.idx, u.r₁.reg)
  yq := ⟨dc + ctx.eval u.q, by omega⟩
  Wq := FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval u.q)
    (arity .yState) hq
  qa := (ctx.eval u.q₀.idx, u.q₀.reg)
  qb := (ctx.eval u.q₁.idx, u.q₁.reg)
  tn := match n, hn with
    | none, _ => none
    | some q, h => some (⟨dc + ctx.eval q.a, by have := h q rfl; omega⟩,
        FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval q.a)
          (arity .yState) (h q rfl),
        (ctx.eval q.r₀.idx, q.r₀.reg), (ctx.eval q.r₁.idx, q.r₁.reg))

/-- The items after a unit's guard: its trailing quarter's leaves. -/
def trailItems (ops : List Operand) (n : Option Quart) : List GItem :=
  match n with
  | some q => (injectLeaves ops q.a q.r₀ q.r₁ true).map .leaf
  | none => []

theorem tItems_eq (ops : List Operand) (u : TUnit) (n : Option Quart) (rest : List GItem) :
    tItems ops u n ++ rest = (tHeadLeaves ops u.a u.r₀ u.r₁).map GItem.leaf ++
      (.guard u.r₀ (injectLeaves ops u.q u.q₀ u.q₁ false) :: (trailItems ops n ++ rest)) := by
  cases n <;> simp [tItems, tHeadLeaves, trailItems]

theorem runGItems_trail (ctx : VContext) (ops : List Operand) (words : List Word) (u : TUnit)
    (n : Option Quart) (rest : List GItem) (hops : vWords dc lw k ctx ops = some words)
    (ha : dc + ctx.eval u.a + 1 ≤ lw) (hq : dc + ctx.eval u.q + 1 ≤ lw)
    (hn : ∀ q ∈ n, dc + ctx.eval q.a + 1 ≤ lw)
    (hn01 : ∀ q ∈ n, ¬ (q.r₁.reg = q.r₀.reg ∧ ctx.eval q.r₁.idx = ctx.eval q.r₀.idx))
    (s : State (Density lw)) :
    runGItems dc lw k ctx (trailItems ops n ++ rest) s =
      collect (runGItems dc lw k ctx rest) ((if n.isSome then quadB else [(false, false)]).map
        fun t ↦ (unitV dc lw ctx words u n ha hq hn).trail t s) := by
  cases n with
  | none =>
      simp only [trailItems, List.nil_append, Option.isSome_none, Bool.false_eq_true, ite_false,
        List.map_cons, List.map_nil, collect_single]
      rfl
  | some q =>
      simp only [trailItems, Option.isSome_some, ite_true]
      rw [runGItems_leaves, runK_inject ctx ops words q.a q.r₀ q.r₁ true _ hops (hn q rfl)
        (hn01 q rfl) s, quad_eq]
      rfl

/-- **A unit, run**: its branches, in the order of `tbitsL`. -/
theorem runGItems_tItems (ctx : VContext) (ops : List Operand) (words : List Word) (u : TUnit)
    (n : Option Quart) (rest : List GItem) (hops : vWords dc lw k ctx ops = some words)
    (ha : dc + ctx.eval u.a + 1 ≤ lw) (hq : dc + ctx.eval u.q + 1 ≤ lw)
    (hn : ∀ q ∈ n, dc + ctx.eval q.a + 1 ≤ lw)
    (h01 : ¬ (u.r₁.reg = u.r₀.reg ∧ ctx.eval u.r₁.idx = ctx.eval u.r₀.idx))
    (hq01 : ¬ (u.q₁.reg = u.q₀.reg ∧ ctx.eval u.q₁.idx = ctx.eval u.q₀.idx))
    (hn01 : ∀ q ∈ n, ¬ (q.r₁.reg = q.r₀.reg ∧ ctx.eval q.r₁.idx = ctx.eval q.r₀.idx))
    (s : State (Density lw)) :
    runGItems dc lw k ctx (tItems ops u n ++ rest) s =
      collect (runGItems dc lw k ctx rest)
        ((tbitsL n.isSome).map fun b ↦ (unitV dc lw ctx words u n ha hq hn).out b s) := by
  have hab : ((ctx.eval u.r₀.idx, u.r₀.reg) : Nat × CReg) ≠ (ctx.eval u.r₁.idx, u.r₁.reg) :=
    fun h ↦ h01 ⟨(Prod.ext_iff.mp h).2.symm, (Prod.ext_iff.mp h).1.symm⟩
  have hguard : ∀ p : Bool × Bool,
      runGItems dc lw k ctx (.guard u.r₀ (injectLeaves ops u.q u.q₀ u.q₁ false) ::
          (trailItems ops n ++ rest))
        (tOut (product lw words) ⟨dc + ctx.eval u.a, by omega⟩
          (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval u.a)
            (arity .tState) ha)
          (ctx.eval u.r₀.idx, u.r₀.reg) (ctx.eval u.r₁.idx, u.r₁.reg) s p.1 p.2) =
      collect (runGItems dc lw k ctx rest)
        ((if p.1 then quadB else [(false, false)]).flatMap fun q ↦
          (if n.isSome then quadB else [(false, false)]).map fun t ↦
            (unitV dc lw ctx words u n ha hq hn).out ⟨p.1, p.2, q.1, q.2, t.1, t.2⟩ s) := by
    intro p
    rw [runGItems_guard]
    have hr := tOut_ra (product lw words) ⟨dc + ctx.eval u.a, by omega⟩
      (FormalRV.Compile.CanonicalPreparationChart.boundedPorts lw (dc + ctx.eval u.a)
        (arity .tState) ha) _ _ hab s p.1 p.2
    simp only at hr
    rw [hr]
    obtain ⟨x, z⟩ := p
    cases x with
    | false =>
        simp only [Bool.false_eq_true, ite_false, pureStep_follow, List.flatMap_cons,
          List.flatMap_nil, List.append_nil]
        rw [runGItems_trail ctx ops words u n rest hops ha hq hn hn01]
        rfl
    | true =>
        simp only [ite_true]
        rw [runBase_runK, runK_inject ctx ops words u.q u.q₀ u.q₁ false _ hops hq hq01,
          collect_pureStep, follow_ok_eq, quad_eq,
          collect_bind_ccz _ (runGItems dc lw k ctx rest) _
            (fun q ↦ (if n.isSome then quadB else [(false, false)]).map fun t ↦
              (unitV dc lw ctx words u n ha hq hn).out ⟨true, z, q.1, q.2, t.1, t.2⟩ s)
            (fun q ↦ runGItems_trail ctx ops words u n rest hops ha hq hn hn01 _)]
  rw [tItems_eq, runGItems_leaves, runK_thead ctx ops words u.a u.r₀ u.r₁ _ hops ha h01 s,
    quad_eq, collect_bind_ccz _ (runGItems dc lw k ctx rest) _ _ hguard]
  congr 1
  simp only [tbitsL, List.map_flatMap, List.map_map]
  rfl

/-! ## Units in sequence -/

/-- The units' branch `bs`: the first unit's outcome first. -/
noncomputable def unitsOut : List (TUnitV lw) → List TBits → State (Density lw) → State (Density lw)
  | U :: Us, b :: bs, s => unitsOut Us bs (U.out b s)
  | _, _, s => s

/-- The units' ports, the last unit's first. -/
def unitsPorts : List (TUnitV lw) → List (Fin lw)
  | [] => []
  | U :: Us => unitsPorts Us ++ U.ports

/-- The units' operator, the first unit rightmost. -/
noncomputable def unitsQ : List (TUnitV lw) → Density lw
  | [] => 1
  | U :: Us => unitsQ Us * tQ U.P U.tn.isSome

/-- The units' outcome lists. -/
def unitsL (Us : List (TUnitV lw)) : List (List TBits) := Us.map fun U ↦ tbitsL U.tn.isSome

/-- The weight of the units' branch `bs`. -/
noncomputable def unitsWt (Us : List (TUnitV lw)) (bs : List TBits) : ℂ :=
  prodEval (Us.map fun U ↦ tbWt U.tn.isSome) bs

/-- **Units, run**: every tuple of their outcomes, in the order of `prodL`. -/
theorem runGItems_units (ctx : VContext) :
    ∀ (units : List (List GItem × TUnitV lw)),
      (∀ u ∈ units, ∀ (rest : List GItem) (s : State (Density lw)),
        runGItems dc lw k ctx (u.1 ++ rest) s = collect (runGItems dc lw k ctx rest)
          ((tbitsL u.2.tn.isSome).map fun b ↦ u.2.out b s)) →
      ∀ s : State (Density lw), runGItems dc lw k ctx (units.flatMap Prod.fst) s =
        .ok ((prodL (unitsL (units.map Prod.snd))).map fun bs ↦
          unitsOut (units.map Prod.snd) bs s)
  | [], _, s => rfl
  | u :: us, h, s => by
      have ih := runGItems_units ctx us (fun v hv ↦ h v (List.mem_cons_of_mem _ hv))
      rw [List.flatMap_cons, h u (List.mem_cons_self ..), collect_map_ok _ _ ih]
      simp only [List.map_cons, unitsL, prodL, List.flatMap_map, List.map_flatMap, List.map_map]
      rfl

/-- **Units, run, then a continuation**: every tuple of their outcomes, in the order of `prodL`,
each continued by the rest. -/
theorem runGItems_units_rest (ctx : VContext) :
    ∀ (units : List (List GItem × TUnitV lw)),
      (∀ u ∈ units, ∀ (rest : List GItem) (s : State (Density lw)),
        runGItems dc lw k ctx (u.1 ++ rest) s = collect (runGItems dc lw k ctx rest)
          ((tbitsL u.2.tn.isSome).map fun b ↦ u.2.out b s)) →
      ∀ (rest : List GItem) (s : State (Density lw)),
        runGItems dc lw k ctx (units.flatMap Prod.fst ++ rest) s =
          collect (runGItems dc lw k ctx rest) ((prodL (unitsL (units.map Prod.snd))).map fun bs ↦
            unitsOut (units.map Prod.snd) bs s)
  | [], _, rest, s => by
      simp only [List.flatMap_nil, List.nil_append, List.map_nil, unitsL, prodL, List.map_cons,
        unitsOut, collect_single]
  | u :: us, h, rest, s => by
      have ih := runGItems_units_rest ctx us (fun v hv ↦ h v (List.mem_cons_of_mem _ hv))
      rw [List.flatMap_cons, List.append_assoc, h u (List.mem_cons_self ..)]
      have e : runGItems dc lw k ctx (us.flatMap Prod.fst ++ rest) = fun s' ↦
          collect (runGItems dc lw k ctx rest) ((prodL (unitsL (us.map Prod.snd))).map fun bs ↦
            unitsOut (us.map Prod.snd) bs s') := funext (ih rest)
      rw [e, ← collect_flatMap]
      simp only [List.map_cons, unitsL, prodL, List.flatMap_map, List.map_flatMap, List.map_map]
      rfl

theorem mem_tbitsL {neg : Bool} {b : TBits} (hb : b ∈ tbitsL neg) :
    (b.x = false → b.q₀ = false ∧ b.q₁ = false) ∧ (neg = false → b.t₀ = false ∧ b.t₁ = false) := by
  simp only [tbitsL, quadB, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil,
    or_false] at hb
  obtain ⟨h, hh, q, hq, t, ht, rfl⟩ := hb
  constructor
  · intro hx
    simp only at hx
    rw [hx] at hq
    simp only [Bool.false_eq_true, ite_false, List.mem_singleton] at hq
    rw [hq]
    exact ⟨rfl, rfl⟩
  · intro hn
    rw [hn] at ht
    simp only [Bool.false_eq_true, ite_false, List.mem_singleton] at ht
    rw [ht]
    exact ⟨rfl, rfl⟩

/-! ## A unit under the branch relation -/

/-- `P`'s quarter after the head's `T†` is a `T`. -/
theorem tQ_quarter {P : Density lw} (hP : P * P = 1) : injQ P false * tQ P true = tQ P false := by
  rw [injQ, tQ, tQ, rot_mul hP, injPhase_false, tPhase, tPhase, ite_eq_left rfl, ite_eq_right (by simp),
    quarter_tdag]

/-- A negative unit's trailing quarter after a `T` is a `T†`. -/
theorem tQ_neg {P : Density lw} (hP : P * P = 1) : injQ P true * tQ P false = tQ P true := by
  rw [injQ, tQ, tQ, rot_mul hP, injPhase_true, tPhase, tPhase, ite_eq_right (by simp), ite_eq_left rfl,
    negquarter_t]

theorem smul_conj_smul (c c' : ℂ) (Q Q' R : Density lw) :
    c • (Q * (c' • (Q' * R * Q'ᴴ)) * Qᴴ) = (c * c') • ((Q * Q') * R * (Q * Q')ᴴ) := by
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

/-- What a unit needs: an involutive axis on data words, its ports past the data, each port's
preparation on it. -/
structure TUnitV.Good (dc : Nat) (U : TUnitV lw) : Prop where
  words : ∃ words, U.P = product lw words ∧ DataWords dc lw words
  sq : U.P * U.P = 1
  herm : U.Pᴴ = U.P
  y : dc ≤ U.y.val
  yq : dc ≤ U.yq.val
  W : U.W 0 = U.y
  Wq : U.Wq 0 = U.yq
  tn : ∀ t ∈ U.tn, dc ≤ t.1.val ∧ t.2.1 0 = t.1

theorem TUnitV.Good.dead {U : TUnitV lw} (hU : U.Good dc) {ω : Wiring lw lw}
    (hfix : DataFixed dc ω) : ∀ w, ¬ ω.Live w → OffWire lw w U.P := by
  obtain ⟨words, hPw, hdw⟩ := hU.words
  rw [hPw]
  exact hfix.dead hdw

theorem TUnitV.Good.off {U : TUnitV lw} (hU : U.Good dc) {y : Fin lw} (hy : dc ≤ y.val) :
    OffWire lw y U.P := by
  obtain ⟨words, hPw, hdw⟩ := hU.words
  rw [hPw]
  exact offWire_product_port hdw hy

theorem TUnitV.Good.lifts {U : TUnitV lw} (hU : U.Good dc) {ω : Wiring lw lw}
    (hfix : DataFixed dc ω) (γ : ℂ) : ω.Lifts (eigP U.P + γ • eigM U.P) (eigP U.P + γ • eigM U.P) := by
  obtain ⟨words, hPw, hdw⟩ := hU.words
  rw [hPw]
  have hl := hfix.lifts hdw
  exact ω.lifts_add (lifts_eigP hl) (ω.lifts_smul _ (lifts_eigM hl))

theorem DataFixed.kill1 {ω : Wiring lw lw} (h : DataFixed dc ω) {y : Fin lw} (hy : dc ≤ y.val) :
    DataFixed dc (ω.killSrcs [y]) :=
  h.killSrcs (fun y' hy' ↦ by simp only [List.mem_singleton] at hy'; rw [hy']; exact hy)

/-- **A unit under the branch relation**: each branch, the unit's ports' carriers killed, cleans
to the view of `w · T R T†` (`T†` for a negative unit). -/
theorem out_view {U : TUnitV lw} (hU : U.Good dc) {ω : Wiring lw lw} (hfix : DataFixed dc ω)
    {s : State (Density lw)} {R : Density lw} (hq : ω.clean s.quantum = ω.view R) (b : TBits) :
    (ω.killSrcs U.ports).clean (U.out b s).quantum =
      (ω.killSrcs U.ports).view (tbWt U.tn.isSome b •
        (tQ U.P U.tn.isSome * R * (tQ U.P U.tn.isSome)ᴴ)) := by
  have hfix₁ := hfix.kill1 hU.y
  have hfix₂ := hfix₁.kill1 hU.yq
  -- the head
  have h1 := t_view hU.sq hU.herm (hU.off hU.y) U.W hU.W U.ra U.rb (hU.dead hfix)
    (fun x ↦ hU.lifts hfix₁ _) hq b.x b.z
  -- the guarded quarter
  have h2 : ((ω.killSrcs [U.y]).killSrcs [U.yq]).clean (if b.x then
        injOut U.P U.yq U.Wq U.qa U.qb false (tOut U.P U.y U.W U.ra U.rb s b.x b.z) b.q₀ b.q₁
      else tOut U.P U.y U.W U.ra U.rb s b.x b.z).quantum =
      ((ω.killSrcs [U.y]).killSrcs [U.yq]).view (((1 / 4 : ℂ) * (if b.x then 1 / 4 else 1)) •
        (tQ U.P false * R * (tQ U.P false)ᴴ)) := by
    cases hx : b.x with
    | false =>
        rw [hx] at h1
        simp only [Bool.false_eq_true, ite_false, mul_one]
        exact kill_view h1 [U.yq]
    | true =>
        rw [hx] at h1
        simp only [ite_true]
        rw [inj_view hU.sq hU.herm (hU.off hU.yq) U.Wq hU.Wq false U.qa U.qb (hU.dead hfix₁)
          (hU.lifts hfix₂ _) h1 b.q₀ b.q₁, smul_conj_smul, tQ_quarter hU.sq, mul_comm]
  -- the trailing quarter
  unfold TUnitV.out TUnitV.trail TUnitV.ports
  cases htn : U.tn with
  | none =>
      simp only [List.nil_append, Option.isSome_none, Bool.false_eq_true, ite_false, mul_one]
      rw [show ([U.yq, U.y] : List (Fin lw)) = [U.yq] ++ [U.y] from rfl, Wiring.killSrcs_append]
      simpa [tbWt] using! h2
  | some t =>
      obtain ⟨yn, Wn, na, nb⟩ := t
      obtain ⟨hyn, hWn⟩ := hU.tn _ (by rw [htn]; rfl)
      simp only [Option.isSome_some, ite_true]
      rw [Wiring.killSrcs_append,
        show ([U.yq, U.y] : List (Fin lw)) = [U.yq] ++ [U.y] from rfl, Wiring.killSrcs_append,
        inj_view hU.sq hU.herm (hU.off hyn) Wn hWn true na nb (hU.dead hfix₂)
          (hU.lifts (hfix₂.kill1 hyn) _) h2 b.t₀ b.t₁, smul_conj_smul, tQ_neg hU.sq]
      congr 2
      simp only [tbWt, ite_true]
      ring

theorem out_records (U : TUnitV lw) (b : TBits) (s : State (Density lw)) (reg : CReg) (i : Nat)
    (h : (i, reg) ∉ U.cells) : (U.out b s).records reg i = s.records reg i := by
  simp only [TUnitV.cells, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    not_or] at h
  obtain ⟨⟨ha, hb, hqa, hqb⟩, ht⟩ := h
  unfold TUnitV.out TUnitV.trail
  have hhead : (tOut U.P U.y U.W U.ra U.rb s b.x b.z).records reg i = s.records reg i :=
    tOut_records _ _ _ _ _ _ _ _ _ _ ⟨ha, hb⟩
  have hmid : (if b.x then
        injOut U.P U.yq U.Wq U.qa U.qb false (tOut U.P U.y U.W U.ra U.rb s b.x b.z) b.q₀ b.q₁
      else tOut U.P U.y U.W U.ra U.rb s b.x b.z).records reg i = s.records reg i := by
    split
    · rw [injOut_records _ _ U.Wq _ _ _ _ _ _ _ _ ⟨hqa, hqb⟩, hhead]
    · exact hhead
  revert ht
  cases U.tn with
  | none => intro _; exact hmid
  | some t =>
      obtain ⟨yn, Wn, na, nb⟩ := t
      intro ht
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
      exact (injOut_records _ _ Wn _ _ _ _ _ _ _ _ ht).trans hmid

/-! ## Units in sequence under the branch relation -/

/-- **Units under the branch relation**: each branch, the ports' carriers killed, cleans to the
view of `w · Q R Q†`, `w` the branch's weight and `Q` the units' operator. -/
theorem units_view :
    ∀ (Us : List (TUnitV lw)), (∀ U ∈ Us, U.Good dc) →
    ∀ (ω : Wiring lw lw) (s : State (Density lw)) (R : Density lw), DataFixed dc ω →
      ω.clean s.quantum = ω.view R → ∀ bs : List TBits, bs.length = Us.length →
        (ω.killSrcs (unitsPorts Us)).clean (unitsOut Us bs s).quantum =
          (ω.killSrcs (unitsPorts Us)).view (unitsWt Us bs • (unitsQ Us * R * (unitsQ Us)ᴴ))
  | [], _, ω, s, R, _, hq, bs, _ => by
      simp [unitsPorts, Wiring.killSrcs, unitsOut, unitsWt, prodEval, unitsQ, hq]
  | U :: Us, hG, ω, s, R, hfix, hq, b :: bs, hl => by
      have hU := hG U (List.mem_cons_self ..)
      have hports : ∀ y ∈ U.ports, dc ≤ y.val := by
        intro y hy
        simp only [TUnitV.ports, List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false] at hy
        rcases hy with hy | hy | hy
        · revert hy
          cases htn : U.tn with
          | none => simp
          | some t =>
              intro hy
              simp only [List.mem_singleton] at hy
              rw [hy]
              exact (hU.tn t (by rw [htn]; rfl)).1
        · rw [hy]; exact hU.yq
        · rw [hy]; exact hU.y
      have h1 := out_view hU hfix hq b
      have ih := units_view Us (fun V hV ↦ hG V (List.mem_cons_of_mem _ hV))
        (ω.killSrcs U.ports) _ _ (hfix.killSrcs hports) h1 bs (by simpa using! hl)
      simp only [unitsPorts, unitsOut, unitsQ, unitsWt, List.map_cons, prodEval]
      rw [Wiring.killSrcs_append, ih]
      congr 1
      simp only [unitsWt, Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
      congr 1
      ring
  | _ :: _, _, _, _, _, _, _, [], hl => by simp at hl

theorem mem_prodL_length {α : Type*} :
    ∀ (Ls : List (List α)) (bs : List α), bs ∈ prodL Ls → bs.length = Ls.length
  | [], bs, h => by simp [prodL] at h; rw [h]; rfl
  | L :: Ls, bs, h => by
      simp only [prodL, List.mem_flatMap, List.mem_map] at h
      obtain ⟨a, -, bs', hbs', rfl⟩ := h
      simp [mem_prodL_length Ls bs' hbs']

theorem mem_prodL_forall {α : Type*} :
    ∀ (Ls : List (List α)) (bs : List α), bs ∈ prodL Ls →
      ∀ (i : Nat) (h₁ : i < bs.length) (h₂ : i < Ls.length), bs[i] ∈ Ls[i]
  | [], bs, h, i, h₁, h₂ => by simp at h₂
  | L :: Ls, bs, h, i, h₁, h₂ => by
      simp only [prodL, List.mem_flatMap, List.mem_map] at h
      obtain ⟨a, ha, bs', hbs', rfl⟩ := h
      cases i with
      | zero => simpa using! ha
      | succ i =>
          simp only [List.getElem_cons_succ]
          exact mem_prodL_forall Ls bs' hbs' i (by simpa using! h₁) (by simpa using! h₂)

theorem units_records :
    ∀ (Us : List (TUnitV lw)) (bs : List TBits) (s : State (Density lw)) (reg : CReg) (i : Nat),
      (∀ U ∈ Us, (i, reg) ∉ U.cells) → (unitsOut Us bs s).records reg i = s.records reg i
  | [], _, s, reg, i, _ => by simp [unitsOut]
  | U :: Us, [], s, reg, i, _ => by simp [unitsOut]
  | U :: Us, b :: bs, s, reg, i, h => by
      simp only [unitsOut]
      rw [units_records Us bs _ reg i (fun V hV ↦ h V (List.mem_cons_of_mem _ hV)),
        out_records U b s reg i (h U (List.mem_cons_self ..))]

/-! ## ppmc's `CCZ` pattern, run -/

theorem vWords_three' {ctx : VContext} {o o' o'' : Operand} {w w' w'' : Word}
    (h : vWord dc lw k ctx o = some w) (h' : vWord dc lw k ctx o' = some w')
    (h'' : vWord dc lw k ctx o'' = some w'') :
    vWords dc lw k ctx [o, o', o''] = some [w, w', w''] := by
  simp [vWords, h, h', h'']

theorem mem_unitsPorts {y : Fin lw} :
    ∀ {Us : List (TUnitV lw)}, y ∈ unitsPorts Us → ∃ U ∈ Us, y ∈ U.ports
  | [], h => by simp [unitsPorts] at h
  | U :: Us, h => by
      simp only [unitsPorts, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨V, hV, hy⟩ := mem_unitsPorts h
        exact ⟨V, List.mem_cons_of_mem _ hV, hy⟩
      · exact ⟨U, List.mem_cons_self .., h⟩

theorem unitV_ports (ctx : VContext) (words : List Word) (u : TUnit) (n : Option Quart)
    (ha : dc + ctx.eval u.a + 1 ≤ lw) (hq : dc + ctx.eval u.q + 1 ≤ lw)
    (hn : ∀ q ∈ n, dc + ctx.eval q.a + 1 ≤ lw) {y : Fin lw}
    (hy : y ∈ (unitV dc lw ctx words u n ha hq hn).ports) :
    y.val = dc + ctx.eval u.a ∨ y.val = dc + ctx.eval u.q ∨ ∃ q ∈ n, y.val = dc + ctx.eval q.a := by
  cases n with
  | none =>
      simp only [TUnitV.ports, unitV, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hy
      rcases hy with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
  | some q =>
      simp only [TUnitV.ports, unitV, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact Or.inr (Or.inr ⟨q, rfl, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl

theorem unitV_cells (ctx : VContext) (words : List Word) (u : TUnit) (n : Option Quart)
    (ha : dc + ctx.eval u.a + 1 ≤ lw) (hq : dc + ctx.eval u.q + 1 ≤ lw)
    (hn : ∀ q ∈ n, dc + ctx.eval q.a + 1 ≤ lw) {x : Nat × CReg}
    (hx : x ∈ (unitV dc lw ctx words u n ha hq hn).cells) :
    ∃ r ∈ u.records ++ (match n with | some q => q.records | none => []),
      x = (ctx.eval r.idx, r.reg) := by
  cases n with
  | none =>
      simp only [TUnitV.cells, unitV, List.append_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      simp only [TUnit.records, List.append_nil, List.mem_cons, List.not_mem_nil, or_false]
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  | some q =>
      simp only [TUnitV.cells, unitV, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      simp only [TUnit.records, Quart.records, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false]
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
      · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rfl⟩

theorem unitV_good (ctx : VContext) (words : List Word) (u : TUnit) (n : Option Quart)
    (ha : dc + ctx.eval u.a + 1 ≤ lw) (hq : dc + ctx.eval u.q + 1 ≤ lw)
    (hn : ∀ q ∈ n, dc + ctx.eval q.a + 1 ≤ lw) (hdw : DataWords dc lw words)
    (hsq : product lw words * product lw words = 1) (hh : (product lw words)ᴴ = product lw words) :
    (unitV dc lw ctx words u n ha hq hn).Good dc := by
  refine ⟨⟨words, rfl, hdw⟩, hsq, hh, Nat.le_add_right _ _, Nat.le_add_right _ _, Fin.ext rfl,
    Fin.ext rfl, ?_⟩
  cases n with
  | none => intro t ht; cases ht
  | some q =>
      intro t ht
      simp only [unitV, Option.mem_def, Option.some.injEq] at ht
      subst ht
      exact ⟨Nat.le_add_right _ _, Fin.ext rfl⟩

theorem zz_inv {x y : Fin lw} (hxy : x ≠ y) :
    wireOp lw x (FormalRV.BQCode.Pauli.Z).toMatrix * wireOp lw y (FormalRV.BQCode.Pauli.Z).toMatrix *
      (wireOp lw x (FormalRV.BQCode.Pauli.Z).toMatrix *
        wireOp lw y (FormalRV.BQCode.Pauli.Z).toMatrix) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (wireOp lw y _), WireView.wireOp_comm hxy.symm,
    Matrix.mul_assoc, wireOp_pauliZ_sq, Matrix.mul_one, wireOp_pauliZ_sq]

theorem zz_herm {x y : Fin lw} (hxy : x ≠ y) :
    (wireOp lw x (FormalRV.BQCode.Pauli.Z).toMatrix *
        wireOp lw y (FormalRV.BQCode.Pauli.Z).toMatrix)ᴴ =
      wireOp lw x (FormalRV.BQCode.Pauli.Z).toMatrix *
        wireOp lw y (FormalRV.BQCode.Pauli.Z).toMatrix := by
  rw [Matrix.conjTranspose_mul, wireOp_pauliZ_herm, wireOp_pauliZ_herm,
    WireView.wireOp_comm hxy.symm]

/-- **ppmc's `CCZ` pattern, run**: seven units, the fourth to sixth negative; their operator is
`CCZ` on the signs of `Z_a`, `Z_b` and the third factor's word (`Z_c`, or `X_c` for the pattern
`fuse-toffoli` lays out), their ports and record cells the pattern's. -/
theorem ccz_source (ctx : VContext) {a b c : LFactor} {ya yb yc : Fin lw} {κ : PKind}
    (hκ : κ = .z ∨ κ = .x)
    (hva : vWord dc lw k ctx (.data a) = some (.z, ya.val))
    (hvb : vWord dc lw k ctx (.data b) = some (.z, yb.val))
    (hvc : vWord dc lw k ctx (.data c) = some (κ, yc.val))
    (had : ya.val < dc) (hbd : yb.val < dc) (hcd : yc.val < dc)
    (hab : ya ≠ yb) (hac : ya ≠ yc) (hbc : yb ≠ yc)
    (u₁ u₂ u₃ u₄ u₅ u₆ u₇ : TUnit) (n₄ n₅ n₆ : Quart)
    (hfit : ∀ e ∈ cczPorts [u₁, u₂, u₃, u₄, u₅, u₆, u₇] [n₄, n₅, n₆], dc + ctx.eval e + 1 ≤ lw)
    (hu : ∀ u ∈ [u₁, u₂, u₃, u₄, u₅, u₆, u₇],
      ¬ (u.r₁.reg = u.r₀.reg ∧ ctx.eval u.r₁.idx = ctx.eval u.r₀.idx) ∧
      ¬ (u.q₁.reg = u.q₀.reg ∧ ctx.eval u.q₁.idx = ctx.eval u.q₀.idx))
    (hn : ∀ n ∈ [n₄, n₅, n₆], ¬ (n.r₁.reg = n.r₀.reg ∧ ctx.eval n.r₁.idx = ctx.eval n.r₀.idx)) :
    ∃ Us : List (TUnitV lw),
      unitsL Us = [tbitsL false, tbitsL false, tbitsL false, tbitsL true, tbitsL true, tbitsL true,
        tbitsL false] ∧
      Us.map (fun U ↦ U.tn.isSome) = [false, false, false, true, true, true, false] ∧
      (∀ U ∈ Us, U.Good dc) ∧
      unitsQ Us = ccz3 (wireOp lw ya (FormalRV.BQCode.Pauli.Z).toMatrix)
        (wireOp lw yb (FormalRV.BQCode.Pauli.Z).toMatrix) (kW κ yc) ∧
      (∀ rest s, runGItems dc lw k ctx
        (cczGItems a b c [u₁, u₂, u₃, u₄, u₅, u₆, u₇] [n₄, n₅, n₆] ++ rest) s =
          collect (runGItems dc lw k ctx rest) ((prodL (unitsL Us)).map fun bs ↦ unitsOut Us bs s)) ∧
      (∀ y ∈ unitsPorts Us, ∃ e ∈ cczPorts [u₁, u₂, u₃, u₄, u₅, u₆, u₇] [n₄, n₅, n₆],
        y.val = dc + ctx.eval e) ∧
      (∀ U ∈ Us, ∀ x ∈ U.cells, ∃ r ∈ cczRecords [u₁, u₂, u₃, u₄, u₅, u₆, u₇] [n₄, n₅, n₆],
        x = (ctx.eval r.idx, r.reg)) := by
  set us := [u₁, u₂, u₃, u₄, u₅, u₆, u₇] with hus
  set ns := [n₄, n₅, n₆] with hns
  have mA : ∀ u ∈ us, dc + ctx.eval u.a + 1 ≤ lw := fun u hu' ↦ hfit _
    (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨u, hu', by simp [TUnit.ports]⟩)))
  have mQ : ∀ u ∈ us, dc + ctx.eval u.q + 1 ≤ lw := fun u hu' ↦ hfit _
    (List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨u, hu', by simp [TUnit.ports]⟩)))
  have mN : ∀ n ∈ ns, ∀ q ∈ some n, dc + ctx.eval q.a + 1 ≤ lw := by
    intro n hn' q hq
    simp only [Option.mem_def, Option.some.injEq] at hq
    subst hq
    exact hfit _ (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨_, hn', by
      simp [Quart.ports]⟩)))
  have hnone : ∀ q ∈ (none : Option Quart), dc + ctx.eval q.a + 1 ≤ lw :=
    fun _ h ↦ absurd h (Option.not_mem_none _)
  set wa : Word := (.z, ya.val)
  set wb : Word := (.z, yb.val)
  set wc : Word := (κ, yc.val)
  set U₁ := unitV dc lw ctx [wa] u₁ none (mA u₁ (by simp [hus])) (mQ u₁ (by simp [hus])) hnone
  set U₂ := unitV dc lw ctx [wb] u₂ none (mA u₂ (by simp [hus])) (mQ u₂ (by simp [hus])) hnone
  set U₃ := unitV dc lw ctx [wc] u₃ none (mA u₃ (by simp [hus])) (mQ u₃ (by simp [hus])) hnone
  set U₄ := unitV dc lw ctx [wa, wb] u₄ (some n₄) (mA u₄ (by simp [hus])) (mQ u₄ (by simp [hus]))
    (mN n₄ (by simp [hns]))
  set U₅ := unitV dc lw ctx [wa, wc] u₅ (some n₅) (mA u₅ (by simp [hus])) (mQ u₅ (by simp [hus]))
    (mN n₅ (by simp [hns]))
  set U₆ := unitV dc lw ctx [wb, wc] u₆ (some n₆) (mA u₆ (by simp [hus])) (mQ u₆ (by simp [hus]))
    (mN n₆ (by simp [hns]))
  set U₇ := unitV dc lw ctx [wa, wb, wc] u₇ none (mA u₇ (by simp [hus])) (mQ u₇ (by simp [hus]))
    hnone
  have hPa : product lw [wa] = wireOp lw ya (FormalRV.BQCode.Pauli.Z).toMatrix :=
    product_port .z ya
  have hPb : product lw [wb] = wireOp lw yb (FormalRV.BQCode.Pauli.Z).toMatrix :=
    product_port .z yb
  have hPc : product lw [wc] = kW κ yc := rfl
  have hPab : product lw [wa, wb] = wireOp lw ya (FormalRV.BQCode.Pauli.Z).toMatrix *
      wireOp lw yb (FormalRV.BQCode.Pauli.Z).toMatrix := by rw [product_pair, hPa, hPb]
  have hPac : product lw [wa, wc] = wireOp lw ya (FormalRV.BQCode.Pauli.Z).toMatrix *
      kW κ yc := by rw [product_pair, hPa, hPc]
  have hPbc : product lw [wb, wc] = wireOp lw yb (FormalRV.BQCode.Pauli.Z).toMatrix *
      kW κ yc := by rw [product_pair, hPb, hPc]
  have hPabc : product lw [wa, wb, wc] = wireOp lw ya (FormalRV.BQCode.Pauli.Z).toMatrix *
      wireOp lw yb (FormalRV.BQCode.Pauli.Z).toMatrix * kW κ yc := by
    rw [product_cons, hPa, hPbc, Matrix.mul_assoc]
  have htri := tri_kW hκ hab hac hbc
  have hdw : ∀ ws : List Word, (∀ v ∈ ws, v = wa ∨ v = wb ∨ v = wc) → DataWords dc lw ws := by
    intro ws h v hv
    rcases h v hv with rfl | rfl | rfl
    · exact ⟨had, ya.isLt⟩
    · exact ⟨hbd, yb.isLt⟩
    · exact ⟨hcd, yc.isLt⟩
  have key3 : ∀ {A B C : Density lw}, A * A = 1 → B * B = 1 → C * C = 1 → B * A = A * B →
      C * A = A * C → C * B = B * C → A * B * C * (A * B * C) = 1 := by
    intro A B C hA hB hC hAB hAC hBC
    calc A * B * C * (A * B * C) = A * B * (C * A) * (B * C) := by simp only [Matrix.mul_assoc]
      _ = A * B * (A * C) * (B * C) := by rw [hAC]
      _ = A * (B * A) * (C * B) * C := by simp only [Matrix.mul_assoc]
      _ = A * (A * B) * (B * C) * C := by rw [hAB, hBC]
      _ = (A * A) * (B * B) * (C * C) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hA, hB, hC, Matrix.one_mul, Matrix.one_mul]
  have habc_inv := key3 htri.sqA htri.sqB htri.sqC htri.ab htri.ac htri.bc
  have habc_herm : (wireOp lw ya (FormalRV.BQCode.Pauli.Z).toMatrix *
      wireOp lw yb (FormalRV.BQCode.Pauli.Z).toMatrix * kW κ yc)ᴴ =
      wireOp lw ya (FormalRV.BQCode.Pauli.Z).toMatrix *
      wireOp lw yb (FormalRV.BQCode.Pauli.Z).toMatrix * kW κ yc := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, wireOp_pauliZ_herm, wireOp_pauliZ_herm,
      kW_herm hκ]
    calc _ = kW κ yc *
          (wireOp lw ya (FormalRV.BQCode.Pauli.Z).toMatrix *
            wireOp lw yb (FormalRV.BQCode.Pauli.Z).toMatrix) := by rw [htri.ab]
      _ = (kW κ yc * wireOp lw ya (FormalRV.BQCode.Pauli.Z).toMatrix) *
            wireOp lw yb (FormalRV.BQCode.Pauli.Z).toMatrix := by rw [Matrix.mul_assoc]
      _ = wireOp lw ya (FormalRV.BQCode.Pauli.Z).toMatrix *
            (kW κ yc * wireOp lw yb (FormalRV.BQCode.Pauli.Z).toMatrix) := by
          rw [htri.ac, Matrix.mul_assoc]
      _ = _ := by rw [htri.bc, Matrix.mul_assoc]
  refine ⟨[U₁, U₂, U₃, U₄, U₅, U₆, U₇], rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro U hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact unitV_good ctx _ _ _ _ _ _ (hdw _ (by simp)) (by rw [hPa]; exact wireOp_pauliZ_sq ya)
        (by rw [hPa]; exact wireOp_pauliZ_herm ya)
    · exact unitV_good ctx _ _ _ _ _ _ (hdw _ (by simp)) (by rw [hPb]; exact wireOp_pauliZ_sq yb)
        (by rw [hPb]; exact wireOp_pauliZ_herm yb)
    · exact unitV_good ctx _ _ _ _ _ _ (hdw _ (by simp)) (by rw [hPc]; exact kW_sq hκ yc)
        (by rw [hPc]; exact kW_herm hκ yc)
    · exact unitV_good ctx _ _ _ _ _ _ (hdw _ (by simp)) (by rw [hPab]; exact zz_inv hab)
        (by rw [hPab]; exact zz_herm hab)
    · exact unitV_good ctx _ _ _ _ _ _ (hdw _ (by simp))
        (by rw [hPac]; exact pair_inv htri.sqA htri.sqC htri.ac)
        (by rw [hPac]; exact comm_herm (wireOp_pauliZ_herm ya) (kW_herm hκ yc) htri.ac)
    · exact unitV_good ctx _ _ _ _ _ _ (hdw _ (by simp))
        (by rw [hPbc]; exact pair_inv htri.sqB htri.sqC htri.bc)
        (by rw [hPbc]; exact comm_herm (wireOp_pauliZ_herm yb) (kW_herm hκ yc) htri.bc)
    · exact unitV_good ctx _ _ _ _ _ _ (hdw _ (by simp)) (by rw [hPabc]; exact habc_inv)
        (by rw [hPabc]; exact habc_herm)
  · show (((((((1 * tQ (product lw [wa, wb, wc]) false) * tQ (product lw [wb, wc]) true) *
      tQ (product lw [wa, wc]) true) * tQ (product lw [wa, wb]) true) * tQ (product lw [wc]) false) *
      tQ (product lw [wb]) false) * tQ (product lw [wa]) false) = _
    rw [hPabc, hPbc, hPac, hPab, hPc, hPb, hPa, ← tRots_ccz htri]
    simp only [tQ, tPhase, Bool.false_eq_true, ite_false, ite_true, Matrix.one_mul, Matrix.mul_assoc]
  · intro rest s
    have hrun := runGItems_units_rest (dc := dc) (lw := lw) (k := k) ctx
      [(tItems [.data a] u₁ none, U₁), (tItems [.data b] u₂ none, U₂), (tItems [.data c] u₃ none, U₃),
        (tItems [.data a, .data b] u₄ (some n₄), U₄), (tItems [.data a, .data c] u₅ (some n₅), U₅),
        (tItems [.data b, .data c] u₆ (some n₆), U₆),
        (tItems [.data a, .data b, .data c] u₇ none, U₇)] ?_ rest s
    · exact hrun
    · intro u hu' rest s'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
      have h1 := hu u₁ (by simp [hus])
      have h2 := hu u₂ (by simp [hus])
      have h3 := hu u₃ (by simp [hus])
      have h4 := hu u₄ (by simp [hus])
      have h5 := hu u₅ (by simp [hus])
      have h6 := hu u₆ (by simp [hus])
      have h7 := hu u₇ (by simp [hus])
      have hnn : ∀ q ∈ (none : Option Quart),
          ¬ (q.r₁.reg = q.r₀.reg ∧ ctx.eval q.r₁.idx = ctx.eval q.r₀.idx) :=
        fun _ h ↦ absurd h (Option.not_mem_none _)
      have hns' : ∀ n ∈ ns, ∀ q ∈ some n,
          ¬ (q.r₁.reg = q.r₀.reg ∧ ctx.eval q.r₁.idx = ctx.eval q.r₀.idx) := by
        intro n hn' q hq
        simp only [Option.mem_def, Option.some.injEq] at hq
        subst hq
        exact hn _ hn'
      rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact runGItems_tItems ctx _ _ _ _ rest (vWords_one hva) (mA u₁ (by simp [hus])) (mQ u₁ (by simp [hus])) hnone h1.1 h1.2 hnn s'
      · exact runGItems_tItems ctx _ _ _ _ rest (vWords_one hvb) (mA u₂ (by simp [hus])) (mQ u₂ (by simp [hus])) hnone h2.1 h2.2 hnn s'
      · exact runGItems_tItems ctx _ _ _ _ rest (vWords_one hvc) (mA u₃ (by simp [hus])) (mQ u₃ (by simp [hus])) hnone h3.1 h3.2 hnn s'
      · exact runGItems_tItems ctx _ _ _ _ rest (vWords_two hva hvb) (mA u₄ (by simp [hus])) (mQ u₄ (by simp [hus]))
          (mN n₄ (by simp [hns])) h4.1 h4.2
          (hns' n₄ (by simp [hns])) s'
      · exact runGItems_tItems ctx _ _ _ _ rest (vWords_two hva hvc) (mA u₅ (by simp [hus])) (mQ u₅ (by simp [hus]))
          (mN n₅ (by simp [hns])) h5.1 h5.2
          (hns' n₅ (by simp [hns])) s'
      · exact runGItems_tItems ctx _ _ _ _ rest (vWords_two hvb hvc) (mA u₆ (by simp [hus])) (mQ u₆ (by simp [hus]))
          (mN n₆ (by simp [hns])) h6.1 h6.2
          (hns' n₆ (by simp [hns])) s'
      · exact runGItems_tItems ctx _ _ _ _ rest (vWords_three' hva hvb hvc) (mA u₇ (by simp [hus]))
          (mQ u₇ (by simp [hus])) hnone h7.1 h7.2 hnn s'
  · intro y hy
    obtain ⟨U, hU, hyU⟩ := mem_unitsPorts hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    have hport : ∀ (u : TUnit) (n : Option Quart), u ∈ us → (∀ q ∈ n, q ∈ ns) →
        ∀ (words : List Word) (ha' : dc + ctx.eval u.a + 1 ≤ lw) (hq' : dc + ctx.eval u.q + 1 ≤ lw)
          (hn' : ∀ q ∈ n, dc + ctx.eval q.a + 1 ≤ lw),
          y ∈ (unitV dc lw ctx words u n ha' hq' hn').ports →
          ∃ e ∈ cczPorts us ns, y.val = dc + ctx.eval e := by
      intro u n hu' hnn words ha' hq' hn' hy'
      rcases unitV_ports ctx words u n ha' hq' hn' hy' with h | h | ⟨q, hq, h⟩
      · exact ⟨u.a, List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨u, hu', by
          simp [TUnit.ports]⟩)), h⟩
      · exact ⟨u.q, List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨u, hu', by
          simp [TUnit.ports]⟩)), h⟩
      · exact ⟨q.a, List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨q, hnn q hq, by
          simp [Quart.ports]⟩)), h⟩
    have hnone' : ∀ q ∈ (none : Option Quart), q ∈ ns := fun _ h ↦ absurd h (Option.not_mem_none _)
    have hsome : ∀ n ∈ ns, ∀ q ∈ some n, q ∈ ns := by
      intro n hn' q hq
      simp only [Option.mem_def, Option.some.injEq] at hq
      subst hq; exact hn'
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hport u₁ none (by simp [hus]) hnone' _ _ _ _ hyU
    · exact hport u₂ none (by simp [hus]) hnone' _ _ _ _ hyU
    · exact hport u₃ none (by simp [hus]) hnone' _ _ _ _ hyU
    · exact hport u₄ (some n₄) (by simp [hus]) (hsome n₄ (by simp [hns])) _ _ _ _ hyU
    · exact hport u₅ (some n₅) (by simp [hus]) (hsome n₅ (by simp [hns])) _ _ _ _ hyU
    · exact hport u₆ (some n₆) (by simp [hus]) (hsome n₆ (by simp [hns])) _ _ _ _ hyU
    · exact hport u₇ none (by simp [hus]) hnone' _ _ _ _ hyU
  · intro U hU x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    have hcell : ∀ (u : TUnit) (n : Option Quart), u ∈ us → (∀ q ∈ n, q ∈ ns) →
        ∀ (words : List Word) (ha' : dc + ctx.eval u.a + 1 ≤ lw) (hq' : dc + ctx.eval u.q + 1 ≤ lw)
          (hn' : ∀ q ∈ n, dc + ctx.eval q.a + 1 ≤ lw),
          x ∈ (unitV dc lw ctx words u n ha' hq' hn').cells →
          ∃ r ∈ cczRecords us ns, x = (ctx.eval r.idx, r.reg) := by
      intro u n hu' hnn words ha' hq' hn' hx'
      obtain ⟨r, hr, hxr⟩ := unitV_cells ctx words u n ha' hq' hn' hx'
      refine ⟨r, ?_, hxr⟩
      rcases List.mem_append.mp hr with hr | hr
      · exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr ⟨u, hu', hr⟩))
      · cases n with
        | none => simp at hr
        | some q => exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨q, hnn q rfl, hr⟩))
    have hnone' : ∀ q ∈ (none : Option Quart), q ∈ ns := fun _ h ↦ absurd h (Option.not_mem_none _)
    have hsome : ∀ n ∈ ns, ∀ q ∈ some n, q ∈ ns := by
      intro n hn' q hq
      simp only [Option.mem_def, Option.some.injEq] at hq
      subst hq; exact hn'
    rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hcell u₁ none (by simp [hus]) hnone' _ _ _ _ hx
    · exact hcell u₂ none (by simp [hus]) hnone' _ _ _ _ hx
    · exact hcell u₃ none (by simp [hus]) hnone' _ _ _ _ hx
    · exact hcell u₄ (some n₄) (by simp [hus]) (hsome n₄ (by simp [hns])) _ _ _ _ hx
    · exact hcell u₅ (some n₅) (by simp [hus]) (hsome n₅ (by simp [hns])) _ _ _ _ hx
    · exact hcell u₆ (some n₆) (by simp [hus]) (hsome n₆ (by simp [hns])) _ _ _ _ hx
    · exact hcell u₇ none (by simp [hus]) hnone' _ _ _ _ hx

end FormalRV.Compile.Passes.Fusion
