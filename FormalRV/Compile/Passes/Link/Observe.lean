import FormalRV.Compile.Passes.Link.Relation
import FormalRV.Compile.Passes.Link.WireComp
import FormalRV.Compile.Passes.Link.WirePrep
import FormalRV.QParamPPM.CczTeleport.Junk

/-!
# What a branch looks like from outside the resources

`place L s` puts a branch of the instrument on the channel's register: the data wires read
`s.quantum`, each record wire holds its record, and every other wire is `|0⟩`.  `branch_trace` says
that an observable that ignores the resources, the measurement records and the parity workspace
cannot tell a piece of the channel's state from the placed branch it carries.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Link

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument
open FormalRV.QParamPPM.CczTeleport (rv rv_rv rv_mul rv_wireOp rv_conjTranspose suppAt_sum')
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.GenericQuarterChannel (CommutesAt)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.WireView
open FormalRV.Compile.Passes.Fusion (resets_append)

variable {dim : Nat}

/-! ## Resetting one wire of the channel's state -/

/-- Reset the wires `ws` of a state in the channel's bit order. -/
noncomputable def wipe (dim : Nat) (ws : List (Fin dim)) (τ : DensityMat dim) : DensityMat dim :=
  rv dim (resets dim ws (rv dim τ))

theorem wipe_nil (τ : DensityMat dim) : wipe dim [] τ = τ := by
  show rv dim (rv dim τ) = τ
  rw [rv_rv]

theorem wipe_cons (w : Fin dim) (ws : List (Fin dim)) (τ : DensityMat dim) :
    wipe dim (w :: ws) τ = wipe dim [w] (wipe dim ws τ) := by
  show rv dim (reset0 dim w (resets dim ws (rv dim τ))) =
    rv dim (reset0 dim w (rv dim (rv dim (resets dim ws (rv dim τ)))))
  rw [rv_rv]

theorem wipe_one (w : Fin dim) (τ : DensityMat dim) :
    wipe dim [w] τ = ∑ c : Fin 2, conjBy (pad_u dim w (ketBra 0 c)) τ := by
  show rv dim (reset0 dim w (rv dim τ)) = _
  simp only [reset0, Fin.sum_univ_two, FormalRV.QParamPPM.CczTeleport.rv_add, rv_mul,
    rv_conjTranspose, rv_wireOp, rv_rv, conjBy]

/-- An observable that ignores a wire does not see it reset. -/
theorem trace_wipe_one {O : Square dim} (w : Fin dim) (hO : CommutesAt O w) (τ : DensityMat dim) :
    Matrix.trace (O * wipe dim [w] τ) = Matrix.trace (O * τ) := by
  have hK : ∀ c : Fin 2, (pad_u dim w (ketBra 0 c))ᴴ = pad_u dim w (ketBra 0 c)ᴴ := fun c ↦
    pad_u_conjTranspose dim w _
  have h1 : ∀ c : Fin 2, Matrix.trace (O * conjBy (pad_u dim w (ketBra 0 c)) τ) =
      Matrix.trace (O * (pad_u dim w ((ketBra 0 c)ᴴ * ketBra 0 c) * τ)) := by
    intro c
    rw [conjBy, hK, ← Matrix.mul_assoc O, ← Matrix.mul_assoc O, Matrix.trace_mul_comm,
      ← pad_u_mul_pad_u]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ O, ← hO, Matrix.mul_assoc]
  rw [wipe_one, Fin.sum_univ_two, Matrix.mul_add, Matrix.trace_add, h1, h1, ← Matrix.trace_add,
    ← Matrix.mul_add, ← Matrix.add_mul, ← pad_u_add,
    ← Fin.sum_univ_two (f := fun c ↦ (ketBra 0 c)ᴴ * ketBra 0 c), sum_ketBra_adj, pad_u_one w.isLt,
    Matrix.one_mul]

theorem trace_wipe {O : Square dim} (τ : DensityMat dim) : ∀ ws : List (Fin dim),
    (∀ w ∈ ws, CommutesAt O w) → Matrix.trace (O * wipe dim ws τ) = Matrix.trace (O * τ)
  | [], _ => by rw [wipe_nil]
  | w :: ws, h => by
      rw [wipe_cons, trace_wipe_one w (h w (List.mem_cons_self ..)),
        trace_wipe τ ws fun v hv ↦ h v (List.mem_cons_of_mem _ hv)]

/-- Resetting other wires keeps the value of a wire. -/
theorem wipe_supp {r : Nat} {x : Bool} {τ : DensityMat dim} (h : SuppAt dim r x τ) :
    ∀ ws : List (Fin dim), (∀ w ∈ ws, w.val ≠ r) → SuppAt dim r x (wipe dim ws τ)
  | [], _ => by rwa [wipe_nil]
  | w :: ws, hw => by
      rw [wipe_cons, wipe_one]
      refine suppAt_sum' _ _ fun c _ ↦ suppAt_conjBy _ ?_
        (wipe_supp h ws fun v hv ↦ hw v (List.mem_cons_of_mem _ hv))
      exact FormalRV.QParamPPM.CczTeleport.Within.pad (S := [w.val]) (by simp) _ r
        (by simpa using! Ne.symm (hw w (List.mem_cons_self ..))) _

/-! ## Records -/

/-- Flip the wires of `ws` that hold `1`. -/
noncomputable def stamp (dim : Nat) (v : Nat → Bool) : List (Fin dim) → DensityMat dim → DensityMat dim
  | [], τ => τ
  | w :: ws, τ => stamp dim v ws (if v w then conjBy (pad_u dim w σx) τ else τ)

theorem flip_flip (w : Fin dim) (τ : DensityMat dim) :
    conjBy (pad_u dim w σx) (conjBy (pad_u dim w σx) τ) = τ := by
  have hx : pad_u dim w σx * pad_u dim w σx = (1 : Square dim) := by
    rw [pad_u_mul_pad_u, show σx * σx = (1 : Matrix (Fin 2) (Fin 2) ℂ) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.mul_apply], pad_u_one w.isLt]
  simp only [conjBy, FormalRV.QParamPPM.LadderConjugation.padX_conjTranspose]
  rw [show pad_u dim w σx * (pad_u dim w σx * τ * pad_u dim w σx) * pad_u dim w σx =
    (pad_u dim w σx * pad_u dim w σx) * τ * (pad_u dim w σx * pad_u dim w σx) by
      simp only [Matrix.mul_assoc], hx, Matrix.one_mul, Matrix.mul_one]

/-- A wire with a known value is reset, then flipped if it held `1`. -/
theorem restore_one (w : Fin dim) {x : Bool} {τ : DensityMat dim} (h : SuppAt dim w x τ) :
    (if x then conjBy (pad_u dim w σx) (wipe dim [w] τ) else wipe dim [w] τ) = τ := by
  have hclean : ∀ {σ : DensityMat dim}, SuppAt dim w false σ → wipe dim [w] σ = σ := fun hσ ↦ by
    show rv dim (reset0 dim w (rv dim _)) = _
    rw [reset0_clean hσ, rv_rv]
  cases x with
  | false => simpa using! hclean h
  | true =>
    simp only [ite_true]
    have h1 : SuppAt dim w false (conjBy (pad_u dim w σx) τ) := by
      have := suppAt_flip_tf w.isLt h
      rwa [conjBy, FormalRV.QParamPPM.LadderConjugation.padX_conjTranspose]
    have h2 : wipe dim [w] τ = wipe dim [w] (conjBy (pad_u dim w σx) τ) := by
      have hk : ∀ c : Fin 2, pad_u dim w (ketBra 0 c) * pad_u dim w σx =
          pad_u dim w (ketBra 0 (1 - c)) := fun c ↦ by
        rw [pad_u_mul_pad_u]; congr 1
        ext i j; fin_cases c <;> fin_cases i <;> fin_cases j <;>
          simp [ketBra, σx, Matrix.mul_apply]
      have hc : ∀ c : Fin 2, conjBy (pad_u dim w (ketBra 0 c)) (conjBy (pad_u dim w σx) τ) =
          conjBy (pad_u dim w (ketBra 0 (1 - c))) τ := fun c ↦ by
        rw [← hk c]
        simp only [conjBy, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [wipe_one, wipe_one, Fin.sum_univ_two, Fin.sum_univ_two, hc, hc]
      simp [add_comm]
    rw [h2, hclean h1, flip_flip]

/-- **Known records**: reset them all, then write them back. -/
theorem stamp_wipe (v : Nat → Bool) {τ : DensityMat dim} : ∀ ws : List (Fin dim), ws.Nodup →
    (∀ w ∈ ws, SuppAt dim w (v w) τ) → stamp dim v ws (wipe dim ws τ) = τ
  | [], _, _ => wipe_nil τ
  | w :: ws, hn, h => by
      have hw := (List.nodup_cons.mp hn).1
      have h1 : SuppAt dim w (v w) (wipe dim ws τ) :=
        wipe_supp (h w (List.mem_cons_self ..)) ws fun u hu e ↦ hw (by rwa [← Fin.ext e])
      show stamp dim v ws (if v w then conjBy (pad_u dim w σx) (wipe dim (w :: ws) τ)
        else wipe dim (w :: ws) τ) = τ
      rw [wipe_cons, restore_one w h1]
      exact stamp_wipe v ws (List.nodup_cons.mp hn).2 fun u hu ↦ h u (List.mem_cons_of_mem _ hu)

/-! ## A branch on the channel's register -/

variable (L : Layout)

/-- The data wires, read in a logical register. -/
def dataOut : Wiring L.dim L.lw :=
  ⟨fun w ↦ if h : w.val < L.dc ∧ w.val < L.dim then some ⟨w.val, h.2⟩ else none, fun e f w h1 h2 ↦ by
    simp only at h1 h2
    split at h1 <;> split at h2 <;> simp_all [Fin.ext_iff]⟩

/-- The record wires. -/
def recordWires : List (Fin L.dim) :=
  (List.finRange L.dim).filter fun w ↦ decide (L.dc ≤ w.val ∧ w.val < L.D)

/-- The wires after the records. -/
def workWires : List (Fin L.dim) := (List.finRange L.dim).filter fun w ↦ decide (L.D ≤ w.val)

/-- **A branch on the channel's register**: its state on the data wires, its records on the record
wires, `|0⟩` everywhere else. -/
noncomputable def place (s : State (Density L.lw)) : DensityMat L.dim :=
  stamp L.dim (s.records .c) (recordWires L) (rv L.dim ((dataOut L).view s.quantum))

variable {L}

/-- Resetting everything but the data leaves the branch's state on the data wires. -/
theorem wipe_view (hL : L.OK) {st : LinkSt} {ω : Wiring L.lw L.dim} (hω : Carries L st ω)
    {q : Density L.lw} {τ : DensityMat L.dim} (h : ω.clean q = ω.view (rv L.dim τ)) :
    wipe L.dim (recordWires L ++ workWires L) τ = rv L.dim ((dataOut L).view q) := by
  have o0 := hL.data; have o1 := hL.records
  have hdead : (dataOut L).view (ω.clean q) = (dataOut L).view q := by
    refine view_resets_dead _ _ _ fun w hw ↦ ?_
    have hl : ¬ ω.Live w := by simpa using! (List.mem_filter.mp hw).2
    simp only [dataOut]
    rw [dite_eq_right]
    rintro ⟨h1, h2⟩
    exact hl ⟨⟨w.val, h2⟩, (hω _ _).mpr (.inl ⟨rfl, h1⟩)⟩
  have hmem : ∀ w : Fin L.dim, w ∈ recordWires L ++ workWires L ↔ L.dc ≤ w.val := by
    intro w
    simp only [recordWires, workWires, List.mem_append, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    omega
  have hcomp : (Wiring.id L.dim).killSrcs (recordWires L ++ workWires L) =
      Wiring.comp (dataOut L) ω := by
    refine Wiring.ext (funext fun e ↦ ?_)
    rw [Wiring.killSrcs_src]
    simp only [Wiring.id, Wiring.comp, hmem]
    by_cases he : L.dc ≤ e.val
    · rw [ite_eq_left he]
      cases hs : ω.src e with
      | none => rfl
      | some w =>
        rcases (hω _ _).mp hs with ⟨h1, h2⟩ | ⟨j, k, _, hw, _⟩
        · omega
        · simp only [Option.bind_some, dataOut]
          rw [dite_eq_right (by omega)]
    · rw [ite_eq_right he]
      have hs : ω.src e = some ⟨e.val, by omega⟩ := (hω _ _).mpr (.inl ⟨rfl, by simp only; omega⟩)
      rw [hs]
      simp only [Option.bind_some, dataOut]
      rw [dite_eq_left ⟨by omega, e.isLt⟩]
  show rv L.dim (resets L.dim _ (rv L.dim τ)) = _
  rw [← hdead, h, view_comp, ← hcomp, ← Wiring.resets_view, Wiring.id_view]

/-- **An observable on data and records sees the placed branch.** -/
theorem branch_trace (hL : L.OK) {st : LinkSt} {s : State (Density L.lw)} {τ : DensityMat L.dim}
    (h : RelB L st s τ) {O : Square L.dim} (hO : ∀ w, L.D ≤ w → CommutesAt O w) :
    Matrix.trace (O * τ) = Matrix.trace (O * place L s) := by
  obtain ⟨ω, hω, hq⟩ := h.wires
  have hwork : ∀ w ∈ workWires L, L.D ≤ w.val := fun w hw ↦ by
    simpa [workWires] using! hw
  have hrec : ∀ w ∈ recordWires L, L.dc ≤ w.val ∧ w.val < L.D := fun w hw ↦ by
    simpa [recordWires] using! hw
  have happ : wipe L.dim (recordWires L ++ workWires L) τ =
      wipe L.dim (recordWires L) (wipe L.dim (workWires L) τ) := by
    show rv L.dim (resets L.dim _ (rv L.dim τ)) =
      rv L.dim (resets L.dim _ (rv L.dim (rv L.dim (resets L.dim _ (rv L.dim τ)))))
    rw [rv_rv, resets_append]
  rw [← trace_wipe τ (workWires L) fun w hw ↦ hO w (hwork w hw), place, ← wipe_view hL hω hq, happ,
    stamp_wipe (s.records .c) (recordWires L) ((List.nodup_finRange _).filter _) fun w hw ↦ ?_]
  refine wipe_supp (h.crec w (hrec w hw).1 (hrec w hw).2) _ fun u hu e ↦ ?_
  have := hwork u hu; have := (hrec w hw).2
  omega

#verify_clean stamp_wipe
#verify_clean wipe_view
#verify_clean branch_trace

end FormalRV.Compile.Passes.Link
