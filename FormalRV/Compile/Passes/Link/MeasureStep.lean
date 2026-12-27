import FormalRV.Compile.Passes.Link.Resolve
import FormalRV.Compile.Passes.Link.WireMeas
import FormalRV.QParamPPM.Pauli.PauliProductResources

/-!
# A measurement is the same instrument in the two meanings

The channel measures a Pauli product with a parity ladder and flips a clean record wire when the
outcome is `1`; its state becomes the sum of two pieces.  Each piece is the instrument's branch for
that outcome (`Sim.measureProgram`, `Sim.measureLocal`: a record of the source program, and a
record of the measurement layer).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Link

open Matrix
open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.PauliRotation (projHalf)
open FormalRV.PPM.Prog (PKind PFactor PauliProduct)
open FormalRV.QParamPPM FormalRV.QParamPPM.Instrument
open FormalRV.QParamPPM.CczTeleport (rv rv_conjTranspose)
open FormalRV.QParamPPM.LadderConjugation (signOf padX_conjTranspose)
open FormalRV.QParamPPM.MeasureResetCore FormalRV.QParamPPM.QuarterRotEncapsulation
open FormalRV.QParamPPM.PauliBasisConjugation (paulis)
open FormalRV.QParamPPM.PauliBasisPin (measurementCom)
open FormalRV.QParamPPM.PauliMeasurementChannel (measurement_channel_clean)
open FormalRV.QParamPPM.PauliProductResources (paulis_adjoint halfProj_comm_resource)
open FormalRV.QParamSpecPPM.Junk
open FormalRV.Compile.AddressedPauliMatrix (Density)
open FormalRV.Compile.Passes.WireView
open FormalRV.Compile.CanonicalSourceExecution (Word product)

/-! ## The piece of one outcome -/

section Piece

variable {dim lw : Nat}

/-- The part of the channel's state with outcome `b`, the outcome stored on the record wire. -/
noncomputable def piece (dim r : Nat) (P : PauliProduct) (b : Bool) (τ : DensityMat dim) :
    DensityMat dim :=
  if b then conjBy (pad_u dim r σx) (conjBy (halfProj dim (signOf b) (paulis dim P)) τ)
  else conjBy (halfProj dim (signOf b) (paulis dim P)) τ

theorem piece_view (ω : Wiring lw dim) {P : PauliProduct} {words : List Word}
    (hd : (P.map PFactor.qubit).Nodup) (hw : ∀ f ∈ P, f.qubit < dim)
    (hrel : ω.WordsRel (groundWords P) words) {r : Nat} (hr : r < dim)
    (hsrc : ω.src ⟨r, hr⟩ = none) {q : Matrix (Fin (2 ^ lw)) (Fin (2 ^ lw)) ℂ} {τ : DensityMat dim}
    (h : ω.clean q = ω.view (rv dim τ)) (b : Bool) :
    ω.clean (projHalf (product lw words) b * q * projHalf (product lw words) b) =
      ω.view (rv dim (piece dim r P b τ)) := by
  have hA := lifts_halfProj ω hd hw hrel b
  have hK : (halfProj dim (signOf b) (paulis dim P))ᴴ = halfProj dim (signOf b) (paulis dim P) :=
    halfProj_conjTranspose (signOf_star b) (paulis_adjoint dim P hd)
  have hv : ω.view (rv dim (conjBy (halfProj dim (signOf b) (paulis dim P)) τ)) =
      projHalf (product lw words) b * ω.view (rv dim τ) * projHalf (product lw words) b := by
    rw [rv_conjBy, ← rv_conjTranspose, hK, ω.lifts_conj hA hA]
  rw [ω.clean_conj (fun w hw ↦ offWire_projHalf ω hrel b w hw)
    (fun w hw ↦ offWire_projHalf ω hrel b w hw), h, ← hv, piece]
  cases b with
  | false => rfl
  | true => exact (view_flip_dead ω (e := ⟨r, hr⟩) hsrc _).symm

theorem suppAt_flip_other {w r : Nat} (hwr : r ≠ w) {x : Bool} {σ : DensityMat dim}
    (h : SuppAt dim w x σ) : SuppAt dim w x (conjBy (pad_u dim r σx) σ) := by
  have := suppAt_X_other hwr h
  rwa [conjBy, padX_conjTranspose]

/-- A wire the measurement does not touch keeps its value. -/
theorem piece_supp {r w : Nat} {P : PauliProduct} (hwP : w ∉ P.map PFactor.qubit) (hwr : r ≠ w)
    {x : Bool} {τ : DensityMat dim} (h : SuppAt dim w x τ) (b : Bool) :
    SuppAt dim w x (piece dim r P b τ) := by
  have hK : SuppAt dim w x (conjBy (halfProj dim (signOf b) (paulis dim P)) τ) :=
    suppAt_conjBy _ (halfProj_comm_resource dim w P hwP _ b) h
  unfold piece
  split
  · exact suppAt_flip_other hwr hK
  · exact hK

/-- The record wire holds the outcome. -/
theorem piece_record {r : Nat} (hr : r < dim) {P : PauliProduct} (hrP : r ∉ P.map PFactor.qubit)
    {τ : DensityMat dim} (h : SuppAt dim r false τ) (b : Bool) :
    SuppAt dim r b (piece dim r P b τ) := by
  have hK : SuppAt dim r false (conjBy (halfProj dim (signOf b) (paulis dim P)) τ) :=
    suppAt_conjBy _ (halfProj_comm_resource dim r P hrP _ b) h
  cases b with
  | false => exact hK
  | true => exact suppAt_conjBy_flip_ft hr hK

end Piece

/-! ## The two record files -/

variable {L : Layout} {st : LinkSt} {off : Nat} {P : List PFactorS}
  {ws : List (PKind × Nat × Nat)}

/-- A wire that carries nothing. -/
theorem carries_none (hw : WF L st) {ω : Wiring L.lw L.dim} (hω : Carries L st ω)
    {r : Nat} (hr : r < L.dim) (h1 : L.dc ≤ r) (h2 : ∀ k, k < st.site → L.ab + k < L.mb → r ≠ L.ab + k) :
    ω.src ⟨r, hr⟩ = none := by
  cases hs : ω.src ⟨r, hr⟩ with
  | none => rfl
  | some w =>
    rcases (hω _ _).mp hs with ⟨he, hlt⟩ | ⟨j, k, hj, _, he⟩
    · simp only at he; omega
    · exact absurd he (h2 k (hw.pm j k hj).1 (hw.pm j k hj).2)

/-- **A measurement into a record of the source program.** -/
theorem Sim.measureProgram (hL : L.OK) (hw : WF L st) (h : resolve L st off P = some ws) {i : Nat}
    (hi : fresh L st i = true) :
    Sim L st { st with wr := i :: st.wr } (measurementCom L.dim L.ma i (chanProduct ws))
      (sourceMeasurement (sourcePlan (product L.lw (logicalWords ws))) .c i) := by
  have hf := (resolve_some L h).1
  have hd := chan_nodup h
  have hlt := chan_lt hL hw hf
  have o1 := hL.records; have o2 := hL.sites; have o3 := hL.slots
  have o4 := hL.parity; have o5 := hL.fits
  simp only [fresh, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hi
  obtain ⟨⟨hi1, hi2⟩, hi3⟩ := hi
  have hiP : i ∉ (chanProduct ws).map PFactor.qubit := fun hm ↦ by
    rcases chan_wires hw hf hm with h' | ⟨k, _, _, h'⟩ <;> omega
  have hmaP : L.ma ∉ (chanProduct ws).map PFactor.qubit := fun hm ↦ by
    rcases chan_wires hw hf hm with h' | ⟨k, _, _, h'⟩ <;> omega
  intro s τ hs
  obtain ⟨ω, hω, hq⟩ := hs.wires
  have hclean : SuppAt L.dim i false τ := by
    have := hs.crec i hi1 hi2
    rwa [hs.cfresh i hi1 hi2 hi3] at this
  have hbranch : ∀ b, RelB L { st with wr := i :: st.wr }
      (measuredState s .c i b (projHalf (product L.lw (logicalWords ws)) b * s.quantum *
        projHalf (product L.lw (logicalWords ws)) b)) (piece L.dim i (chanProduct ws) b τ) := by
    intro b
    refine ⟨⟨ω, hω, piece_view ω hd hlt (wordsRel hL hw hω hf) (by omega)
      (carries_none hw hω _ hi1 fun k _ _ ↦ by omega) hq b⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact piece_supp hmaP (by omega) hs.parity b
    · intro k hk hk2
      refine piece_supp (fun hm ↦ ?_) (by omega) (hs.sites k hk hk2) b
      rcases chan_wires hw hf hm with h' | ⟨k', h1, _, h'⟩
      · omega
      · simp only at hk; omega
    · intro k hk hk2
      refine piece_supp (fun hm ↦ ?_) (by omega) (hs.slots k hk hk2) b
      rcases chan_wires hw hf hm with h' | ⟨k', _, _, h'⟩ <;> omega
    · intro j hj1 hj2
      by_cases hji : j = i
      · subst hji
        simpa [measuredState] using! piece_record (by omega) hiP hclean b
      · have : (measuredState s .c i b (projHalf (product L.lw (logicalWords ws)) b * s.quantum *
            projHalf (product L.lw (logicalWords ws)) b)).records .c j = s.records .c j := by
          simp [measuredState, State.write, hji]
        rw [this]
        refine piece_supp (fun hm ↦ ?_) (Ne.symm hji) (hs.crec j hj1 hj2) b
        rcases chan_wires hw hf hm with h' | ⟨k', _, _, h'⟩ <;> omega
    · intro j hj1 hj2 hjw
      have hji : j ≠ i := fun e ↦ hjw (by simp [e])
      have := hs.cfresh j hj1 hj2 fun hm ↦ hjw (List.mem_cons_of_mem _ hm)
      simpa [measuredState, State.write, hji] using! this
    · intro k w hk
      have hk' := hs.mrec k w hk
      have hwr := hw.rm k w hk
      have : (measuredState s .c i b (projHalf (product L.lw (logicalWords ws)) b * s.quantum *
          projHalf (product L.lw (logicalWords ws)) b)).records .m k = s.records .m k := by
        simp [measuredState, State.write]
      rw [this]
      refine piece_supp (fun hm ↦ ?_) (by omega) hk' b
      rcases chan_wires hw hf hm with h' | ⟨k', _, _, h'⟩ <;> omega
  refine ⟨_, [piece L.dim i (chanProduct ws) false τ, piece L.dim i (chanProduct ws) true τ], rfl,
    .cons (hbranch false) (.cons (hbranch true) .nil), ?_⟩
  rw [measurement_channel_clean L.dim L.ma i _ hL.fits hd hlt hmaP hiP (by omega) τ hs.parity]
  simp only [piece, List.sum_cons, List.sum_nil, add_zero, ite_true, Bool.false_eq_true, ite_false]
  exact add_comm _ _

/-- **A measurement into a record of the measurement layer**, on a fresh wire. -/
theorem Sim.measureLocal (hL : L.OK) (hw : WF L st) (h : resolve L st off P = some ws) (k₀ : Nat)
    (hs₀ : L.mb + st.slot < L.ma) :
    Sim L st (st.record k₀) (measurementCom L.dim L.ma (L.mb + st.slot) (chanProduct ws))
      (sourceMeasurement (sourcePlan (product L.lw (logicalWords ws))) .m k₀) := by
  have hf := (resolve_some L h).1
  have hd := chan_nodup h
  have hlt := chan_lt hL hw hf
  have o1 := hL.records; have o2 := hL.sites; have o3 := hL.slots
  have o4 := hL.parity; have o5 := hL.fits
  have hrP : L.mb + st.slot ∉ (chanProduct ws).map PFactor.qubit := fun hm ↦ by
    rcases chan_wires hw hf hm with h' | ⟨k, _, _, h'⟩ <;> omega
  have hmaP : L.ma ∉ (chanProduct ws).map PFactor.qubit := fun hm ↦ by
    rcases chan_wires hw hf hm with h' | ⟨k, _, _, h'⟩ <;> omega
  intro s τ hs
  obtain ⟨ω, hω, hq⟩ := hs.wires
  have hclean : SuppAt L.dim (L.mb + st.slot) false τ := hs.slots _ le_rfl hs₀
  have hbranch : ∀ b, RelB L (st.record k₀)
      (measuredState s .m k₀ b (projHalf (product L.lw (logicalWords ws)) b * s.quantum *
        projHalf (product L.lw (logicalWords ws)) b))
      (piece L.dim (L.mb + st.slot) (chanProduct ws) b τ) := by
    intro b
    refine ⟨⟨ω, hω, piece_view ω hd hlt (wordsRel hL hw hω hf) (by omega)
      (carries_none hw hω _ (by omega) fun k _ _ ↦ by omega) hq b⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact piece_supp hmaP (by omega) hs.parity b
    · intro k hk hk2
      simp only [LinkSt.record] at hk
      refine piece_supp (fun hm ↦ ?_) (by omega) (hs.sites k hk hk2) b
      rcases chan_wires hw hf hm with h' | ⟨k', h1, _, h'⟩ <;> omega
    · intro k hk hk2
      simp only [LinkSt.record] at hk
      refine piece_supp (fun hm ↦ ?_) (by omega) (hs.slots k (by omega) hk2) b
      rcases chan_wires hw hf hm with h' | ⟨k', _, _, h'⟩ <;> omega
    · intro j hj1 hj2
      have : (measuredState s .m k₀ b (projHalf (product L.lw (logicalWords ws)) b * s.quantum *
          projHalf (product L.lw (logicalWords ws)) b)).records .c j = s.records .c j := by
        simp [measuredState, State.write]
      rw [this]
      refine piece_supp (fun hm ↦ ?_) (by omega) (hs.crec j hj1 hj2) b
      rcases chan_wires hw hf hm with h' | ⟨k', _, _, h'⟩ <;> omega
    · intro j hj1 hj2 hjw
      have := hs.cfresh j hj1 hj2 hjw
      simpa [measuredState, State.write] using! this
    · intro k w hk
      simp only [LinkSt.record] at hk
      by_cases hkk : k = k₀
      · subst hkk
        rw [ite_eq_left rfl] at hk
        cases Option.some.inj hk
        simpa [measuredState] using! piece_record (by omega) hrP hclean b
      · rw [ite_eq_right hkk] at hk
        have hwr := hw.rm k w hk
        have : (measuredState s .m k₀ b (projHalf (product L.lw (logicalWords ws)) b * s.quantum *
            projHalf (product L.lw (logicalWords ws)) b)).records .m k = s.records .m k := by
          simp [measuredState, State.write, hkk]
        rw [this]
        refine piece_supp (fun hm ↦ ?_) (by omega) (hs.mrec k w hk) b
        rcases chan_wires hw hf hm with h' | ⟨k', _, _, h'⟩ <;> omega
  refine ⟨_, [piece L.dim (L.mb + st.slot) (chanProduct ws) false τ,
    piece L.dim (L.mb + st.slot) (chanProduct ws) true τ], rfl,
    .cons (hbranch false) (.cons (hbranch true) .nil), ?_⟩
  rw [measurement_channel_clean L.dim L.ma _ _ hL.fits hd hlt hmaP hrP (by omega) τ hs.parity]
  simp only [piece, List.sum_cons, List.sum_nil, add_zero, ite_true, Bool.false_eq_true, ite_false]
  exact add_comm _ _

#verify_clean Sim.measureProgram
#verify_clean Sim.measureLocal

end FormalRV.Compile.Passes.Link
