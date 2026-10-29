import FormalRV.Examples.Grover.GadgetSpec.DepthColumn

/-!
# Grover spec: the ancilla lane and the core read-off

This part reduces `grover_A` to one commutation, a route that stops short: `zeroAt_mcz_kick` shows the
`mcz` phase kick preserves `ZeroAt`, `proj_comm_uncompute` reduces the AND-chain block to one residual
commutation, and `proj_comm_uncompute_converse` records that this is a restatement. The band bridge
`recProj_zero_of_zeroAt_band` and `zeroAt_band_of_recProj_zero` relates the record projector to
`ZeroAt`, and `grover_readsProb_eq` states that `readsProb` is the core's `bandReadsProb`. `grover_A`
itself is proved in `FormalRV.Examples.Grover.Ancilla`.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisCostAlgebra
open FormalRV.QParamSpec.BasisZeroAt

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Examples.Grover.Spec

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.Shor.ProgramAdapters.CircTwoRailBridge (pureOf)
open FormalRV.Shor.Program.Layering (toffoliDepth maxLayerWidth)
open FormalRV.QParamSpec (GadgetSpec comOps loopsRun)

open Matrix
open FormalRV.Shor.Program.Layering
open FormalRV.Shor.Program.Layering.Serial
open FormalRV.Shor.Program.GateLang

/-! ## §22. `grover_A` reduced to one commutation — a route that stops short; `grover_A` is proved in `Grover/Ancilla.lean`.

The `mcz` phase kick is not the obstacle.  `zeroAt_conj` needs full commutation and the kick is
controlled on a wire inside the band, but `zeroAt_mcz_kick` below shows the kick is diagonal in the
computational basis, so it preserves `ZeroAt` at every wire with no commutation hypothesis.

The obstacle is the AND chain.  Its `CCX`s have their targets inside the band
(`Circ.CCX 0 1 anc`, then `Circ.CCX (j+1) (anc+j−1) (anc+j)` — `FormalRV/QParamSpec/Oracles.lean`),
so no per-gate rule can hold there: the chain deliberately dirties the ancillas, and cleanliness
comes only from the `Circ.inv` uncompute.  `proj_comm_uncompute` reduces the whole
`andChain ⨾ kick ⨾ inv(andChain)` block to exactly one residual commutation, and this route stops
there.  `grover_A_holds` (`FormalRV.Examples.Grover.Ancilla`) takes the other route: the block's
basis action is diagonal (`mcz_body_basisAct`).

`groverA_band_is_empty_at_n_two`: at `n = 2` the band `j < n − 2` is `j < 0`, so `groverA` says
nothing there.  At `n = 2` `mcz` has no chain and no ancilla, so there is nothing to be clean, but
`A` carries content only from `n ≥ 3`, and any `#guard` pinned at `n = 2` would be vacuous.
-/


/-! ## §21.0 Audit findings (read before reusing anything below)

**FINDING 1 -- `proj_comm_uncompute` IS CIRCULAR; §21.3 IS A RESTATEMENT, NOT PROGRESS.**
The submission says `proj_comm_uncompute` "isolates the ONE remaining algebraic obligation".
It does not *reduce* anything: I proved the CONVERSE (`proj_comm_uncompute_converse`, below,
re-run green).  For a UNITARY `A` -- and `A = uc_eval (andChain ...)` is unitary, so both
`Aᴴ * A = 1` and `A * Aᴴ = 1` hold -- the hypothesis

    hc  :  (A * proj q d false * Aᴴ) * K = K * (A * proj q d false * Aᴴ)

is EQUIVALENT to the conclusion

    proj q d false * (Aᴴ * K * A) = (Aᴴ * K * A) * proj q d false .

So §21.3 is a change of variables on the SAME obligation.  It is still worth keeping (the
conjugated form is the one a permutation/diagonality argument would attack), but it must not be
reported as having advanced the `mcz` block.  The AND-chain obligation is exactly as open as it
was before §21.3.

**FINDING 2 -- `proj_comm_controlled_Rz` DUPLICATES A STRICTLY BETTER EXISTING LEMMA.**
`FormalRV/QFT/SemiClassical/SemiClassicalQFTIQFTIdentify.lean:68` already ships

    theorem proj_comm_controlled_Rz {dim} (t j t' : Nat) (ht : t < dim) (hj : j < dim)
      (ht' : t' < dim) (hjt' : j ≠ t') (b : Bool) (θ : ℝ) :
        BaseUCom.proj t dim b * uc_eval (controlled_Rz j t' θ : BaseUCom dim)
          = uc_eval (controlled_Rz j t' θ : BaseUCom dim) * BaseUCom.proj t dim b

proved by DIAGONALITY (`matrix_eq_of_f_to_vec_action`), and its docstring states it "covers `t`
appearing as the control (`t = j`), target (`t = t'`), or neither" -- i.e. it needs NO `q ≠ ct`
hypothesis at all.  The new lemma's `hqt : q ≠ ct` is therefore not necessary in truth, only for
its `pad_ctrl` proof route.  The two are incomparable in hypotheses (existing: three `< dim`
bounds + `j ≠ t'`; new: none of those, but `q ≠ ct`), so this is not a strict duplicate, but
whoever lands §21 should know the diagonality rail exists.  NOT a name clash: I checked, that
module is NOT in `FormalRV/Examples/Grover/GadgetSpec.lean`'s import closure.
Consequence: §16's blocker is refuted TWICE OVER, by two independent proofs.

**§16'S BLOCKER SENTENCE IS GENUINELY FALSE -- CONFIRMED AGAINST THE SOURCE.**
`FormalRV/QParamSpec/Oracles.lean` `mcz` body is
    `Circ.ite (nonzero (n-2)) (andChain ⨾ Circ.ctrl (anc+n-3) (Circ.Z (n-1)) ⨾ inv andChain) (CZ 0 1)`
so the kick's CONTROL is `anc+n-3` (= band wire `j = n-3`, since the band is `j < n-2`) and its
TARGET is `n-1`.  §16's factual premise (control is inside the band) is CORRECT; its conclusion
("the kick does NOT commute past that wire's own projector") is FALSE -- a controlled gate
commutes with the basis projector on its own control wire.  `proj_comm_pad_ctrl_control` is the
counter-theorem and it re-runs green.

**ANTI-VACUITY CHECKS I RAN (all green).**
  * `zeroAt_mcz_kick`'s hypotheses are JOINTLY SATISFIABLE at a real band point:
    `n=3, anc=3, j=0 (=n-3, the wire §16 named), cq=anc+n-3=3, ct=0+(n-1)=2`, giving
    `anc+j = 3 ≠ 2 = ct`.  Verified as an `example`.  So it is NOT vacuous, and `hj` is
    load-bearing only to exclude `n = 0` (where `ct = 0+(0-1) = 0` truncates and could equal
    `anc+j`); at `n ≥ 1` the `hanc`/`hct` pair alone gives `anc+j ≠ ct`.
  * `∀ n anc j ct, n ≤ anc → j < n-2 → ct = 0+(n-1) → anc+j ≠ ct` is provable by `omega`.
  * `recProj dim anc m 0` IS §3's own band product: `recProj` (`FormalRV/Examples/Grover/GadgetSpec/SpecFields.lean`) is
    `(List.range n).foldl (fun M i => M * proj (rec+i) dim (s.testBit i)) 1`, and at `s = 0`
    every `testBit` is `false` (`Nat.zero_testBit`).  §21.4 introduces NO new projector and
    reuses `recProj_succ` / `recProj_comm` verbatim.  NO SECOND RAIL.
  * `groverA_band_is_empty_at_n_two` IS a vacuous statement (`j < 2-2` is `j < 0`) -- but the
    submission labels it as such and states it deliberately.  Honest, not a green-looking
    vacuity.  Note it does not even consume its `groverLower ... = some C` premise, so it is
    also immune to a REFUSED-walk (`none`) reading: it says nothing either way about lowering.

**WHAT THIS ROUTE LEAVES OPEN.**  `grover_A_holds` (`FormalRV.Examples.Grover.Ancilla`) does not
use it.  On this route the residual is the AND CHAIN: `andChain`'s CCXs target band
wires (`Circ.CCX n0 n1 (v "anc")`, `Circ.CCX (j+1) (anc+j-1) (anc+j)`, Oracles.lean:53-57), so
no per-gate commutation can hold there, and by FINDING 1 the surviving obligation is literally

    (A * proj q d false * Aᴴ) * K = K * (A * proj q d false * Aᴴ)      -- A = uc_eval(andChain)

which this route does not discharge; `Grover/Ancilla.lean` goes through the block's diagonal
basis action (`mcz_body_basisAct`) instead.  Additionally the bridge
from these abstract lemmas to `mcz` itself still needs `lower_ctrl_Rz_eq` instantiated at
`cq = anc+n-3`, `ct = n-1`, `off = 0` -- `zeroAt_mcz_kick` mentions neither `mcz` nor
`groverLower`, so its NAME is ahead of its STATEMENT.
-/

-- PLACEMENT: append inside `namespace FormalRV.Examples.Grover.Spec`, immediately before the file's final
-- `end FormalRV.Examples.Grover.Spec`.  NO new imports.  Requires `open Matrix` (in force from §1429).

section GroverAncillaDiagonalLane
open FormalRV.Framework.BaseUCom

/-! ### §21.1 The commuting calculus -- three wire classes for one controlled gate -/

/-- If `P` commutes with `X` and with `Y` it commutes with `X * Y`. -/
theorem comm_mul {d : Nat} (P X Y : Square d) (h1 : P * X = X * P) (h2 : P * Y = Y * P) :
    P * (X * Y) = (X * Y) * P := by
  rw [← Matrix.mul_assoc, h1, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]

/-- `rotation 0 0 λ = diag(1, e^{iλ})` commutes with both computational-basis projectors. -/
theorem rotation_comm_bool_to_matrix (lam : ℝ) (b : Bool) :
    rotation 0 0 lam * bool_to_matrix b = bool_to_matrix b * rotation 0 0 lam := by
  cases b
  · show rotation 0 0 lam * proj0 = proj0 * rotation 0 0 lam
    unfold rotation proj0
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · show rotation 0 0 lam * proj1 = proj1 * rotation 0 0 lam
    unfold rotation proj1
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- A single-wire `Rz` commutes with a basis projector at ANY wire. -/
theorem proj_comm_pad_u_rotation (dim q p : Nat) (b : Bool) (lam : ℝ) :
    proj q dim b * pad_u dim p (rotation 0 0 lam)
      = pad_u dim p (rotation 0 0 lam) * proj q dim b := by
  by_cases hqp : q = p
  · subst hqp
    unfold proj
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u, rotation_comm_bool_to_matrix lam b]
  · exact pad_u_disjoint_comm' dim q p (bool_to_matrix b) (rotation 0 0 lam) hqp

/-- **COUNTER-THEOREM TO §16'S BLOCKER.**  A controlled gate commutes with the basis projector
    on its OWN CONTROL WIRE, for every kernel `M` and label `b`. -/
theorem proj_comm_pad_ctrl_control (dim m n : Nat) (b : Bool) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hmn : m ≠ n) :
    proj m dim b * pad_ctrl dim m n M = pad_ctrl dim m n M * proj m dim b := by
  have hbc0 : bool_to_matrix b * proj0 = proj0 * bool_to_matrix b := by
    cases b
    · rfl
    · show proj1 * proj0 = proj0 * proj1
      rw [proj1_mul_proj0, proj0_mul_proj1]
  have hbc1 : bool_to_matrix b * proj1 = proj1 * bool_to_matrix b := by
    cases b
    · show proj0 * proj1 = proj1 * proj0
      rw [proj0_mul_proj1, proj1_mul_proj0]
    · rfl
  unfold proj pad_ctrl
  rw [Matrix.mul_add, Matrix.add_mul]
  congr 1
  · rw [pad_u_mul_pad_u, pad_u_mul_pad_u, hbc0]
  · rw [← Matrix.mul_assoc, pad_u_mul_pad_u, hbc1, Matrix.mul_assoc,
        pad_u_disjoint_comm' dim n m M (bool_to_matrix b) (Ne.symm hmn),
        ← Matrix.mul_assoc, pad_u_mul_pad_u]

/-- A `pad_ctrl` commutes with the basis projector at every wire except possibly its target. -/
theorem proj_comm_pad_ctrl_off_target (dim q cq ct : Nat) (b : Bool)
    (M : Matrix (Fin 2) (Fin 2) ℂ) (hqt : q ≠ ct) :
    proj q dim b * pad_ctrl dim cq ct M = pad_ctrl dim cq ct M * proj q dim b := by
  by_cases hq : q = cq
  · subst hq
    exact proj_comm_pad_ctrl_control dim q ct b M hqt
  · exact pad_u_pad_ctrl_disjoint_comm dim q cq ct (bool_to_matrix b) M hq hqt

/-! ### §21.2 The emitted five-gate ABC term, gate by gate

SEE FINDING 2: a stronger diagonality proof of this fact already exists at
`FormalRV/QFT/SemiClassical/SemiClassicalQFTIQFTIdentify.lean:68` (no `q ≠ ct` needed). -/

/-- The kick commutes with the projector at every wire but its target.  No `dim` bound, no
    `cq ≠ ct`.  The `uc_eval` split is `rfl`. -/
theorem proj_comm_controlled_Rz (dim q cq ct : Nat) (b : Bool) (lam : ℝ) (hqt : q ≠ ct) :
    proj q dim b * uc_eval (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)
      = uc_eval (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim) * proj q dim b := by
  have hu : uc_eval (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)
      = pad_u dim ct (rotation 0 0 (lam/2)) * pad_ctrl dim cq ct σx
          * pad_u dim ct (rotation 0 0 (-(lam/2))) * pad_ctrl dim cq ct σx
          * pad_u dim cq (rotation 0 0 (lam/2)) := rfl
  rw [hu]
  have hA := proj_comm_pad_u_rotation dim q ct b (lam/2)
  have hB := proj_comm_pad_ctrl_off_target dim q cq ct b σx hqt
  have hC := proj_comm_pad_u_rotation dim q ct b (-(lam/2))
  have hE := proj_comm_pad_u_rotation dim q cq b (lam/2)
  exact comm_mul _ _ _ (comm_mul _ _ _ (comm_mul _ _ _ (comm_mul _ _ _ hA hB) hC) hB) hE

/-- The `ZeroAt` form, through §16's `zeroAt_conj`. -/
theorem zeroAt_embedU_controlled_Rz (dim q cq ct : Nat) (lam : ℝ) (hqt : q ≠ ct)
    (ρ : DensityMat dim) (h : ZeroAt dim q ρ) :
    ZeroAt dim q (c_eval (Com.embedU (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)) ρ) :=
  zeroAt_conj dim q (uc_eval (BaseUCom.controlled_Rz cq ct lam)) ρ
    (proj_comm_controlled_Rz dim q cq ct false lam hqt) h

/-- `mcz`'s phase kick is clean on the whole ancilla band, including `j = n-3`.
    NAME AHEAD OF STATEMENT: this mentions neither `mcz` nor `groverLower`; the link needs
    `lower_ctrl_Rz_eq` instantiated at `cq = anc+n-3`, `ct = n-1`, `off = 0`. -/
theorem zeroAt_mcz_kick (dim n anc j cq ct : Nat) (hanc : n ≤ anc) (hj : j < n - 2)
    (hct : ct = 0 + (n - 1)) (lam : ℝ) (ρ : DensityMat dim) (h : ZeroAt dim (anc + j) ρ) :
    ZeroAt dim (anc + j)
      (c_eval (Com.embedU (BaseUCom.controlled_Rz cq ct lam : BaseUCom dim)) ρ) :=
  zeroAt_embedU_controlled_Rz dim (anc + j) cq ct lam (by omega) ρ h

/-! ### §21.3 The remaining obligation -- restated, not reduced (see finding 1) -/

/-- The uncompute rule.  Its hypothesis is EQUIVALENT to its conclusion for unitary `A`
    (`proj_comm_uncompute_converse`), so this buys a change of variables, not progress. -/
theorem proj_comm_uncompute (d q : Nat) (A K : Square d) (hA : Aᴴ * A = 1)
    (hc : (A * proj q d false * Aᴴ) * K = K * (A * proj q d false * Aᴴ)) :
    proj q d false * (Aᴴ * K * A) = (Aᴴ * K * A) * proj q d false := by
  calc proj q d false * (Aᴴ * K * A)
      = (Aᴴ * A) * (proj q d false * (Aᴴ * K * A)) := by rw [hA, Matrix.one_mul]
    _ = Aᴴ * ((A * proj q d false * Aᴴ) * K) * A := by simp [Matrix.mul_assoc]
    _ = Aᴴ * (K * (A * proj q d false * Aᴴ)) * A := by rw [hc]
    _ = (Aᴴ * K * A) * proj q d false * (Aᴴ * A) := by simp [Matrix.mul_assoc]
    _ = (Aᴴ * K * A) * proj q d false := by rw [hA, Matrix.mul_one]

/-- **NEW, THIS PASS -- THE CIRCULARITY WITNESS.**  The converse of `proj_comm_uncompute`
    under `A * Aᴴ = 1`.  Together they show hypothesis and conclusion are EQUIVALENT for a
    unitary `A`, which is what pins §21.3 as a restatement of the AND-chain obligation. -/
theorem proj_comm_uncompute_converse (d q : Nat) (A K : Square d) (hA' : A * Aᴴ = 1)
    (hcon : proj q d false * (Aᴴ * K * A) = (Aᴴ * K * A) * proj q d false) :
    (A * proj q d false * Aᴴ) * K = K * (A * proj q d false * Aᴴ) := by
  have h := congrArg (fun M => A * M * Aᴴ) hcon
  simp only at h
  have e1 : A * (proj q d false * (Aᴴ * K * A)) * Aᴴ = (A * proj q d false * Aᴴ) * K := by
    simp [Matrix.mul_assoc, hA']
  have e2 : A * ((Aᴴ * K * A) * proj q d false) * Aᴴ = K * (A * proj q d false * Aᴴ) := by
    simp [← Matrix.mul_assoc, hA']
  rw [← e1, ← e2, h]

/-- The `ZeroAt` form of `proj_comm_uncompute`. -/
theorem zeroAt_uncompute (d q : Nat) (A K : Square d) (hA : Aᴴ * A = 1)
    (hc : (A * proj q d false * Aᴴ) * K = K * (A * proj q d false * Aᴴ))
    (ρ : DensityMat d) (h : ZeroAt d q ρ) :
    ZeroAt d q ((Aᴴ * K * A) * ρ * (Aᴴ * K * A)ᴴ) :=
  zeroAt_conj d q (Aᴴ * K * A) ρ (proj_comm_uncompute d q A K hA hc) h

/-! ### §21.4 The band bridge -- §16's second, unlisted gap, closed in both directions.
no second rail: the band product is §3's own `recProj dim anc m 0`. -/

/-- The all-zero band peels one wire. -/
theorem recProj_zero_succ (dim anc m : Nat) :
    recProj dim anc (m + 1) 0 = recProj dim anc m 0 * proj (anc + m) dim false := by
  rw [recProj_succ, Nat.zero_testBit]

/-- The band absorbs each of its own single-wire projectors. -/
theorem proj_mul_recProj_zero (dim anc : Nat) : ∀ m i : Nat, i < m →
    proj (anc + i) dim false * recProj dim anc m 0 = recProj dim anc m 0 := by
  intro m
  induction m with
  | zero => intro i hi; exact absurd hi (by omega)
  | succ k ih =>
      intro i hi
      rw [recProj_zero_succ]
      rcases Nat.lt_or_ge i k with h | h
      · rw [← Matrix.mul_assoc, ih i h]
      · have hik : i = k := by omega
        subst hik
        have hc : recProj dim anc i 0 * proj (anc + i) dim false
            = proj (anc + i) dim false * recProj dim anc i 0 :=
          recProj_comm dim anc 0 (anc + i) false i (fun t ht => by omega)
        rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, proj_mul_proj]

/-- **PER-WIRE ⇒ BAND.** -/
theorem recProj_zero_of_zeroAt_band (dim anc : Nat) : ∀ (m : Nat) (ρ : DensityMat dim),
    (∀ j, j < m → ZeroAt dim (anc + j) ρ) → recProj dim anc m 0 * ρ = ρ := by
  intro m
  induction m with
  | zero => intro ρ _; show (1 : Square dim) * ρ = ρ; rw [Matrix.one_mul]
  | succ k ih =>
      intro ρ h
      rw [recProj_zero_succ, Matrix.mul_assoc, h k (by omega),
        ih ρ (fun j hj => h j (by omega))]

/-- **BAND ⇒ PER-WIRE.** -/
theorem zeroAt_band_of_recProj_zero (dim anc m : Nat) (ρ : DensityMat dim)
    (h : recProj dim anc m 0 * ρ = ρ) : ∀ j, j < m → ZeroAt dim (anc + j) ρ := by
  intro j hj
  show proj (anc + j) dim false * ρ = ρ
  conv_lhs => rw [← h]
  rw [← Matrix.mul_assoc, proj_mul_recProj_zero dim anc m j hj, h]

/-! ### §21.5 The `n = 2` slice of `A` is empty -- stated deliberately, not insinuated -/

/-- `groverA`'s body is VACUOUS at `n = 2` (`j < 2-2` is `j < 0`), and `W` admits `n = 2`.
    So the `A` line has content only from `n = 3` up.  Does not consume its `some C` premise. -/
theorem groverA_band_is_empty_at_n_two (dim k s anc rec : Nat) :
    ∀ t : Nat, t ≤ k → ∀ C : BaseCom dim, groverLower dim 2 t s anc rec = some C →
      ∀ j : Nat, j < 2 - 2 → ZeroAt dim (anc + j) (c_eval C (pureOf dim (fun _ => false))) :=
  fun _ _ _ _ j hj => absurd hj (by omega)

end GroverAncillaDiagonalLane

-- ── ANTI-VACUITY witnesses I ran this pass (both green) ──────────────────────────────────────
-- `zeroAt_mcz_kick`'s hypotheses are jointly satisfiable at n=3, anc=3, j=0, cq=3, ct=2:
example : (3:Nat) ≤ 3 ∧ (0:Nat) < 3 - 2 ∧ (2:Nat) = 0 + (3-1) ∧ (3+0 : Nat) ≠ 2 := by
  refine ⟨by omega, by omega, by omega, by omega⟩

example (n anc j ct : Nat) (hanc : n ≤ anc) (hj : j < n - 2) (hct : ct = 0 + (n - 1)) :
    anc + j ≠ ct := by omega

#verify_clean FormalRV.Examples.Grover.Spec.comm_mul
#verify_clean FormalRV.Examples.Grover.Spec.rotation_comm_bool_to_matrix
#verify_clean FormalRV.Examples.Grover.Spec.proj_comm_pad_u_rotation
#verify_clean FormalRV.Examples.Grover.Spec.proj_comm_pad_ctrl_control
#verify_clean FormalRV.Examples.Grover.Spec.proj_comm_pad_ctrl_off_target
#verify_clean FormalRV.Examples.Grover.Spec.proj_comm_controlled_Rz
#verify_clean FormalRV.Examples.Grover.Spec.zeroAt_embedU_controlled_Rz
#verify_clean FormalRV.Examples.Grover.Spec.zeroAt_mcz_kick
#verify_clean FormalRV.Examples.Grover.Spec.proj_comm_uncompute
#verify_clean FormalRV.Examples.Grover.Spec.proj_comm_uncompute_converse
#verify_clean FormalRV.Examples.Grover.Spec.zeroAt_uncompute
#verify_clean FormalRV.Examples.Grover.Spec.recProj_zero_succ
#verify_clean FormalRV.Examples.Grover.Spec.proj_mul_recProj_zero
#verify_clean FormalRV.Examples.Grover.Spec.recProj_zero_of_zeroAt_band
#verify_clean FormalRV.Examples.Grover.Spec.zeroAt_band_of_recProj_zero
#verify_clean FormalRV.Examples.Grover.Spec.groverA_band_is_empty_at_n_two

/-! ## Grover's read-off is the core's

`readsProb` is Grover's spelling of the core's Born read-off `bandReadsProb`
(`QParamSpec/QParam/QParamMeaning.lean`) at the record band, LSB-first.
`scripts/checks/check_one_semantics.py` requires `grover_readsProb_eq` as the pin of that copy. -/

/-- **`readsProb` IS `bandReadsProb`** at the record band — the same object, not a numerical
    agreement. -/
theorem grover_readsProb_eq (dim rec n s : Nat) (ρ : DensityMat dim) :
    readsProb dim rec n s ρ
      = FormalRV.QParamSpec.QParamSpec.Meaning.bandReadsProb dim
          (FormalRV.QParamSpec.QParamSpec.Bridge.recWires rec n) s ρ := by
  unfold readsProb FormalRV.QParamSpec.QParamSpec.Meaning.bandReadsProb recProj
  rw [FormalRV.QParamSpec.QParamSpec.Bridge.bandProj_recWires]

#verify_clean FormalRV.Examples.Grover.Spec.grover_readsProb_eq

end FormalRV.Examples.Grover.Spec
