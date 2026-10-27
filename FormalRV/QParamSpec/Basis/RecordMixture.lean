import FormalRV.QParamSpec.QParam.QParamMeaning
import FormalRV.Verifier.ProofGate

/-!
# Record-wire flips, branch sums and the uniform record mixture

A measuring block leaves its record band in a mixture: one branch per assignment to the records,
each branch the common core with an `X` on the records that read `1`. `xConj dim w` conjugates by
that `X` on wire `w`, `flipBy` flips a list of wires, `branchSum` sums a branch list over a common
core, `allMasks ws` lists all `2^|ws|` subsets of `ws`, and `mix dim ws A = branchSum dim (allMasks
ws) A` is the unnormalised uniform mixture over a record band (`mix_cons`: one more measured
record doubles it).

`forgetRest` (the reset-based "forget these wires" channel of `QParamMeaning`) is blind to a flip
on any wire it forgets (`forgetRest_mem_blind`, `forgetRest_flip_blind`), so it sees only the
number of branches (`forgetRest_branchSum`). That gives the list driver for the `| none =>` arm of
`specTriple`: `satisfiesKetStab_of_branches`, `_of_full_band` and `_of_two_branches`. The basis
facts `σx_conjTranspose` and `uc_eval_X_eq` (`X` is the pad of `σx`) are stated here for the
calculus. Channels that commute with a record flip are in `FlipCovariance`; the measuring Hoare
rules (`Hoare/Measure`), the readout frames (`Basis/Readout`), the event-distance bounds
(`Basis/Probability`), the Lookup example and the paper audits use this calculus.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.QParamSpec.Basis

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open Matrix

/-! ## §0 Basis facts, and `forgetRest` on sums -/

/-- `σx` is Hermitian. -/
theorem σx_conjTranspose : (σx : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = σx := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]

/-- The `X` gate on wire `w` is the pad of `σx` there. -/
theorem uc_eval_X_eq (dim w : Nat) :
    uc_eval (BaseUCom.X w : BaseUCom dim) = pad_u dim w σx := by
  show ueval_r dim w BaseUCom.U_X = _
  simp only [BaseUCom.U_X, ueval_r]
  rw [rotation_X]

/-- Forgetting wires is additive. -/
theorem forgetRest_add (dim : Nat) (rs : List Nat) (ρ σ : DensityMat dim) :
    forgetRest dim rs (ρ + σ) = forgetRest dim rs ρ + forgetRest dim rs σ :=
  FormalRV.Framework.BaseCom.c_eval_add _ _ _

/-- Forgetting wires sends `0` to `0`. -/
theorem forgetRest_zero (dim : Nat) (rs : List Nat) :
    forgetRest dim rs (0 : DensityMat dim) = 0 :=
  FormalRV.Framework.BaseCom.c_eval_zero _

/-- Forgetting a band that starts at `w` does not see an `X` conjugation on `w`. -/
theorem forgetRest_head_blind (dim w : Nat) (t : List Nat) (ρ : DensityMat dim) :
    forgetRest dim (w :: t) (pad_u dim w σx * ρ * pad_u dim w σx) = forgetRest dim (w :: t) ρ := by
  rw [forgetRest_cons, forgetRest_cons, resetAt_blind_to_X]

/-! ## §1 Blindness at an arbitrary member of the band

`forgetRest_head_blind` only sees a flip on the FIRST rest wire.  A depth-`d` `unaryQROMSegCoh`
measures into `2^d - 1` wires and `restWires` returns them in ASCENDING order, so the wire the
top-level `measure` writes is the LAST one — the head-only lemma is never applicable to it.

THE MISSING STEP IS COMMUTATION, AND IT IS NOT FREE: `resetAt dim v` is built from `pad_u dim v`,
so moving it past a flip at `w ≠ v` is exactly `pad_u_disjoint_comm'`.  That is proved once here and
then never appears again. -/

/-- conjugation by an `X` on one wire — the difference between the two branches of one `measure`. -/
noncomputable def xConj (dim w : Nat) (ρ : DensityMat dim) : DensityMat dim :=
  pad_u dim w σx * ρ * pad_u dim w σx

/-- `xConj` is additive. -/
theorem xConj_add (dim w : Nat) (ρ σ : DensityMat dim) :
    xConj dim w (ρ + σ) = xConj dim w ρ + xConj dim w σ := by
  show pad_u dim w σx * (ρ + σ) * pad_u dim w σx = _
  rw [Matrix.mul_add, Matrix.add_mul]; rfl

/-- `xConj` sends `0` to `0`. -/
theorem xConj_zero (dim w : Nat) : xConj dim w (0 : DensityMat dim) = 0 := by
  show pad_u dim w σx * 0 * pad_u dim w σx = 0
  rw [Matrix.mul_zero, Matrix.zero_mul]

/-- `xConj` commutes with scalars. -/
theorem xConj_smul (dim w : Nat) (k : ℂ) (ρ : DensityMat dim) :
    xConj dim w (k • ρ) = k • xConj dim w ρ := by
  show pad_u dim w σx * (k • ρ) * pad_u dim w σx = k • (pad_u dim w σx * ρ * pad_u dim w σx)
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- `xConj` on a pure density is the pure density of the flipped vector. -/
theorem xConj_pureV (n w : Nat) (y : Matrix (Fin (2 ^ n)) (Fin 1) ℂ) :
    xConj n w (y * yᴴ)
      = (uc_eval (BaseUCom.X w : BaseUCom n) * y)
        * (uc_eval (BaseUCom.X w : BaseUCom n) * y)ᴴ := by
  show pad_u n w σx * (y * yᴴ) * pad_u n w σx = _
  rw [uc_eval_X_eq, Matrix.conjTranspose_mul, pad_u_conjTranspose, σx_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- **A RESET ON ONE WIRE COMMUTES WITH A FLIP ON ANOTHER.**  The two Kraus pads of the reset
    sit at `v`; the flip sits at `w ≠ v`; `pad_u_disjoint_comm'` moves them past each other. -/
theorem resetAt_comm_xConj (dim v w : Nat) (hvw : w ≠ v) (ρ : DensityMat dim) :
    c_eval (resetAt dim v) (xConj dim w ρ) = xConj dim w (c_eval (resetAt dim v) ρ) := by
  have hmove : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ),
      pad_u dim v M * pad_u dim w σx = pad_u dim w σx * pad_u dim v M :=
    fun M => pad_u_disjoint_comm' dim v w M σx (Ne.symm hvw)
  have hmove' : ∀ (M : Matrix (Fin 2) (Fin 2) ℂ),
      pad_u dim w σx * pad_u dim v M = pad_u dim v M * pad_u dim w σx :=
    fun M => pad_u_disjoint_comm' dim w v σx M hvw
  show c_eval (resetAt dim v) (pad_u dim w σx * ρ * pad_u dim w σx)
      = pad_u dim w σx * c_eval (resetAt dim v) ρ * pad_u dim w σx
  rw [c_eval_resetAt, c_eval_resetAt, Matrix.mul_add, Matrix.add_mul]
  congr 1 <;>
  · simp only [← Matrix.mul_assoc, hmove]
    simp only [Matrix.mul_assoc, hmove']

/-- **THE BAND IS BLIND TO AN `X` ON *ANY* OF ITS WIRES** — not merely the head.  This is
    the lemma that makes a `2^d - 1`-wire record band usable. -/
theorem forgetRest_mem_blind (dim w : Nat) :
    ∀ (rs : List Nat), w ∈ rs → ∀ (ρ : DensityMat dim),
      forgetRest dim rs (xConj dim w ρ) = forgetRest dim rs ρ
  | [],     hw, _ => absurd hw (by simp)
  | v :: t, hw, ρ => by
      by_cases hvw : w = v
      · subst hvw
        exact forgetRest_head_blind dim w t ρ
      · have hmem : w ∈ t := by
          rcases List.mem_cons.mp hw with h | h
          · exact absurd h hvw
          · exact h
        rw [forgetRest_cons, forgetRest_cons, resetAt_comm_xConj dim v w hvw ρ,
          forgetRest_mem_blind dim w t hmem]

/-! ### §1b THE MASK — a whole SET of wires flipped at once -/

/-- flip every wire in `ms`, outermost first. -/
noncomputable def flipBy (dim : Nat) : List Nat → DensityMat dim → DensityMat dim
  | [],     ρ => ρ
  | w :: t, ρ => xConj dim w (flipBy dim t ρ)

/-- Flipping no wire is the identity. -/
theorem flipBy_nil (dim : Nat) (ρ : DensityMat dim) : flipBy dim [] ρ = ρ := rfl

/-- Flipping `w :: t` flips `t` first, then `w`. -/
theorem flipBy_cons (dim w : Nat) (t : List Nat) (ρ : DensityMat dim) :
    flipBy dim (w :: t) ρ = xConj dim w (flipBy dim t ρ) := rfl

/-- `flipBy` is additive. -/
theorem flipBy_add (dim : Nat) :
    ∀ (ms : List Nat) (ρ σ : DensityMat dim),
      flipBy dim ms (ρ + σ) = flipBy dim ms ρ + flipBy dim ms σ
  | [],     _, _ => rfl
  | w :: t, ρ, σ => by rw [flipBy_cons, flipBy_cons, flipBy_cons, flipBy_add dim t, xConj_add]

/-- `flipBy` commutes with scalars. -/
theorem flipBy_smul (dim : Nat) :
    ∀ (ms : List Nat) (k : ℂ) (ρ : DensityMat dim),
      flipBy dim ms (k • ρ) = k • flipBy dim ms ρ
  | [],     _, _ => rfl
  | w :: t, k, ρ => by rw [flipBy_cons, flipBy_cons, flipBy_smul dim t, xConj_smul]

/-- **THE MASK-LEVEL BLINDNESS.**  A flip anywhere inside the band is invisible. -/
theorem forgetRest_flip_blind (dim : Nat) (rs : List Nat) :
    ∀ (ms : List Nat), (∀ w ∈ ms, w ∈ rs) → ∀ (ρ : DensityMat dim),
      forgetRest dim rs (flipBy dim ms ρ) = forgetRest dim rs ρ
  | [],     _, _ => rfl
  | w :: t, h, ρ => by
      rw [flipBy_cons, forgetRest_mem_blind dim w rs (h w (by simp)),
        forgetRest_flip_blind dim rs t (fun u hu => h u (by simp [hu]))]

/-! ## §2 The list-level driver

A depth-`d` measuring block's output is a SUM over measurement branches, one summand per assignment
to the record band, all differing from a common core by `X`s on record wires.  `bs` is the branch
list; the driver says the marginal cannot tell them apart. -/

/-- the run of a measuring block, as a branch list over a common core. -/
noncomputable def branchSum (dim : Nat) (bs : List (List Nat)) (A : DensityMat dim) :
    DensityMat dim :=
  (bs.map (fun m => flipBy dim m A)).sum

/-- The empty branch list sums to `0`. -/
theorem branchSum_nil (dim : Nat) (A : DensityMat dim) : branchSum dim [] A = 0 := rfl

/-- One more branch adds its flipped core. -/
theorem branchSum_cons (dim : Nat) (m : List Nat) (t : List (List Nat)) (A : DensityMat dim) :
    branchSum dim (m :: t) A = flipBy dim m A + branchSum dim t A := rfl

/-- The branch sum of two concatenated lists is the sum of the two branch sums. -/
theorem branchSum_append (dim : Nat) :
    ∀ (bs cs : List (List Nat)) (A : DensityMat dim),
      branchSum dim (bs ++ cs) A = branchSum dim bs A + branchSum dim cs A
  | [],     cs, A => by rw [List.nil_append, branchSum_nil, zero_add]
  | m :: t, cs, A => by
      rw [List.cons_append, branchSum_cons, branchSum_cons, branchSum_append dim t cs, add_assoc]

/-- Forgetting wires commutes with natural multiples. -/
theorem forgetRest_nsmul (dim : Nat) (rs : List Nat) :
    ∀ (n : Nat) (ρ : DensityMat dim), forgetRest dim rs (n • ρ) = n • forgetRest dim rs ρ
  | 0,     ρ => by rw [zero_smul, forgetRest_zero, zero_smul]
  | n + 1, ρ => by
      rw [succ_nsmul, forgetRest_add, forgetRest_nsmul dim rs n, succ_nsmul]

/-- **THE BAND SEES ONLY THE BRANCH COUNT.**  Every branch collapses onto the same core, so
    the marginal of the whole run is `|bs| • (marginal of the core)`. -/
theorem forgetRest_branchSum (dim : Nat) (rs : List Nat) (A : DensityMat dim) :
    ∀ (bs : List (List Nat)), (∀ m ∈ bs, ∀ w ∈ m, w ∈ rs) →
      forgetRest dim rs (branchSum dim bs A) = bs.length • forgetRest dim rs A
  | [],     _ => by rw [branchSum_nil, forgetRest_zero, List.length_nil, zero_smul]
  | m :: t, h => by
      rw [branchSum_cons, forgetRest_add, forgetRest_flip_blind dim rs m (h m (by simp)) A,
        forgetRest_branchSum dim rs A t (fun n hn => h n (by simp [hn])),
        List.length_cons, succ_nsmul, add_comm]

/-- **THE DRIVER.**  The `2^d - 1`-fold analogue of
`satisfiesKetStab_of_two_branches`: an arbitrary branch list over an arbitrary record band.

What a measuring lane owes is now exactly THREE things, none of them about the record band's own
state: (1) the branches only ever flip wires the `ensures` does NOT name; (2) the run is the branch
sum of a common core `A`; (3) `|bs| • A` is the target.  (3) is where the block's real content
lives — it is the DATA claim, and the driver does not weaken it. -/
theorem satisfiesKetStab_of_branches (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (bs : List (List Nat)) (A ρ : DensityMat dim)
    (hsub : ∀ m ∈ bs, ∀ w ∈ m, w ∈ restWires dim (Ket.wires de fuel c kt))
    (hrun : ρ = branchSum dim bs A)
    (htgt : bs.length • A = Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ) :
    satisfiesKetStab de fuel c dim kt ρ := by
  show forgetRest dim (restWires dim (Ket.wires de fuel c kt)) ρ
      = forgetRest dim (restWires dim (Ket.wires de fuel c kt)) _
  rw [← htgt, hrun, forgetRest_branchSum dim _ A bs hsub, forgetRest_nsmul]

/-! ### §2b THE CANONICAL BRANCH LIST — every assignment to the record band -/

/-- all `2^|ws|` subsets of `ws`, as masks. -/
def allMasks : List Nat → List (List Nat)
  | []     => [[]]
  | w :: t => allMasks t ++ (allMasks t).map (fun m => w :: m)

/-- `ws` has `2^|ws|` masks. -/
theorem allMasks_length : ∀ (ws : List Nat), (allMasks ws).length = 2 ^ ws.length
  | []     => rfl
  | w :: t => by
      show ((allMasks t) ++ (allMasks t).map _).length = _
      rw [List.length_append, List.length_map, allMasks_length t, List.length_cons]
      ring

/-- Every mask of `ws` lists only wires of `ws`. -/
theorem allMasks_sub : ∀ (ws : List Nat), ∀ m ∈ allMasks ws, ∀ w ∈ m, w ∈ ws
  | [],     m, hm, w, hw => by
      rw [show allMasks [] = [[]] from rfl] at hm
      rw [List.mem_singleton.mp hm] at hw
      exact absurd hw (by simp)
  | v :: t, m, hm, w, hw => by
      have hsplit : m ∈ allMasks t ∨ m ∈ (allMasks t).map (fun m => v :: m) :=
        List.mem_append.mp hm
      rcases hsplit with h | h
      · exact List.mem_cons_of_mem v (allMasks_sub t m h w hw)
      · obtain ⟨m', hm', rfl⟩ := List.mem_map.mp h
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem v (allMasks_sub t m' hm' w hw')

/-- **ONE MEASUREMENT DOUBLES THE BRANCH LIST.**  This is the induction STEP of a
    self-recursive measuring gadget, as an equation on the run: the state after the new `measure`
    is `S + X_w S X_w`, and that is again a `branchSum` — over one more wire. -/
theorem branchSum_allMasks_cons (dim w : Nat) (t : List Nat) (A : DensityMat dim) :
    branchSum dim (allMasks (w :: t)) A
      = branchSum dim (allMasks t) A + xConj dim w (branchSum dim (allMasks t) A) := by
  have hmap : ∀ (bs : List (List Nat)),
      branchSum dim (bs.map (fun m => w :: m)) A = xConj dim w (branchSum dim bs A) := by
    intro bs
    induction bs with
    | nil => rw [List.map_nil, branchSum_nil, xConj_zero]
    | cons m t ih =>
        rw [List.map_cons, branchSum_cons, branchSum_cons, ih, flipBy_cons, xConj_add]
  show branchSum dim (allMasks t ++ (allMasks t).map (fun m => w :: m)) A = _
  rw [branchSum_append, hmap]

/-- Over the empty record band the branch sum is the core itself. -/
theorem branchSum_allMasks_nil (dim : Nat) (A : DensityMat dim) :
    branchSum dim (allMasks []) A = A := by
  show branchSum dim [[]] A = A
  rw [branchSum_cons, branchSum_nil, flipBy_nil, add_zero]

/-- **THE `2^d - 1`-FOLD DRIVER, SPECIALISED TO A FULL RECORD BAND.**  `rs` is the whole
    rest-set, `2^|rs|` branches, one per assignment to it. -/
theorem satisfiesKetStab_of_full_band (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (A ρ : DensityMat dim)
    (hrun : ρ = branchSum dim (allMasks (restWires dim (Ket.wires de fuel c kt))) A)
    (htgt : (2 ^ (restWires dim (Ket.wires de fuel c kt)).length) • A
      = Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ) :
    satisfiesKetStab de fuel c dim kt ρ :=
  satisfiesKetStab_of_branches de fuel c dim kt _ A ρ
    (allMasks_sub _) hrun (by rwa [allMasks_length])

/-! ### §2c IT SUBSUMES THE ONE-WIRE DRIVER — the two-branch lemma is `|rs| = 1` -/

theorem satisfiesKetStab_of_two_branches (de : DefEnv) (fuel : Nat) (c : Ctx) (dim : Nat)
    (kt : Ket) (w : Nat) (ρ A : DensityMat dim)
    (hrest : restWires dim (Ket.wires de fuel c kt) = [w])
    (hrun : ρ = A + pad_u dim w σx * A * pad_u dim w σx)
    (htgt : A + A = Ket.toVec de fuel c dim kt * (Ket.toVec de fuel c dim kt)ᴴ) :
    satisfiesKetStab de fuel c dim kt ρ := by
  refine satisfiesKetStab_of_branches de fuel c dim kt [[], [w]] A ρ ?_ ?_ ?_
  · intro m hm u hu
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact absurd hu (by simp)
    · rw [List.mem_singleton.mp hm'] at hu
      rw [hrest, List.mem_singleton.mp hu]
      exact List.mem_cons_self
  · rw [hrun, branchSum_cons, branchSum_cons, branchSum_nil, flipBy_nil, add_zero, flipBy_cons,
      flipBy_nil]
    rfl
  · show 2 • A = _
    rwa [two_nsmul]

/-! ## §3 THE UNIFORM RECORD MIXTURE — `mix`, the branch sum over every assignment -/

noncomputable def mix (dim : Nat) (ws : List Nat) (A : DensityMat dim) : DensityMat dim :=
  branchSum dim (allMasks ws) A

/-- The mixture over no record is the core. -/
theorem mix_nil (dim : Nat) (A : DensityMat dim) : mix dim [] A = A :=
  branchSum_allMasks_nil dim A

/-- One more record wire `w` adds the `X`-flipped copy on `w`. -/
theorem mix_cons (dim w : Nat) (t : List Nat) (A : DensityMat dim) :
    mix dim (w :: t) A = mix dim t A + xConj dim w (mix dim t A) :=
  branchSum_allMasks_cons dim w t A

/-- The mixture over `a ++ b` is the mixture over `a` of the mixture over `b`. -/
theorem mix_append (dim : Nat) : ∀ (a b : List Nat) (A : DensityMat dim),
    mix dim (a ++ b) A = mix dim a (mix dim b A)
  | [],     _, _ => by rw [List.nil_append, mix_nil]
  | w :: t, b, A => by
      rw [List.cons_append, mix_cons, mix_cons, mix_append dim t b]

/-- A branch sum is additive in its core. -/
theorem branchSum_addg (dim : Nat) : ∀ (bs : List (List Nat)) (A B : DensityMat dim),
    branchSum dim bs (A + B) = branchSum dim bs A + branchSum dim bs B
  | [],     _, _ => by rw [branchSum_nil, branchSum_nil, branchSum_nil, add_zero]
  | m :: t, A, B => by
      rw [branchSum_cons, branchSum_cons, branchSum_cons, flipBy_add, branchSum_addg dim t]
      abel

/-- A branch sum commutes with scalars on its core. -/
theorem branchSum_smulg (dim : Nat) : ∀ (bs : List (List Nat)) (k : ℂ) (A : DensityMat dim),
    branchSum dim bs (k • A) = k • branchSum dim bs A
  | [],     _, _ => by rw [branchSum_nil, branchSum_nil, smul_zero]
  | m :: t, k, A => by
      rw [branchSum_cons, branchSum_cons, flipBy_smul, branchSum_smulg dim t, smul_add]

/-- `mix` is additive in its core. -/
theorem mix_add (dim : Nat) (ws : List Nat) (A B : DensityMat dim) :
    mix dim ws (A + B) = mix dim ws A + mix dim ws B := branchSum_addg dim _ A B

/-- `mix` commutes with scalars on its core. -/
theorem mix_smul (dim : Nat) (ws : List Nat) (k : ℂ) (A : DensityMat dim) :
    mix dim ws (k • A) = k • mix dim ws A := branchSum_smulg dim _ k A

/-- `X` conjugations on two wires commute. -/
theorem xConj_comm (dim v w : Nat) (ρ : DensityMat dim) :
    xConj dim v (xConj dim w ρ) = xConj dim w (xConj dim v ρ) := by
  by_cases h : v = w
  · subst h; rfl
  · have hPQ : pad_u dim v σx * pad_u dim w σx = pad_u dim w σx * pad_u dim v σx :=
      pad_u_disjoint_comm' dim v w σx σx h
    show pad_u dim v σx * (pad_u dim w σx * ρ * pad_u dim w σx) * pad_u dim v σx
        = pad_u dim w σx * (pad_u dim v σx * ρ * pad_u dim v σx) * pad_u dim w σx
    have e1 : pad_u dim v σx * (pad_u dim w σx * ρ * pad_u dim w σx) * pad_u dim v σx
        = (pad_u dim v σx * pad_u dim w σx) * ρ * (pad_u dim w σx * pad_u dim v σx) := by
      simp only [Matrix.mul_assoc]
    have e2 : pad_u dim w σx * (pad_u dim v σx * ρ * pad_u dim v σx) * pad_u dim w σx
        = (pad_u dim w σx * pad_u dim v σx) * ρ * (pad_u dim v σx * pad_u dim w σx) := by
      simp only [Matrix.mul_assoc]
    rw [e1, e2, hPQ]

/-- An `X` conjugation on any wire commutes with a record mixture. -/
theorem mix_xConj (dim w : Nat) : ∀ (ws : List Nat) (ρ : DensityMat dim),
    mix dim ws (xConj dim w ρ) = xConj dim w (mix dim ws ρ)
  | [],     _ => by rw [mix_nil, mix_nil]
  | v :: t, ρ => by
      rw [mix_cons, mix_cons, xConj_add, mix_xConj dim w t ρ, xConj_comm dim v w]

end FormalRV.QParamSpec.Basis

#verify_clean FormalRV.QParamSpec.Basis.forgetRest_mem_blind
#verify_clean FormalRV.QParamSpec.Basis.forgetRest_flip_blind
#verify_clean FormalRV.QParamSpec.Basis.forgetRest_branchSum
#verify_clean FormalRV.QParamSpec.Basis.satisfiesKetStab_of_branches
#verify_clean FormalRV.QParamSpec.Basis.satisfiesKetStab_of_full_band
#verify_clean FormalRV.QParamSpec.Basis.satisfiesKetStab_of_two_branches
#verify_clean FormalRV.QParamSpec.Basis.allMasks_length
#verify_clean FormalRV.QParamSpec.Basis.allMasks_sub
#verify_clean FormalRV.QParamSpec.Basis.branchSum_allMasks_cons
#verify_clean FormalRV.QParamSpec.Basis.mix_append
#verify_clean FormalRV.QParamSpec.Basis.mix_add
#verify_clean FormalRV.QParamSpec.Basis.mix_smul
#verify_clean FormalRV.QParamSpec.Basis.mix_xConj
