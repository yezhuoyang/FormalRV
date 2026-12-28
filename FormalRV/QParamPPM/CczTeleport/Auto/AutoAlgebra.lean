import FormalRV.QParamPPM.CczTeleport.Kraus
import FormalRV.Core.PadAction.PadActionComposite.SevenTPhaseCancellation

/-!
# The `|AutoCCZ>` template, operator by operator

The S-ACCX template (docs/design/CCZ_SELECTION_PASS.md §8) on wire operators: the teleportation
through any diagonal phase state (`zcopy_phase`, `phase_teleport`; `ccz_teleport` is the case of
`cczPhase`), the readouts of a `|+>` wire under a diagonal (`xread_diag`, `zread_diag`), the routing
pairs (`pair_read`, `three_pairs`), the shift identities (`pair_shift`, `ccz_shift`,
`auto_point`), one branch of the template (`auto_branch`) and the preparation (`auto_prep`).
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.Fusion

open Matrix
open FormalRV.Framework.EightTToCCZ (cczPhase)
open FormalRV.PauliRotation (projHalf)
open FormalRV.Compile.Passes.WireView
open FormalRV.Framework (σx σz proj0 proj1 hMatrix)
open FormalRV.QParamPPM.CczTeleport (wireOp_h_sq prepW prep_eq_insert)

section phase

variable {n : Nat} (a b c x y z : Fin n)

/-- A diagonal phase on three wires. -/
noncomputable def phaseW (φ : Bool → Bool → Bool → ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal (fun i ↦ φ (bitOf i x) (bitOf i y) (bitOf i z))

/-- **The copy, for any phase**: after the surgeries `Z_a Z_x`, `Z_b Z_y`, `Z_c Z_z`, a diagonal
phase `φ` on the ancillas `x y z` is the same phase on the data, shifted by the outcomes. -/
theorem zcopy_phase (φ : Bool → Bool → Bool → ℂ) (ma mb mc : Bool) :
    projHalf (zW c * zW z) mc * (projHalf (zW b * zW y) mb *
        (projHalf (zW a * zW x) ma * phaseW x y z φ)) =
      diag3 (zW a) (zW b) (zW c) (fun p q r ↦ φ (xor p ma) (xor q mb) (xor r mc)) *
        (projHalf (zW c * zW z) mc * (projHalf (zW b * zW y) mb * projHalf (zW a * zW x) ma)) := by
  simp only [zW, wireOp_Z_diag, diag3_diagonal, phaseW, Matrix.diagonal_mul_diagonal,
    projHalf_diagonal]
  refine congrArg Matrix.diagonal ?_
  funext i
  rcases ha : bitOf i a <;> rcases hb : bitOf i b <;> rcases hc : bitOf i c <;>
    rcases hx : bitOf i x <;> rcases hy : bitOf i y <;> rcases hz : bitOf i z <;>
    cases ma <;> cases mb <;> cases mc <;> simp [sgn] <;> norm_num

/-- `|+++>` on three wires, unnormalised. -/
noncomputable abbrev plus3 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  wireOp n x (col 1 1) * (wireOp n y (col 1 1) * wireOp n z (col 1 1))

/-- **Teleportation through a phase state**: the phase state `φ |+++>` on `x y z`, the surgeries
`Z_a Z_x`, `Z_b Z_y`, `Z_c Z_z`, the readouts of `X_x X_y X_z` and the frames `Z_a^sx Z_b^sy Z_c^sz`
are the phase `φ` on the data with its arguments shifted by the surgeries' outcomes, each ancilla
left in `|±⟩`.  `ccz_teleport` is the case `φ = cczPhase`. -/
theorem phase_teleport (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z) (hbx : b ≠ x) (hby : b ≠ y)
    (hbz : b ≠ z) (hcx : c ≠ x) (hcy : c ≠ y) (hcz : c ≠ z) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (φ : Bool → Bool → Bool → ℂ) (ma mb mc sx sy sz : Bool) :
    (zIf c sz * (zIf b sy * zIf a sx)) *
      (xR z sz * (xR y sy * (xR x sx * (zzR c z mc * (zzR b y mb * (zzR a x ma *
        (phaseW x y z φ * plus3 x y z))))))) =
      (kap sx ma * kap sy mb * kap sz mc) •
        (diag3 (zW a) (zW b) (zW c) (fun p q r ↦ φ (xor p ma) (xor q mb) (xor r mc)) *
          (xD x sx * (xD y sy * xD z sz))) := by
  have htri := zW_tri hab hac hbc
  set Sh := diag3 (zW a) (zW b) (zW c) (fun p q r ↦ φ (xor p ma) (xor q mb) (xor r mc))
    with hSh
  have hcopy := zcopy_phase a b c x y z φ ma mb mc
  have e1 : zzR c z mc * (zzR b y mb * (zzR a x ma * (phaseW x y z φ * plus3 x y z))) =
      Sh * (zzR c z mc * (zzR b y mb * (zzR a x ma * plus3 x y z))) := by
    calc _ = (zzR c z mc * (zzR b y mb * (zzR a x ma * phaseW x y z φ))) * plus3 x y z := by
          simp only [Matrix.mul_assoc]
      _ = (Sh * (zzR c z mc * (zzR b y mb * zzR a x ma))) * plus3 x y z := by
          rw [← hcopy]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [e1]
  have hSx := offWire_diag3 (offWire_wireOp hax (FormalRV.BQCode.Pauli.Z).toMatrix)
    (offWire_wireOp hbx (FormalRV.BQCode.Pauli.Z).toMatrix)
    (offWire_wireOp hcx (FormalRV.BQCode.Pauli.Z).toMatrix)
    (fun p q r ↦ φ (xor p ma) (xor q mb) (xor r mc))
  have hSy := offWire_diag3 (offWire_wireOp hay (FormalRV.BQCode.Pauli.Z).toMatrix)
    (offWire_wireOp hby (FormalRV.BQCode.Pauli.Z).toMatrix)
    (offWire_wireOp hcy (FormalRV.BQCode.Pauli.Z).toMatrix)
    (fun p q r ↦ φ (xor p ma) (xor q mb) (xor r mc))
  have hSz := offWire_diag3 (offWire_wireOp haz (FormalRV.BQCode.Pauli.Z).toMatrix)
    (offWire_wireOp hbz (FormalRV.BQCode.Pauli.Z).toMatrix)
    (offWire_wireOp hcz (FormalRV.BQCode.Pauli.Z).toMatrix)
    (fun p q r ↦ φ (xor p ma) (xor q mb) (xor r mc))
  rw [xR_comm_mul hSx, xR_comm_mul hSy, xR_comm_mul hSz,
    three_readouts a b c x y z hax hay haz hbx hby hbz hcx hcy hcz hxy hxz hyz]
  obtain ⟨ha1, hb1, hc1⟩ := zIf_diag3 hab hac hbc sx
  obtain ⟨ha2, hb2, hc2⟩ := zIf_diag3 hab hac hbc sy
  obtain ⟨ha3, hb3, hc3⟩ := zIf_diag3 hab hac hbc sz
  have hframes : (zIf c sz * (zIf b sy * zIf a sx)) * (Sh * (zIf a sx * (zIf b sy * zIf c sz))) =
      Sh := by
    rw [ha1, hb2, hc3, hSh]
    simp only [diag3_mul htri]
    refine diag3_congr fun p q r ↦ ?_
    cases sx <;> cases sy <;> cases sz <;> cases p <;> cases q <;> cases r <;> simp [sgn]
  simp only [Matrix.mul_smul]
  refine congrArg₂ _ rfl ?_
  calc (zIf c sz * (zIf b sy * zIf a sx)) *
        (Sh * ((zIf a sx * (zIf b sy * zIf c sz)) * (xD x sx * (xD y sy * xD z sz))))
      = ((zIf c sz * (zIf b sy * zIf a sx)) * (Sh * (zIf a sx * (zIf b sy * zIf c sz)))) *
          (xD x sx * (xD y sy * xD z sz)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hframes]

/-- The basis index `i` with wire `w` set to `c`. -/
def setB (i : Fin (2 ^ n)) (w : Fin n) (c : Fin 2) : Fin (2 ^ n) :=
  bits.symm (Function.update (bits i) w c)

/-- **An `X` readout sums out a wire**: on `|+>` on `w` under a diagonal phase `f`, the readout
`X_w = (-1)^s` leaves `|±>` on `w` and the diagonal `(f|_{w=0} + (-1)^s f|_{w=1}) / 2`, which no
longer reads `w`. -/
theorem xread_diag (w : Fin n) (f : Fin (2 ^ n) → ℂ) (s : Bool)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    xR w s * (Matrix.diagonal f * (wireOp n w (col 1 1) * M)) =
      Matrix.diagonal (fun i ↦ (f (setB i w 0) + (if s then -1 else 1) * f (setB i w 1)) / 2) *
        (xD w s * M) := by
  ext i j
  obtain ⟨x, rfl⟩ := bits.symm.surjective i
  rw [xR, projHalf_wireOp]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [sum_wireOp_left w _ x (fun k ↦ f k * ∑ l, wireOp n w (col 1 1) k l * M l j)]
  rw [sum_wireOp_left w _ x (fun l ↦ M l j)]
  simp only [sum_wireOp_left w _ _ (fun l ↦ M l j), setB, Equiv.apply_symm_apply,
    Function.update_self, Function.update_idem, Fin.sum_univ_two]
  rcases Fin.exists_fin_two.mp ⟨x w, rfl⟩ with h | h <;> rw [h] <;>
    cases s <;> simp [projHalf, col, pauliX_eq] <;> ring

/-- The `Z` readout of a wire. -/
noncomputable abbrev zR (w : Fin n) (s : Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  projHalf (zW w) s

/-- A wire left in `|s>` after its `Z` readout. -/
noncomputable abbrev zD (w : Fin n) (s : Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  wireOp n w (col (if s then 0 else 1) (if s then 1 else 0))

/-- The bit `s` as a wire value. -/
def bitF (s : Bool) : Fin 2 := if s then 1 else 0

/-- **A `Z` readout fixes a wire**: on `|+>` on `w` under a diagonal phase `f`, the readout
`Z_w = (-1)^s` leaves `|s>` on `w` and the diagonal `f|_{w=s}`. -/
theorem zread_diag (w : Fin n) (f : Fin (2 ^ n) → ℂ) (s : Bool)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    zR w s * (Matrix.diagonal f * (wireOp n w (col 1 1) * M)) =
      Matrix.diagonal (fun i ↦ f (setB i w (bitF s))) * (zD w s * M) := by
  ext i j
  obtain ⟨x, rfl⟩ := bits.symm.surjective i
  rw [zR, zW, projHalf_wireOp]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [sum_wireOp_left w _ x (fun k ↦ f k * ∑ l, wireOp n w (col 1 1) k l * M l j)]
  simp only [sum_wireOp_left w _ _ (fun l ↦ M l j), setB, Equiv.apply_symm_apply,
    Function.update_self, Function.update_idem, Fin.sum_univ_two, bitF]
  rcases Fin.exists_fin_two.mp ⟨x w, rfl⟩ with h | h <;> rw [h] <;>
    cases s <;> simp [projHalf, col, pauliZ_eq] <;> ring

theorem bitOf_setB (i : Fin (2 ^ n)) (w v : Fin n) (c : Fin 2) :
    bitOf (setB i w c) v = if v = w then decide (c = 1) else bitOf i v := by
  unfold bitOf setB
  rw [Equiv.apply_symm_apply]
  by_cases h : v = w
  · subst h; simp
  · simp [h]

/-- The routing pair's link phase: `CZ|++>` on `P Q`, CNOT-linked from `u v`. -/
def pr (P Q u v : Bool) : ℂ := if (xor P u) && (xor Q v) then -1 else 1

/-- **The pair read in `X`**: summing the link over both sites with signs `(-1)^x1`,
`(-1)^x2` leaves `½ (-1)^(x1 x2) (-1)^(x1 u) (-1)^(x2 v)`: the fix-up is gone, two frames
remain. -/
theorem pr_x (x1 x2 u v : Bool) :
    ((pr false false u v + sgn x2 * pr false true u v) / 2 +
        sgn x1 * ((pr true false u v + sgn x2 * pr true true u v) / 2)) / 2 =
      (1 / 2 : ℂ) * (sgn (x1 && x2) * sgn (x1 && u) * sgn (x2 && v)) := by
  cases x1 <;> cases x2 <;> cases u <;> cases v <;> simp [pr, sgn] <;> norm_num

theorem decide_bitF (s : Bool) : decide (bitF s = 1) = s := by cases s <;> rfl

/-- **A routing pair read in `Z`**: its two sites are fixed to the outcomes, and the link becomes
the phase `pr s1 s2 u v` on the state qubits it was linked from. -/
theorem pair_z {p q u v : Fin n} (hpq : p ≠ q) (hup : u ≠ p) (huq : u ≠ q) (hvp : v ≠ p)
    (hvq : v ≠ q) (g : Fin (2 ^ n) → ℂ) (hgp : ∀ i c, g (setB i p c) = g i)
    (hgq : ∀ i c, g (setB i q c) = g i) (s1 s2 : Bool) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    zR q s2 * (zR p s1 * (Matrix.diagonal
        (fun i ↦ g i * pr (bitOf i p) (bitOf i q) (bitOf i u) (bitOf i v)) *
        (wireOp n p (col 1 1) * (wireOp n q (col 1 1) * M)))) =
      Matrix.diagonal (fun i ↦ g i * pr s1 s2 (bitOf i u) (bitOf i v)) *
        (zD q s2 * (zD p s1 * M)) := by
  rw [zread_diag p, ← Matrix.mul_assoc (zD p s1), WireView.wireOp_comm hpq, Matrix.mul_assoc,
    zread_diag q]
  congr 1
  congr 1
  funext i
  simp [hgp, hgq, bitOf_setB, Ne.symm hpq, hup, huq, hvp, hvq, decide_bitF]

/-- **A routing pair read in `X`**: its two sites are left in `|±>`, and the link becomes the two
frames `Z_u^x1 Z_v^x2` (and a sign), with weight `1/2`. -/
theorem pair_x {p q u v : Fin n} (hpq : p ≠ q) (hup : u ≠ p) (huq : u ≠ q) (hvp : v ≠ p)
    (hvq : v ≠ q) (g : Fin (2 ^ n) → ℂ) (hgp : ∀ i c, g (setB i p c) = g i)
    (hgq : ∀ i c, g (setB i q c) = g i) (x1 x2 : Bool) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    xR q x2 * (xR p x1 * (Matrix.diagonal
        (fun i ↦ g i * pr (bitOf i p) (bitOf i q) (bitOf i u) (bitOf i v)) *
        (wireOp n p (col 1 1) * (wireOp n q (col 1 1) * M)))) =
      Matrix.diagonal (fun i ↦ g i * ((1 / 2 : ℂ) *
          (sgn (x1 && x2) * sgn (x1 && bitOf i u) * sgn (x2 && bitOf i v)))) *
        (xD q x2 * (xD p x1 * M)) := by
  rw [xread_diag p, ← Matrix.mul_assoc (xD p x1), WireView.wireOp_comm hpq, Matrix.mul_assoc,
    xread_diag q]
  congr 1
  congr 1
  funext i
  simp only [hgp, hgq, bitOf_setB, ite_true, ite_eq_right hpq, ite_eq_right (Ne.symm hpq),
    ite_eq_right hup,
    ite_eq_right huq, ite_eq_right hvp, ite_eq_right hvq, show decide ((0 : Fin 2) = 1) =
    false from rfl, decide_true]
  have h := pr_x x1 x2 (bitOf i u) (bitOf i v)
  simp only [sgn] at h ⊢
  linear_combination g i * h

/-- What one routing pair leaves on its state qubits `u v` in one branch: read in `Z` (choice
`c`), the link at the outcomes; read in `X`, two frames and weight `1/2`. -/
noncomputable def brPhase (c s1 s2 u v : Bool) : ℂ :=
  if c then pr s1 s2 u v else (1 / 2 : ℂ) * (sgn (s1 && s2) * sgn (s1 && u) * sgn (s2 && v))

/-- The template's frame exponents for a pair `(u, v)` with choice `c`, outcomes `s1 s2` and the
surgery records `pu pv`: `u^(z2 + p_v) v^(z1 + p_u)` when `c`, `u^x1 v^x2` otherwise. -/
def frU (c s1 s2 pv : Bool) : Bool := if c then xor s2 pv else s1
def frV (c s1 s2 pu : Bool) : Bool := if c then xor s1 pu else s2

/-- The constant one pair leaves. -/
noncomputable def kPair (c s1 s2 pu pv : Bool) : ℂ :=
  if c then sgn (xor (xor (s1 && s2) (s1 && pv)) (xor (pu && s2) (pu && pv)))
  else (1 / 2 : ℂ) * sgn (xor (s1 && s2) (xor (s1 && pu) (s2 && pv)))

/-- **One routing pair, shifted**: on the data bits `Q R` (the state qubits are `Q ⊕ pu`,
`R ⊕ pv` after the surgeries), the pair's phase and its frames are `CZ(Q, R)` when the pair was
chosen and nothing otherwise, up to a constant. -/
theorem pair_shift (c s1 s2 pu pv Q R : Bool) :
    brPhase c s1 s2 (xor Q pu) (xor R pv) * sgn (Q && frU c s1 s2 pv) * sgn (R && frV c s1 s2 pu) =
      kPair c s1 s2 pu pv * (if c then sgn (Q && R) else 1) := by
  cases c <;> cases s1 <;> cases s2 <;> cases pu <;> cases pv <;> cases Q <;> cases R <;>
    simp [brPhase, pr, sgn, frU, frV, kPair]

/-- **The `CCZ` shift, scalar form** (`fixups_shift` on one basis state): the shifted `CCZ` phase,
the three chosen `CZ`s and the three doubly guarded frames are the `CCZ` phase up to the sign
`(-1)^(ma mb mc)`. -/
theorem ccz_shift (ma mb mc P Q R : Bool) :
    cczPhase (xor P ma) (xor Q mb) (xor R mc) * (if ma then sgn (Q && R) else 1) *
        (if mb then sgn (P && R) else 1) * (if mc then sgn (P && Q) else 1) *
        sgn (R && (ma && mb)) * sgn (Q && (ma && mc)) * sgn (P && (mb && mc)) =
      sgn (ma && mb && mc) * cczPhase P Q R := by
  cases ma <;> cases mb <;> cases mc <;> cases P <;> cases Q <;> cases R <;> simp [cczPhase, sgn]

theorem bitOf_setB_ne (i : Fin (2 ^ n)) {w v : Fin n} (c : Fin 2) (h : v ≠ w) :
    bitOf (setB i w c) v = bitOf i v := by
  rw [bitOf_setB, ite_eq_right h]

/-- One routing pair's readings in the chosen basis: `Z` when `c`, `X` otherwise. -/
noncomputable def readP (p q : Fin n) (c s1 s2 : Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  if c then zR q s2 * zR p s1 else xR q s2 * xR p s1

/-- What the readings leave on the pair's sites. -/
noncomputable def junkP (p q : Fin n) (c s1 s2 : Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  if c then zD q s2 * zD p s1 else xD q s2 * xD p s1

/-- **A routing pair read in its chosen basis.** -/
theorem pair_read {p q u v : Fin n} (hpq : p ≠ q) (hup : u ≠ p) (huq : u ≠ q) (hvp : v ≠ p)
    (hvq : v ≠ q) (g : Fin (2 ^ n) → ℂ) (hgp : ∀ i c, g (setB i p c) = g i)
    (hgq : ∀ i c, g (setB i q c) = g i) (c s1 s2 : Bool)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    readP p q c s1 s2 * (Matrix.diagonal
        (fun i ↦ g i * pr (bitOf i p) (bitOf i q) (bitOf i u) (bitOf i v)) *
        (wireOp n p (col 1 1) * (wireOp n q (col 1 1) * M))) =
      Matrix.diagonal (fun i ↦ g i * brPhase c s1 s2 (bitOf i u) (bitOf i v)) *
        (junkP p q c s1 s2 * M) := by
  unfold readP junkP brPhase
  cases c
  · simp only [Bool.false_eq_true, ite_false, Matrix.mul_assoc]
    exact pair_x hpq hup huq hvp hvq g hgp hgq s1 s2 M
  · simp only [ite_true, Matrix.mul_assoc]
    exact pair_z hpq hup huq hvp hvq g hgp hgq s1 s2 M

theorem offWire_junkP {p q w : Fin n} (hp : p ≠ w) (hq : q ≠ w) (c s1 s2 : Bool) :
    OffWire n w (junkP p q c s1 s2) := by
  unfold junkP; split
  · exact OffWire.mul (offWire_wireOp hq _) (offWire_wireOp hp _)
  · exact OffWire.mul (offWire_wireOp hq _) (offWire_wireOp hp _)

/-- The `|AutoCCZ>` phase on its nine wires: the `CCZ` state on `x y z` and the three routing
pairs `(p1 q1)` linked from `(y z)`, `(p2 q2)` from `(x z)`, `(p3 q3)` from `(x y)`. -/
noncomputable def autoPsi (x y z p1 q1 p2 q2 p3 q3 : Fin n) (i : Fin (2 ^ n)) : ℂ :=
  cczPhase (bitOf i x) (bitOf i y) (bitOf i z) *
    pr (bitOf i p1) (bitOf i q1) (bitOf i y) (bitOf i z) *
    pr (bitOf i p2) (bitOf i q2) (bitOf i x) (bitOf i z) *
    pr (bitOf i p3) (bitOf i q3) (bitOf i x) (bitOf i y)

/-- The phase the three pairs leave on `x y z` in one branch. -/
noncomputable def autoPhi (ma mb mc s1 s2 t1 t2 w1 w2 : Bool) (X Y Z : Bool) : ℂ :=
  cczPhase X Y Z * brPhase ma s1 s2 Y Z * brPhase mb t1 t2 X Z * brPhase mc w1 w2 X Y

/-- `|+>` on each routing site, then `N`. -/
noncomputable abbrev plusPairs (p1 q1 p2 q2 p3 q3 : Fin n)
    (N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  wireOp n p1 (col 1 1) * (wireOp n q1 (col 1 1) * (wireOp n p2 (col 1 1) *
    (wireOp n q2 (col 1 1) * (wireOp n p3 (col 1 1) * (wireOp n q3 (col 1 1) * N)))))

/-- **The three routing pairs, read**: each in its chosen basis, they turn the `|AutoCCZ>` phase
into the phase `autoPhi` on the `CCZ` state's qubits, and leave their sites in `junkP`. -/
theorem three_pairs {x y z p1 q1 p2 q2 p3 q3 : Fin n}
    (hd : [x, y, z, p1, q1, p2, q2, p3, q3].Nodup)
    (ma mb mc s1 s2 t1 t2 w1 w2 : Bool) (N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    readP p3 q3 mc w1 w2 * (readP p2 q2 mb t1 t2 * (readP p1 q1 ma s1 s2 *
        (Matrix.diagonal (autoPsi x y z p1 q1 p2 q2 p3 q3) * plusPairs p1 q1 p2 q2 p3 q3 N))) =
      phaseW x y z (autoPhi ma mb mc s1 s2 t1 t2 w1 w2) *
        (junkP p3 q3 mc w1 w2 * (junkP p2 q2 mb t1 t2 * (junkP p1 q1 ma s1 s2 * N))) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hxy, hxz, hxp1, hxq1, hxp2, hxq2, hxp3, hxq3⟩, ⟨hyz, hyp1, hyq1, hyp2, hyq2, hyp3, hyq3⟩,
    ⟨hzp1, hzq1, hzp2, hzq2, hzp3, hzq3⟩, ⟨hp1q1, hp1p2, hp1q2, hp1p3, hp1q3⟩,
    ⟨hq1p2, hq1q2, hq1p3, hq1q3⟩, ⟨hp2q2, hp2p3, hp2q3⟩, ⟨hq2p3, hq2q3⟩, hp3q3, -⟩ := hd
  -- pair 1
  have e1 : autoPsi x y z p1 q1 p2 q2 p3 q3 = fun i ↦
      (cczPhase (bitOf i x) (bitOf i y) (bitOf i z) *
        pr (bitOf i p2) (bitOf i q2) (bitOf i x) (bitOf i z) *
        pr (bitOf i p3) (bitOf i q3) (bitOf i x) (bitOf i y)) *
      pr (bitOf i p1) (bitOf i q1) (bitOf i y) (bitOf i z) := by
    funext i; unfold autoPsi; ring
  rw [e1, plusPairs, pair_read hp1q1 hyp1 hyq1 hzp1 hzq1 _
    (fun i c ↦ by simp only [bitOf_setB_ne _ _ hxp1, bitOf_setB_ne _ _ hyp1, bitOf_setB_ne _ _ hzp1,
    bitOf_setB_ne _ _ (Ne.symm hp1p2), bitOf_setB_ne _ _ (Ne.symm hp1q2),
    bitOf_setB_ne _ _ (Ne.symm hp1p3), bitOf_setB_ne _ _ (Ne.symm hp1q3)])
    (fun i c ↦ by simp only [bitOf_setB_ne _ _ hxq1, bitOf_setB_ne _ _ hyq1, bitOf_setB_ne _ _ hzq1,
      bitOf_setB_ne _ _ (Ne.symm hq1p2), bitOf_setB_ne _ _ (Ne.symm hq1q2),
      bitOf_setB_ne _ _ (Ne.symm hq1p3), bitOf_setB_ne _ _ (Ne.symm hq1q3)])]
  -- pair 2: the first pair's junk passes the second pair's columns
  rw [← wireOp_comm_mul _ (offWire_junkP hp1p2 hq1p2 ma s1 s2) (col 1 1),
    ← wireOp_comm_mul _ (offWire_junkP hp1q2 hq1q2 ma s1 s2) (col 1 1)]
  have e2 : (fun i ↦ (cczPhase (bitOf i x) (bitOf i y) (bitOf i z) *
        pr (bitOf i p2) (bitOf i q2) (bitOf i x) (bitOf i z) *
        pr (bitOf i p3) (bitOf i q3) (bitOf i x) (bitOf i y)) *
      brPhase ma s1 s2 (bitOf i y) (bitOf i z)) = fun i ↦
      (cczPhase (bitOf i x) (bitOf i y) (bitOf i z) *
        pr (bitOf i p3) (bitOf i q3) (bitOf i x) (bitOf i y) *
        brPhase ma s1 s2 (bitOf i y) (bitOf i z)) *
      pr (bitOf i p2) (bitOf i q2) (bitOf i x) (bitOf i z) := by
    funext i; ring
  rw [e2, pair_read hp2q2 hxp2 hxq2 hzp2 hzq2 _
    (fun i c ↦ by simp only [bitOf_setB_ne _ _ hxp2, bitOf_setB_ne _ _ hyp2, bitOf_setB_ne _ _ hzp2,
    bitOf_setB_ne _ _ (Ne.symm hp2p3), bitOf_setB_ne _ _ (Ne.symm hp2q3)])
    (fun i c ↦ by simp only [bitOf_setB_ne _ _ hxq2, bitOf_setB_ne _ _ hyq2, bitOf_setB_ne _ _ hzq2,
      bitOf_setB_ne _ _ (Ne.symm hq2p3), bitOf_setB_ne _ _ (Ne.symm hq2q3)])]
  -- pair 3
  rw [← wireOp_comm_mul _ (offWire_junkP hp1p3 hq1p3 ma s1 s2) (col 1 1),
    ← wireOp_comm_mul _ (offWire_junkP hp1q3 hq1q3 ma s1 s2) (col 1 1),
    ← wireOp_comm_mul _ (offWire_junkP hp2p3 hq2p3 mb t1 t2) (col 1 1),
    ← wireOp_comm_mul _ (offWire_junkP hp2q3 hq2q3 mb t1 t2) (col 1 1)]
  have e3 : (fun i ↦ (cczPhase (bitOf i x) (bitOf i y) (bitOf i z) *
        pr (bitOf i p3) (bitOf i q3) (bitOf i x) (bitOf i y) *
        brPhase ma s1 s2 (bitOf i y) (bitOf i z)) *
      brPhase mb t1 t2 (bitOf i x) (bitOf i z)) = fun i ↦
      (cczPhase (bitOf i x) (bitOf i y) (bitOf i z) *
        brPhase ma s1 s2 (bitOf i y) (bitOf i z) * brPhase mb t1 t2 (bitOf i x) (bitOf i z)) *
      pr (bitOf i p3) (bitOf i q3) (bitOf i x) (bitOf i y) := by
    funext i; ring
  rw [e3, pair_read hp3q3 hxp3 hxq3 hyp3 hyq3 _
    (fun i c ↦ by simp only [bitOf_setB_ne _ _ hxp3, bitOf_setB_ne _ _ hyp3,
    bitOf_setB_ne _ _ hzp3])
    (fun i c ↦ by simp only [bitOf_setB_ne _ _ hxq3, bitOf_setB_ne _ _ hyq3,
      bitOf_setB_ne _ _ hzq3])]
  rfl

/-- The constant one branch of the template leaves. -/
noncomputable def kAuto (ma mb mc s1 s2 t1 t2 w1 w2 : Bool) : ℂ :=
  kPair ma s1 s2 mb mc * kPair mb t1 t2 ma mc * kPair mc w1 w2 ma mb * sgn (ma && mb && mc)

/-- **The auto shift, one basis state**: the teleported phase of the three read pairs and the
`CCZ` state, on data bits `P Q R`, times every frame of the template (the pairs' frames and the
three doubly guarded ones), is the `CCZ` phase up to the branch constant. -/
theorem auto_point (ma mb mc s1 s2 t1 t2 w1 w2 P Q R : Bool) :
    autoPhi ma mb mc s1 s2 t1 t2 w1 w2 (xor P ma) (xor Q mb) (xor R mc) *
        (sgn (Q && frU ma s1 s2 mc) * sgn (R && frV ma s1 s2 mb) *
          sgn (P && frU mb t1 t2 mc) * sgn (R && frV mb t1 t2 ma) *
          sgn (P && frU mc w1 w2 mb) * sgn (Q && frV mc w1 w2 ma)) *
        (sgn (R && (ma && mb)) * sgn (Q && (ma && mc)) * sgn (P && (mb && mc))) =
      kAuto ma mb mc s1 s2 t1 t2 w1 w2 * cczPhase P Q R := by
  have h1 := pair_shift ma s1 s2 mb mc Q R
  have h2 := pair_shift mb t1 t2 ma mc P R
  have h3 := pair_shift mc w1 w2 ma mb P Q
  have h4 := ccz_shift ma mb mc P Q R
  unfold autoPhi kAuto
  rw [show cczPhase (xor P ma) (xor Q mb) (xor R mc) * brPhase ma s1 s2 (xor Q mb) (xor R mc) *
        brPhase mb t1 t2 (xor P ma) (xor R mc) * brPhase mc w1 w2 (xor P ma) (xor Q mb) *
        (sgn (Q && frU ma s1 s2 mc) * sgn (R && frV ma s1 s2 mb) *
          sgn (P && frU mb t1 t2 mc) * sgn (R && frV mb t1 t2 ma) *
          sgn (P && frU mc w1 w2 mb) * sgn (Q && frV mc w1 w2 ma)) *
        (sgn (R && (ma && mb)) * sgn (Q && (ma && mc)) * sgn (P && (mb && mc))) =
      cczPhase (xor P ma) (xor Q mb) (xor R mc) *
        (brPhase ma s1 s2 (xor Q mb) (xor R mc) * sgn (Q && frU ma s1 s2 mc) *
          sgn (R && frV ma s1 s2 mb)) *
        (brPhase mb t1 t2 (xor P ma) (xor R mc) * sgn (P && frU mb t1 t2 mc) *
          sgn (R && frV mb t1 t2 ma)) *
        (brPhase mc w1 w2 (xor P ma) (xor Q mb) * sgn (P && frU mc w1 w2 mb) *
          sgn (Q && frV mc w1 w2 ma)) *
        (sgn (R && (ma && mb)) * sgn (Q && (ma && mc)) * sgn (P && (mb && mc))) by ring,
    h1, h2, h3]
  linear_combination (kPair ma s1 s2 mb mc * kPair mb t1 t2 ma mc * kPair mc w1 w2 ma mb) * h4

theorem readP_comm {p q : Fin n} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hp : OffWire n p M)
    (hq : OffWire n q M) (c s1 s2 : Bool) (N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    readP p q c s1 s2 * (M * N) = M * (readP p q c s1 s2 * N) := by
  unfold readP
  split
  · simp only [zR, zW, projHalf_wireOp, Matrix.mul_assoc]
    rw [wireOp_comm_mul _ hp, wireOp_comm_mul _ hq]
  · simp only [xR, projHalf_wireOp, Matrix.mul_assoc]
    rw [wireOp_comm_mul _ hp, wireOp_comm_mul _ hq]

theorem zIf_sgn {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (s : Bool) :
    zIf a s = diag3 (zW a) (zW b) (zW c) (fun p _ _ ↦ sgn (p && s)) ∧
    zIf b s = diag3 (zW a) (zW b) (zW c) (fun _ q _ ↦ sgn (q && s)) ∧
    zIf c s = diag3 (zW a) (zW b) (zW c) (fun _ _ r ↦ sgn (r && s)) := by
  obtain ⟨h1, h2, h3⟩ := zIf_diag3 hab hac hbc s
  refine ⟨h1.trans (diag3_congr fun p q r ↦ ?_), h2.trans (diag3_congr fun p q r ↦ ?_),
    h3.trans (diag3_congr fun p q r ↦ ?_)⟩ <;> cases s <;> cases p <;> cases q <;> cases r <;> rfl

theorem comm_plus3 {x y z : Fin n} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hx : OffWire n x M) (hy : OffWire n y M) (hz : OffWire n z M)
    (N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    M * (plus3 x y z * N) = plus3 x y z * (M * N) := by
  simp only [plus3, Matrix.mul_assoc]
  rw [← wireOp_comm_mul _ hx, ← wireOp_comm_mul _ hy, ← wireOp_comm_mul _ hz]

theorem comm_plus3' {x y z : Fin n} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hx : OffWire n x M) (hy : OffWire n y M) (hz : OffWire n z M) :
    M * plus3 x y z = plus3 x y z * M := by
  simpa using comm_plus3 hx hy hz 1

/-- **One branch of the `|AutoCCZ>` template is `CCZ`**: the delivery of `|AutoCCZ>`, the three
surgeries, the three `X` readouts and their frames, each routing pair read in the basis its
choice record selects, the pairs' frames and the three doubly guarded frames are `CCZ` on the
data times a constant, every ancilla left in its readout state. -/
theorem auto_branch {a b c x y z p1 q1 p2 q2 p3 q3 : Fin n}
    (hd : [a, b, c, x, y, z, p1, q1, p2, q2, p3, q3].Nodup)
    (ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 : Bool) :
    (zIf c (ma && mb) * (zIf b (ma && mc) * zIf a (mb && mc))) *
      ((zIf b (frU ma s1 s2 mc) * (zIf c (frV ma s1 s2 mb) * (zIf a (frU mb t1 t2 mc) *
        (zIf c (frV mb t1 t2 ma) * (zIf a (frU mc w1 w2 mb) * zIf b (frV mc w1 w2 ma)))))) *
      (readP p3 q3 mc w1 w2 * (readP p2 q2 mb t1 t2 * (readP p1 q1 ma s1 s2 *
        ((zIf c sz * (zIf b sy * zIf a sx)) * (xR z sz * (xR y sy * (xR x sx *
          (zzR c z mc * (zzR b y mb * (zzR a x ma *
            (Matrix.diagonal (autoPsi x y z p1 q1 p2 q2 p3 q3) *
              plusPairs p1 q1 p2 q2 p3 q3 (plus3 x y z))))))))))))) =
      ((kap sx ma * kap sy mb * kap sz mc) * kAuto ma mb mc s1 s2 t1 t2 w1 w2) •
        (ccz3 (zW a) (zW b) (zW c) * ((xD x sx * (xD y sy * xD z sz)) *
          (junkP p3 q3 mc w1 w2 * (junkP p2 q2 mb t1 t2 * junkP p1 q1 ma s1 s2)))) := by
  have hd9 : [x, y, z, p1, q1, p2, q2, p3, q3].Nodup := (List.drop_sublist 3 _).nodup hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hab, hac, hax, hay, haz, hap1, haq1, hap2, haq2, hap3, haq3⟩,
    ⟨hbc, hbx, hby, hbz, hbp1, hbq1, hbp2, hbq2, hbp3, hbq3⟩,
    ⟨hcx, hcy, hcz, hcp1, hcq1, hcp2, hcq2, hcp3, hcq3⟩,
    ⟨hxy, hxz, hxp1, hxq1, hxp2, hxq2, hxp3, hxq3⟩, ⟨hyz, hyp1, hyq1, hyp2, hyq2, hyp3, hyq3⟩,
    ⟨hzp1, hzq1, hzp2, hzq2, hzp3, hzq3⟩, ⟨hp1q1, hp1p2, hp1q2, hp1p3, hp1q3⟩,
    ⟨hq1p2, hq1q2, hq1p3, hq1q3⟩, ⟨hp2q2, hp2p3, hp2q3⟩, ⟨hq2p3, hq2q3⟩, hp3q3, -⟩ := hd
  -- the prefix: frames, readouts, surgeries
  set Pre := (zIf c sz * (zIf b sy * zIf a sx)) * (xR z sz * (xR y sy * (xR x sx *
      (zzR c z mc * (zzR b y mb * zzR a x ma))))) with hPre
  have off : ∀ w : Fin n, a ≠ w → b ≠ w → c ≠ w → x ≠ w → y ≠ w → z ≠ w → OffWire n w Pre :=
    fun w ha hb hc hx hy hz ↦ OffWire.mul
      (OffWire.mul (offWire_zIf hc sz) (OffWire.mul (offWire_zIf hb sy) (offWire_zIf ha sx)))
      (OffWire.mul (offWire_xR hz sz)
        (OffWire.mul (offWire_xR hy sy) (OffWire.mul (offWire_xR hx sx)
        (OffWire.mul (offWire_zzR hc hz mc) (OffWire.mul (offWire_zzR hb hy mb)
          (offWire_zzR ha hx ma))))))
  rw [show (zIf c sz * (zIf b sy * zIf a sx)) * (xR z sz * (xR y sy * (xR x sx *
          (zzR c z mc * (zzR b y mb * (zzR a x ma *
            (Matrix.diagonal (autoPsi x y z p1 q1 p2 q2 p3 q3) *
              plusPairs p1 q1 p2 q2 p3 q3 (plus3 x y z)))))))) =
        Pre * (Matrix.diagonal (autoPsi x y z p1 q1 p2 q2 p3 q3) *
          plusPairs p1 q1 p2 q2 p3 q3 (plus3 x y z)) by simp only [hPre, Matrix.mul_assoc]]
  rw [readP_comm (off p1 hap1 hbp1 hcp1 hxp1 hyp1 hzp1) (off q1 haq1 hbq1 hcq1 hxq1 hyq1 hzq1),
    readP_comm (off p2 hap2 hbp2 hcp2 hxp2 hyp2 hzp2) (off q2 haq2 hbq2 hcq2 hxq2 hyq2 hzq2),
    readP_comm (off p3 hap3 hbp3 hcp3 hxp3 hyp3 hzp3) (off q3 haq3 hbq3 hcq3 hxq3 hyq3 hzq3),
    three_pairs hd9]
  -- the pairs' junk passes the CCZ state's columns
  rw [comm_plus3' (offWire_junkP (Ne.symm hxp1) (Ne.symm hxq1) ma s1 s2)
    (offWire_junkP (Ne.symm hyp1) (Ne.symm hyq1) ma s1 s2)
      (offWire_junkP (Ne.symm hzp1) (Ne.symm hzq1) ma s1 s2),
    comm_plus3 (offWire_junkP (Ne.symm hxp2) (Ne.symm hxq2) mb t1 t2)
      (offWire_junkP (Ne.symm hyp2) (Ne.symm hyq2) mb t1 t2)
      (offWire_junkP (Ne.symm hzp2) (Ne.symm hzq2) mb t1 t2),
    comm_plus3 (offWire_junkP (Ne.symm hxp3) (Ne.symm hxq3) mc w1 w2)
      (offWire_junkP (Ne.symm hyp3) (Ne.symm hyq3) mc w1 w2)
      (offWire_junkP (Ne.symm hzp3) (Ne.symm hzq3) mc w1 w2)]
  -- the teleportation through the phase state
  rw [show Pre * (phaseW x y z (autoPhi ma mb mc s1 s2 t1 t2 w1 w2) *
        (plus3 x y z * (junkP p3 q3 mc w1 w2 * (junkP p2 q2 mb t1 t2 * junkP p1 q1 ma s1 s2)))) =
      ((zIf c sz * (zIf b sy * zIf a sx)) * (xR z sz * (xR y sy * (xR x sx *
        (zzR c z mc * (zzR b y mb * (zzR a x ma *
          (phaseW x y z (autoPhi ma mb mc s1 s2 t1 t2 w1 w2) * plus3 x y z)))))))) *
        (junkP p3 q3 mc w1 w2 * (junkP p2 q2 mb t1 t2 * junkP p1 q1 ma s1 s2)) by
      simp only [hPre, Matrix.mul_assoc],
    phase_teleport a b c x y z hab hac hbc hax hay haz hbx hby hbz hcx hcy hcz hxy hxz hyz]
  -- the frames and the teleported phase are `CCZ`
  have htri := zW_tri hab hac hbc
  have hD : (zIf c (ma && mb) * (zIf b (ma && mc) * zIf a (mb && mc))) *
      ((zIf b (frU ma s1 s2 mc) * (zIf c (frV ma s1 s2 mb) * (zIf a (frU mb t1 t2 mc) *
        (zIf c (frV mb t1 t2 ma) * (zIf a (frU mc w1 w2 mb) * zIf b (frV mc w1 w2 ma)))))) *
      diag3 (zW a) (zW b) (zW c)
        (fun p q r ↦ autoPhi ma mb mc s1 s2 t1 t2 w1 w2 (xor p ma) (xor q mb) (xor r mc))) =
      kAuto ma mb mc s1 s2 t1 t2 w1 w2 • ccz3 (zW a) (zW b) (zW c) := by
    rw [(zIf_sgn hab hac hbc (ma && mb)).2.2, (zIf_sgn hab hac hbc (ma && mc)).2.1,
      (zIf_sgn hab hac hbc (mb && mc)).1, (zIf_sgn hab hac hbc (frU ma s1 s2 mc)).2.1,
      (zIf_sgn hab hac hbc (frV ma s1 s2 mb)).2.2, (zIf_sgn hab hac hbc (frU mb t1 t2 mc)).1,
      (zIf_sgn hab hac hbc (frV mb t1 t2 ma)).2.2, (zIf_sgn hab hac hbc (frU mc w1 w2 mb)).1,
      (zIf_sgn hab hac hbc (frV mc w1 w2 ma)).2.1]
    simp only [diag3_mul htri, ccz3, diag3_smul]
    refine diag3_congr fun P Q R ↦ ?_
    have h := auto_point ma mb mc s1 s2 t1 t2 w1 w2 P Q R
    linear_combination h
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  rw [show (zIf c (ma && mb) * (zIf b (ma && mc) * zIf a (mb && mc))) *
      ((zIf b (frU ma s1 s2 mc) * (zIf c (frV ma s1 s2 mb) * (zIf a (frU mb t1 t2 mc) *
        (zIf c (frV mb t1 t2 ma) * (zIf a (frU mc w1 w2 mb) * zIf b (frV mc w1 w2 ma)))))) *
      (diag3 (zW a) (zW b) (zW c)
          (fun p q r ↦ autoPhi ma mb mc s1 s2 t1 t2 w1 w2 (xor p ma) (xor q mb) (xor r mc)) *
        (xD x sx * (xD y sy * xD z sz)) *
        (junkP p3 q3 mc w1 w2 * (junkP p2 q2 mb t1 t2 * junkP p1 q1 ma s1 s2)))) =
      ((zIf c (ma && mb) * (zIf b (ma && mc) * zIf a (mb && mc))) *
      ((zIf b (frU ma s1 s2 mc) * (zIf c (frV ma s1 s2 mb) * (zIf a (frU mb t1 t2 mc) *
        (zIf c (frV mb t1 t2 ma) * (zIf a (frU mc w1 w2 mb) * zIf b (frV mc w1 w2 ma)))))) *
      diag3 (zW a) (zW b) (zW c)
        (fun p q r ↦ autoPhi ma mb mc s1 s2 t1 t2 w1 w2 (xor p ma) (xor q mb) (xor r mc)))) *
        ((xD x sx * (xD y sy * xD z sz)) *
          (junkP p3 q3 mc w1 w2 * (junkP p2 q2 mb t1 t2 * junkP p1 q1 ma s1 s2))) by
      simp only [Matrix.mul_assoc], hD, Matrix.smul_mul, smul_smul]

/-- `CNOT` with control `u` and target `t`, as wire operators. -/
noncomputable def cxW (u t : Fin n) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  wireOp n u proj0 + wireOp n u proj1 * wireOp n t σx

/-- The basis index `i` with wire `t` flipped. -/
def flipB (i : Fin (2 ^ n)) (t : Fin n) : Fin (2 ^ n) := setB i t (bitF (!bitOf i t))

/-- **`X` moves past a diagonal by flipping its wire.** -/
theorem x_diag (t : Fin n) (f : Fin (2 ^ n) → ℂ) :
    wireOp n t σx * Matrix.diagonal f =
      Matrix.diagonal (fun i ↦ f (flipB i t)) * wireOp n t σx := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : wireOp n t σx i j = 0
  · rw [h]; simp
  · have hag : ∀ v, v ≠ t → bits i v = bits j v := by
      by_contra hc
      exact h (by simp only [wireOp]; rw [ite_eq_right hc])
    have hne : bits i t ≠ bits j t := by
      intro he
      apply h
      simp only [wireOp, ite_eq_left hag, he]
      rcases Fin.exists_fin_two.mp ⟨bits j t, rfl⟩ with hj | hj <;> rw [hj] <;> rfl
    have hj : j = flipB i t := by
      apply bits.injective
      unfold flipB setB bitOf bitF
      rw [Equiv.apply_symm_apply]
      funext v
      by_cases hv : v = t
      · subst hv
        rw [Function.update_self]
        rcases Fin.exists_fin_two.mp ⟨bits i v, rfl⟩ with hi | hi <;>
          rcases Fin.exists_fin_two.mp ⟨bits j v, rfl⟩ with hj' | hj' <;>
          simp_all
      · rw [Function.update_of_ne hv]; exact (hag v hv).symm
    rw [hj, mul_comm]

theorem σx_col : σx * col 1 1 = col 1 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σx, col, Matrix.mul_apply, Fin.sum_univ_two]

theorem proj0_diagonal : proj0 = Matrix.diagonal (fun c : Fin 2 ↦ if c = 0 then 1 else 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0]

theorem proj1_diagonal : proj1 = Matrix.diagonal (fun c : Fin 2 ↦ if c = 1 then 1 else 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj1]

theorem setB_self (i : Fin (2 ^ n)) (t : Fin n) : setB i t (bitF (bitOf i t)) = i := by
  apply bits.injective
  unfold setB bitF bitOf
  rw [Equiv.apply_symm_apply]
  funext v
  by_cases hv : v = t
  · subst hv; rw [Function.update_self]
    rcases Fin.exists_fin_two.mp ⟨bits i v, rfl⟩ with h | h <;> simp [h]
  · rw [Function.update_of_ne hv]

/-- **A `CNOT` into a `|+>` wire relabels the phase**: on `|+>` on `t` under a diagonal `f`, the
`CNOT` from `u` leaves `|+>` on `t` and the phase `f` with `t`'s bit XORed with `u`'s. -/
theorem cx_plus (u t : Fin n) (f : Fin (2 ^ n) → ℂ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    cxW u t * (Matrix.diagonal f * (wireOp n t (col 1 1) * M)) =
      Matrix.diagonal (fun i ↦ f (setB i t (bitF (xor (bitOf i t) (bitOf i u))))) *
        (wireOp n t (col 1 1) * M) := by
  have hX : wireOp n t σx * (wireOp n t (col 1 1) * M) = wireOp n t (col 1 1) * M := by
    rw [← Matrix.mul_assoc, wireOp_mul_same, σx_col]
  rw [cxW, Matrix.add_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (wireOp n t σx) (Matrix.diagonal f), x_diag, Matrix.mul_assoc, hX,
    ← Matrix.mul_assoc (wireOp n u proj0), ← Matrix.mul_assoc (wireOp n u proj1), ← Matrix.add_mul,
    proj0_diagonal, proj1_diagonal, wireOp_diagonal, wireOp_diagonal,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
  congr 2
  funext i
  unfold flipB
  rcases Fin.exists_fin_two.mp ⟨bits i u, rfl⟩ with h | h
  · have hb : bitOf i u = false := by simp [bitOf, h]
    simp [h, hb, setB_self]
  · have hb : bitOf i u = true := by simp [bitOf, h]
    simp [h, hb]

theorem sqrt2_inv : ((Real.sqrt 2 : ℂ))⁻¹ = (Real.sqrt 2 / 2 : ℂ) := by
  have h : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); exact_mod_cast this
  have h0 : ((Real.sqrt 2 : ℂ)) ≠ 0 := by
    intro h0; rw [h0] at h; norm_num at h
  field_simp
  rw [h]

theorem h_proj0 : hMatrix * proj0 = ((Real.sqrt 2 : ℂ))⁻¹ • col 1 1 := by
  rw [sqrt2_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hMatrix, proj0, col, Matrix.mul_apply, Fin.sum_univ_two]

/-- **`CZ` from a `CNOT` between two `H`s**, as a diagonal. -/
theorem hzConj_cxW {p q : Fin n} (hpq : p ≠ q) :
    wireOp n q hMatrix * (cxW p q * wireOp n q hMatrix) =
      Matrix.diagonal (fun i ↦ sgn (bitOf i p && bitOf i q)) := by
  have h0 : OffWire n q (wireOp n p proj0) := offWire_wireOp hpq _
  have h1 : OffWire n q (wireOp n p proj1) := offWire_wireOp hpq _
  have hzx : wireOp n q hMatrix * (wireOp n q σx * wireOp n q hMatrix) = wireOp n q σz := by
    rw [wireOp_mul_same, wireOp_mul_same, ← Matrix.mul_assoc, FormalRV.Framework.hMatrix_σx_hMatrix]
  rw [cxW, Matrix.add_mul, Matrix.mul_add, wireOp_comm_mul q h0, wireOp_h_sq, Matrix.mul_one,
    Matrix.mul_assoc, wireOp_comm_mul q h1, hzx, proj0_diagonal, proj1_diagonal,
    show σz = Matrix.diagonal (fun c : Fin 2 ↦ if c = 1 then -1 else 1) by
      ext i j; fin_cases i <;> fin_cases j <;> simp [σz]]
  simp only [wireOp_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_add]
  congr 1
  funext i
  rcases Fin.exists_fin_two.mp ⟨bits i p, rfl⟩ with hp | hp <;>
    rcases Fin.exists_fin_two.mp ⟨bits i q, rfl⟩ with hq | hq <;> simp [hp, hq, bitOf, sgn]

/-- The routing pair's preparation on clean sites `p q`, linked from `u v`:
`H p; CX p q; H q; CX u p; CX v q`. -/
noncomputable def pairPrepW (p q u v : Fin n) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  cxW v q * (cxW u p * (wireOp n q hMatrix * (cxW p q * (wireOp n p hMatrix *
    (wireOp n p proj0 * (wireOp n q proj0 * M))))))

/-- **The routing pair's preparation**: `|+>|+>` on `p q` under the link phase `pr`, with
weight `1/2`. -/
theorem pair_prep {p q u v : Fin n} (hpq : p ≠ q) (hup : u ≠ p) (huq : u ≠ q) (hvp : v ≠ p)
    (hvq : v ≠ q) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    pairPrepW p q u v M = (1 / 2 : ℂ) • (Matrix.diagonal
        (fun i ↦ pr (bitOf i p) (bitOf i q) (bitOf i u) (bitOf i v)) *
        (wireOp n p (col 1 1) * (wireOp n q (col 1 1) * M))) := by
  set c : ℂ := ((Real.sqrt 2 : ℂ))⁻¹ with hc
  have hp0 : ∀ X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      wireOp n p hMatrix * (wireOp n p proj0 * X) = c • (wireOp n p (col 1 1) * X) := by
    intro X; rw [← Matrix.mul_assoc, wireOp_mul_same, h_proj0, wireOp_smul, Matrix.smul_mul]
  have hq0 : wireOp n q proj0 * M = wireOp n q hMatrix * (c • (wireOp n q (col 1 1) * M)) := by
    rw [show wireOp n q proj0 * M = (wireOp n q hMatrix * wireOp n q hMatrix) *
        (wireOp n q proj0 * M) by rw [wireOp_h_sq, Matrix.one_mul],
      Matrix.mul_assoc, ← Matrix.mul_assoc (wireOp n q hMatrix) (wireOp n q proj0),
      wireOp_mul_same, h_proj0, wireOp_smul, Matrix.smul_mul]
  unfold pairPrepW
  rw [hq0, hp0]
  simp only [Matrix.mul_smul, smul_smul]
  rw [wireOp_comm_mul p (offWire_wireOp (Ne.symm hpq) hMatrix),
    ← Matrix.mul_assoc (cxW p q) (wireOp n q hMatrix),
    ← Matrix.mul_assoc (wireOp n q hMatrix) (cxW p q * wireOp n q hMatrix), hzConj_cxW hpq,
    cx_plus u p, ← Matrix.mul_assoc (wireOp n p (col 1 1)), WireView.wireOp_comm hpq,
    Matrix.mul_assoc, cx_plus v q, ← Matrix.mul_assoc (wireOp n q (col 1 1)),
    ← WireView.wireOp_comm hpq, Matrix.mul_assoc]
  have hcc : c * c = 1 / 2 := by
    rw [hc, ← mul_inv, ← sq]
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [show ((Real.sqrt 2 : ℂ)) ^ 2 = 2 by exact_mod_cast this]
    norm_num
  rw [hcc]
  congr 2
  funext i
  simp only [bitOf_setB, ite_eq_right hpq, ite_eq_right (Ne.symm hpq), ite_eq_right huq,
    decide_bitF]
  cases bitOf i p <;> cases bitOf i q <;> cases bitOf i u <;> cases bitOf i v <;> rfl

/-- **A diagonal that does not read a wire commutes with every operator on it.** -/
theorem offWire_diagonal {w : Fin n} {f : Fin (2 ^ n) → ℂ} (hf : ∀ i c, f (setB i w c) = f i) :
    OffWire n w (Matrix.diagonal f) := by
  intro U
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hag : ∀ v, v ≠ w → bits i v = bits j v
  · have hj : j = setB i w (bits j w) := by
      apply bits.injective
      unfold setB
      rw [Equiv.apply_symm_apply]
      funext v
      by_cases hv : v = w
      · subst hv; rw [Function.update_self]
      · rw [Function.update_of_ne hv]; exact (hag v hv).symm
    rw [hj, hf, mul_comm]
  · simp only [wireOp, ite_eq_right hag, zero_mul, mul_zero]

/-- The `|AutoCCZ>` preparation on clean sites: the `CCZ` state on `x y z`, then the three routing
pairs `(p1 q1)` from `(y z)`, `(p2 q2)` from `(x z)`, `(p3 q3)` from `(x y)`. -/
noncomputable def autoPrepW (x y z p1 q1 p2 q2 p3 q3 : Fin n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  pairPrepW p3 q3 x y (pairPrepW p2 q2 x z (pairPrepW p1 q1 y z (prepW x y z)))

/-- **The `|AutoCCZ>` preparation is the diagonal state**: `autoPsi` on `|+>` on all nine wires,
with weight `1/8 · 1/√8`. -/
theorem auto_prep {x y z p1 q1 p2 q2 p3 q3 : Fin n}
    (hd : [x, y, z, p1, q1, p2, q2, p3, q3].Nodup) :
    autoPrepW x y z p1 q1 p2 q2 p3 q3 =
      ((1 / 8 : ℂ) * ((Real.sqrt 8 : ℂ))⁻¹) •
        (Matrix.diagonal (autoPsi x y z p1 q1 p2 q2 p3 q3) *
          plusPairs p1 q1 p2 q2 p3 q3 (plus3 x y z)) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd
  obtain ⟨⟨hxy, hxz, hxp1, hxq1, hxp2, hxq2, hxp3, hxq3⟩, ⟨hyz, hyp1, hyq1, hyp2, hyq2, hyp3, hyq3⟩,
    ⟨hzp1, hzq1, hzp2, hzq2, hzp3, hzq3⟩, ⟨hp1q1, hp1p2, hp1q2, hp1p3, hp1q3⟩,
    ⟨hq1p2, hq1q2, hq1p3, hq1q3⟩, ⟨hp2q2, hp2p3, hp2q3⟩, ⟨hq2p3, hq2q3⟩, hp3q3, -⟩ := hd
  have hW : Function.Injective ![x, y, z] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  unfold autoPrepW
  rw [pair_prep hp1q1 hyp1 hyq1 hzp1 hzq1, pair_prep hp2q2 hxp2 hxq2 hzp2 hzq2,
    pair_prep hp3q3 hxp3 hxq3 hyp3 hyq3, prep_eq_insert hxy hxz hyz, insertOp_ccz hW]
  simp only [Matrix.mul_smul, smul_smul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [wireOp_comm_mul q3 (offWire_diagonal
    (f := fun i => pr (bitOf i p2) (bitOf i q2) (bitOf i x) (bitOf i z))
    (fun i c ↦ by simp only [bitOf_setB_ne _ _ hp2q3, bitOf_setB_ne _ _ hq2q3,
    bitOf_setB_ne _ _ hxq3, bitOf_setB_ne _ _ hzq3])),
    wireOp_comm_mul p3 (offWire_diagonal
    (f := fun i => pr (bitOf i p2) (bitOf i q2) (bitOf i x) (bitOf i z))
    (fun i c ↦ by simp only [bitOf_setB_ne _ _ hp2p3, bitOf_setB_ne _ _ hq2p3,
    bitOf_setB_ne _ _ hxp3, bitOf_setB_ne _ _ hzp3])),
    wireOp_comm_mul q2 (offWire_diagonal
      (f := fun i => pr (bitOf i p1) (bitOf i q1) (bitOf i y) (bitOf i z))
      (fun i c ↦ by simp only [bitOf_setB_ne _ _ hp1q2, bitOf_setB_ne _ _ hq1q2,
      bitOf_setB_ne _ _ hyq2, bitOf_setB_ne _ _ hzq2])),
    wireOp_comm_mul p2 (offWire_diagonal
      (f := fun i => pr (bitOf i p1) (bitOf i q1) (bitOf i y) (bitOf i z))
      (fun i c ↦ by simp only [bitOf_setB_ne _ _ hp1p2, bitOf_setB_ne _ _ hq1p2,
      bitOf_setB_ne _ _ hyp2, bitOf_setB_ne _ _ hzp2])),
    wireOp_comm_mul q3 (offWire_diagonal
      (f := fun i => pr (bitOf i p1) (bitOf i q1) (bitOf i y) (bitOf i z))
      (fun i c ↦ by simp only [bitOf_setB_ne _ _ hp1q3, bitOf_setB_ne _ _ hq1q3,
      bitOf_setB_ne _ _ hyq3, bitOf_setB_ne _ _ hzq3])),
    wireOp_comm_mul p3 (offWire_diagonal
      (f := fun i => pr (bitOf i p1) (bitOf i q1) (bitOf i y) (bitOf i z))
      (fun i c ↦ by simp only [bitOf_setB_ne _ _ hp1p3, bitOf_setB_ne _ _ hq1p3,
      bitOf_setB_ne _ _ hyp3, bitOf_setB_ne _ _ hzp3])),
    wireOp_comm_mul q1 (offWire_diagonal
      (f := fun i => cczPhase (bitOf i x) (bitOf i y) (bitOf i z))
      (fun i c ↦ by simp only [bitOf_setB_ne _ _ hxq1, bitOf_setB_ne _ _ hyq1,
      bitOf_setB_ne _ _ hzq1])),
    wireOp_comm_mul p1 (offWire_diagonal
      (f := fun i => cczPhase (bitOf i x) (bitOf i y) (bitOf i z))
      (fun i c ↦ by simp only [bitOf_setB_ne _ _ hxp1, bitOf_setB_ne _ _ hyp1,
      bitOf_setB_ne _ _ hzp1])),
    wireOp_comm_mul q2 (offWire_diagonal
      (f := fun i => cczPhase (bitOf i x) (bitOf i y) (bitOf i z))
      (fun i c ↦ by simp only [bitOf_setB_ne _ _ hxq2, bitOf_setB_ne _ _ hyq2,
      bitOf_setB_ne _ _ hzq2])),
    wireOp_comm_mul p2 (offWire_diagonal
      (f := fun i => cczPhase (bitOf i x) (bitOf i y) (bitOf i z))
      (fun i c ↦ by simp only [bitOf_setB_ne _ _ hxp2, bitOf_setB_ne _ _ hyp2,
      bitOf_setB_ne _ _ hzp2])),
    wireOp_comm_mul q3 (offWire_diagonal
      (f := fun i => cczPhase (bitOf i x) (bitOf i y) (bitOf i z))
      (fun i c ↦ by simp only [bitOf_setB_ne _ _ hxq3, bitOf_setB_ne _ _ hyq3,
      bitOf_setB_ne _ _ hzq3])),
    wireOp_comm_mul p3 (offWire_diagonal
      (f := fun i => cczPhase (bitOf i x) (bitOf i y) (bitOf i z))
      (fun i c ↦ by simp only [bitOf_setB_ne _ _ hxp3, bitOf_setB_ne _ _ hyp3,
      bitOf_setB_ne _ _ hzp3]))]
  rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal (fun i ↦ cczPhase _ _ _)),
    Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _),
    Matrix.diagonal_mul_diagonal]
  rw [wireOp_comm_mul q2 (offWire_wireOp hp1q2 (col 1 1)),
    wireOp_comm_mul p2 (offWire_wireOp hp1p2 (col 1 1)),
    wireOp_comm_mul q3 (offWire_wireOp hp1q3 (col 1 1)),
    wireOp_comm_mul p3 (offWire_wireOp hp1p3 (col 1 1)),
    wireOp_comm_mul q2 (offWire_wireOp hq1q2 (col 1 1)),
    wireOp_comm_mul p2 (offWire_wireOp hq1p2 (col 1 1)),
    wireOp_comm_mul q3 (offWire_wireOp hq1q3 (col 1 1)),
    wireOp_comm_mul p3 (offWire_wireOp hq1p3 (col 1 1)),
    wireOp_comm_mul q3 (offWire_wireOp hp2q3 (col 1 1)),
    wireOp_comm_mul p3 (offWire_wireOp hp2p3 (col 1 1)),
    wireOp_comm_mul q3 (offWire_wireOp hq2q3 (col 1 1)),
    wireOp_comm_mul p3 (offWire_wireOp hq2p3 (col 1 1))]
  have h8 : (1 / 2 * (1 / 2 * (1 / 2 * ((Real.sqrt 8 : ℂ))⁻¹)) : ℂ) =
      1 / 8 * ((Real.sqrt 8 : ℂ))⁻¹ := by ring
  rw [h8, show (fun i ↦ pr (bitOf i p3) (bitOf i q3) (bitOf i x) (bitOf i y) *
        pr (bitOf i p2) (bitOf i q2) (bitOf i x) (bitOf i z) *
        (pr (bitOf i p1) (bitOf i q1) (bitOf i y) (bitOf i z) *
        cczPhase (bitOf i x) (bitOf i y) (bitOf i z))) = autoPsi x y z p1 q1 p2 q2 p3 q3 from
      funext fun i ↦ by unfold autoPsi; ring]

/-- One routing pair's frames on the data pair `(u, v)`, in the template's order. -/
noncomputable def frW (u v : Fin n) (c s1 s2 su sv : Bool) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  if c then zIf v su * (zIf v s1 * (zIf u sv * zIf u s2)) else zIf v s2 * zIf u s1

theorem offWire_frW {u v w : Fin n} (hu : u ≠ w) (hv : v ≠ w) (c s1 s2 su sv : Bool) :
    OffWire n w (frW u v c s1 s2 su sv) := by
  unfold frW; split
  · exact (offWire_zIf hv _).mul
      ((offWire_zIf hv _).mul ((offWire_zIf hu _).mul (offWire_zIf hu _)))
  · exact (offWire_zIf hv _).mul (offWire_zIf hu _)

theorem sgn_false' : sgn false = 1 := rfl

theorem sgn_not (w : Bool) : sgn (!w) = - sgn w := by cases w <;> simp [sgn]

/-- **The frames agree**: the template's pair frames and doubly guarded frames, in its order, are
the collected frames of `auto_branch`. -/
theorem frames_eq {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ma mb mc s1 s2 t1 t2 w1 w2 : Bool) :
    zIf a (mb && mc) * (zIf b (ma && mc) * (zIf c (ma && mb) *
      (frW a b mc w1 w2 ma mb * (frW a c mb t1 t2 ma mc * frW b c ma s1 s2 mb mc)))) =
    (zIf c (ma && mb) * (zIf b (ma && mc) * zIf a (mb && mc))) *
      (zIf b (frU ma s1 s2 mc) * (zIf c (frV ma s1 s2 mb) * (zIf a (frU mb t1 t2 mc) *
        (zIf c (frV mb t1 t2 ma) * (zIf a (frU mc w1 w2 mb) * zIf b (frV mc w1 w2 ma)))))) := by
  have htri := zW_tri hab hac hbc
  have za := fun s ↦ (zIf_sgn hab hac hbc s).1
  have zb := fun s ↦ (zIf_sgn hab hac hbc s).2.1
  have zc := fun s ↦ (zIf_sgn hab hac hbc s).2.2
  cases ma <;> cases mb <;> cases mc <;>
    simp only [frW, frU, frV, ite_true, Bool.false_eq_true, ite_false, za, zb, zc,
    diag3_mul htri] <;>
    refine diag3_congr fun P Q R ↦ ?_ <;>
    cases P <;> cases Q <;> cases R <;>
    simp only [Bool.true_and, Bool.false_and, sgn_false', show sgn true = -1 from rfl, one_mul,
      mul_one, Bool.xor_false, Bool.xor_true, sgn_not] <;> ring

/-- **One branch of the template, in its own order**: `auto_branch` with each pair's frames right
after its readings and the doubly guarded frames last, as the channel applies them. -/
theorem auto_branch_ch {a b c x y z p1 q1 p2 q2 p3 q3 : Fin n}
    (hd : [a, b, c, x, y, z, p1, q1, p2, q2, p3, q3].Nodup)
    (ma mb mc sx sy sz s1 s2 t1 t2 w1 w2 : Bool) :
    zIf a (mb && mc) * (zIf b (ma && mc) * (zIf c (ma && mb) *
      (frW a b mc w1 w2 ma mb * (readP p3 q3 mc w1 w2 *
        (frW a c mb t1 t2 ma mc * (readP p2 q2 mb t1 t2 *
          (frW b c ma s1 s2 mb mc * (readP p1 q1 ma s1 s2 *
            ((zIf c sz * (zIf b sy * zIf a sx)) * (xR z sz * (xR y sy * (xR x sx *
              (zzR c z mc * (zzR b y mb * (zzR a x ma *
                (Matrix.diagonal (autoPsi x y z p1 q1 p2 q2 p3 q3) *
                  plusPairs p1 q1 p2 q2 p3 q3 (plus3 x y z))))))))))))))))) =
      ((kap sx ma * kap sy mb * kap sz mc) * kAuto ma mb mc s1 s2 t1 t2 w1 w2) •
        (ccz3 (zW a) (zW b) (zW c) * ((xD x sx * (xD y sy * xD z sz)) *
          (junkP p3 q3 mc w1 w2 * (junkP p2 q2 mb t1 t2 * junkP p1 q1 ma s1 s2)))) := by
  have hd' := hd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hd'
  obtain ⟨⟨hab, hac, hax, hay, haz, hap1, haq1, hap2, haq2, hap3, haq3⟩,
    ⟨hbc, hbx, hby, hbz, hbp1, hbq1, hbp2, hbq2, hbp3, hbq3⟩,
    ⟨hcx, hcy, hcz, hcp1, hcq1, hcp2, hcq2, hcp3, hcq3⟩,
    ⟨hxy, hxz, hxp1, hxq1, hxp2, hxq2, hxp3, hxq3⟩, ⟨hyz, hyp1, hyq1, hyp2, hyq2, hyp3, hyq3⟩,
    ⟨hzp1, hzq1, hzp2, hzq2, hzp3, hzq3⟩, ⟨hp1q1, hp1p2, hp1q2, hp1p3, hp1q3⟩,
    ⟨hq1p2, hq1q2, hq1p3, hq1q3⟩, ⟨hp2q2, hp2p3, hp2q3⟩, ⟨hq2p3, hq2q3⟩, hp3q3, -⟩ := hd'
  rw [readP_comm (offWire_frW hap3 hcp3 mb t1 t2 ma mc) (offWire_frW haq3 hcq3 mb t1 t2 ma mc),
    readP_comm (offWire_frW hbp2 hcp2 ma s1 s2 mb mc) (offWire_frW hbq2 hcq2 ma s1 s2 mb mc),
    readP_comm (offWire_frW hbp3 hcp3 ma s1 s2 mb mc) (offWire_frW hbq3 hcq3 ma s1 s2 mb mc)]
  rw [show ∀ N : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      zIf a (mb && mc) * (zIf b (ma && mc) * (zIf c (ma && mb) *
        (frW a b mc w1 w2 ma mb * (frW a c mb t1 t2 ma mc * (frW b c ma s1 s2 mb mc * N))))) =
      (zIf a (mb && mc) * (zIf b (ma && mc) * (zIf c (ma && mb) *
        (frW a b mc w1 w2 ma mb * (frW a c mb t1 t2 ma mc * frW b c ma s1 s2 mb mc))))) * N by
      intro N; simp only [Matrix.mul_assoc],
    frames_eq hab hac hbc]
  have h := auto_branch hd ma mb mc sx sy sz s1 s2 t1 t2 w1 w2
  simp only [Matrix.mul_assoc] at h ⊢
  exact h

end phase

end FormalRV.Compile.Passes.Fusion
