/-
  FormalRV.QParam.Ex3_MeasUncompute — **MEASUREMENT-BASED UNCOMPUTATION, IN TWO LAYERS.**

  ## The question this file answers

  `Circ` has `measure` and `cif`. GE2021 (`Library/1905.09749/source/main.tex:595`) frees the
  table-lookup output register by *measuring it away* and repairing the damage with a classically
  controlled fixup — "measurement-based uncomputation". The architectural question is whether that
  pattern forces a mixed-state / density rail into the semantics, or whether it can be handled by
  DEFERRING the measurement (Nielsen-Chuang §4.4: replace `measure q; cif q B` by a coherent copy
  onto a fresh wire and a quantum-controlled `B`), leaving the gadget UNITARY.

  **VERDICT (proved below).** Deferral is available, and it is a purely SYNTACTIC move: it maps a
  `measure`/`cif` program to a program in the `X`/`CX`/`H`/`ctrl` fragment (§3), which the shipped
  lowering sends to a `Com` built only from `Com.embedU`. So the *program* becomes unitary. What
  deferral does NOT do by itself is make the two claims true: it converts a measurement into
  ENTANGLEMENT with the fresh wire, and the two claims behave completely differently.

    (a) CLEANLINESS — the ancilla is returned to |0⟩.
        UNCONDITIONAL. No side condition at all. Proved twice: at the pure-state level on the
        DEFERRED circuit (`defer_clean`, §6) and — the version that matters — directly on the
        ACTUAL `measure`+`cif` circuit under the repo's own non-deterministic semantics
        (`mz_clean_nd`, §7), for EVERY reachable branch and EVERY input state, entangled or not.
        No density matrices are needed for (a).

    (b) DATA UNAFFECTED — **conditional, and the condition is the whole content of the gadget.**
        It holds iff the CORRECTION DISENTANGLES the deferred outcome wire. Both cases are proved:
          * NAIVE (`Circ.mz` on an ancilla that still holds a function of the data) — (b) is FALSE,
            and `naive_every_branch_projects_the_data` (§8) shows exactly how: the gadget's two reachable outputs
            are `|0⟩⟨0|_d ψ` and `|1⟩⟨1|_d ψ`. The "uncomputation" MEASURES THE DATA. The deferred
            picture says the same thing without any measurement: `move_theorem` (§6) shows the
            value is COPIED onto the fresh wire, so the fresh wire stays entangled with the data.
          * PAPER-FAITHFUL (X-basis measurement + phase fixup on the data, GE2021's actual gadget)
            — (b) is TRUE, and `paper_uncompute_factors` (§9) proves it at the PURE-STATE level:
            the whole gadget, on inputs with the ancillae clean, acts as
                `(identity on the data) ⊗ |0⟩⟨0|_a ⊗ |+⟩⟨0|_w`
            — a PRODUCT. The deferred wire `w` ends in |+⟩, unentangled, so the data register's
            state is *literally* unchanged, with no partial trace taken and no channel written.

  So: **the density rail is not needed for a correct measurement-based uncomputation.** It becomes
  unavoidable only for the INCORRECT one, and only because there the honest statement ("the data
  register alone is in state ρ") is a statement about a subsystem of an entangled pure state.

  ## Is the outcome ever used to change WHAT IS COMPUTED?

  No, and not by accident: `Circ.cif` has ONE body. There is no `cif c thenB elseB`. The language's
  only two-way branch, `Circ.ite`, tests a `GPred` over PARAMETERS, and `Elab.elab_ite` resolves it
  during elaboration, so it never reaches the circuit. A measurement outcome can therefore only ADD
  a correction — never select between two computations — which is exactly the precondition the
  deferred-measurement principle needs. `cif_else_is_always_skip` (§4) witnesses this on the
  shipped lowering: the `else` slot of the emitted `Com.meas` is always `Com.cskip`. That is a
  property of the LANGUAGE, so deferral is available for every `measure`+`cif` in it.

  The two gadgets differ in what the correction is FOR, and §4 separates them syntactically:
  `Circ.mz`'s conditional body touches only the measured wire (a reset), while the paper gadget's
  touches the DATA (a repair). Neither is adaptive.

  ## Defect found on the way (reported, not repaired)

  `Circ.writeWires` is PHASE-BLIND: its `.Rz` case falls into the catch-all `_ => []`, so the paper
  gadget's phase fixup — the entire content of the correction — is reported as writing nothing.
  Any connectivity or liveness check built on `writeWires` will read the fixup as dead code.
  `writeWires_misses_the_phase_fixup` (§4) pins it.

  ## The two layers are kept apart

  Layer 1 (`FormalRV.QParam.Elab`) is elaboration: `Circ → Circ`. §2-§4 live there and contain no
  quantum object of any kind. Layer 2 is ordinary linear algebra on the TARGET IR reached by the
  shipped `Circ.toBaseCom`; §5-§9 live there and mention no `Circ`. The bridge is §5, one `rfl`
  per gadget. No new `Circ → state` function is defined anywhere in this file.

  ## Honest scope

  * §9's product theorem is proved for the ONE-DATA-WIRE kernel of the paper gadget, at ABSTRACT
    `dim` and ABSTRACT pairwise-distinct wire indices. The Layer-1 gadget (§2) is parametric in the
    number of data wires `n`; the Layer-2 lift of §9 from one data wire to `n` is an induction over
    the fixup loop that is NOT performed here.
  * The DEFERRED-MEASUREMENT PRINCIPLE itself — that the deferred circuit and the measured circuit
    agree once the fresh wire is discarded — is NOT proved here. It cannot be stated without a
    partial trace, and `FormalRV.Core.DensityPtrace` is where that would live. What is proved is
    that both circuits independently satisfy (a), and that they tell the same story about (b).
  * §9 writes the deferred fixup as `H t ⨾ CX c t ⨾ H t` rather than as `Circ.CZ c t`. They are the
    same operator (`cz_eq_pad_ctrl`, proved here), but `Circ.CZ` lowers through the five-gate
    controlled-`Rz` arm of `toBaseCom`, whose equality to `pad_ctrl σz` is a separate obligation
    living in `Core/UnitaryOps.lean`. Routing through `H`/`CX` keeps this file's dependency
    closure inside the sorry-free part of the semantics.
-/
import FormalRV.QParam.Elab
import FormalRV.Shor.Program.GateLangLower
import FormalRV.Core.NDSem

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- Layer 2 below reuses ONE kernel-algebra lemma set (§1) across every circuit identity, so that
-- each proof reads as "expand into cells, then 2x2 arithmetic". Most goals therefore mention only
-- a few of the listed lemmas. That redundancy is deliberate — trimming each call to its exact
-- lemmas would make four structurally identical proofs look different — so the redundancy linter
-- is off. It reports style only; it has no bearing on soundness, and the `#verify_clean` axiom
-- check in §11 is what the correctness claim rests on.
set_option linter.unusedSimpArgs false

namespace FormalRV.QParam.Ex3

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParam

/-! ## §1. Two-by-two kernel algebra

Everything Layer 2 does is `pad_u`-lifted 2x2 algebra, so the 2x2 facts are isolated here. `k10`
is `|1⟩⟨0|` and `k01` is `|0⟩⟨1|` — the two off-diagonal matrix units that a CNOT produces when it
hits a projector, and the reason the "measurement outcome" is visible as a MOVE. -/

/-- `|1⟩⟨0|`. -/
def k10 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- `|0⟩⟨1|`. -/
def k01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

theorem σx_mul_proj0 : σx * proj0 = k10 := by
  unfold σx proj0 k10
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem σx_mul_proj1 : σx * proj1 = k01 := by
  unfold σx proj1 k01
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem σx_mul_k10 : σx * k10 = proj0 := by
  unfold σx k10 proj0
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem proj0_mul_k10 : proj0 * k10 = 0 := by
  unfold proj0 k10
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem proj1_mul_k10 : proj1 * k10 = k10 := by
  unfold proj1 k10
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem proj1_mul_k01 : proj1 * k01 = 0 := by
  unfold proj1 k01
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem proj0_mul_k01 : proj0 * k01 = k01 := by
  unfold proj0 k01
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem proj1_mul_σx_mul_proj1 : proj1 * σx * proj1 = 0 := by
  rw [Matrix.mul_assoc, σx_mul_proj1, proj1_mul_k01]

theorem proj0_mul_σx : proj0 * σx = k01 := by
  unfold σx proj0 k01
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem k01_mul_proj0 : k01 * proj0 = 0 := by
  unfold k01 proj0
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem k01_mul_σx : k01 * σx = proj0 := by
  unfold k01 σx proj0
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem σi_mul (A : Matrix (Fin 2) (Fin 2) ℂ) : σi * A = A := by
  rw [σi_eq_one, Matrix.one_mul]

theorem mul_σi (A : Matrix (Fin 2) (Fin 2) ℂ) : A * σi = A := by
  rw [σi_eq_one, Matrix.mul_one]

theorem proj1_mul_σx : proj1 * σx = k10 := by
  unfold proj1 σx k10
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem k10_mul_proj0 : k10 * proj0 = k10 := by
  unfold k10 proj0
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem k10_mul_proj1 : k10 * proj1 = 0 := by
  unfold k10 proj1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem k01_mul_proj1 : k01 * proj1 = k01 := by
  unfold k01 proj1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem σz_mul_proj0 : σz * proj0 = proj0 := by
  unfold σz proj0
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem σz_mul_proj1 : σz * proj1 = -proj1 := by
  unfold σz proj1
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `H·X = Z·H`. The Hadamard conjugation fact, proved WITHOUT any `√2` arithmetic — every entry
    equality is linear. This is what makes `CZ = H·CX·H` cheap below. -/
theorem hMatrix_mul_σx : hMatrix * σx = σz * hMatrix := by
  unfold hMatrix σx σz
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem hMatrix_mul_σx_mul_hMatrix : hMatrix * σx * hMatrix = σz := by
  rw [hMatrix_mul_σx, Matrix.mul_assoc, hMatrix_mul_hMatrix, σi_eq_one, Matrix.mul_one]

/-! ### The four Hadamard matrix elements that the paper gadget needs

`hc` is `⟨0|H|0⟩ = ⟨1|H|0⟩ = ⟨0|H|1⟩ = -⟨1|H|1⟩ = √2/2`. Only ONE entry value is ever extracted,
and it is never squared, so none of this needs `Real.sq_sqrt`. -/

/-- `√2/2`, as a complex scalar. -/
noncomputable def hc : ℂ := (Real.sqrt 2 / 2 : ℂ)

theorem hMatrix_mul_proj0 : hMatrix * proj0 = hc • (proj0 + k10) := by
  unfold hMatrix proj0 k10 hc
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply]

theorem proj0_mul_hMatrix_mul_proj0 : proj0 * (hMatrix * proj0) = hc • proj0 := by
  unfold hMatrix proj0 hc
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]

theorem proj1_mul_hMatrix_mul_proj0 : proj1 * (hMatrix * proj0) = hc • k10 := by
  unfold hMatrix proj0 proj1 k10 hc
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]

theorem proj0_mul_hMatrix_mul_k10 : proj0 * (hMatrix * k10) = hc • proj0 := by
  unfold hMatrix proj0 k10 hc
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]

theorem proj1_mul_hMatrix_mul_k10 : proj1 * (hMatrix * k10) = -(hc • k10) := by
  unfold hMatrix proj1 k10 hc
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.neg_apply]

/-! ## §2. THE THREE-WIRE CELL — the only Layer-2 engine in this file

Every operator that appears below acts on at most three wires: the DATA wire `x`, the ANCILLA
wire `y` being freed, and the FRESH wire `z` the deferred outcome lands on. `cell A B C` is
`A` on `x`, `B` on `y`, `C` on `z`. `cell_mul` says these compose ENTRYWISE — which turns every
circuit identity below into 2x2 arithmetic, done once in §1.

This is the whole reason the file is short. It is stated at ABSTRACT `dim` and ABSTRACT pairwise
distinct wires: nothing here is a concrete instance. -/

section Cell

variable {dim x y z : Nat}

/-- `A` on wire `x`, `B` on wire `y`, `C` on wire `z`. -/
noncomputable def cell (dim x y z : Nat) (A B C : Matrix (Fin 2) (Fin 2) ℂ) : Square dim :=
  pad_u dim x A * pad_u dim y B * pad_u dim z C

/-- **THE COMPOSITION LAW.** Cells on the same three (distinct) wires multiply slotwise. -/
theorem cell_mul (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (A B C A' B' C' : Matrix (Fin 2) (Fin 2) ℂ) :
    cell dim x y z A B C * cell dim x y z A' B' C'
      = cell dim x y z (A * A') (B * B') (C * C') := by
  have c1 : pad_u dim z C * pad_u dim x A' = pad_u dim x A' * pad_u dim z C :=
    pad_u_disjoint_comm' dim z x C A' (Ne.symm hxz)
  have c2 : pad_u dim y B * pad_u dim x A' = pad_u dim x A' * pad_u dim y B :=
    pad_u_disjoint_comm' dim y x B A' (Ne.symm hxy)
  have c3 : pad_u dim z C * pad_u dim y B' = pad_u dim y B' * pad_u dim z C :=
    pad_u_disjoint_comm' dim z y C B' (Ne.symm hyz)
  simp only [cell, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (pad_u dim z C) (pad_u dim x A'), c1, Matrix.mul_assoc,
      ← Matrix.mul_assoc (pad_u dim z C) (pad_u dim y B'), c3, Matrix.mul_assoc,
      pad_u_mul_pad_u,
      ← Matrix.mul_assoc (pad_u dim y B) (pad_u dim x A'), c2, Matrix.mul_assoc,
      ← Matrix.mul_assoc (pad_u dim y B) (pad_u dim y B'), pad_u_mul_pad_u,
      ← Matrix.mul_assoc (pad_u dim x A) (pad_u dim x A'), pad_u_mul_pad_u]

theorem cell_zero_x (B C : Matrix (Fin 2) (Fin 2) ℂ) : cell dim x y z 0 B C = 0 := by
  simp only [cell, pad_u_zero, Matrix.zero_mul]

theorem cell_zero_y (A C : Matrix (Fin 2) (Fin 2) ℂ) : cell dim x y z A 0 C = 0 := by
  simp only [cell, pad_u_zero, Matrix.mul_zero, Matrix.zero_mul]

theorem cell_zero_z (A B : Matrix (Fin 2) (Fin 2) ℂ) : cell dim x y z A B 0 = 0 := by
  simp only [cell, pad_u_zero, Matrix.mul_zero]

theorem cell_add_x (A A' B C : Matrix (Fin 2) (Fin 2) ℂ) :
    cell dim x y z (A + A') B C = cell dim x y z A B C + cell dim x y z A' B C := by
  simp only [cell, pad_u_add, Matrix.add_mul]

theorem cell_add_z (A B C C' : Matrix (Fin 2) (Fin 2) ℂ) :
    cell dim x y z A B (C + C') = cell dim x y z A B C + cell dim x y z A B C' := by
  simp only [cell, pad_u_add, Matrix.mul_add]

theorem cell_neg_x (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    cell dim x y z (-A) B C = -cell dim x y z A B C := by
  simp only [cell, pad_u_neg, Matrix.neg_mul]

theorem cell_neg_y (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    cell dim x y z A (-B) C = -cell dim x y z A B C := by
  simp only [cell, pad_u_neg, Matrix.mul_neg, Matrix.neg_mul]

theorem cell_smul_x (c : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    cell dim x y z (c • A) B C = c • cell dim x y z A B C := by
  simp only [cell, pad_u_smul, Matrix.smul_mul]

theorem cell_smul_y (c : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    cell dim x y z A (c • B) C = c • cell dim x y z A B C := by
  simp only [cell, pad_u_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem cell_smul_z (c : ℂ) (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    cell dim x y z A B (c • C) = c • cell dim x y z A B C := by
  simp only [cell, pad_u_smul, Matrix.mul_smul]

/-- A single-wire operator, in cell form. -/
theorem pad_u_x_eq_cell (hy : y < dim) (hz : z < dim) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u dim x A = cell dim x y z A σi σi := by
  simp only [cell, pad_u_id hy, pad_u_id hz, Matrix.mul_one]

theorem pad_u_y_eq_cell (hx : x < dim) (hz : z < dim) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u dim y B = cell dim x y z σi B σi := by
  simp only [cell, pad_u_id hx, pad_u_id hz, Matrix.mul_one, Matrix.one_mul]

theorem pad_u_z_eq_cell (hx : x < dim) (hy : y < dim) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u dim z C = cell dim x y z σi σi C := by
  simp only [cell, pad_u_id hx, pad_u_id hy, Matrix.one_mul]

end Cell

/-! ## §3. LAYER 1 — the two gadgets, parametric in the register width

Nothing in this section is quantum. These are `Circ` terms and `Circ → Circ` equations. -/

section Layer1

variable (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)

/-- **COMPUTE INTO AN ANCILLA**, parametric in the width `n`: `a ^= d₀ ⊕ … ⊕ d_{n-1}`. The
    smallest parametric stand-in for "a lookup has written something data-dependent into the
    output register, and we now want the register back". -/
def computeInto (d a n : GExpr) : Circ :=
  .forRange "i" (.lit 0) n (.CX (.add d (.var "i")) a)

/-- **GADGET N — the naive uncompute.** Compute, then free the ancilla with `Circ.mz`: Z-basis
    measure-and-reset. This is the `measure`+`cif` pattern the exercise names. §8 proves it is
    WRONG: it measures the data. -/
def gadgetNaive (d a n : GExpr) : Circ := computeInto d a n ⨾ Circ.mz a

/-- The paper's fixup: one `Z` per data wire the ancilla depended on. For the parity ancilla
    `a = ⊕ᵢ dᵢ` the kickback phase is `(-1)^(m·⊕ᵢdᵢ) = ∏ᵢ (-1)^(m·dᵢ)`, so the correction is one
    `Z` per data wire — parametric in `n`, exactly like the computation it undoes. -/
def phaseFixup (d n : GExpr) : Circ :=
  .forRange "i" (.lit 0) n (Circ.Z (.add d (.var "i")))

/-- **GADGET P — GE2021's uncompute** (`Library/1905.09749/source/main.tex:595`): rotate the
    ancilla into the X basis, measure it away, and repair the phase kickback on the DATA register.
    The ancilla reset rides inside the same classically controlled block. §9 proves this one is
    exactly right. -/
def gadgetPaper (d a n : GExpr) : Circ :=
  computeInto d a n ⨾ (.H a ⨾ (.measure a a ⨾ .cif a (phaseFixup d n ⨾ .X a)))

/-! ### The elaboration rules — Layer 1, at abstract bodies and abstract widths -/

/-- **THE COMPUTE LOOP ELABORATES TO ITS UNROLLING**, parametric in `n`. Composition of
    `Elab.elab_forRange` with `Elab.elab_CX`; nothing is instantiated. -/
theorem elab_computeInto (d a n : GExpr) :
    elabAt genv aenv (f + 2) env (computeInto d a n)
      = unrollAsc (fun k =>
          Circ.CX (GExpr.lit ((GExpr.add d (GExpr.var "i")).eval (("i", 0 + k) :: env) aenv))
                  (GExpr.lit (a.eval (("i", 0 + k) :: env) aenv)))
          (n.eval env aenv - 0) :=
  by rw [computeInto, elab_forRange]; simp only [elab_CX]; rfl

/-- **ONE MORE DATA WIRE APPENDS ONE MORE `CX`** — the induction step every "for all widths"
    argument over `computeInto` needs, via `Elab.unrollAsc_succ`. -/
theorem elab_computeInto_peel (d a n n' : GExpr) (m : Nat)
    (hm : n.eval env aenv = m) (hm' : n'.eval env aenv = m + 1) :
    elabAt genv aenv (f + 2) env (computeInto d a n')
      = (elabAt genv aenv (f + 2) env (computeInto d a n)
         ⨾ Circ.CX (GExpr.lit ((GExpr.add d (GExpr.var "i")).eval (("i", 0 + m) :: env) aenv))
                   (GExpr.lit (a.eval (("i", 0 + m) :: env) aenv))) := by
  rw [elab_computeInto, elab_computeInto, hm, hm', Nat.sub_zero, Nat.sub_zero, unrollAsc_succ]

/-- **THE MEASURE-AND-RESET ELABORATES TO ITSELF, LITERALISED.** Both the measured wire and the
    classical slot become literals, and the `cif` node SURVIVES elaboration — Layer 1 does not,
    and must not, resolve a data-dependent branch. -/
theorem elab_mz (q : GExpr) :
    elabAt genv aenv (f + 3) env (Circ.mz q)
      = (Circ.measure (.lit (q.eval env aenv)) (.lit (q.eval env aenv))
         ⨾ Circ.cif (.lit (q.eval env aenv)) (Circ.X (.lit (q.eval env aenv)))) := by
  rw [Circ.mz, elab_seq, elab_measure, elab_cif, elab_X]

/-! ## §4. LAYER 1 — DEFERRAL IS A SYNTACTIC MOVE

The architectural claim, stated where it belongs: on the syntax. Deferring a measurement maps a
program OUT of the `measure`/`cif` fragment and INTO the reversible fragment. -/

/-- **THE DEFERRAL of `Circ.mz q`**: copy the would-be outcome coherently onto a FRESH wire `w`,
    then use that copy to perform the reset. `|x⟩|0⟩ ↦ |0⟩|x⟩` — a MOVE, and unitary (§6). -/
def deferMz (q w : GExpr) : Circ := .CX q w ⨾ .CX w q

/-- `CZ` written in the `H`/`CX` fragment — see the header note on why. -/
def czHCH (c t : GExpr) : Circ := .H t ⨾ (.CX c t ⨾ .H t)

/-- **THE DEFERRAL of gadget P's `measure`+`cif`.** The classical control becomes a QUANTUM
    control on the fresh wire, so each `Z` fixup becomes a `CZ`, and the ancilla reset becomes the
    second half of a move. -/
def deferPaperFixup (d w n : GExpr) : Circ :=
  .forRange "i" (.lit 0) n (czHCH w (.add d (.var "i")))

/-- **GADGET P, DEFERRED.** No `measure`, no `cif` — see `gadgetPaperDeferred_classicalFree`. -/
def gadgetPaperDeferred (d a w n : GExpr) : Circ :=
  computeInto d a n ⨾ (.H a ⨾ (.CX a w ⨾ (deferPaperFixup d w n ⨾ .CX w a)))

/-- The measured gadget USES the classical register. -/
theorem mz_not_classicalFree (q : GExpr) : (Circ.mz q).classicalFree = false := rfl

theorem gadgetNaive_not_classicalFree (d a n : GExpr) :
    (gadgetNaive d a n).classicalFree = false := rfl

theorem gadgetPaper_not_classicalFree (d a n : GExpr) :
    (gadgetPaper d a n).classicalFree = false := rfl

/-- **THE DEFERRED FORM LEAVES THE MEASUREMENT FRAGMENT.** No `measure`, no `cif`. -/
theorem deferMz_classicalFree (q w : GExpr) : (deferMz q w).classicalFree = true := rfl

/-- …and it is REVERSIBLE: `Circ.reverse` is a genuine inverse on it (`reverseOk` refuses
    `measure`, which is precisely why the measured form is not reversible). -/
theorem deferMz_reverseOk (q w : GExpr) : (deferMz q w).reverseOk = true := rfl

theorem mz_not_reverseOk (q : GExpr) : (Circ.mz q).reverseOk = false := rfl

/-- …and it has a basis-state meaning, so even the cheapest Layer-2 interpretation applies. -/
theorem deferMz_basisDefined (q w : GExpr) : (deferMz q w).basisDefined = true := rfl

/-- …and it lowers into the target IR. -/
theorem deferMz_comReady (q w : GExpr) : (deferMz q w).comReady = true := rfl

/-- **GADGET P DEFERRED IS CLASSICAL-REGISTER-FREE, AT EVERY WIDTH `n`.** The `forRange` over the
    fixup is not unrolled here: `classicalFree` recurses into the loop BODY, so this is a
    statement about all widths at once. -/
theorem gadgetPaperDeferred_classicalFree (d a w n : GExpr) :
    (gadgetPaperDeferred d a w n).classicalFree = true := rfl

theorem gadgetPaperDeferred_comReady (d a w n : GExpr) :
    (gadgetPaperDeferred d a w n).comReady = true := rfl

/-- **BUT NOT `basisDefined`** — the `H` puts it outside the reversible-classical fragment. The
    deferral buys unitarity, not classicality; §9 is genuinely a superposition statement. -/
theorem gadgetPaperDeferred_not_basisDefined (d a w n : GExpr) :
    (gadgetPaperDeferred d a w n).basisDefined = false := rfl

/-! ### Is the outcome ever used to CHANGE WHAT IS COMPUTED?

No — and the reason is structural, not a property of these two gadgets. `Circ.cif` has ONE body:
there is no `cif c thenB elseB`. The language's only two-way branch is `Circ.ite`, and that
branches on a `GPred` over PARAMETERS, which `Elab.elab_ite` resolves at elaboration time and
which therefore never reaches the circuit. So a measurement outcome can only ADD a correction; it
can never select between two different computations. That is what makes deferral available for
EVERY `measure`+`cif` in this language, not just for these gadgets. `cif_else_is_always_skip`
witnesses it on the lowering: the `else` slot of the emitted `Com.meas` is always `Com.cskip`. -/

theorem cif_else_is_always_skip (dim : Nat) (c : GExpr) (b : Circ) (off : Nat) :
    Circ.toBaseCom aenv dim (.cif c b) env off
      = (Circ.toBaseCom aenv dim b env off).map
          (fun b' => Com.meas (off + c.eval env aenv) b' Com.cskip) := by
  cases h : Circ.toBaseCom aenv dim b env off <;> simp [Circ.toBaseCom, h]

/-- **THE `mz` CORRECTION TOUCHES ONLY THE MEASURED WIRE** — it is a RESET, and nothing
    downstream can observe the outcome. -/
theorem mz_cif_body_touches_only_the_ancilla (q : GExpr) :
    (Circ.X q).wires env aenv = [q.eval env aenv] := rfl

/-- **THE PAPER CORRECTION TOUCHES THE DATA** — it is a genuine repair of the data register, not
    a reset. Still not an adaptive branch: the body is a fixed circuit. -/
theorem paper_cif_body_touches_the_data (d a : GExpr) :
    (Circ.Z d ⨾ Circ.X a).wires env aenv = [d.eval env aenv, a.eval env aenv] := rfl

/-- **DEFECT (reported, not repaired): `writeWires` IS PHASE-BLIND.** The paper correction writes
    a `Z` onto the data — the whole point of the gadget — and `writeWires` reports the ancilla
    only, because its `.Rz` case falls into the catch-all `_ => []`. Any connectivity check built
    on `writeWires` will therefore believe the fixup is dead code. -/
theorem writeWires_misses_the_phase_fixup (d a : GExpr) :
    (Circ.Z d ⨾ Circ.X a).writeWires env aenv = [a.eval env aenv] := rfl

/-- `Circ.mzRecord`, by contrast, writes a SECOND wire — that is what makes an outcome readable
    later, and it is the shape a genuinely adaptive program would need. -/
theorem mzRecord_writes_a_second_wire (q r : GExpr) :
    (Circ.mzRecord q r).writeWires env aenv
      = [q.eval env aenv, r.eval env aenv, q.eval env aenv] := rfl

/-! ## §5. THE BRIDGE — Layer 1 out, Layer 2 in

One `rfl` per gadget. After this point no `Circ` appears. -/

theorem toBaseCom_mz (dim : Nat) (q : GExpr) (off : Nat) :
    Circ.toBaseCom aenv dim (Circ.mz q) env off
      = some (Com.useq (Com.meas (off + q.eval env aenv) Com.cskip Com.cskip)
                (Com.meas (off + q.eval env aenv)
                  (Com.embedU (BaseUCom.X (off + q.eval env aenv))) Com.cskip)) := rfl

theorem toBaseCom_deferMz (dim : Nat) (q w : GExpr) (off : Nat) :
    Circ.toBaseCom aenv dim (deferMz q w) env off
      = some (Com.useq
                (Com.embedU (BaseUCom.CNOT (off + q.eval env aenv) (off + w.eval env aenv)))
                (Com.embedU (BaseUCom.CNOT (off + w.eval env aenv) (off + q.eval env aenv))))
    := rfl

theorem toBaseCom_czHCH (dim : Nat) (c t : GExpr) (off : Nat) :
    Circ.toBaseCom aenv dim (czHCH c t) env off
      = some (Com.useq (Com.embedU (BaseUCom.H (off + t.eval env aenv)))
                (Com.useq
                  (Com.embedU (BaseUCom.CNOT (off + c.eval env aenv) (off + t.eval env aenv)))
                  (Com.embedU (BaseUCom.H (off + t.eval env aenv))))) := rfl

end Layer1

/-! ## §6. LAYER 2 — the deferred `mz` is a MOVE, and the ancilla is clean

Wire convention for the whole of Layer 2: `x` is a DATA wire, `y` is the ANCILLA being freed,
`z` is the FRESH wire the deferred outcome lands on. All three are distinct and in range. Every
statement is at ABSTRACT `dim` and ABSTRACT wire indices. -/

section Layer2

variable {dim x y z : Nat}

theorem uc_eval_CNOT (c t : Nat) :
    uc_eval (BaseUCom.CNOT c t : BaseUCom dim) = pad_ctrl dim c t σx := rfl

theorem uc_eval_X (n : Nat) : uc_eval (BaseUCom.X n : BaseUCom dim) = pad_u dim n σx := by
  show pad_u dim n (rotation Real.pi 0 Real.pi) = pad_u dim n σx
  rw [rotation_X]

theorem uc_eval_H (n : Nat) : uc_eval (BaseUCom.H n : BaseUCom dim) = pad_u dim n hMatrix := by
  show pad_u dim n (rotation (Real.pi / 2) 0 Real.pi) = pad_u dim n hMatrix
  rw [rotation_H]

theorem proj_eq_pad_true (q : Nat) : BaseUCom.proj q dim true = pad_u dim q proj1 := rfl
theorem proj_eq_pad_false (q : Nat) : BaseUCom.proj q dim false = pad_u dim q proj0 := rfl

/-! ### The four gates of the gadget, in cell form -/

theorem cnot_xy_cell (hy : y < dim) (hz : z < dim) :
    pad_ctrl dim x y σx = cell dim x y z proj0 σi σi + cell dim x y z proj1 σx σi := by
  simp only [pad_ctrl, cell, pad_u_id hy, pad_u_id hz, Matrix.mul_one]

theorem cnot_yz_cell (hx : x < dim) (hz : z < dim) :
    pad_ctrl dim y z σx = cell dim x y z σi proj0 σi + cell dim x y z σi proj1 σx := by
  simp only [pad_ctrl, cell, pad_u_id hx, pad_u_id hz, Matrix.mul_one, Matrix.one_mul]

theorem cnot_zy_cell (hx : x < dim) (hy : y < dim) (hyz : y ≠ z) :
    pad_ctrl dim z y σx = cell dim x y z σi σi proj0 + cell dim x y z σi σx proj1 := by
  simp only [pad_ctrl, cell, pad_u_id hx, pad_u_id hy, Matrix.one_mul]
  rw [pad_u_disjoint_comm' dim z y proj1 σx (Ne.symm hyz)]

theorem cz_zx_cell (hx : x < dim) (hy : y < dim) (hxz : x ≠ z) :
    pad_ctrl dim z x σz = cell dim x y z σi σi proj0 + cell dim x y z σz σi proj1 := by
  simp only [pad_ctrl, cell, pad_u_id hx, pad_u_id hy, Matrix.one_mul, Matrix.mul_one]
  rw [pad_u_disjoint_comm' dim z x proj1 σz (Ne.symm hxz)]

theorem had_y_cell (hx : x < dim) (hz : z < dim) :
    pad_u dim y hMatrix = cell dim x y z σi hMatrix σi := pad_u_y_eq_cell hx hz hMatrix

/-- **THE MOVE THEOREM.** Deferring `Circ.mz y` onto the fresh wire `z` gives a UNITARY whose
    action on any state with `z` clean is: wire `y` is emptied to |0⟩ and its value is transported
    to `z`. `|v⟩_y|0⟩_z ↦ |0⟩_y|v⟩_z`. Read the two summands: the `proj0`/`proj0` term is the
    `v = 0` branch, and the `k01 = |0⟩⟨1|` / `k10 = |1⟩⟨0|` term is the `v = 1` branch — the
    measurement outcome, still coherent, now sitting on `z`.

    THIS IS ALSO THE REFUTATION OF CLAIM (b) FOR THE NAIVE GADGET, in one line: the value is not
    destroyed, it is COPIED. Whatever `y` was correlated with, `z` is now correlated with. -/
theorem move_theorem_cell (hx : x < dim) (hz : z < dim) (hy : y < dim)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pad_ctrl dim z y σx * pad_ctrl dim y z σx * cell dim x y z σi σi proj0
      = cell dim x y z σi proj0 proj0 + cell dim x y z σi k01 k10 := by
  rw [cnot_yz_cell hx hz, cnot_zy_cell hx hy hyz]
  simp only [Matrix.add_mul, Matrix.mul_add, cell_mul hxy hxz hyz, σi_mul, mul_σi,
    proj0_mul_proj0, proj1_mul_proj0, proj0_mul_proj1, proj1_mul_proj1,
    σx_mul_proj0, σx_mul_proj1, proj0_mul_σx, proj1_mul_σx, k01_mul_proj0, k10_mul_proj0,
    proj0_mul_k10, proj1_mul_k10, cell_zero_y, cell_zero_z, add_zero, zero_add]

theorem move_theorem (hx : x < dim) (hy : y < dim) (hz : z < dim)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    uc_eval (UCom.seq (BaseUCom.CNOT y z) (BaseUCom.CNOT z y) : BaseUCom dim)
        * pad_u dim z proj0
      = pad_u dim y proj0 * pad_u dim z proj0 + pad_u dim y k01 * pad_u dim z k10 := by
  have h := move_theorem_cell hx hz hy hxy hxz hyz
  simp only [cell, pad_u_id hx, pad_u_id hy, pad_u_id hz, Matrix.one_mul, Matrix.mul_one] at h
  exact h

/-- **CLAIM (a), DEFERRED FORM — CLEANLINESS, UNCONDITIONAL.** Whatever the input state (it may be
    arbitrarily entangled with the data), the deferred `mz` leaves wire `y` with ZERO amplitude on
    |1⟩. There is NO side condition beyond "the fresh wire started clean". -/
theorem defer_clean (hx : x < dim) (hy : y < dim) (hz : z < dim)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    BaseUCom.proj y dim true
        * (uc_eval (UCom.seq (BaseUCom.CNOT y z) (BaseUCom.CNOT z y) : BaseUCom dim)
            * pad_u dim z proj0)
      = 0 := by
  rw [move_theorem hx hy hz hxy hxz hyz, proj_eq_pad_true, Matrix.mul_add]
  simp only [← Matrix.mul_assoc, pad_u_mul_pad_u, proj1_mul_proj0, proj1_mul_k01, pad_u_zero,
    Matrix.zero_mul, add_zero]

/-- The state-level reading of `defer_clean`: for EVERY input `ψ` whose fresh wire is clean, the
    output has no |1⟩ component on the ancilla. -/
theorem defer_clean_state (hx : x < dim) (hy : y < dim) (hz : z < dim)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (ψ : StateVec dim)
    (hfresh : pad_u dim z proj0 * ψ = ψ) :
    BaseUCom.proj y dim true
        * (uc_eval (UCom.seq (BaseUCom.CNOT y z) (BaseUCom.CNOT z y) : BaseUCom dim) * ψ) = 0 := by
  have h1 : BaseUCom.proj y dim true
        * (uc_eval (UCom.seq (BaseUCom.CNOT y z) (BaseUCom.CNOT z y) : BaseUCom dim) * ψ)
      = (BaseUCom.proj y dim true
          * (uc_eval (UCom.seq (BaseUCom.CNOT y z) (BaseUCom.CNOT z y) : BaseUCom dim)
              * pad_u dim z proj0)) * ψ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hfresh]
  rw [h1, defer_clean hx hy hz hxy hxz hyz, Matrix.zero_mul]

/-! ### The deferred program really is deterministic

`nd_eval` is the repo's non-deterministic semantics: a program with measurements has SEVERAL
reachable outputs. The deferred program has exactly one. That is what "it became unitary" means
operationally. -/

theorem nd_eval_deferMz (ψ : StateVec dim) :
    nd_eval (Com.useq (Com.embedU (BaseUCom.CNOT y z)) (Com.embedU (BaseUCom.CNOT z y))) ψ
      (uc_eval (UCom.seq (BaseUCom.CNOT y z) (BaseUCom.CNOT z y) : BaseUCom dim) * ψ) := by
  have h : uc_eval (UCom.seq (BaseUCom.CNOT y z) (BaseUCom.CNOT z y) : BaseUCom dim) * ψ
      = uc_eval (BaseUCom.CNOT z y : BaseUCom dim)
          * (uc_eval (BaseUCom.CNOT y z : BaseUCom dim) * ψ) := by
    show (uc_eval (BaseUCom.CNOT z y : BaseUCom dim) * uc_eval (BaseUCom.CNOT y z : BaseUCom dim))
        * ψ = _
    rw [Matrix.mul_assoc]
  rw [h]
  exact nd_eval.useq (nd_eval.embedU _ _) (nd_eval.embedU _ _)

/-- **THE DEFERRED PROGRAM HAS EXACTLY ONE REACHABLE OUTPUT** — no branching survives. -/
theorem nd_eval_deferMz_unique (ψ ψ'' : StateVec dim)
    (h : nd_eval (Com.useq (Com.embedU (BaseUCom.CNOT y z)) (Com.embedU (BaseUCom.CNOT z y)))
          ψ ψ'') :
    ψ'' = uc_eval (UCom.seq (BaseUCom.CNOT y z) (BaseUCom.CNOT z y) : BaseUCom dim) * ψ := by
  cases h with
  | useq h1 h2 =>
      cases h1 with
      | embedU _ _ =>
          cases h2 with
          | embedU _ _ =>
              show _ = (uc_eval (BaseUCom.CNOT z y : BaseUCom dim)
                        * uc_eval (BaseUCom.CNOT y z : BaseUCom dim)) * ψ
              rw [Matrix.mul_assoc]

/-! ## §7. CLAIM (a) ON THE ACTUAL `measure`+`cif` CIRCUIT — no deferral, no density

This is the version that matters, because it is about the circuit the gadget actually IS. The
semantics used is the repo's own `nd_eval` (`Core/NDSem.lean`): a relation "from `ψ`, this program
CAN produce `ψ''`", which branches at every measurement. The theorem quantifies over EVERY branch
and EVERY input state — including states in which the ancilla is arbitrarily entangled with the
data — and says the ancilla comes out with zero amplitude on |1⟩.

CLEANLINESS THEREFORE HOLDS UNCONDITIONALLY. It needs no side condition, no product-state
assumption, and no density matrix. -/

/-- The lowering of `Circ.mz q` at offset 0 (see `toBaseCom_mz`). -/
noncomputable def mzCom (dim q : Nat) : BaseCom dim :=
  Com.useq (Com.meas q Com.cskip Com.cskip)
    (Com.meas q (Com.embedU (BaseUCom.X q)) Com.cskip)

private theorem pad_chain (q : Nat) (A B : Matrix (Fin 2) (Fin 2) ℂ) (ψ : StateVec dim) :
    pad_u dim q A * (pad_u dim q B * ψ) = pad_u dim q (A * B) * ψ := by
  rw [← Matrix.mul_assoc, pad_u_mul_pad_u]

/-- **CLAIM (a) — THE ANCILLA IS CLEAN, ON EVERY BRANCH, FOR EVERY INPUT.**
    `Circ.mz q` is `measure q q ⨾ cif q (X q)`; the two `Com.meas` nodes give four derivations,
    and all four land in the |0⟩ eigenspace of wire `q`. Nothing is assumed about `ψ`. -/
theorem mz_clean_nd (q : Nat) (ψ ψ'' : StateVec dim) (h : nd_eval (mzCom dim q) ψ ψ'') :
    BaseUCom.proj q dim true * ψ'' = 0 := by
  cases h with
  | useq h1 h2 =>
      cases h1 with
      | meas_t hi1 =>
          cases hi1
          cases h2 with
          | meas_t hi2 =>
              cases hi2
              simp only [proj_eq_pad_true, proj_eq_pad_false, uc_eval_X, pad_chain,
                proj0_mul_proj0, proj0_mul_proj1, proj1_mul_proj0, proj1_mul_proj1,
                σx_mul_proj0, σx_mul_proj1, proj1_mul_k01, proj1_mul_k10,
                pad_u_zero, Matrix.zero_mul, Matrix.mul_zero]
          | meas_f hi2 =>
              cases hi2
              simp only [proj_eq_pad_true, proj_eq_pad_false, uc_eval_X, pad_chain,
                proj0_mul_proj0, proj0_mul_proj1, proj1_mul_proj0, proj1_mul_proj1,
                σx_mul_proj0, σx_mul_proj1, proj1_mul_k01, proj1_mul_k10,
                pad_u_zero, Matrix.zero_mul, Matrix.mul_zero]
      | meas_f hi1 =>
          cases hi1
          cases h2 with
          | meas_t hi2 =>
              cases hi2
              simp only [proj_eq_pad_true, proj_eq_pad_false, uc_eval_X, pad_chain,
                proj0_mul_proj0, proj0_mul_proj1, proj1_mul_proj0, proj1_mul_proj1,
                σx_mul_proj0, σx_mul_proj1, proj1_mul_k01, proj1_mul_k10,
                pad_u_zero, Matrix.zero_mul, Matrix.mul_zero]
          | meas_f hi2 =>
              cases hi2
              simp only [proj_eq_pad_true, proj_eq_pad_false, uc_eval_X, pad_chain,
                proj0_mul_proj0, proj0_mul_proj1, proj1_mul_proj0, proj1_mul_proj1,
                σx_mul_proj0, σx_mul_proj1, proj1_mul_k01, proj1_mul_k10,
                pad_u_zero, Matrix.zero_mul, Matrix.mul_zero]

/-! ## §8. CLAIM (b) IS FALSE FOR THE NAIVE GADGET — it MEASURES THE DATA

Two wires suffice here, so we use the two-wire cell. `x` is the data wire, `y` the ancilla. -/

noncomputable def cell2 (dim x y : Nat) (A B : Matrix (Fin 2) (Fin 2) ℂ) : Square dim :=
  pad_u dim x A * pad_u dim y B

theorem cell2_mul (hxy : x ≠ y) (A B A' B' : Matrix (Fin 2) (Fin 2) ℂ) :
    cell2 dim x y A B * cell2 dim x y A' B' = cell2 dim x y (A * A') (B * B') := by
  have c : pad_u dim y B * pad_u dim x A' = pad_u dim x A' * pad_u dim y B :=
    pad_u_disjoint_comm' dim y x B A' (Ne.symm hxy)
  simp only [cell2, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (pad_u dim y B) (pad_u dim x A'), c, Matrix.mul_assoc,
      pad_u_mul_pad_u, ← Matrix.mul_assoc (pad_u dim x A) (pad_u dim x A'), pad_u_mul_pad_u]

theorem cell2_zero_x (B : Matrix (Fin 2) (Fin 2) ℂ) : cell2 dim x y 0 B = 0 := by
  simp only [cell2, pad_u_zero, Matrix.zero_mul]

theorem cell2_zero_y (A : Matrix (Fin 2) (Fin 2) ℂ) : cell2 dim x y A 0 = 0 := by
  simp only [cell2, pad_u_zero, Matrix.mul_zero]

theorem cnot_xy_cell2 (hy : y < dim) :
    pad_ctrl dim x y σx = cell2 dim x y proj0 σi + cell2 dim x y proj1 σx := by
  simp only [pad_ctrl, cell2, pad_u_id hy, Matrix.mul_one]

theorem proj_y_false_cell2 (hx : x < dim) :
    BaseUCom.proj y dim false = cell2 dim x y σi proj0 := by
  rw [proj_eq_pad_false]; simp only [cell2, pad_u_id hx, Matrix.one_mul]

theorem proj_y_true_cell2 (hx : x < dim) :
    BaseUCom.proj y dim true = cell2 dim x y σi proj1 := by
  rw [proj_eq_pad_true]; simp only [cell2, pad_u_id hx, Matrix.one_mul]

theorem padX_y_cell2 (hx : x < dim) : pad_u dim y σx = cell2 dim x y σi σx := by
  simp only [cell2, pad_u_id hx, Matrix.one_mul]

/-- **THE OUTCOME-0 BRANCH OPERATOR IS A PROJECTION OF THE DATA.** -/
theorem naive_branch0_op (hx : x < dim) (hy : y < dim) (hxy : x ≠ y) :
    BaseUCom.proj y dim false * BaseUCom.proj y dim false
        * uc_eval (BaseUCom.CNOT x y : BaseUCom dim) * BaseUCom.proj y dim false
      = pad_u dim x proj0 * BaseUCom.proj y dim false := by
  rw [uc_eval_CNOT, cnot_xy_cell2 hy, proj_y_false_cell2 (y := y) hx]
  simp only [Matrix.mul_add, Matrix.add_mul, cell2_mul hxy, σi_mul, mul_σi,
    proj0_mul_proj0, proj0_mul_proj1, proj1_mul_proj0, proj1_mul_proj1,
    σx_mul_proj0, σx_mul_proj1, σx_mul_k10, proj0_mul_σx, proj1_mul_σx,
    proj0_mul_k10, proj1_mul_k10, proj0_mul_k01, proj1_mul_k01,
    k01_mul_proj0, k01_mul_proj1, k01_mul_σx, k10_mul_proj0, k10_mul_proj1,
    cell2_zero_x, cell2_zero_y, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  simp only [cell2, pad_u_id hx, Matrix.one_mul]

/-- **THE OUTCOME-1 BRANCH OPERATOR IS THE COMPLEMENTARY PROJECTION OF THE DATA.** -/
theorem naive_branch1_op (hx : x < dim) (hy : y < dim) (hxy : x ≠ y) :
    uc_eval (BaseUCom.X y : BaseUCom dim) * BaseUCom.proj y dim true
        * BaseUCom.proj y dim true
        * uc_eval (BaseUCom.CNOT x y : BaseUCom dim) * BaseUCom.proj y dim false
      = pad_u dim x proj1 * BaseUCom.proj y dim false := by
  rw [uc_eval_CNOT, uc_eval_X, cnot_xy_cell2 hy, proj_y_false_cell2 (y := y) hx,
    proj_y_true_cell2 (y := y) hx, padX_y_cell2 hx]
  simp only [Matrix.mul_add, Matrix.add_mul, cell2_mul hxy, σi_mul, mul_σi,
    proj0_mul_proj0, proj0_mul_proj1, proj1_mul_proj0, proj1_mul_proj1,
    σx_mul_proj0, σx_mul_proj1, σx_mul_k10, proj0_mul_σx, proj1_mul_σx,
    proj0_mul_k10, proj1_mul_k10, proj0_mul_k01, proj1_mul_k01,
    k01_mul_proj0, k01_mul_proj1, k01_mul_σx, k10_mul_proj0, k10_mul_proj1,
    cell2_zero_x, cell2_zero_y, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  simp only [cell2, pad_u_id hx, Matrix.one_mul]

/-- The two mixed branches contribute nothing. -/
theorem naive_branch_tf_op (hx : x < dim) (hy : y < dim) (hxy : x ≠ y) :
    BaseUCom.proj y dim false * BaseUCom.proj y dim true
        * uc_eval (BaseUCom.CNOT x y : BaseUCom dim) * BaseUCom.proj y dim false = 0 := by
  rw [uc_eval_CNOT, cnot_xy_cell2 hy, proj_y_false_cell2 (y := y) hx,
    proj_y_true_cell2 (y := y) hx]
  simp only [Matrix.mul_add, Matrix.add_mul, cell2_mul hxy, σi_mul, mul_σi,
    proj0_mul_proj0, proj0_mul_proj1, proj1_mul_proj0, proj1_mul_proj1,
    σx_mul_proj0, σx_mul_proj1, σx_mul_k10, proj0_mul_σx, proj1_mul_σx,
    proj0_mul_k10, proj1_mul_k10, proj0_mul_k01, proj1_mul_k01,
    k01_mul_proj0, k01_mul_proj1, k01_mul_σx, k10_mul_proj0, k10_mul_proj1,
    cell2_zero_x, cell2_zero_y, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem naive_branch_ft_op (hx : x < dim) (hy : y < dim) (hxy : x ≠ y) :
    uc_eval (BaseUCom.X y : BaseUCom dim) * BaseUCom.proj y dim true
        * BaseUCom.proj y dim false
        * uc_eval (BaseUCom.CNOT x y : BaseUCom dim) * BaseUCom.proj y dim false = 0 := by
  rw [uc_eval_CNOT, uc_eval_X, cnot_xy_cell2 hy, proj_y_false_cell2 (y := y) hx,
    proj_y_true_cell2 (y := y) hx, padX_y_cell2 hx]
  simp only [Matrix.mul_add, Matrix.add_mul, cell2_mul hxy, σi_mul, mul_σi,
    proj0_mul_proj0, proj0_mul_proj1, proj1_mul_proj0, proj1_mul_proj1,
    σx_mul_proj0, σx_mul_proj1, σx_mul_k10, proj0_mul_σx, proj1_mul_σx,
    proj0_mul_k10, proj1_mul_k10, proj0_mul_k01, proj1_mul_k01,
    k01_mul_proj0, k01_mul_proj1, k01_mul_σx, k10_mul_proj0, k10_mul_proj1,
    cell2_zero_x, cell2_zero_y, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- The lowering of `gadgetNaive` at one data wire. -/
noncomputable def naiveCom (dim x y : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT x y)) (mzCom dim y)

/-- **THE OUTCOME-0 BRANCH IS REACHABLE, AND ITS OUTPUT IS THE DATA PROJECTED ONTO |0⟩.**
    Without this and its sibling, the "every branch" theorem below could be vacuously true. -/
theorem naive_reaches_data_proj0 (hx : x < dim) (hy : y < dim) (hxy : x ≠ y)
    (ψ : StateVec dim) (hclean : BaseUCom.proj y dim false * ψ = ψ) :
    nd_eval (naiveCom dim x y) ψ (pad_u dim x proj0 * ψ) := by
  have key : BaseUCom.proj y dim false * (BaseUCom.proj y dim false
      * (uc_eval (BaseUCom.CNOT x y : BaseUCom dim) * ψ)) = pad_u dim x proj0 * ψ := by
    conv_lhs => rw [← hclean]
    simp only [← Matrix.mul_assoc]
    rw [naive_branch0_op hx hy hxy, Matrix.mul_assoc, hclean]
  rw [← key]
  exact nd_eval.useq (nd_eval.embedU _ _)
    (nd_eval.useq (nd_eval.meas_f nd_eval.cskip) (nd_eval.meas_f nd_eval.cskip))

/-- **THE OUTCOME-1 BRANCH IS REACHABLE, AND ITS OUTPUT IS THE DATA PROJECTED ONTO |1⟩.** -/
theorem naive_reaches_data_proj1 (hx : x < dim) (hy : y < dim) (hxy : x ≠ y)
    (ψ : StateVec dim) (hclean : BaseUCom.proj y dim false * ψ = ψ) :
    nd_eval (naiveCom dim x y) ψ (pad_u dim x proj1 * ψ) := by
  have key : uc_eval (BaseUCom.X y : BaseUCom dim) * (BaseUCom.proj y dim true
      * (BaseUCom.proj y dim true
          * (uc_eval (BaseUCom.CNOT x y : BaseUCom dim) * ψ))) = pad_u dim x proj1 * ψ := by
    conv_lhs => rw [← hclean]
    simp only [← Matrix.mul_assoc]
    rw [naive_branch1_op hx hy hxy, Matrix.mul_assoc, hclean]
  rw [← key]
  exact nd_eval.useq (nd_eval.embedU _ _)
    (nd_eval.useq (nd_eval.meas_t nd_eval.cskip) (nd_eval.meas_t (nd_eval.embedU _ _)))

/-- **CLAIM (b) IS FALSE — AND THIS IS EXACTLY HOW.** Every reachable output of the naive gadget
    is `|0⟩⟨0|_x ψ`, `|1⟩⟨1|_x ψ`, or zero: the "uncomputation" has performed a computational-basis
    MEASUREMENT OF THE DATA WIRE. On `ψ = |+⟩_x|0⟩_y` the two live branches are `|0⟩_x|0⟩_y` and
    `|1⟩_x|0⟩_y`, so the data's X-basis coherence is gone. No pure state describes the data
    afterwards; that — and only that — is what would force a density rail. -/
theorem naive_every_branch_projects_the_data (hx : x < dim) (hy : y < dim) (hxy : x ≠ y)
    (ψ ψ'' : StateVec dim) (hclean : BaseUCom.proj y dim false * ψ = ψ)
    (h : nd_eval (naiveCom dim x y) ψ ψ'') :
    ψ'' = pad_u dim x proj0 * ψ ∨ ψ'' = pad_u dim x proj1 * ψ ∨ ψ'' = 0 := by
  cases h with
  | useq hC hM =>
      cases hC with
      | embedU _ _ =>
          cases hM with
          | useq h1 h2 =>
              cases h1 with
              | meas_t hi1 =>
                  cases hi1
                  cases h2 with
                  | meas_t hi2 =>
                      cases hi2
                      refine Or.inr (Or.inl ?_)
                      conv_lhs => rw [← hclean]
                      simp only [← Matrix.mul_assoc]
                      rw [naive_branch1_op hx hy hxy, Matrix.mul_assoc, hclean]
                  | meas_f hi2 =>
                      cases hi2
                      refine Or.inr (Or.inr ?_)
                      conv_lhs => rw [← hclean]
                      simp only [← Matrix.mul_assoc]
                      rw [naive_branch_tf_op hx hy hxy, Matrix.zero_mul]
              | meas_f hi1 =>
                  cases hi1
                  cases h2 with
                  | meas_t hi2 =>
                      cases hi2
                      refine Or.inr (Or.inr ?_)
                      conv_lhs => rw [← hclean]
                      simp only [← Matrix.mul_assoc]
                      rw [naive_branch_ft_op hx hy hxy, Matrix.zero_mul]
                  | meas_f hi2 =>
                      cases hi2
                      refine Or.inl ?_
                      conv_lhs => rw [← hclean]
                      simp only [← Matrix.mul_assoc]
                      rw [naive_branch0_op hx hy hxy, Matrix.mul_assoc, hclean]

/-! ## §9. THE PAPER GADGET: CLAIM (b) HOLDS, AND IT HOLDS AT THE PURE-STATE LEVEL

GE2021's uncomputation, deferred, at ONE data wire and abstract `dim`/wires. The five gates, in
application order (rightmost first): compute `CX x y`; rotate the ancilla into the X basis `H y`;
copy the would-be outcome onto the fresh wire `CX y z`; apply the phase fixup to the DATA,
controlled by the fresh wire `CZ z x`; reset the ancilla `CX z y`.

`cz_eq_pad_ctrl` below justifies writing that `CZ` as `H x ⨾ CX z x ⨾ H x` at Layer 1. -/

/-- `CZ = H·CX·H`, at abstract `dim` and abstract wires. Proved from `H·X = Z·H` and `H² = I`,
    so it needs no `√2` arithmetic. -/
theorem hMatrix_conj_σx : hMatrix * (σx * hMatrix) = σz := by
  rw [← Matrix.mul_assoc, hMatrix_mul_σx_mul_hMatrix]

theorem cz_eq_pad_ctrl (c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t) :
    uc_eval (UCom.seq (UCom.seq (BaseUCom.H t) (BaseUCom.CNOT c t)) (BaseUCom.H t) : BaseUCom dim)
      = pad_ctrl dim c t σz := by
  show uc_eval (BaseUCom.H t : BaseUCom dim)
      * (uc_eval (BaseUCom.CNOT c t : BaseUCom dim) * uc_eval (BaseUCom.H t : BaseUCom dim))
      = pad_ctrl dim c t σz
  rw [uc_eval_H, uc_eval_CNOT,
    show pad_u dim t hMatrix = cell2 dim c t σi hMatrix from by
      simp only [cell2, pad_u_id hc, Matrix.one_mul],
    cnot_xy_cell2 (x := c) (y := t) ht,
    show pad_ctrl dim c t σz = cell2 dim c t proj0 σi + cell2 dim c t proj1 σz from by
      simp only [pad_ctrl, cell2, pad_u_id ht, Matrix.mul_one]]
  simp only [Matrix.mul_add, Matrix.add_mul, cell2_mul hct, σi_mul, mul_σi,
    proj0_mul_proj0, proj1_mul_proj1, hMatrix_mul_hMatrix, hMatrix_conj_σx]

/-- **THE PAYOFF.** On any input with the ancilla `y` and the fresh wire `z` clean, GE2021's
    measurement-based uncomputation acts as

        (nothing at all on the data) ⊗ |0⟩⟨0| on `y` ⊗ H|0⟩⟨0| on `z`

    — a PRODUCT, with NO operator on the data wire `x` anywhere in it. Read off both claims:

      (a) the ancilla `y` is returned to |0⟩;
      (b) the data register is EXACTLY unaffected — the `σi` in the `x` slot is the whole claim,
          and it holds for arbitrary inputs, including inputs where `x` is in superposition or
          entangled with wires outside the gadget.

    And crucially the deferred outcome wire `z` ends in the FIXED state H|0⟩ = |+⟩, independent of
    the data. THAT is why no density matrix is needed: the deferred measurement record factors
    out, so "the data register alone" is a pure state and no partial trace is taken. Compare
    `move_theorem`, where the corresponding wire ends CORRELATED with the data — that gadget's
    claim (b) is false, and it is false for exactly this reason. -/
theorem paper_uncompute_factors (hx : x < dim) (hy : y < dim) (hz : z < dim)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pad_ctrl dim z y σx * (pad_ctrl dim z x σz * (pad_ctrl dim y z σx
        * (pad_u dim y hMatrix * (pad_ctrl dim x y σx * cell dim x y z σi proj0 proj0))))
      = cell dim x y z σi proj0 (hMatrix * proj0) := by
  rw [cnot_zy_cell (x := x) (y := y) (z := z) hx hy hyz,
    cz_zx_cell (x := x) (y := y) (z := z) hx hy hxz,
    cnot_yz_cell (x := x) (y := y) (z := z) hx hz,
    had_y_cell (x := x) (y := y) (z := z) hx hz,
    cnot_xy_cell (x := x) (y := y) (z := z) hy hz]
  simp only [Matrix.add_mul, Matrix.mul_add, cell_mul hxy hxz hyz, σi_mul, mul_σi,
    Matrix.mul_smul, Matrix.smul_mul, cell_smul_x, cell_smul_y, cell_smul_z,
    cell_neg_x, cell_neg_y, Matrix.mul_neg, Matrix.neg_mul,
    proj0_mul_proj0, proj0_mul_proj1, proj1_mul_proj0, proj1_mul_proj1,
    σx_mul_proj0, σx_mul_proj1, σx_mul_k10, σz_mul_proj0, σz_mul_proj1,
    proj0_mul_hMatrix_mul_proj0, proj1_mul_hMatrix_mul_proj0,
    proj0_mul_hMatrix_mul_k10, proj1_mul_hMatrix_mul_k10,
    proj0_mul_k10, proj1_mul_k10, k10_mul_proj0, k10_mul_proj1,
    cell_zero_x, cell_zero_y, cell_zero_z, add_zero, zero_add, smul_neg, neg_neg]
  rw [hMatrix_mul_proj0, cell_smul_z, cell_add_z,
    show (σi : Matrix (Fin 2) (Fin 2) ℂ) = proj0 + proj1 from proj0_add_proj1_eq_id.symm,
    cell_add_x, cell_add_x]
  simp only [smul_add]
  abel

/-- The same statement with the cell unpacked: identity on the data (no `x` factor at all),
    `|0⟩⟨0|` on the ancilla, `H|0⟩⟨0|` on the deferred outcome wire. -/
theorem paper_uncompute_factors_unpacked (hx : x < dim) (hy : y < dim) (hz : z < dim)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pad_ctrl dim z y σx * (pad_ctrl dim z x σz * (pad_ctrl dim y z σx
        * (pad_u dim y hMatrix * (pad_ctrl dim x y σx * cell dim x y z σi proj0 proj0))))
      = pad_u dim y proj0 * (pad_u dim z hMatrix * pad_u dim z proj0) := by
  rw [paper_uncompute_factors hx hy hz hxy hxz hyz, cell, pad_u_mul_pad_u]
  simp only [pad_u_id hx, Matrix.one_mul]

/-- **CLAIM (a) FOR THE PAPER GADGET.** The ancilla comes back to |0⟩. -/
theorem paper_clean (hx : x < dim) (hy : y < dim) (hz : z < dim)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    BaseUCom.proj y dim true
        * (pad_ctrl dim z y σx * (pad_ctrl dim z x σz * (pad_ctrl dim y z σx
            * (pad_u dim y hMatrix * (pad_ctrl dim x y σx * cell dim x y z σi proj0 proj0)))))
      = 0 := by
  rw [paper_uncompute_factors hx hy hz hxy hxz hyz, proj_eq_pad_true,
    pad_u_y_eq_cell (x := x) (z := z) hx hz proj1, cell_mul hxy hxz hyz]
  simp only [σi_mul, proj1_mul_proj0, cell_zero_y]

/-- **CLAIM (b) FOR THE PAPER GADGET, IN ITS STRONGEST FORM.** The output operator COMMUTES with
    every single-qubit operator on the data wire. Since it is also a product with the data slot
    empty, the data register's state is unchanged — exactly, not up to a phase, and with no
    partial trace anywhere. -/
theorem paper_data_untouched (hx : x < dim) (hy : y < dim) (hz : z < dim)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u dim x M
        * (pad_ctrl dim z y σx * (pad_ctrl dim z x σz * (pad_ctrl dim y z σx
            * (pad_u dim y hMatrix * (pad_ctrl dim x y σx * cell dim x y z σi proj0 proj0)))))
      = (pad_ctrl dim z y σx * (pad_ctrl dim z x σz * (pad_ctrl dim y z σx
            * (pad_u dim y hMatrix * (pad_ctrl dim x y σx * cell dim x y z σi proj0 proj0)))))
        * pad_u dim x M := by
  rw [paper_uncompute_factors_unpacked hx hy hz hxy hxz hyz, pad_u_mul_pad_u,
    ← Matrix.mul_assoc (pad_u dim x M) (pad_u dim y proj0),
    pad_u_disjoint_comm' dim x y M proj0 hxy,
    Matrix.mul_assoc (pad_u dim y proj0) (pad_u dim x M),
    pad_u_disjoint_comm' dim x z M (hMatrix * proj0) hxz,
    ← Matrix.mul_assoc (pad_u dim y proj0)]

/-- `CZ = H·CX·H`, padded, in the grouping the state calculation meets it. -/
theorem cz_HCH_pad (c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t) :
    pad_u dim t hMatrix * (pad_ctrl dim c t σx * pad_u dim t hMatrix) = pad_ctrl dim c t σz := by
  have h := cz_eq_pad_ctrl c t hc ht hct
  rw [show uc_eval (UCom.seq (UCom.seq (BaseUCom.H t) (BaseUCom.CNOT c t))
        (BaseUCom.H t) : BaseUCom dim)
      = uc_eval (BaseUCom.H t : BaseUCom dim)
        * (uc_eval (BaseUCom.CNOT c t : BaseUCom dim)
          * uc_eval (BaseUCom.H t : BaseUCom dim)) from rfl, uc_eval_H, uc_eval_CNOT] at h
  exact h

/-- …applied to a trailing operator. -/
theorem cz_HCH_app (c t : Nat) (hc : c < dim) (ht : t < dim) (hct : c ≠ t)
    (R : StateVec dim) :
    pad_u dim t hMatrix * (pad_ctrl dim c t σx * (pad_u dim t hMatrix * R))
      = pad_ctrl dim c t σz * R := by
  rw [← Matrix.mul_assoc (pad_ctrl dim c t σx) (pad_u dim t hMatrix) R,
    ← Matrix.mul_assoc (pad_u dim t hMatrix) (pad_ctrl dim c t σx * pad_u dim t hMatrix) R,
    cz_HCH_pad c t hc ht hct]

/-- The payoff, left-associated, for use inside a state calculation. -/
theorem paper_uncompute_factors_left (hx : x < dim) (hy : y < dim) (hz : z < dim)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    pad_ctrl dim z y σx * pad_ctrl dim z x σz * pad_ctrl dim y z σx * pad_u dim y hMatrix
        * pad_ctrl dim x y σx * cell dim x y z σi proj0 proj0
      = pad_u dim y proj0 * pad_u dim z hMatrix * pad_u dim z proj0 := by
  have h := paper_uncompute_factors_unpacked hx hy hz hxy hxz hyz
  simp only [← Matrix.mul_assoc] at h
  exact h

/-- The lowering of `gadgetPaperDeferred1` (see `toBaseCom_gadgetPaperDeferred1_eq_paperCom`). -/
noncomputable def paperCom (dim x y z : Nat) : BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.CNOT x y))
    (Com.useq (Com.embedU (BaseUCom.H y))
      (Com.useq (Com.embedU (BaseUCom.CNOT y z))
        (Com.useq
          (Com.useq (Com.embedU (BaseUCom.H x))
            (Com.useq (Com.embedU (BaseUCom.CNOT z x)) (Com.embedU (BaseUCom.H x))))
          (Com.embedU (BaseUCom.CNOT z y)))))

/-- **THE PAYOFF, ON THE ACTUAL LOWERED PROGRAM.** From any input with the ancilla `y` and the
    fresh wire `z` clean, the ONLY reachable output of the lowered deferred paper gadget is

        `|0⟩⟨0|_y · H|0⟩⟨0|_z · ψ`

    — the data component of `ψ` is carried through untouched, the ancilla is |0⟩, and the deferred
    outcome wire is in the fixed state |+⟩. This is `paper_uncompute_factors` consumed by the
    program `Circ.toBaseCom` actually emits, not by a matrix product written down by hand. -/
theorem nd_eval_paperCom (hx : x < dim) (hy : y < dim) (hz : z < dim)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ψ : StateVec dim) (hclean : cell dim x y z σi proj0 proj0 * ψ = ψ) :
    nd_eval (paperCom dim x y z) ψ
      (pad_u dim y proj0 * pad_u dim z hMatrix * pad_u dim z proj0 * ψ) := by
  have h : nd_eval (paperCom dim x y z) ψ
      (uc_eval (BaseUCom.CNOT z y : BaseUCom dim) *
        (uc_eval (BaseUCom.H x : BaseUCom dim) *
          (uc_eval (BaseUCom.CNOT z x : BaseUCom dim) *
            (uc_eval (BaseUCom.H x : BaseUCom dim) *
              (uc_eval (BaseUCom.CNOT y z : BaseUCom dim) *
                (uc_eval (BaseUCom.H y : BaseUCom dim) *
                  (uc_eval (BaseUCom.CNOT x y : BaseUCom dim) * ψ))))))) :=
    nd_eval.useq (nd_eval.embedU _ _)
      (nd_eval.useq (nd_eval.embedU _ _)
        (nd_eval.useq (nd_eval.embedU _ _)
          (nd_eval.useq
            (nd_eval.useq (nd_eval.embedU _ _)
              (nd_eval.useq (nd_eval.embedU _ _) (nd_eval.embedU _ _)))
            (nd_eval.embedU _ _))))
  have e : uc_eval (BaseUCom.CNOT z y : BaseUCom dim) *
        (uc_eval (BaseUCom.H x : BaseUCom dim) *
          (uc_eval (BaseUCom.CNOT z x : BaseUCom dim) *
            (uc_eval (BaseUCom.H x : BaseUCom dim) *
              (uc_eval (BaseUCom.CNOT y z : BaseUCom dim) *
                (uc_eval (BaseUCom.H y : BaseUCom dim) *
                  (uc_eval (BaseUCom.CNOT x y : BaseUCom dim) * ψ))))))
      = pad_u dim y proj0 * pad_u dim z hMatrix * pad_u dim z proj0 * ψ := by
    rw [uc_eval_CNOT, uc_eval_CNOT, uc_eval_CNOT, uc_eval_CNOT, uc_eval_H, uc_eval_H]
    conv_lhs => rw [← hclean]
    rw [cz_HCH_app z x hz hx (Ne.symm hxz)]
    simp only [← Matrix.mul_assoc]
    rw [paper_uncompute_factors_left hx hy hz hxy hxz hyz]
  exact e ▸ h

end Layer2

/-! ## §10. THE TWO LAYERS MEET

The `Circ` object §9 is a theorem about, and the `rfl` that carries it to the target IR. -/

section Meet

variable (aenv : ArrEnv) (env : VarEnv)

/-- **GE2021's measurement-based uncomputation at one data wire, DEFERRED** — the exact `Circ`
    program whose matrix action `paper_uncompute_factors` computes. `w` is the fresh wire the
    measurement record is moved onto; `czHCH w d` is the phase fixup, now quantum-controlled. -/
def gadgetPaperDeferred1 (d a w : GExpr) : Circ :=
  .CX d a ⨾ (.H a ⨾ (.CX a w ⨾ (czHCH w d ⨾ .CX w a)))

theorem gadgetPaperDeferred1_classicalFree (d a w : GExpr) :
    (gadgetPaperDeferred1 d a w).classicalFree = true := rfl

theorem gadgetPaperDeferred1_comReady (d a w : GExpr) :
    (gadgetPaperDeferred1 d a w).comReady = true := rfl

/-- **THE BRIDGE.** The shipped lowering sends the deferred gadget to a `Com` built ONLY from
    `Com.embedU` — no `Com.meas` anywhere — and that `Com` is exactly `paperCom`, the program
    `nd_eval_paperCom` computes the action of. One `rfl`. -/
theorem toBaseCom_gadgetPaperDeferred1_eq_paperCom (dim : Nat) (d a w : GExpr) (off : Nat) :
    Circ.toBaseCom aenv dim (gadgetPaperDeferred1 d a w) env off
      = some (paperCom dim (off + d.eval env aenv) (off + a.eval env aenv)
                (off + w.eval env aenv)) := rfl

end Meet

end FormalRV.QParam.Ex3

/-! ## §11. Verifier gate -/

#verify_clean FormalRV.QParam.Ex3.σx_mul_proj0
#verify_clean FormalRV.QParam.Ex3.σx_mul_proj1
#verify_clean FormalRV.QParam.Ex3.σx_mul_k10
#verify_clean FormalRV.QParam.Ex3.proj0_mul_k10
#verify_clean FormalRV.QParam.Ex3.proj1_mul_k10
#verify_clean FormalRV.QParam.Ex3.proj1_mul_k01
#verify_clean FormalRV.QParam.Ex3.proj0_mul_k01
#verify_clean FormalRV.QParam.Ex3.proj1_mul_σx_mul_proj1
#verify_clean FormalRV.QParam.Ex3.proj0_mul_σx
#verify_clean FormalRV.QParam.Ex3.k01_mul_proj0
#verify_clean FormalRV.QParam.Ex3.k01_mul_σx
#verify_clean FormalRV.QParam.Ex3.σi_mul
#verify_clean FormalRV.QParam.Ex3.mul_σi
#verify_clean FormalRV.QParam.Ex3.proj1_mul_σx
#verify_clean FormalRV.QParam.Ex3.k10_mul_proj0
#verify_clean FormalRV.QParam.Ex3.k10_mul_proj1
#verify_clean FormalRV.QParam.Ex3.k01_mul_proj1
#verify_clean FormalRV.QParam.Ex3.σz_mul_proj0
#verify_clean FormalRV.QParam.Ex3.σz_mul_proj1
#verify_clean FormalRV.QParam.Ex3.hMatrix_mul_σx
#verify_clean FormalRV.QParam.Ex3.hMatrix_mul_σx_mul_hMatrix
#verify_clean FormalRV.QParam.Ex3.hMatrix_mul_proj0
#verify_clean FormalRV.QParam.Ex3.proj0_mul_hMatrix_mul_proj0
#verify_clean FormalRV.QParam.Ex3.proj1_mul_hMatrix_mul_proj0
#verify_clean FormalRV.QParam.Ex3.proj0_mul_hMatrix_mul_k10
#verify_clean FormalRV.QParam.Ex3.proj1_mul_hMatrix_mul_k10
#verify_clean FormalRV.QParam.Ex3.cell_mul
#verify_clean FormalRV.QParam.Ex3.cell_zero_x
#verify_clean FormalRV.QParam.Ex3.cell_zero_y
#verify_clean FormalRV.QParam.Ex3.cell_zero_z
#verify_clean FormalRV.QParam.Ex3.cell_add_x
#verify_clean FormalRV.QParam.Ex3.cell_add_z
#verify_clean FormalRV.QParam.Ex3.cell_neg_x
#verify_clean FormalRV.QParam.Ex3.cell_neg_y
#verify_clean FormalRV.QParam.Ex3.cell_smul_x
#verify_clean FormalRV.QParam.Ex3.cell_smul_y
#verify_clean FormalRV.QParam.Ex3.cell_smul_z
#verify_clean FormalRV.QParam.Ex3.pad_u_x_eq_cell
#verify_clean FormalRV.QParam.Ex3.pad_u_y_eq_cell
#verify_clean FormalRV.QParam.Ex3.pad_u_z_eq_cell
#verify_clean FormalRV.QParam.Ex3.elab_computeInto
#verify_clean FormalRV.QParam.Ex3.elab_computeInto_peel
#verify_clean FormalRV.QParam.Ex3.elab_mz
#verify_clean FormalRV.QParam.Ex3.mz_not_classicalFree
#verify_clean FormalRV.QParam.Ex3.gadgetNaive_not_classicalFree
#verify_clean FormalRV.QParam.Ex3.gadgetPaper_not_classicalFree
#verify_clean FormalRV.QParam.Ex3.deferMz_classicalFree
#verify_clean FormalRV.QParam.Ex3.deferMz_reverseOk
#verify_clean FormalRV.QParam.Ex3.mz_not_reverseOk
#verify_clean FormalRV.QParam.Ex3.deferMz_basisDefined
#verify_clean FormalRV.QParam.Ex3.deferMz_comReady
#verify_clean FormalRV.QParam.Ex3.gadgetPaperDeferred_classicalFree
#verify_clean FormalRV.QParam.Ex3.gadgetPaperDeferred_comReady
#verify_clean FormalRV.QParam.Ex3.gadgetPaperDeferred_not_basisDefined
#verify_clean FormalRV.QParam.Ex3.cif_else_is_always_skip
#verify_clean FormalRV.QParam.Ex3.mz_cif_body_touches_only_the_ancilla
#verify_clean FormalRV.QParam.Ex3.paper_cif_body_touches_the_data
#verify_clean FormalRV.QParam.Ex3.writeWires_misses_the_phase_fixup
#verify_clean FormalRV.QParam.Ex3.mzRecord_writes_a_second_wire
#verify_clean FormalRV.QParam.Ex3.toBaseCom_mz
#verify_clean FormalRV.QParam.Ex3.toBaseCom_deferMz
#verify_clean FormalRV.QParam.Ex3.toBaseCom_czHCH
#verify_clean FormalRV.QParam.Ex3.uc_eval_CNOT
#verify_clean FormalRV.QParam.Ex3.uc_eval_X
#verify_clean FormalRV.QParam.Ex3.uc_eval_H
#verify_clean FormalRV.QParam.Ex3.proj_eq_pad_true
#verify_clean FormalRV.QParam.Ex3.proj_eq_pad_false
#verify_clean FormalRV.QParam.Ex3.cnot_xy_cell
#verify_clean FormalRV.QParam.Ex3.cnot_yz_cell
#verify_clean FormalRV.QParam.Ex3.cnot_zy_cell
#verify_clean FormalRV.QParam.Ex3.cz_zx_cell
#verify_clean FormalRV.QParam.Ex3.had_y_cell
#verify_clean FormalRV.QParam.Ex3.move_theorem_cell
#verify_clean FormalRV.QParam.Ex3.move_theorem
#verify_clean FormalRV.QParam.Ex3.defer_clean
#verify_clean FormalRV.QParam.Ex3.defer_clean_state
#verify_clean FormalRV.QParam.Ex3.nd_eval_deferMz
#verify_clean FormalRV.QParam.Ex3.nd_eval_deferMz_unique
#verify_clean FormalRV.QParam.Ex3.mz_clean_nd
#verify_clean FormalRV.QParam.Ex3.cell2_mul
#verify_clean FormalRV.QParam.Ex3.cell2_zero_x
#verify_clean FormalRV.QParam.Ex3.cell2_zero_y
#verify_clean FormalRV.QParam.Ex3.cnot_xy_cell2
#verify_clean FormalRV.QParam.Ex3.proj_y_false_cell2
#verify_clean FormalRV.QParam.Ex3.proj_y_true_cell2
#verify_clean FormalRV.QParam.Ex3.padX_y_cell2
#verify_clean FormalRV.QParam.Ex3.naive_branch0_op
#verify_clean FormalRV.QParam.Ex3.naive_branch1_op
#verify_clean FormalRV.QParam.Ex3.naive_branch_tf_op
#verify_clean FormalRV.QParam.Ex3.naive_branch_ft_op
#verify_clean FormalRV.QParam.Ex3.naive_reaches_data_proj0
#verify_clean FormalRV.QParam.Ex3.naive_reaches_data_proj1
#verify_clean FormalRV.QParam.Ex3.naive_every_branch_projects_the_data
#verify_clean FormalRV.QParam.Ex3.hMatrix_conj_σx
#verify_clean FormalRV.QParam.Ex3.cz_eq_pad_ctrl
#verify_clean FormalRV.QParam.Ex3.paper_uncompute_factors
#verify_clean FormalRV.QParam.Ex3.paper_uncompute_factors_unpacked
#verify_clean FormalRV.QParam.Ex3.paper_clean
#verify_clean FormalRV.QParam.Ex3.paper_data_untouched
#verify_clean FormalRV.QParam.Ex3.gadgetPaperDeferred1_classicalFree
#verify_clean FormalRV.QParam.Ex3.gadgetPaperDeferred1_comReady
#verify_clean FormalRV.QParam.Ex3.toBaseCom_gadgetPaperDeferred1_eq_paperCom
#verify_clean FormalRV.QParam.Ex3.cz_HCH_pad
#verify_clean FormalRV.QParam.Ex3.cz_HCH_app
#verify_clean FormalRV.QParam.Ex3.paper_uncompute_factors_left
#verify_clean FormalRV.QParam.Ex3.nd_eval_paperCom
