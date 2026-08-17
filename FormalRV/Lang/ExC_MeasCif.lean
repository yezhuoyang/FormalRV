/-
  FormalRV.Lang.ExC_MeasCif — **EXERCISE C (`measure`, `cif`): `SPECS.md` §C1, AT EVERY WIDTH.**

  ## The spec being proved (SPECS.md §C1, quoted, not restated)

      W. ancilla wire disjoint from the data band; the correction targets the ancilla, not the data.
      S. the gadget acts as `1_data ⊗ |0⟩⟨0|_a` — the data register is unchanged.
      A. ★ the ancilla is returned to |0⟩ — unconditionally, and provable at the PURE-STATE level
         with no density machinery.
      R. count: 1 measurement + 1 conditional Clifford | depth: measurement depth 1 | space: 1
         ancilla, REUSED.  ★ the R-spec must show the uncompute is cheaper than running the
         computation backwards.
      N. moves: a dirty ancilla to |0⟩ | false at: `Circ.mz`, which fails S.

  ## What was already closed, and what this file adds

  `FormalRV/Lang/Ex3_MeasUncompute.lean` proved `A` on the real `measure`+`cif` circuit
  (`mz_clean_nd`), and proved `S` for GE2021's gadget **at ONE data wire, and only after DEFERRING
  the measurement** (`paper_uncompute_factors`).  Its own honest-scope note reads: *"the Layer-2
  lift of §9 from one data wire to `n` is an induction over the fixup loop that is NOT performed
  here"*.  That lift is this file, and two things fall out of doing it properly:

  1. **THE DEFERRAL IS NOT NEEDED — AND NEITHER IS A BRANCH RELATION.**  The pure-state content of
     the gadget is `branch0_op` / `branch1_op` (§2): per measurement outcome, GE2021's uncompute
     acts as `hc · (1_data ⊗ |0⟩⟨0|_a)` with `hc = √2/2` — an OPERATOR identity, so no state, no
     partial trace, and no fresh wire to defer onto.  Deferral buys nothing here.  What a
     pure-state statement cannot do is stitch the two outcomes back onto the PROGRAM: the only
     branch-enumerating relation in this tree is `Core.NDSem.nd_eval`, which this suite FORBIDS.
     The program-level statement therefore uses the shipped `c_eval` — and it comes out STRONGER
     rather than weaker: the two outcomes carry the SAME operator, so they sum to the IDENTITY
     channel (`uncompute_channel`), with no leftover normalisation.  §7 exhibits the configuration
     where the claim genuinely FAILS — `Circ.mz`, the spec's own named counterexample, proved
     unconditionally rather than asserted.

  2. **THE WIDTH IS FREE, AND SO IS THE FUNCTION.**  §2 is stated at an ABSTRACT compute operator,
     characterised by ONE equation (`compute` below) that says "the ancilla now holds `f` of the
     data", with `f` never named.  Nothing in it knows how many data wires there are.  §3 then
     exhibits the hypothesis bundle INHABITED at every width `n` — the `n`-wire parity band, by
     induction — so the abstract theorem is not an unsatisfiable-hypothesis vacuity.

  ## The canonical path, and nothing else

      Circ --[elabAt = Circ.instantiate]--> Circ (ground) --[Circ.toBaseCom]--> BaseCom --[c_eval]

  §4 carries the gadget across BOTH arrows at abstract width; §5 is the composition (the C-spec).
  The target semantics is the shipped `c_eval` — the only one defined on a `Com` containing
  `Com.meas`.  No forbidden rail appears: not `denote`, `applyNat`, `dSem`, `runAt`, `toEGate`,
  `toGate`, `toBaseCom!`, `denoteU`, and NOT `nd_eval` (see §2.1 for why the pure-state branch
  relation is neither needed nor permitted).  The `Com` this file evaluates is the one
  `Circ.toBaseCom` emits, proved equal to it in §4 — not a transcription.

  ## Layering

  §1 is Layer 1: `Circ = Circ`, no matrix, no state.  §2 and §3 are Layer 2: no `Circ` appears.
  §4 is the bridge, §5 the composition, §6 the independent resource path, §7 non-vacuity.

  Kernel-clean: no `sorry`, no `admit`, no `decide` / `native_decide`, no new axiom.  `#verify_clean`
  on every declaration in §9.
-/
import FormalRV.Lang.Ex3_MeasUncompute
import FormalRV.Core.DensitySem
import FormalRV.Lang.Unitary
import FormalRV.Shor.Program.WiresFootprint
import FormalRV.Verifier.ProofGate

-- An auto-bound implicit in a THEOREM STATEMENT is a vacuity hazard (a mistyped identifier
-- silently becomes a fresh universal variable).  Same hygiene as `Lang/Elab.lean`.
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Lang.ExC

open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Lang
open FormalRV.Lang.Ex3
open FormalRV.Framework.BaseCom (c_eval c_eval_useq c_eval_meas c_eval_embedU c_eval_skip)
open Matrix

/-! ## §1. LAYER 1 — the gadget, its elaboration, and its well-formedness

Pure structure: `Circ = Circ` and `List Nat`.  No matrix, no state, no ket appears in this
section.  The gadget is Ex3's `gadgetPaper` — REUSED, not restated (SPEC_NORM rule 4). -/

section Layer1

variable (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)

/-- **THE GADGET ELABORATES TO ITS UNROLLING, AT EVERY WIDTH `nn`.**  One Layer-1 theorem for the
    whole gadget: the compute loop becomes a chain of `CX`, the phase fixup becomes a chain of `Z`,
    and — the part that matters — the `measure` and the `cif` SURVIVE, with their indices
    literalised.  Layer 1 does not, and must not, resolve a data-dependent branch.

    ⚠ The fuel is `f + 7` for an ARBITRARY `f`: seven is the gadget's nesting depth, and every
    larger fuel gives the same answer by `Elab.elab_saturates`.  At fuel `0` elaboration is the
    identity (`Elab.elab_fuel_zero`), which is the one way to get a silently un-elaborated
    program. -/
theorem elab_gadgetPaper (dd aa nn : Nat) :
    elabAt genv aenv (f + 7) env (gadgetPaper (.lit dd) (.lit aa) (.lit nn))
      = (unrollAsc (fun k => Circ.CX (.lit (dd + k)) (.lit aa)) nn
          ⨾ (Circ.H (.lit aa)
              ⨾ (Circ.measure (.lit aa) (.lit aa)
                  ⨾ Circ.cif (.lit aa)
                      (unrollAsc (fun k => Circ.Rz (.lit (dd + k)) (.lit 0)) nn
                        ⨾ Circ.X (.lit aa))))) := by
  rw [gadgetPaper, computeInto, phaseFixup, elab_seq, elab_forRange, elab_seq, elab_seq,
    elab_measure, elab_cif, elab_seq, elab_forRange, elab_H, elab_X]
  simp only [elab_CX, Circ.Z, elab_Rz, GExpr.eval, List.find?, Nat.zero_add, Nat.sub_zero,
    beq_self_eq_true, Option.map_some, Option.getD_some]

/-- **W, AS A DECIDABLE STATEMENT ABOUT THE PROGRAM.**  The compute stage touches the data band
    `[dd, dd+nn)` and the ancilla `aa`, and NOTHING else.  So "the ancilla is disjoint from the
    data band" — the first `W` clause, which the language itself cannot state — is exactly
    `∀ k < nn, dd + k ≠ aa`, the hypothesis §3 and §5 carry.

    ⚠ The `∃ k < nn` scopes the ancilla too, and that is not a wart: at `nn = 0` the loop is
    `skip` and the gadget touches NO wire at all.  That is `N`'s "false at `n = 0`" made
    mechanical.

    REUSE: `WiresFootprint.Circ.mem_wires_forRange_iff` (an `iff`, so this is coverage AND
    confinement, not the vacuous half). -/
theorem mem_wires_computeInto_iff (dd aa nn x : Nat) :
    x ∈ Circ.wires env aenv (computeInto (.lit dd) (.lit aa) (.lit nn))
      ↔ ∃ k < nn, (x = dd + k ∨ x = aa) := by
  rw [computeInto, Circ.mem_wires_forRange_iff]
  simp only [Circ.wires, GExpr.eval, List.find?, beq_self_eq_true, Option.map_some,
    Option.getD_some, Nat.zero_add, Nat.sub_zero, List.mem_cons, List.not_mem_nil, or_false]

end Layer1

/-! ## §2. LAYER 2 — MEASUREMENT-BASED UNCOMPUTATION, AT AN ABSTRACT COMPUTE

`Circ` does not appear in §2 or §3.  Both sections would still typecheck if the language did not
exist; that separation is the design under test.

The whole gadget is characterised by ONE equation.  Write `f` for whatever function of the data
the compute stage left in the ancilla, `E0` for the projector onto `f = 0` and `E1` for the
projector onto `f = 1`.  Then, on inputs whose ancilla is clean,

    V · |0⟩⟨0|_a  =  E0 ⊗ |0⟩⟨0|_a  +  E1 ⊗ |1⟩⟨0|_a          (`compute`)

— "the ancilla now holds `f` of the data".  `f` is never named, the data register is never
decomposed, and NOTHING here knows how many data wires there are: that is why §5 is a theorem at
every width.  The two algebraic facts used are `E0 + E1 = 1` (they are a resolution of the
identity) and `(E0 − E1)² = 1` (the phase `(−1)^f` is an involution) — both properties of a
BOOLEAN `f`, and both discharged for the `n`-wire parity band in §3. -/

section Layer2Core

variable {dim a : Nat}

/-- **THE HYPOTHESIS BUNDLE.**  A structure, not five loose hypotheses, so that §3 can exhibit it
    INHABITED at every width — an unsatisfiable bundle proves everything, and this repo has
    adjudicated that failure before. -/
structure UncomputeSpec (dim a : Nat) where
  /-- Projector onto the data states with `f = 0` (never applied to a named `f`). -/
  E0 : Square dim
  /-- Projector onto the data states with `f = 1`. -/
  E1 : Square dim
  /-- The compute stage's unitary. -/
  V : Square dim
  /-- `E0` is a DATA-side operator: it does not touch the ancilla wire. -/
  comm_E0 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, E0 * pad_u dim a A = pad_u dim a A * E0
  /-- `E1` is a DATA-side operator. -/
  comm_E1 : ∀ A : Matrix (Fin 2) (Fin 2) ℂ, E1 * pad_u dim a A = pad_u dim a A * E1
  /-- The two branches of a BOOLEAN function resolve the identity. -/
  sum_eq : E0 + E1 = 1
  /-- The phase `(−1)^f = E0 − E1` is an involution. -/
  sq_eq : (E0 - E1) * (E0 - E1) = 1
  /-- ★ **THE ONLY THING ASSUMED ABOUT THE COMPUTE**: from a clean ancilla it writes `f`. -/
  compute : V * pad_u dim a proj0 = E0 * pad_u dim a proj0 + E1 * pad_u dim a k10

/-- Slide a data-side operator out through two ancilla-side factors.  Used four times below; it is
    the only place `comm_E*` is consumed. -/
private theorem pull (E : Square dim) (hE : ∀ A, E * pad_u dim a A = pad_u dim a A * E)
    (A B C : Matrix (Fin 2) (Fin 2) ℂ) :
    pad_u dim a A * (pad_u dim a B * (E * pad_u dim a C)) = E * pad_u dim a (A * (B * C)) := by
  rw [hE, ← Matrix.mul_assoc (pad_u dim a B), pad_u_mul_pad_u, ← Matrix.mul_assoc,
    pad_u_mul_pad_u, ← hE]

/-- Two disagreeing outcomes on one wire annihilate: the `|0⟩` reading after a `|1⟩` reading. -/
private theorem clash01 (R : StateVec dim) :
    pad_u dim a proj0 * (pad_u dim a proj1 * R) = 0 := by
  rw [← Matrix.mul_assoc, pad_u_mul_pad_u, proj0_mul_proj1, pad_u_zero, Matrix.zero_mul]

/-- …and the `|1⟩` reading after a `|0⟩` reading. -/
private theorem clash10 (R : StateVec dim) :
    pad_u dim a proj1 * (pad_u dim a proj0 * R) = 0 := by
  rw [← Matrix.mul_assoc, pad_u_mul_pad_u, proj1_mul_proj0, pad_u_zero, Matrix.zero_mul]

/-- Idempotence of a repeated reading — `measure q q ⨾ cif q …` reads the same wire twice. -/
private theorem same0 (R : StateVec dim) :
    pad_u dim a proj0 * (pad_u dim a proj0 * R) = pad_u dim a proj0 * R := by
  rw [← Matrix.mul_assoc, pad_u_mul_pad_u, proj0_mul_proj0]

private theorem same1 (R : StateVec dim) :
    pad_u dim a proj1 * (pad_u dim a proj1 * R) = pad_u dim a proj1 * R := by
  rw [← Matrix.mul_assoc, pad_u_mul_pad_u, proj1_mul_proj1]

/-- **THE `0` BRANCH.**  Outcome `0`: no correction runs, and the gadget acts as
    `hc · (1_data ⊗ |0⟩⟨0|_a)`.  There is NO operator on the data — that absence IS the `S`
    obligation, and it is an equation between operators, so it holds for every input state,
    entangled or not.  `hc = √2/2` is the branch amplitude, not a change of the data. -/
theorem branch0_op (S : UncomputeSpec dim a) :
    pad_u dim a proj0 * (pad_u dim a hMatrix * (S.V * pad_u dim a proj0))
      = hc • pad_u dim a proj0 := by
  rw [S.compute, Matrix.mul_add, Matrix.mul_add,
    pull S.E0 S.comm_E0, pull S.E1 S.comm_E1,
    proj0_mul_hMatrix_mul_proj0, proj0_mul_hMatrix_mul_k10,
    pad_u_smul, Matrix.mul_smul, Matrix.mul_smul, ← smul_add, ← Matrix.add_mul,
    S.sum_eq, Matrix.one_mul]

/-- **THE `1` BRANCH.**  Outcome `1`: the phase fixup `E0 − E1` and the ancilla reset `σx` run,
    and the gadget acts as `hc · (1_data ⊗ |0⟩⟨0|_a)` — THE SAME OPERATOR as the `0` branch.
    That agreement is the entire content of measurement-based uncomputation: the outcome is
    random, the action is not. -/
theorem branch1_op (S : UncomputeSpec dim a) :
    pad_u dim a σx * ((S.E0 - S.E1)
        * (pad_u dim a proj1 * (pad_u dim a hMatrix * (S.V * pad_u dim a proj0))))
      = hc • pad_u dim a proj0 := by
  have inner : pad_u dim a proj1 * (pad_u dim a hMatrix * (S.V * pad_u dim a proj0))
      = hc • ((S.E0 - S.E1) * pad_u dim a k10) := by
    rw [S.compute, Matrix.mul_add, Matrix.mul_add,
      pull S.E0 S.comm_E0, pull S.E1 S.comm_E1,
      proj1_mul_hMatrix_mul_proj0, proj1_mul_hMatrix_mul_k10,
      pad_u_smul, pad_u_neg, pad_u_smul, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_smul,
      Matrix.sub_mul, smul_sub, ← sub_eq_add_neg]
  rw [inner, Matrix.mul_smul, ← Matrix.mul_assoc, S.sq_eq, Matrix.one_mul, Matrix.mul_smul,
    pad_u_mul_pad_u, σx_mul_k10]

/-- **THE COMPUTE STAGE, READ IN THE `0` OUTCOME.**  Projecting the ancilla onto `|0⟩` right after
    the compute leaves `E0` on the data — no `H`, no repair.  This is the naive gadget's first
    branch, and §7 turns it into the refutation. -/
theorem compute_branch0_pre (S : UncomputeSpec dim a) :
    pad_u dim a proj0 * (S.V * pad_u dim a proj0) = S.E0 * pad_u dim a proj0 := by
  rw [S.compute, Matrix.mul_add,
    show pad_u dim a proj0 * (S.E0 * pad_u dim a proj0)
        = S.E0 * (pad_u dim a proj0 * pad_u dim a proj0) from by
      rw [← Matrix.mul_assoc, ← S.comm_E0, Matrix.mul_assoc],
    show pad_u dim a proj0 * (S.E1 * pad_u dim a k10)
        = S.E1 * (pad_u dim a proj0 * pad_u dim a k10) from by
      rw [← Matrix.mul_assoc, ← S.comm_E1, Matrix.mul_assoc],
    pad_u_mul_pad_u, pad_u_mul_pad_u, proj0_mul_proj0, proj0_mul_k10, pad_u_zero,
    Matrix.mul_zero, add_zero]

/-- **…AND IN THE `1` OUTCOME**: `E1`, with the ancilla's excitation still there (`k10`). -/
theorem compute_branch1_pre (S : UncomputeSpec dim a) :
    pad_u dim a proj1 * (S.V * pad_u dim a proj0) = S.E1 * pad_u dim a k10 := by
  rw [S.compute, Matrix.mul_add,
    show pad_u dim a proj1 * (S.E0 * pad_u dim a proj0)
        = S.E0 * (pad_u dim a proj1 * pad_u dim a proj0) from by
      rw [← Matrix.mul_assoc, ← S.comm_E0, Matrix.mul_assoc],
    show pad_u dim a proj1 * (S.E1 * pad_u dim a k10)
        = S.E1 * (pad_u dim a proj1 * pad_u dim a k10) from by
      rw [← Matrix.mul_assoc, ← S.comm_E1, Matrix.mul_assoc],
    pad_u_mul_pad_u, pad_u_mul_pad_u, proj1_mul_proj0, proj1_mul_k10, pad_u_zero,
    Matrix.mul_zero, zero_add]

/-- The phase `E0 − E1` is a data-side operator too. -/
theorem comm_phase (S : UncomputeSpec dim a) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (S.E0 - S.E1) * pad_u dim a A = pad_u dim a A * (S.E0 - S.E1) := by
  rw [Matrix.sub_mul, S.comm_E0, S.comm_E1, ← Matrix.mul_sub]

/-- The lowered shape of the uncompute gadget: compute, rotate the ancilla into the X basis,
    measure it, and — on outcome `1` — repair the data phase and reset the ancilla.

    ⚠ TWO `Com.meas` nodes on one wire, because `Circ.measure q q ⨾ Circ.cif q b` lowers that way
    (`GateLangLower`'s classical-bit convention: a classical slot IS the wire it was read from).
    The density semantics sums four terms, of which the two that read the wire inconsistently
    vanish (`meas_idem`) — so the pair behaves as ONE reading, which is what the convention
    claims and what nothing in the tree had checked.  §4 proves this `Com` is the one
    `Circ.toBaseCom` emits. -/
noncomputable def uncomputeCom (dim a : Nat) (Vc Fc : BaseCom dim) : BaseCom dim :=
  Com.useq Vc
    (Com.useq (Com.embedU (BaseUCom.H a))
      (Com.useq (Com.meas a Com.cskip Com.cskip)
        (Com.meas a (Com.useq Fc (Com.embedU (BaseUCom.X a))) Com.cskip)))

/-! ### §2.1 The channel

⚠ **WHY `c_eval` AND NOT A PURE-STATE RELATION.**  The brief asks for the pure-state statement,
with explicit deferral, before reaching for density.  Both halves of that are here, and the answer
is sharper than "we needed a channel":

* the pure-state content IS `branch0_op` / `branch1_op` above — per outcome, the gadget acts as
  `hc · (1_data ⊗ |0⟩⟨0|_a)`, an operator identity with no state, no trace and no deferral.  A
  DEFERRED circuit is needed neither to state it nor to prove it.
* what a pure-state statement cannot do is *stitch the two outcomes back onto the program*: the
  only relation in this tree that enumerates measurement branches is `Core.NDSem.nd_eval`, and
  that is a FORBIDDEN rail for this suite (SPECS.md's list names it).  The shipped semantics of a
  `Com` containing `Com.meas` is `c_eval`.
* and the density statement is STRICTLY STRONGER, not a retreat: per branch the pure-state form
  carries an un-normalised `hc = √2/2`, whereas the two branches SUM to the IDENTITY channel
  (`hc·conj hc + hc·conj hc = 1`).  `uncompute_channel` says the gadget is the identity on the
  clean-ancilla subspace — exactly, with no leftover scalar. -/

/-- Conjugation composes: `M ∘ (N · Nᴴ) ∘ Mᴴ = (M·N) · (M·N)ᴴ`.  Used at every stage below. -/
private theorem conj_comp (M N ρ : Square dim) :
    M * (N * ρ * Nᴴ) * Mᴴ = (M * N) * ρ * (M * N)ᴴ := by
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Re-reading a wire that was just read gives the same branch back: the OTHER branch's
    contribution is annihilated.  This is what makes the lowering's two `Com.meas` nodes on one
    wire (`measure q q ⨾ cif q …`) behave as a single reading. -/
private theorem meas_idem (A B σ : Square dim) (hAA : A * A = A) (hAB : A * B = 0) :
    A * (A * σ * Aᴴ + B * σ * Bᴴ) * Aᴴ = A * σ * Aᴴ := by
  rw [Matrix.mul_add, Matrix.add_mul, conj_comp, conj_comp, hAA, hAB, Matrix.zero_mul,
    Matrix.zero_mul, add_zero]

private theorem meas_idem' (A B σ : Square dim) (hAA : A * A = A) (hAB : A * B = 0) :
    A * (B * σ * Bᴴ + A * σ * Aᴴ) * Aᴴ = A * σ * Aᴴ := by
  rw [add_comm]
  exact meas_idem A B σ hAA hAB

private theorem smul_conj (c : ℂ) (M ρ : Square dim) :
    (c • M) * ρ * (c • M)ᴴ = (c * (starRingEnd ℂ) c) • (M * ρ * Mᴴ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rfl

/-- `hc = √2/2` is the branch amplitude: `|hc|² = 1/2`, so the two outcomes sum to one. -/
theorem hc_mul_conj : hc * (starRingEnd ℂ) hc = 1 / 2 := by
  have hconj : (starRingEnd ℂ) hc = hc := by
    rw [hc, map_div₀, Complex.conj_ofReal, map_ofNat]
  rw [hconj, hc, div_mul_div_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **★★★★★★ S AND A, ON THE ACTUAL `measure`+`cif` PROGRAM.**

    For EVERY input `ρ` whose ancilla is clean — including states in which the data is in
    superposition or entangled with wires outside the gadget — GE2021's measurement-based
    uncomputation is the IDENTITY:

        c_eval (gadget) ρ = ρ.

    Read off both obligations at once.  `S`: the data register is not merely un-measured, it is
    untouched, and there is no operator on the data anywhere in the result.  `A`: the ancilla is
    back to `|0⟩` (`uncompute_A`).  The statement is outcome-independent by construction: the two
    branches contribute the SAME operator (`branch0_op` = `branch1_op`), each with weight
    `|hc|² = 1/2`.

    The hypotheses on `Vc` and `Fc` say only that those two stages are the unitary conjugations
    they are meant to be; §5 discharges them from the LOWERING of the actual loops. -/
theorem uncompute_channel (S : UncomputeSpec dim a) (Vc Fc : BaseCom dim) (ρ : Square dim)
    (hV : ∀ σ : Square dim, c_eval Vc σ = S.V * σ * S.Vᴴ)
    (hF : ∀ σ : Square dim, c_eval Fc σ = (S.E0 - S.E1) * σ * (S.E0 - S.E1)ᴴ)
    (hclean : pad_u dim a proj0 * ρ * (pad_u dim a proj0)ᴴ = ρ) :
    c_eval (uncomputeCom dim a Vc Fc) ρ = ρ := by
  have hp1 : pad_u dim a proj1 * pad_u dim a proj1 = pad_u dim a proj1 := by
    rw [pad_u_mul_pad_u, proj1_mul_proj1]
  have hp0 : pad_u dim a proj0 * pad_u dim a proj0 = pad_u dim a proj0 := by
    rw [pad_u_mul_pad_u, proj0_mul_proj0]
  have hp10 : pad_u dim a proj1 * pad_u dim a proj0 = 0 := by
    rw [pad_u_mul_pad_u, proj1_mul_proj0, pad_u_zero]
  have hp01 : pad_u dim a proj0 * pad_u dim a proj1 = 0 := by
    rw [pad_u_mul_pad_u, proj0_mul_proj1, pad_u_zero]
  simp only [uncomputeCom, c_eval_useq, c_eval_meas, c_eval_embedU, c_eval_skip, hV, hF,
    uc_eval_H, uc_eval_X, proj_eq_pad_true, proj_eq_pad_false]
  rw [meas_idem _ _ _ hp1 hp10, meas_idem' _ _ _ hp0 hp01]
  have m1 : pad_u dim a σx * (S.E0 - S.E1) * pad_u dim a proj1 * pad_u dim a hMatrix * S.V
        * pad_u dim a proj0 = hc • pad_u dim a proj0 := by
    simp only [Matrix.mul_assoc]
    exact branch1_op S
  have m0 : pad_u dim a proj0 * pad_u dim a hMatrix * S.V * pad_u dim a proj0
        = hc • pad_u dim a proj0 := by
    simp only [Matrix.mul_assoc]
    exact branch0_op S
  simp only [conj_comp]
  conv_lhs => rw [← hclean]
  simp only [conj_comp]
  simp only [← Matrix.mul_assoc]
  rw [m1, m0, smul_conj, hclean, hc_mul_conj, ← two_smul ℂ, smul_smul]
  norm_num

/-- **A — THE ANCILLA IS RETURNED TO `|0⟩`.**  A corollary with no extra hypothesis: the output
    has zero amplitude on `|1⟩` of the ancilla, because the output IS the input and the input was
    clean. -/
theorem uncompute_A (S : UncomputeSpec dim a) (Vc Fc : BaseCom dim) (ρ : Square dim)
    (hV : ∀ σ : Square dim, c_eval Vc σ = S.V * σ * S.Vᴴ)
    (hF : ∀ σ : Square dim, c_eval Fc σ = (S.E0 - S.E1) * σ * (S.E0 - S.E1)ᴴ)
    (hclean : pad_u dim a proj0 * ρ * (pad_u dim a proj0)ᴴ = ρ) :
    BaseUCom.proj a dim true * c_eval (uncomputeCom dim a Vc Fc) ρ = 0 := by
  rw [uncompute_channel S Vc Fc ρ hV hF hclean, proj_eq_pad_true, ← hclean, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, pad_u_mul_pad_u, proj1_mul_proj0, pad_u_zero, Matrix.zero_mul,
    Matrix.zero_mul]

/-- **S — THE DATA IS UNTOUCHED, FOR EVERY DATA-SIDE OPERATOR.**  Stated separately because
    "acts as `1_data ⊗ |0⟩⟨0|_a`" is a claim about the DATA, and this is the form a caller
    consumes: whatever is done to the data afterwards sees the state it would have seen had the
    gadget not run. -/
theorem uncompute_S (S : UncomputeSpec dim a) (Vc Fc : BaseCom dim) (ρ : Square dim)
    (hV : ∀ σ : Square dim, c_eval Vc σ = S.V * σ * S.Vᴴ)
    (hF : ∀ σ : Square dim, c_eval Fc σ = (S.E0 - S.E1) * σ * (S.E0 - S.E1)ᴴ)
    (hclean : pad_u dim a proj0 * ρ * (pad_u dim a proj0)ᴴ = ρ) (M : Square dim) :
    M * c_eval (uncomputeCom dim a Vc Fc) ρ * Mᴴ = M * ρ * Mᴴ := by
  rw [uncompute_channel S Vc Fc ρ hV hF hclean]

end Layer2Core

/-! ## §3. THE BUNDLE IS INHABITED AT EVERY WIDTH — the `n`-wire parity band

An unsatisfiable hypothesis bundle proves everything, so §2 is worth exactly as much as this
section.  Here the abstract `E0`/`E1`/`V` are CONSTRUCTED, by induction on the width `n`, for
GE2021's actual compute stage: `n` CNOTs writing the parity of the data band `[d, d+n)` into the
ancilla.  Every hypothesis of `UncomputeSpec` is discharged, at ABSTRACT `dim`, `d`, `a` and `n`.

`bandZ n` is the phase `(−1)^{parity}` — the operator the `cif` block's `n` `Z` gates apply — and
`bandE n` is the pair of parity projectors.  Their recursions are the same recursion, which is why
`(bandE n).1 − (bandE n).2 = bandZ n` (`bandE_diff`) is an induction and not a coincidence. -/

section Band

/-- `(−1)^{parity}` on the band `[d, d+n)`: one `Z` per data wire. -/
noncomputable def bandZ (dim d : Nat) : Nat → Square dim
  | 0 => 1
  | n + 1 => pad_u dim (d + n) σz * bandZ dim d n

/-- The two parity projectors of the band `[d, d+n)`, defined by one mutual recursion:
    adding a wire either preserves the parity (control `0`) or flips it (control `1`). -/
noncomputable def bandE (dim d : Nat) : Nat → Square dim × Square dim
  | 0 => (1, 0)
  | n + 1 =>
      (pad_u dim (d + n) proj0 * (bandE dim d n).1 + pad_u dim (d + n) proj1 * (bandE dim d n).2,
       pad_u dim (d + n) proj0 * (bandE dim d n).2 + pad_u dim (d + n) proj1 * (bandE dim d n).1)

/-- The compute stage: one CNOT from each band wire onto the ancilla. -/
noncomputable def bandV (dim d a : Nat) : Nat → Square dim
  | 0 => 1
  | n + 1 => pad_ctrl dim (d + n) a σx * bandV dim d a n

theorem proj0_sub_proj1 : proj0 - proj1 = σz := by
  unfold proj0 proj1 σz
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.sub_apply]

variable {dim : Nat}

private theorem sum_pair (Q0 Q1 e0 e1 : Square dim) :
    (Q0 * e0 + Q1 * e1) + (Q0 * e1 + Q1 * e0) = (Q0 + Q1) * (e0 + e1) := by
  simp only [Matrix.add_mul, Matrix.mul_add]; abel

private theorem diff_pair (Q0 Q1 e0 e1 : Square dim) :
    (Q0 * e0 + Q1 * e1) - (Q0 * e1 + Q1 * e0) = (Q0 - Q1) * (e0 - e1) := by
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add]; abel

private theorem comm_pair (Q0 Q1 P e0 e1 : Square dim)
    (hq0 : Q0 * P = P * Q0) (hq1 : Q1 * P = P * Q1)
    (h0 : e0 * P = P * e0) (h1 : e1 * P = P * e1) :
    (Q0 * e0 + Q1 * e1) * P = P * (Q0 * e0 + Q1 * e1) := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc, h0, h1,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hq0, hq1, Matrix.mul_assoc, Matrix.mul_assoc]

/-- The band's phase operator commutes with anything on a wire OUTSIDE the band. -/
theorem bandZ_comm (d q : Nat) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ n : Nat, (∀ k, k < n → d + k ≠ q) →
      pad_u dim q A * bandZ dim d n = bandZ dim d n * pad_u dim q A
  | 0, _ => by rw [bandZ, Matrix.mul_one, Matrix.one_mul]
  | n + 1, h => by
      rw [bandZ, ← Matrix.mul_assoc,
        pad_u_disjoint_comm' dim q (d + n) A σz (fun hh => h n (Nat.lt_succ_self n) hh.symm),
        Matrix.mul_assoc, bandZ_comm d q A n (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        ← Matrix.mul_assoc]

/-- **THE PHASE IS AN INVOLUTION**, at every width: `Z^{⊗band}` squares to the identity. -/
theorem bandZ_sq (d : Nat) :
    ∀ n : Nat, (∀ k, k < n → d + k < dim) → bandZ dim d n * bandZ dim d n = 1
  | 0, _ => by rw [bandZ, Matrix.mul_one]
  | n + 1, h => by
      have hcomm : pad_u dim (d + n) σz * bandZ dim d n
          = bandZ dim d n * pad_u dim (d + n) σz :=
        bandZ_comm d (d + n) σz n (fun k hk hh => by omega)
      rw [bandZ, Matrix.mul_assoc, ← Matrix.mul_assoc (bandZ dim d n), ← hcomm,
        Matrix.mul_assoc, bandZ_sq d n (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        Matrix.mul_one, pad_u_mul_pad_u, σz_mul_σz,
        pad_u_id (h n (Nat.lt_succ_self n))]

/-- **THE TWO PROJECTORS RESOLVE THE IDENTITY**, at every width. -/
theorem bandE_sum (d : Nat) :
    ∀ n : Nat, (∀ k, k < n → d + k < dim) →
      (bandE dim d n).1 + (bandE dim d n).2 = 1
  | 0, _ => by rw [bandE]; exact add_zero 1
  | n + 1, h => by
      rw [bandE, sum_pair, bandE_sum d n (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        Matrix.mul_one, ← pad_u_add, proj0_add_proj1_eq_id,
        pad_u_id (h n (Nat.lt_succ_self n))]

/-- **AND THEIR DIFFERENCE IS THE PHASE** — no side condition at all: it is the same recursion
    read twice. This is what ties the `cif` block's `Z` ladder to the compute stage's CNOT ladder,
    and it is the step Ex3 left open at widths above one. -/
theorem bandE_diff (d : Nat) :
    ∀ n : Nat, (bandE dim d n).1 - (bandE dim d n).2 = bandZ dim d n
  | 0 => by rw [bandE, bandZ]; exact sub_zero 1
  | n + 1 => by
      rw [bandE, diff_pair, bandE_diff d n, ← pad_u_sub, proj0_sub_proj1, bandZ]

/-- Both projectors are DATA-side operators: they never touch a wire outside the band. -/
theorem bandE_comm (d q : Nat) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ n : Nat, (∀ k, k < n → d + k ≠ q) →
      (bandE dim d n).1 * pad_u dim q A = pad_u dim q A * (bandE dim d n).1
        ∧ (bandE dim d n).2 * pad_u dim q A = pad_u dim q A * (bandE dim d n).2
  | 0, _ => by
      refine ⟨?_, ?_⟩ <;> rw [bandE]
      · rw [Matrix.one_mul, Matrix.mul_one]
      · rw [Matrix.zero_mul, Matrix.mul_zero]
  | n + 1, h => by
      obtain ⟨i0, i1⟩ := bandE_comm d q A n (fun k hk => h k (Nat.lt_succ_of_lt hk))
      have hqn : d + n ≠ q := h n (Nat.lt_succ_self n)
      have hc0 : pad_u dim (d + n) proj0 * pad_u dim q A
          = pad_u dim q A * pad_u dim (d + n) proj0 :=
        pad_u_disjoint_comm' dim (d + n) q proj0 A hqn
      have hc1 : pad_u dim (d + n) proj1 * pad_u dim q A
          = pad_u dim q A * pad_u dim (d + n) proj1 :=
        pad_u_disjoint_comm' dim (d + n) q proj1 A hqn
      refine ⟨?_, ?_⟩ <;> rw [bandE]
      · exact comm_pair _ _ _ _ _ hc0 hc1 i0 i1
      · exact comm_pair _ _ _ _ _ hc0 hc1 i1 i0

/-- One CNOT step of the compute ladder, at abstract data-side operators. -/
private theorem cx_step {a : Nat} (q : Nat) (e0 e1 : Square dim)
    (h0 : ∀ A, e0 * pad_u dim a A = pad_u dim a A * e0)
    (h1 : ∀ A, e1 * pad_u dim a A = pad_u dim a A * e1) :
    pad_ctrl dim q a σx * (e0 * pad_u dim a proj0 + e1 * pad_u dim a k10)
      = (pad_u dim q proj0 * e0 + pad_u dim q proj1 * e1) * pad_u dim a proj0
        + (pad_u dim q proj0 * e1 + pad_u dim q proj1 * e0) * pad_u dim a k10 := by
  have t0 : pad_u dim a σx * (e0 * pad_u dim a proj0) = e0 * pad_u dim a k10 := by
    rw [h0, ← Matrix.mul_assoc, pad_u_mul_pad_u, Ex3.σx_mul_proj0, ← h0]
  have t1 : pad_u dim a σx * (e1 * pad_u dim a k10) = e1 * pad_u dim a proj0 := by
    rw [h1, ← Matrix.mul_assoc, pad_u_mul_pad_u, Ex3.σx_mul_k10, ← h1]
  simp only [pad_ctrl, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, t0, t1]
  abel

/-- **★ THE COMPUTE HYPOTHESIS, DISCHARGED AT EVERY WIDTH.**  `n` CNOTs from the band onto a clean
    ancilla put the band's PARITY there — stated as `UncomputeSpec.compute` requires, with no
    basis-state sum and no named `f`. -/
theorem bandV_compute (d a : Nat) :
    ∀ n : Nat, (∀ k, k < n → d + k ≠ a) →
      bandV dim d a n * pad_u dim a proj0
        = (bandE dim d n).1 * pad_u dim a proj0 + (bandE dim d n).2 * pad_u dim a k10
  | 0, _ => by rw [bandV, bandE, Matrix.one_mul, Matrix.zero_mul, add_zero]
  | n + 1, h => by
      have hn := fun k hk => h k (Nat.lt_succ_of_lt hk)
      rw [bandV, Matrix.mul_assoc, bandV_compute d a n hn,
        cx_step (a := a) (d + n) _ _ (fun A => (bandE_comm d a A n hn).1)
          (fun A => (bandE_comm d a A n hn).2),
        bandE]

/-- **★★★★★ THE WITNESS.**  At EVERY width `n`, every band base `d`, every ancilla `a` disjoint
    from the band, and every `dim` containing the band, the hypothesis bundle of §2 is INHABITED —
    by GE2021's actual compute stage.  So `uncompute_nd` is not a theorem about an empty class. -/
noncomputable def bandSpec (dim d a n : Nat)
    (hq : ∀ k, k < n → d + k ≠ a) (hlt : ∀ k, k < n → d + k < dim) : UncomputeSpec dim a where
  E0 := (bandE dim d n).1
  E1 := (bandE dim d n).2
  V := bandV dim d a n
  comm_E0 := fun A => (bandE_comm d a A n hq).1
  comm_E1 := fun A => (bandE_comm d a A n hq).2
  sum_eq := bandE_sum d n hlt
  sq_eq := by rw [bandE_diff]; exact bandZ_sq d n hlt
  compute := bandV_compute d a n hq

@[simp] theorem bandSpec_E0 (dim d a n : Nat) (hq : ∀ k, k < n → d + k ≠ a)
    (hlt : ∀ k, k < n → d + k < dim) :
    (bandSpec dim d a n hq hlt).E0 = (bandE dim d n).1 := rfl

@[simp] theorem bandSpec_E1 (dim d a n : Nat) (hq : ∀ k, k < n → d + k ≠ a)
    (hlt : ∀ k, k < n → d + k < dim) :
    (bandSpec dim d a n hq hlt).E1 = (bandE dim d n).2 := rfl

@[simp] theorem bandSpec_V (dim d a n : Nat) (hq : ∀ k, k < n → d + k ≠ a)
    (hlt : ∀ k, k < n → d + k < dim) :
    (bandSpec dim d a n hq hlt).V = bandV dim d a n := rfl

end Band

/-! ## §4. THE BRIDGE — one arrow, then the other

`Circ` reappears here.  Nothing in this section is new semantics: it carries the ELABORATED gadget
through the SHIPPED `Circ.toBaseCom` and identifies the result with the `Com` §2 evaluates.  The
two loop-shaped stages need one generic lemma each — a lowering rule for `unrollAsc`, and its
`c_eval` reading — and both are stated at an ABSTRACT cell, so they are reusable by every other
loop-shaped gadget in the suite. -/

section Bridge

/-- The `Com` an `unrollAsc` lowers to: left-nested, seeded with `cskip`. -/
noncomputable def comChain (dim : Nat) (h : Nat → BaseCom dim) : Nat → BaseCom dim
  | 0 => Com.cskip
  | n + 1 => Com.useq (comChain dim h n) (h n)

/-- …and the operator it denotes: the cells apply left to right, so the product builds up on the
    LEFT.  This is `bandV`'s and `bandZ`'s shape, which is why §3 defined them that way. -/
noncomputable def matChain (dim : Nat) (M : Nat → Square dim) : Nat → Square dim
  | 0 => 1
  | n + 1 => M n * matChain dim M n

theorem matChain_eq_bandV (dim d a : Nat) :
    ∀ n, matChain dim (fun k => pad_ctrl dim (d + k) a σx) n = bandV dim d a n
  | 0 => rfl
  | n + 1 => by rw [matChain, bandV, matChain_eq_bandV dim d a n]

theorem matChain_eq_bandZ (dim d : Nat) :
    ∀ n, matChain dim (fun k => pad_u dim (d + k) σz) n = bandZ dim d n
  | 0 => rfl
  | n + 1 => by rw [matChain, bandZ, matChain_eq_bandZ dim d n]

/-- **THE LOWERING RULE FOR AN UNROLLED LOOP**, at an abstract cell: if every cell lowers, the
    unrolling lowers to the chain of the lowered cells.  ∀ trip count. -/
theorem toBaseCom_unrollAsc (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (h : Nat → BaseCom dim)
    (hg : ∀ k, Circ.toBaseCom aenv dim (g k) env off = some (h k)) :
    ∀ n : Nat, Circ.toBaseCom aenv dim (unrollAsc g n) env off = some (comChain dim h n)
  | 0 => rfl
  | n + 1 => by
      rw [unrollAsc_succ]
      simp only [Circ.toBaseCom, toBaseCom_unrollAsc aenv dim env off g h hg n, hg n, comChain]

/-- **THE CHAIN IS THE PRODUCT**, at an abstract cell: if every cell of an unrolled loop is the
    conjugation by its own matrix, the whole chain is the conjugation by their product.  ∀ trip
    count.  This is the only induction §5 needs to reach an arbitrary width. -/
theorem c_eval_comChain {dim : Nat} (h : Nat → BaseCom dim) (M : Nat → Square dim)
    (hcell : ∀ (k : Nat) (σ : Square dim), c_eval (h k) σ = M k * σ * (M k)ᴴ) :
    ∀ (n : Nat) (σ : Square dim),
      c_eval (comChain dim h n) σ = matChain dim M n * σ * (matChain dim M n)ᴴ
  | 0, σ => by
      rw [comChain, matChain, c_eval_skip, Matrix.one_mul, Matrix.conjTranspose_one,
        Matrix.mul_one]
  | n + 1, σ => by
      rw [comChain, c_eval_useq, c_eval_comChain h M hcell n σ, hcell, matChain, conj_comp]

/-- `Circ.Z` lowers to `BaseUCom.Rz (−π/2⁰)`, whose matrix is `σz`.  ⚠ This is the one place the
    lowering's angle convention is consumed: `Rz q k` carries `−π/2^k`, so `Circ.Z = Rz q 0` is
    `Rz(−π)`, and `e^{−iπ} = −1` makes it `σz`.  `Core`'s `rotation_Z` is stated at `+π` and does
    not apply directly. -/
theorem rotation_negPi : rotation 0 0 (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))) = σz := by
  unfold rotation σz
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Complex.exp_neg, Complex.exp_pi_mul_I]

theorem uc_eval_Z {dim : Nat} (q : Nat) :
    uc_eval (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))) q : BaseUCom dim) = pad_u dim q σz := by
  show pad_u dim q (rotation 0 0 (-(Real.pi / (2 : ℝ) ^ (0 : ℕ)))) = pad_u dim q σz
  rw [rotation_negPi]

/-- **★ THE WHOLE GADGET, ACROSS BOTH ARROWS, AT EVERY WIDTH.**  `elab` then `lower` sends
    GE2021's measurement-based uncomputation to exactly the `Com` §2 is a theorem about — the two
    `Com.meas` nodes included.  Nothing is transcribed by hand. -/
theorem toBaseCom_elab_gadgetPaper (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (dim off dd aa nn : Nat) :
    Circ.toBaseCom aenv dim
        (elabAt genv aenv (f + 7) env (gadgetPaper (.lit dd) (.lit aa) (.lit nn))) env off
      = some (uncomputeCom dim (off + aa)
          (comChain dim (fun k => Com.embedU (BaseUCom.CNOT (off + dd + k) (off + aa))) nn)
          (comChain dim
            (fun k => Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))) (off + dd + k)))
            nn)) := by
  have hV := toBaseCom_unrollAsc aenv dim env off
      (fun k => Circ.CX (.lit (dd + k)) (.lit aa))
      (fun k => Com.embedU (BaseUCom.CNOT (off + dd + k) (off + aa)))
      (fun k => by
        show Circ.toBaseCom aenv dim (Circ.CX (.lit (dd + k)) (.lit aa)) env off
            = some (Com.embedU (BaseUCom.CNOT (off + dd + k) (off + aa)))
        rw [show off + dd + k = off + (dd + k) from Nat.add_assoc off dd k]
        rfl) nn
  have hF := toBaseCom_unrollAsc aenv dim env off
      (fun k => Circ.Rz (.lit (dd + k)) (.lit 0))
      (fun k => Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))) (off + dd + k)))
      (fun k => by
        show Circ.toBaseCom aenv dim (Circ.Rz (.lit (dd + k)) (.lit 0)) env off
            = some (Com.embedU
                (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))) (off + dd + k)))
        rw [show off + dd + k = off + (dd + k) from Nat.add_assoc off dd k]
        rfl) nn
  rw [elab_gadgetPaper]
  simp only [Circ.toBaseCom, hV, hF, uncomputeCom, GExpr.eval]

end Bridge

/-! ## §5. THE C-SPEC — the one theorem joining §1 and §3

`W`, `S` and `A` for GE2021's measurement-based uncomputation, on the canonical path, at EVERY
data-band width. -/

section CSpec

/-- **★★★★★★ THE C-SPEC.**  Fix any `dim`, any data band `[dd, dd+nn)`, any ancilla `aa`, and any
    placement offset `off`.  Assume `W`: the ancilla is outside the band, and the band is inside
    the machine.  Then

      * the gadget `elab`s and `lower`s — the first conjunct proves the lowering TOTAL at that
        point rather than assuming it;
      * `S` — on every input whose ancilla is clean, the whole gadget is the IDENTITY channel:
        the data register is untouched and the two measurement outcomes act identically;
      * `A` — the ancilla is returned to `|0⟩`.

    ∀ `nn`.  The width enters only through `bandSpec`, and `bandSpec` is built by induction, so
    nothing here is true "at one size". -/
theorem gadgetPaper_C_spec (genv : GadgetEnv) (aenv : ArrEnv) (f : Nat) (env : VarEnv)
    (dim off dd aa nn : Nat)
    (hq : ∀ k, k < nn → dd + k ≠ aa) (hlt : ∀ k, k < nn → off + dd + k < dim)
    (ρ : Square dim)
    (hclean : pad_u dim (off + aa) proj0 * ρ * (pad_u dim (off + aa) proj0)ᴴ = ρ) :
    ∃ C : BaseCom dim,
      Circ.toBaseCom aenv dim
          (elabAt genv aenv (f + 7) env (gadgetPaper (.lit dd) (.lit aa) (.lit nn))) env off
        = some C
      ∧ c_eval C ρ = ρ
      ∧ BaseUCom.proj (off + aa) dim true * c_eval C ρ = 0 := by
  have hq' : ∀ k, k < nn → off + dd + k ≠ off + aa := by
    intro k hk hh
    exact hq k hk (by omega)
  have hV : ∀ σ : Square dim,
      c_eval (comChain dim
          (fun k => Com.embedU (BaseUCom.CNOT (off + dd + k) (off + aa))) nn) σ
        = bandV dim (off + dd) (off + aa) nn * σ * (bandV dim (off + dd) (off + aa) nn)ᴴ := by
    intro σ
    have h := c_eval_comChain (fun k => Com.embedU (BaseUCom.CNOT (off + dd + k) (off + aa)))
      (fun k => pad_ctrl dim (off + dd + k) (off + aa) σx)
      (fun k σ' => by rw [c_eval_embedU, uc_eval_CNOT]) nn σ
    rwa [matChain_eq_bandV] at h
  have hF : ∀ σ : Square dim,
      c_eval (comChain dim
          (fun k => Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))) (off + dd + k))) nn) σ
        = bandZ dim (off + dd) nn * σ * (bandZ dim (off + dd) nn)ᴴ := by
    intro σ
    have h := c_eval_comChain
      (fun k => Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))) (off + dd + k)))
      (fun k => pad_u dim (off + dd + k) σz)
      (fun k σ' => by rw [c_eval_embedU, uc_eval_Z]) nn σ
    rwa [matChain_eq_bandZ] at h
  have hEZ : (bandSpec dim (off + dd) (off + aa) nn hq' hlt).E0
      - (bandSpec dim (off + dd) (off + aa) nn hq' hlt).E1 = bandZ dim (off + dd) nn :=
    bandE_diff (off + dd) nn
  have hF' : ∀ σ : Square dim,
      c_eval (comChain dim
          (fun k => Com.embedU (BaseUCom.Rz (-(Real.pi / (2 : ℝ) ^ (0 : ℕ))) (off + dd + k))) nn) σ
        = ((bandSpec dim (off + dd) (off + aa) nn hq' hlt).E0
            - (bandSpec dim (off + dd) (off + aa) nn hq' hlt).E1) * σ
          * ((bandSpec dim (off + dd) (off + aa) nn hq' hlt).E0
            - (bandSpec dim (off + dd) (off + aa) nn hq' hlt).E1)ᴴ := by
    intro σ; rw [hEZ]; exact hF σ
  refine ⟨_, toBaseCom_elab_gadgetPaper genv aenv f env dim off dd aa nn, ?_, ?_⟩
  · exact uncompute_channel (bandSpec dim (off + dd) (off + aa) nn hq' hlt) _ _ ρ hV hF' hclean
  · exact uncompute_A (bandSpec dim (off + dd) (off + aa) nn hq' hlt) _ _ ρ hV hF' hclean

end CSpec

/-! ## §6. THE R-SPEC — the independent path

Nothing in this section mentions a state, a matrix or a `BaseCom`.  It shares with §1-§5 only the
gadget term itself, and it is proved through the shipped resource walk (`Circ.cost?` /
`Lang.circCostSym?`), never by evaluating a circuit. -/

section Resource

variable (env : VarEnv) (aenv : ArrEnv)

/-- The uncompute BLOCK alone — the part whose price the spec compares against re-running the
    computation backwards.  A projection of Ex3's `gadgetPaper`, not a second definition of it
    (`gadgetPaper_split`). -/
def uncomputeBlock (d a n : GExpr) : Circ :=
  Circ.H a ⨾ (Circ.measure a a ⨾ Circ.cif a (phaseFixup d n ⨾ Circ.X a))

theorem gadgetPaper_split (d a n : GExpr) :
    gadgetPaper d a n = (computeInto d a n ⨾ uncomputeBlock d a n) := rfl

/-- `Cost` addition, componentwise — `Cost.add` sits behind an `Add` instance, so a bare
    `simp [Cost.add]` does not fire. -/
private theorem cost_add_eq (x y : Cost) :
    x + y = { t := x.t + y.t, toff := x.toff + y.toff, cliff := x.cliff + y.cliff,
              rot := x.rot + y.rot, meas := x.meas + y.meas } := rfl

private theorem cost_cliff_add (x y : Nat) :
    ({ cliff := x } : Cost) + { cliff := y } = { cliff := x + y } := rfl

/-- The `Option`-fold of `costN?` over a loop whose body costs one Clifford at every index. -/
private theorem foldl_cost_cliff (F : Nat → Option Cost) (hF : ∀ k, F k = some { cliff := 1 }) :
    ∀ (m j : Nat),
      (List.range m).foldl
          (fun acc k => match acc, F k with
            | some x, some y => some (x + y)
            | _, _ => none) (some { cliff := j })
        = some { cliff := j + m } := by
  intro m
  induction m with
  | zero => intro j; rfl
  | succ m ih =>
      intro j
      rw [List.range_succ, List.foldl_append, ih j]
      simp only [List.foldl_cons, List.foldl_nil, hF, cost_cliff_add]
      rfl

theorem cost_seq (x y : Circ) (kx ky : Cost)
    (hx : Circ.cost? env aenv x = some kx) (hy : Circ.cost? env aenv y = some ky) :
    Circ.cost? env aenv (x ⨾ y) = some (kx + ky) := by
  show (match Circ.costN? 0 env aenv x, Circ.costN? 0 env aenv y with
        | some p, some q => some (p + q) | _, _ => none) = _
  rw [show Circ.costN? 0 env aenv x = some kx from hx,
    show Circ.costN? 0 env aenv y = some ky from hy]

/-- **THE COMPUTE LADDER COSTS `nn` CLIFFORDS**, ∀ `nn`.  Through the shipped `Circ.cost?`. -/
theorem cost_computeInto (dd aa nn : Nat) :
    Circ.cost? env aenv (computeInto (.lit dd) (.lit aa) (.lit nn)) = some { cliff := nn } := by
  show (List.range (nn - 0)).foldl
      (fun acc k => match acc,
          Circ.costN? 0 (("i", 0 + k) :: env) aenv (Circ.CX (.add (.lit dd) (.var "i")) (.lit aa))
        with
        | some x, some y => some (x + y)
        | _, _ => none) (some { cliff := 0 }) = _
  rw [Nat.sub_zero, foldl_cost_cliff
    (fun k => Circ.costN? 0 (("i", 0 + k) :: env) aenv
      (Circ.CX (.add (.lit dd) (.var "i")) (.lit aa))) (fun _ => rfl) nn 0, Nat.zero_add]

/-- **THE PHASE FIXUP COSTS `nn` CLIFFORDS**, ∀ `nn` — `Rz q 0` is `Z`, and the shipped `rzCost`
    charges it as Clifford, not as a rotation. -/
theorem cost_phaseFixup (dd nn : Nat) :
    Circ.cost? env aenv (phaseFixup (.lit dd) (.lit nn)) = some { cliff := nn } := by
  show (List.range (nn - 0)).foldl
      (fun acc k => match acc,
          Circ.costN? 0 (("i", 0 + k) :: env) aenv (Circ.Z (.add (.lit dd) (.var "i")))
        with
        | some x, some y => some (x + y)
        | _, _ => none) (some { cliff := 0 }) = _
  rw [Nat.sub_zero, foldl_cost_cliff
    (fun k => Circ.costN? 0 (("i", 0 + k) :: env) aenv
      (Circ.Z (.add (.lit dd) (.var "i")))) (fun _ => rfl) nn 0, Nat.zero_add]

/-- **★ R — THE UNCOMPUTE BLOCK'S EXACT COST, AT EVERY WIDTH.**  ONE measurement, `nn + 2`
    Cliffords (`H`, the `nn` conditional `Z`s, the conditional reset `X`) — and **zero** `T`, zero
    Toffoli, zero synthesised rotation.

    ⚠ SPEC DEVIATION, reported not silently repaired: `SPECS.md` §C1's `R` line reads "1
    measurement + 1 conditional Clifford".  The measurement count is right at every width; the
    conditional-Clifford count is `nn + 1`, not 1 — the phase repair is one `Z` per data wire the
    ancilla depended on, so a single conditional Clifford is only correct at `nn = 0`.  The
    ∀-parametric count is the one proved here. -/
theorem uncomputeBlock_R_count (dd aa nn : Nat) :
    Circ.cost? env aenv (uncomputeBlock (.lit dd) (.lit aa) (.lit nn))
      = some { cliff := nn + 2, meas := 1 } := by
  have hfix : Circ.cost? env aenv (phaseFixup (.lit dd) (.lit nn) ⨾ Circ.X (.lit aa))
      = some { cliff := nn + 1 } := by
    rw [cost_seq env aenv _ _ _ _ (cost_phaseFixup env aenv dd nn) (show
      Circ.cost? env aenv (Circ.X (.lit aa)) = some { cliff := 1 } from rfl)]
    simp only [cost_add_eq, Option.some.injEq, Cost.mk.injEq, true_and, and_true]
    try omega
  have hcif : Circ.cost? env aenv
      (Circ.cif (.lit aa) (phaseFixup (.lit dd) (.lit nn) ⨾ Circ.X (.lit aa)))
      = some { cliff := nn + 1 } := hfix
  have hmc := cost_seq env aenv (Circ.measure (.lit aa) (.lit aa)) _ _ _
    (show Circ.cost? env aenv (Circ.measure (.lit aa) (.lit aa)) = some { meas := 1 } from rfl) hcif
  rw [uncomputeBlock, cost_seq env aenv _ _ _ _
    (show Circ.cost? env aenv (Circ.H (.lit aa)) = some { cliff := 1 } from rfl) hmc]
  simp only [cost_add_eq, Option.some.injEq, Cost.mk.injEq, true_and, and_true]
  try omega

/-- **R — THE WHOLE GADGET'S EXACT COST, AT EVERY WIDTH.** -/
theorem gadgetPaper_R_count (dd aa nn : Nat) :
    Circ.cost? env aenv (gadgetPaper (.lit dd) (.lit aa) (.lit nn))
      = some { cliff := 2 * nn + 2, meas := 1 } := by
  rw [gadgetPaper_split, cost_seq env aenv _ _ _ _ (cost_computeInto env aenv dd aa nn)
    (uncomputeBlock_R_count env aenv dd aa nn)]
  simp only [cost_add_eq, Option.some.injEq, Cost.mk.injEq, true_and, and_true]
  try omega

/-- **R — EXACTLY ONE MEASUREMENT, AT EVERY WIDTH.**  The spec's "measurement depth 1": a single
    `measure` node cannot occupy two measurement layers, whatever the schedule. -/
theorem gadgetPaper_R_measure_one (dd aa nn : Nat) (k : Cost)
    (h : Circ.cost? env aenv (gadgetPaper (.lit dd) (.lit aa) (.lit nn)) = some k) :
    k.meas = 1 := by
  rw [gadgetPaper_R_count] at h
  cases h
  rfl

/-- **★★★ R — THE POINT OF THE GADGET: IT IS CHEAPER THAN RUNNING THE COMPUTATION BACKWARDS.**

    Let `b` be ANY compute stage with a defined cost, and let `r` be ANY circuit costing what `b`
    costs — which is what "run the computation backwards" costs, since a reversal is the same gate
    multiset in the opposite order.  Then:

      * uncomputing by MEASUREMENT costs `b`'s Toffolis **plus nothing**: `k₁.toff = kb.toff`;
      * uncomputing by RE-RUNNING costs **twice** `b`'s Toffolis: `k₂.toff = 2 * kb.toff`;
      * and the price paid instead is ONE measurement and `nn + 2` Cliffords, both explicit here.

    So the measurement uncompute is strictly cheaper in the papers' headline metric whenever the
    computation contains a single Toffoli, and never more expensive.  ∀ `b`, ∀ `r`, ∀ width.

    ⚠ Why `r` is a HYPOTHESIS rather than `Circ.reverse b`: this theorem was written when
    `Circ.costN?` REFUSED `.inv` outright.  Since 2026-08-16 it does not (`inv_costs_the_body`
    below), so `Circ.inv b` is now one of the `r`s this theorem already covers, whenever
    `b.revCostOk`.  The `∀ r` form is kept because it is the STRONGER statement — it also covers
    an uncompute written out by hand rather than as an `.inv`. -/
theorem uncompute_cheaper_than_reverse (b r : Circ) (kb : Cost) (dd aa nn : Nat)
    (hb : Circ.cost? env aenv b = some kb) (hr : Circ.cost? env aenv r = some kb) :
    ∃ k₁ k₂ : Cost,
      Circ.cost? env aenv (b ⨾ uncomputeBlock (.lit dd) (.lit aa) (.lit nn)) = some k₁
        ∧ Circ.cost? env aenv (b ⨾ r) = some k₂
        ∧ k₁.toff = kb.toff ∧ k₂.toff = 2 * kb.toff
        ∧ k₁.t = kb.t ∧ k₂.t = 2 * kb.t
        ∧ k₁.meas = kb.meas + 1 := by
  refine ⟨kb + { cliff := nn + 2, meas := 1 }, kb + kb,
    cost_seq env aenv _ _ _ _ hb (uncomputeBlock_R_count env aenv dd aa nn),
    cost_seq env aenv _ _ _ _ hb hr, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [cost_add_eq]
      try omega

/-- ★★ **2026-08-16 — THE REFUSAL THIS CONTROL DOCUMENTED IS GONE; HERE IS WHAT REPLACED IT.**

    `inv_has_no_cost` used to read `Circ.cost? env aenv (Circ.inv b) = none`, and that was the
    reason `uncompute_cheaper_than_reverse` above quantifies over an equal-cost `r` instead of
    naming `Circ.reverse b`.  `Circ.costN?`'s `.inv` arm now charges the body's own tally under
    `Circ.revCostOk` (`GateLang.lean` §8b/§9), so an `inv` over a reversal-safe body has EXACTLY
    the cost of its body — which is the tally of the circuit `.inv b` elaborates to
    (`ExF.costN?_reverse`, `ExF.costN?_inv_arm`).  ∀ `b`, ∀ control depth, ∀ env, ∀ aenv.

    ⚠ `uncompute_cheaper_than_reverse` is deliberately NOT restated on `Circ.inv b`: it is a
    theorem about any circuit `r` costing what `b` costs, and this theorem says `Circ.inv b` is now
    one such `r` (whenever `b.revCostOk`) rather than the excluded case it used to be. -/
theorem inv_costs_the_body (b : Circ) (n : Nat) (h : b.revCostOk = true) :
    Circ.costN? n env aenv (Circ.inv b) = Circ.costN? n env aenv b := by
  simp only [Circ.costN?, if_pos h]

/-- …at the headline entry point. -/
theorem inv_cost_eq_body_cost (b : Circ) (h : b.revCostOk = true) :
    Circ.cost? env aenv (Circ.inv b) = Circ.cost? env aenv b :=
  inv_costs_the_body env aenv b 0 h

/-- …and the same on the parametric entry point, so the repair is not an artefact of the concrete
    walk. -/
theorem circCostSym?_inv_is_the_body (b : Circ) (h : b.revCostOk = true) :
    circCostSym? (Circ.inv b) env = circCostSym? b env := by
  show Circ.costSymN 0 (Circ.inv b) = Circ.costSymN 0 b
  simp only [Circ.costSymN, if_pos h]

/-- ⚠ **THE ATTRIBUTABLE NEGATIVE CONTROL — the guard is load-bearing, and it names its clause.**
    A NESTED `inv` fails `Circ.revCostOk`'s first clause (`Circ.reverse` PEELS an `.inv` node, so
    reversing it does not invert it), and both walks still refuse there.  So the widening is
    conditional, not unconditional: `some` is not handed out for every `inv`. -/
theorem nested_inv_still_has_no_cost (q : GExpr) :
    (Circ.inv (Circ.X q)).revCostOk = false
      ∧ Circ.cost? env aenv (Circ.inv (Circ.inv (Circ.X q))) = none
      ∧ circCostSym? (Circ.inv (Circ.inv (Circ.X q))) env = none :=
  ⟨rfl, rfl, rfl⟩

/-- ⚠ **THE SECOND ATTRIBUTABLE CONTROL — the ASCENDING-LOOP clause.**  A loop whose upper bound
    READS ITS OWN BINDER is the configuration at which reversal genuinely changes the tally
    (`ExF.loopWit_refutes_unconditional_reverse`: three Cliffords against two Cliffords and a T).
    `Circ.revCostOk` refuses it, so an `inv` over it has no cost — attributable to that clause and
    not to the `.inv` one, which this body passes. -/
theorem inv_over_a_self_reading_loop_has_no_cost :
    (Circ.forRange "v" (.lit 0) (.var "v") (Circ.Rz (.lit 0) (.var "v"))).revCostOk = false
      ∧ Circ.cost? env aenv
          (Circ.inv (Circ.forRange "v" (.lit 0) (.var "v") (Circ.Rz (.lit 0) (.var "v")))) = none :=
  ⟨rfl, rfl⟩

/-- ⚠⚠⚠ **THE PRICE OF THE WIDENING, COMPILED: `Circ.costN?` IS NO LONGER STABLE UNDER
    SUBSTITUTION AT `.inv`.**

    `Circ.revCostOk` reads the loop bounds' FREE VARIABLES, and substitution changes those.  Here a
    loop whose upper bound reads a name its own body rebinds is REFUSED; substituting that name
    away makes the very same node ACCEPTED.  So `(c[v ↦ e]).costN? env` can be `some` where
    `c.costN? ((v,e) :: env)` is `none`.

    ⇒ `ExF.costN?_substE_one` (`FormalRV/Lang/ExF_CallInvPrim.lean`) is FALSE at `.inv` as stated;
    its docstring records the repair (add `v ∉ binders c`) and why it was not taken there (that
    file does not build).  This theorem is the counterexample, in a file that does.

    ⚠ The failure is ONE-SIDED — the guard only ever becomes more permissive under substitution, so
    when both sides are `some` they agree, and no cost NUMBER in this tree is wrong because of it.
    What is lost is a domain equality, not a value. -/
theorem substE_can_unblock_the_inv_guard :
    let b : Circ := Circ.forRange "j" (.lit 0) (.var "x")
                      (Circ.forRange "x" (.lit 0) (.lit 2) (Circ.X (.lit 0)))
    b.revCostOk = false
      ∧ (b.substE [("x", GExpr.lit 3)]).revCostOk = true
      ∧ Circ.costN? 0 [] [] ((Circ.inv b).substE [("x", GExpr.lit 3)]) = some { cliff := 6 }
      ∧ Circ.costN? 0 [("x", (GExpr.lit 3).eval [] [])] [] (Circ.inv b) = none
      ∧ (GExpr.lit 3).freeVars [] = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The phase fixup touches the data band and nothing else — in particular it does NOT touch the
    ancilla, which is the second `W` clause ("the correction targets the ancilla, not the data")
    read on the phase half of the correction. -/
theorem mem_wires_phaseFixup_iff (dd nn x : Nat) :
    x ∈ Circ.wires env aenv (phaseFixup (.lit dd) (.lit nn)) ↔ ∃ k < nn, x = dd + k := by
  rw [phaseFixup, Circ.mem_wires_forRange_iff]
  simp only [Circ.Z, Circ.wires, GExpr.eval, List.find?, beq_self_eq_true, Option.map_some,
    Option.getD_some, Nat.zero_add, Nat.sub_zero, List.mem_singleton]

/-- **R — SPACE: ONE ANCILLA, REUSED.**  Every wire the gadget touches is a data wire of the band
    or the SINGLE ancilla `aa` — at every width.  That is the reuse claim: the ancilla count does
    not grow with the number of trips, so the footprint is `nn + 1`, not `2·nn`.  (Coverage — that
    the band really is touched — is `mem_wires_computeInto_iff` in §1; this is the confinement
    half, which is the one a space bound needs.) -/
theorem gadgetPaper_space (dd aa nn : Nat) (x : Nat)
    (hx : x ∈ Circ.wires env aenv (gadgetPaper (.lit dd) (.lit aa) (.lit nn))) :
    (∃ k < nn, x = dd + k) ∨ x = aa := by
  rw [gadgetPaper_split, Circ.wires_seq, List.mem_append, mem_wires_computeInto_iff] at hx
  rcases hx with ⟨k, hk, hkx⟩ | hx
  · rcases hkx with rfl | rfl
    · exact Or.inl ⟨k, hk, rfl⟩
    · exact Or.inr rfl
  · rw [uncomputeBlock, Circ.wires_seq, List.mem_append, Circ.wires_seq, List.mem_append] at hx
    rcases hx with h | h | h
    · simp only [Circ.wires, GExpr.eval, List.mem_singleton] at h
      exact Or.inr h
    · simp only [Circ.wires, GExpr.eval, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact Or.inr rfl
    · rw [show Circ.wires env aenv
              (Circ.cif (.lit aa) (phaseFixup (.lit dd) (.lit nn) ⨾ Circ.X (.lit aa)))
            = aa :: Circ.wires env aenv (phaseFixup (.lit dd) (.lit nn) ⨾ Circ.X (.lit aa))
          from rfl, List.mem_cons, Circ.wires_seq, List.mem_append,
        mem_wires_phaseFixup_iff] at h
      rcases h with rfl | ⟨k, hk, rfl⟩ | h
      · exact Or.inr rfl
      · exact Or.inl ⟨k, hk, rfl⟩
      · simp only [Circ.wires, GExpr.eval, List.mem_singleton] at h
        exact Or.inr h

/-- **R — DEPTH, THE PART THAT IS ABOUT PARALLELISM.**  The `nn` conditional `Z`s of the fixup act
    on PAIRWISE DISJOINT wires, so they occupy ONE layer however wide the band is.  This is the
    B1-style disjointness obligation, discharged on the fixup's own cells. -/
theorem fixup_cells_wire_disjoint (dd i j : Nat) (hij : i ≠ j) :
    ∀ x, x ∈ Circ.wires env aenv (Circ.Z (.lit (dd + i))) →
      x ∉ Circ.wires env aenv (Circ.Z (.lit (dd + j))) := by
  intro x hx hx'
  simp only [Circ.Z, Circ.wires, GExpr.eval, List.mem_singleton] at hx hx'
  omega

end Resource

/-! ## §7. NON-VACUITY, AND THE CONFIGURATION WHERE THE SPEC IS FALSE

`N` demands a state the gadget MOVES and a named configuration where the claim FAILS.  Both are
here, and the failing configuration is the spec's own: `Circ.mz` — Z-basis measure-and-reset with
no `H` and no phase repair. -/

section NonVacuity

variable {dim a : Nat}

/-- The branch amplitude is not zero — so `uncompute_nd`'s `out = hc • ψ` is a claim that the
    output IS the input, not a disguised "the output vanishes". -/
theorem hc_ne_zero : (hc : ℂ) ≠ 0 := by
  rw [hc]
  have h2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  simp [h2]

/-- **THE STATE THE GADGET MOVES.**  Before the uncompute the ancilla is DIRTY: its `|1⟩`
    component is `E1` of the data — nonzero exactly when the computed function is not identically
    zero on the input's support.  After it, `uncompute_A` says that component is `0`.  The pair is
    the `N` "moves" obligation. -/
theorem uncompute_moves (S : UncomputeSpec dim a) (ψ : StateVec dim)
    (hclean : pad_u dim a proj0 * ψ = ψ) :
    pad_u dim a proj1 * (S.V * ψ) = S.E1 * (pad_u dim a k10 * ψ) := by
  have hVψ : S.V * ψ = (S.V * pad_u dim a proj0) * ψ := by rw [Matrix.mul_assoc, hclean]
  rw [hVψ, ← Matrix.mul_assoc, compute_branch1_pre, Matrix.mul_assoc]

/-- **THE NAIVE GADGET'S TWO BRANCHES, AS OPERATORS.**  `Circ.mz` on an ancilla that holds `f` of
    the data: outcome `0` applies `E0` to the data and outcome `1` applies `E1`.  It PROJECTS the
    data — at every width, and stated with no reference to any particular `f`.  (Ex3 proved this
    at one data wire, in the deferred picture; this is the same fact for the real circuit at every
    width.) -/
theorem naive_branch0_op (S : UncomputeSpec dim a) :
    pad_u dim a proj0 * (S.V * pad_u dim a proj0) = S.E0 * pad_u dim a proj0 :=
  compute_branch0_pre S

theorem naive_branch1_op (S : UncomputeSpec dim a) :
    pad_u dim a σx * (pad_u dim a proj1 * (S.V * pad_u dim a proj0))
      = S.E1 * pad_u dim a proj0 := by
  rw [compute_branch1_pre, ← Matrix.mul_assoc, ← S.comm_E1, Matrix.mul_assoc, pad_u_mul_pad_u,
    Ex3.σx_mul_k10]

/-- **★★★ THE SPEC IS FALSE AT `Circ.mz` — UNCONDITIONALLY, AND WITHOUT A CONCRETE STATE.**

    Suppose the naive gadget's two outcomes acted identically on every input with a clean ancilla —
    which is what `S` ("the gadget acts as `1_data ⊗ |0⟩⟨0|_a`") asserts.  Then EVERY such input is
    the zero vector: the precondition would have no nonzero solutions, so there is no state on
    which the claim could be tested.

    Contrapositive, and this is the honest reading: for any nonzero state with a clean ancilla, the
    Z-basis measure-and-reset acts DIFFERENTLY on the two outcomes — its action depends on the
    measurement result, so it measures the data.  That is `SPECS.md` §C1's own named
    counterexample, proved rather than asserted, at every width and at abstract `dim`.

    The proof uses only `(E0 − E1)² = 1`: the phase is an involution, hence invertible, hence
    cannot annihilate a nonzero vector. -/
theorem naive_S_fails (S : UncomputeSpec dim a)
    (hagree : ∀ ψ : StateVec dim, pad_u dim a proj0 * ψ = ψ →
      pad_u dim a proj0 * (S.V * ψ) = pad_u dim a σx * (pad_u dim a proj1 * (S.V * ψ)))
    (ψ : StateVec dim) (hclean : pad_u dim a proj0 * ψ = ψ) : ψ = 0 := by
  have h := hagree ψ hclean
  have hVψ : S.V * ψ = (S.V * pad_u dim a proj0) * ψ := by rw [Matrix.mul_assoc, hclean]
  rw [hVψ] at h
  have h0 := naive_branch0_op S
  have h1 := naive_branch1_op S
  simp only [← Matrix.mul_assoc] at h h0 h1
  rw [h0, h1] at h
  -- `(E0 − E1) ψ = 0`, and `E0 − E1` is an involution
  have hz : (S.E0 - S.E1) * ψ = 0 := by
    rw [Matrix.sub_mul]
    have e0 : S.E0 * ψ = S.E0 * pad_u dim a proj0 * ψ := by
      rw [Matrix.mul_assoc, hclean]
    have e1 : S.E1 * ψ = S.E1 * pad_u dim a proj0 * ψ := by
      rw [Matrix.mul_assoc, hclean]
    rw [e0, e1, h, sub_self]
  calc ψ = (1 : Square dim) * ψ := by rw [Matrix.one_mul]
    _ = ((S.E0 - S.E1) * (S.E0 - S.E1)) * ψ := by rw [S.sq_eq]
    _ = (S.E0 - S.E1) * ((S.E0 - S.E1) * ψ) := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hz, Matrix.mul_zero]

/-- **AND THE PHASE FIXUP IS LOAD-BEARING.**  Drop it (keep the `H` and the reset) and the
    outcome-`1` branch produces `hc • ((E0 − E1) ψ)` where the full gadget produces `hc • ψ`.  The
    two agree for every clean input only if the phase acts as the identity there — i.e. only if
    the ancilla never got dirty.  So `S` is false for the H-but-no-repair gadget too, and the
    correction is not decoration. -/
theorem no_fixup_branch1_op (S : UncomputeSpec dim a) :
    pad_u dim a σx * (pad_u dim a proj1 * (pad_u dim a hMatrix * (S.V * pad_u dim a proj0)))
      = hc • ((S.E0 - S.E1) * pad_u dim a proj0) := by
  have inner : pad_u dim a proj1 * (pad_u dim a hMatrix * (S.V * pad_u dim a proj0))
      = hc • ((S.E0 - S.E1) * pad_u dim a k10) := by
    rw [S.compute, Matrix.mul_add, Matrix.mul_add,
      pull S.E0 S.comm_E0, pull S.E1 S.comm_E1,
      proj1_mul_hMatrix_mul_proj0, proj1_mul_hMatrix_mul_k10,
      pad_u_smul, pad_u_neg, pad_u_smul, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_smul,
      Matrix.sub_mul, smul_sub, ← sub_eq_add_neg]
  rw [inner, Matrix.mul_smul, comm_phase S k10, ← Matrix.mul_assoc, pad_u_mul_pad_u,
    Ex3.σx_mul_k10, ← comm_phase S proj0]

/-- **THE DEGENERATE CONFIGURATION, NAMED.**  At width `0` the compute writes nothing: `E1 = 0`,
    the ancilla is never dirty, and the gadget is `hc` times the identity.  Every claim above is
    true there and says nothing — which is why the width is quantified. -/
theorem band_zero_degenerate (dim d a : Nat) :
    bandE dim d 0 = (1, 0) ∧ bandV dim d a 0 = 1 ∧ bandZ dim d 0 = 1 :=
  ⟨rfl, rfl, rfl⟩

end NonVacuity


/-! ## §8. WHAT IS AND IS NOT CLOSED

**CLOSED, ∀-parametrically.**

* `W` — `mem_wires_computeInto_iff` (an iff: coverage and confinement) and
  `mem_wires_phaseFixup_iff` turn the two `W` clauses into statements about the program's own
  wire set; the disjointness hypothesis they justify (`∀ k < nn, dd + k ≠ aa`) is carried
  explicitly through `bandSpec` and `gadgetPaper_C_spec`.
* `S` and `A` — `gadgetPaper_C_spec`, on the canonical path (`elabAt`, then `Circ.toBaseCom`,
  then the shipped `c_eval`), for every `dim`, every band base, every ancilla, every offset and
  EVERY WIDTH, on the real `measure`+`cif` program: the gadget is the IDENTITY channel on
  clean-ancilla inputs.  The per-outcome pure-state form (`branch0_op` / `branch1_op`) is proved
  too, and needs no deferral.  No partial trace, no legacy rail.
* `R` — `gadgetPaper_R_count` (exact cost at every width), `gadgetPaper_R_measure_one`,
  `uncompute_cheaper_than_reverse` (the ★ obligation), `gadgetPaper_space` (one ancilla, reused).
* `N` — `naive_S_fails` (the spec's own named counterexample, unconditional),
  `no_fixup_branch1_op` (the repair is load-bearing), `uncompute_moves` (the state moved),
  `hc_ne_zero` (the claim is not "the output vanishes"), `band_zero_degenerate` (the named
  degenerate configuration), and `bandSpec` itself (the §2 hypothesis bundle is INHABITED at
  every width — without it every §2 theorem would be about an empty class).

**NOT CLOSED — reported, not worked around.**

1. **PATH GAP: `Circ` has no all-gate circuit depth.**  The only depth in the tree,
   `Shor.Program.Layering.toffoliDepth`, counts TOFFOLI layers and explicitly gives Cliffords no
   layer.  This gadget contains zero Toffolis (`gadgetPaper_R_count`: `toff = 0`), so its depth is
   identically `0` on the only instrument available — i.e. the spec's "measurement depth 1" cannot
   be *measured* here, only bounded by the measurement COUNT (`gadgetPaper_R_measure_one`) and
   supported by the disjointness/commutation facts (`fixup_cells_wire_disjoint`,
   `bandZ_comm`).  Closing it means adding a per-class layering to `Layering.lean`; that is a
   MERGE into the resource path, not a rail.

2. **SPEC DEVIATION (reported at `uncomputeBlock_R_count`).**  `SPECS.md` §C1's `R` line says
   "1 measurement + 1 conditional Clifford".  The measurement count is exact; the conditional
   Clifford count is `nn + 1` (one phase repair per data wire the ancilla depended on, plus the
   reset), so the spec's constant is right only at `nn = 0`.  Proved here is the ∀-`nn` count.

3. **CLOSED 2026-08-16 — `costN?_reverse` exists (`ExF_CallInvPrim.lean` §D.4) and the cost walk
   now consults it.**  `Circ.costN?`'s `.inv` arm charges the body's tally under `Circ.revCostOk`
   (`GateLang.lean` §8b/§9), so `Circ.inv b` is an instance of the `r` that
   `uncompute_cheaper_than_reverse` quantifies over rather than the excluded case it was written
   around.  `inv_costs_the_body` / `circCostSym?_inv_is_the_body` record the repair;
   `nested_inv_still_has_no_cost` and `inv_over_a_self_reading_loop_has_no_cost` are the two
   attributable negative controls, one per clause of the guard.

4. **The compute stage of the WITNESS is the parity ladder.**  §2 is stated at an abstract
   compute and covers every boolean `f`; §3 discharges the bundle for `f = parity`.  A different
   `f` needs its own instance of `UncomputeSpec` — the theorem does not need re-proving, only
   re-instantiating.

## §9. Verifier gate — every public declaration of this module -/

end FormalRV.Lang.ExC

#verify_clean FormalRV.Lang.ExC.UncomputeSpec
#verify_clean FormalRV.Lang.ExC.uncomputeCom
#verify_clean FormalRV.Lang.ExC.uncomputeBlock
#verify_clean FormalRV.Lang.ExC.bandZ
#verify_clean FormalRV.Lang.ExC.bandE
#verify_clean FormalRV.Lang.ExC.bandV
#verify_clean FormalRV.Lang.ExC.comChain
#verify_clean FormalRV.Lang.ExC.matChain
#verify_clean FormalRV.Lang.ExC.elab_gadgetPaper
#verify_clean FormalRV.Lang.ExC.mem_wires_computeInto_iff
#verify_clean FormalRV.Lang.ExC.branch0_op
#verify_clean FormalRV.Lang.ExC.branch1_op
#verify_clean FormalRV.Lang.ExC.compute_branch0_pre
#verify_clean FormalRV.Lang.ExC.compute_branch1_pre
#verify_clean FormalRV.Lang.ExC.comm_phase
#verify_clean FormalRV.Lang.ExC.hc_mul_conj
#verify_clean FormalRV.Lang.ExC.uncompute_channel
#verify_clean FormalRV.Lang.ExC.c_eval_comChain
#verify_clean FormalRV.Lang.ExC.uncompute_A
#verify_clean FormalRV.Lang.ExC.uncompute_S
#verify_clean FormalRV.Lang.ExC.proj0_sub_proj1
#verify_clean FormalRV.Lang.ExC.bandZ_comm
#verify_clean FormalRV.Lang.ExC.bandZ_sq
#verify_clean FormalRV.Lang.ExC.bandE_sum
#verify_clean FormalRV.Lang.ExC.bandE_diff
#verify_clean FormalRV.Lang.ExC.bandE_comm
#verify_clean FormalRV.Lang.ExC.bandV_compute
#verify_clean FormalRV.Lang.ExC.bandSpec
#verify_clean FormalRV.Lang.ExC.bandSpec_E0
#verify_clean FormalRV.Lang.ExC.bandSpec_E1
#verify_clean FormalRV.Lang.ExC.bandSpec_V
#verify_clean FormalRV.Lang.ExC.matChain_eq_bandV
#verify_clean FormalRV.Lang.ExC.matChain_eq_bandZ
#verify_clean FormalRV.Lang.ExC.toBaseCom_unrollAsc
#verify_clean FormalRV.Lang.ExC.rotation_negPi
#verify_clean FormalRV.Lang.ExC.uc_eval_Z
#verify_clean FormalRV.Lang.ExC.toBaseCom_elab_gadgetPaper
#verify_clean FormalRV.Lang.ExC.gadgetPaper_C_spec
#verify_clean FormalRV.Lang.ExC.gadgetPaper_split
#verify_clean FormalRV.Lang.ExC.cost_seq
#verify_clean FormalRV.Lang.ExC.cost_computeInto
#verify_clean FormalRV.Lang.ExC.cost_phaseFixup
#verify_clean FormalRV.Lang.ExC.uncomputeBlock_R_count
#verify_clean FormalRV.Lang.ExC.gadgetPaper_R_count
#verify_clean FormalRV.Lang.ExC.gadgetPaper_R_measure_one
#verify_clean FormalRV.Lang.ExC.uncompute_cheaper_than_reverse
#verify_clean FormalRV.Lang.ExC.inv_costs_the_body
#verify_clean FormalRV.Lang.ExC.inv_cost_eq_body_cost
#verify_clean FormalRV.Lang.ExC.circCostSym?_inv_is_the_body
#verify_clean FormalRV.Lang.ExC.nested_inv_still_has_no_cost
#verify_clean FormalRV.Lang.ExC.substE_can_unblock_the_inv_guard
#verify_clean FormalRV.Lang.ExC.inv_over_a_self_reading_loop_has_no_cost
#verify_clean FormalRV.Lang.ExC.mem_wires_phaseFixup_iff
#verify_clean FormalRV.Lang.ExC.gadgetPaper_space
#verify_clean FormalRV.Lang.ExC.fixup_cells_wire_disjoint
#verify_clean FormalRV.Lang.ExC.hc_ne_zero
#verify_clean FormalRV.Lang.ExC.uncompute_moves
#verify_clean FormalRV.Lang.ExC.naive_branch0_op
#verify_clean FormalRV.Lang.ExC.naive_branch1_op
#verify_clean FormalRV.Lang.ExC.naive_S_fails
#verify_clean FormalRV.Lang.ExC.no_fixup_branch1_op
#verify_clean FormalRV.Lang.ExC.band_zero_degenerate
