/-
  FormalRV.PPM.Proofs.MeasPChannel
  ────────────────────────────────
  **THE COMPILED PAULI-PRODUCT MEASUREMENT *IS* THE IDEAL ONE — AS A CHANNEL, AT GENERAL `dim`.**

  ## WHY THIS FILE EXISTS

  Every unit of `10_DJ.qppm` and `20_Grover.qppm` except `mz` is a chain of `quarterRot` gadgets,
  and every `quarterRot` opens with a JOINT measurement `measure Z q[Q] Z anc[0] -> m[k]`.  Three
  separate notes in this tree record the same blocker in three wordings —

  * `QuarterRotLift` §4: *"convert §3's four VECTOR identities into a statement about `c_eval`
    (a density channel), then lift the wires … the vector→channel half does not exist"*;
  * `CheckQppmObligations` §2: *"(b2) is open at the MULTI-FACTOR axis, i.e. for every unit
    containing a `CX`"*;
  * `Obligation.lean` §3's table: *"(b2) … ⚠ the MULTI-FACTOR axis (`Z⊗X`, i.e. every `CX`) is
    numeric-only"*.

  ⚠⚠ **AND ALL THREE ARE ABOUT A GADGET THAT DOES NOT EXIST AT THE `Com` LAYER.**  `toCircFresh`
  does NOT lower a product measurement to a four-branch `Fin 4` object.  Measured
  (`ToCirc.measPCircAtWire`, and dumped from the artifact itself in §1): it lowers to

      basis-change ; CX q₁→measAnc ; CX q₂→measAnc ; measure measAnc ; CX q₂→measAnc ; CX q₁→measAnc ; un-basis-change

  — `MeasBridge` §2's one-rung shape with MORE RUNGS.  So the missing bridge is a LADDER argument
  over `c_eval`, not a lift of the 4×4 amplitude theorems, and `PauliProjectors` §9–§12 has already
  done the operator half at general `dim`.  This file spends it: §3 is the channel identity.

  ## WHAT IS PROVED

      c_eval ⟦measure Z q[Q] Z anc[A] -> m[R]⟧ ρ
        =  X_R (Π₁ ρ Π₁) X_R  +  Π₀ ρ Π₀        with Π = the eigenprojectors of Z_Q·Z_A

  at ARBITRARY `dim` and arbitrary distinct wires, for any ρ whose parity ancilla is clean.  That
  is: **the compiler's ladder gadget is the textbook non-destructive projective measurement of the
  axis the source names, with the outcome recorded on the `m` wire.**

  ⚠ THE `CleanAt` HYPOTHESIS IS LOAD-BEARING AND NOT COSMETIC.  §9's conjugation leaves the ladder
  measuring `Z_Q·Z_A·Z_M`, one factor MORE than the gadget names; the extra factor drops only on a
  `measAnc` in `|0⟩`.  On a `|1⟩` ancilla the recorded bit is complemented and every downstream
  `when m[k]` takes the wrong branch.

  ## ⚠ WHAT IS **NOT** PROVED HERE

  * Not the whole `quarterRot`.  A quarter rotation is this measurement, then an `X`-axis one on the
    ancilla, then two `when`-corrections; §4 does the second measurement, the four-branch assembly
    is still owed.
  * Not `nparH`, and not any `.qppm` row.  This is a LEAF identity — the one every row needs, and
    the one none of them could have.
-/
import FormalRV.PPM.Proofs.PauliProjectors
import FormalRV.QParamPPM.ToCirc
-- ⚠ for `pad_u_apply` alone — §5's anti-vacuity control reads a matrix ENTRY, which is the only
--   way to show two padded axes are different operators rather than one wearing two names.
import FormalRV.Shor.ShiftBaseCom

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace FormalRV.PPM.Proofs.MeasPChannel

open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)
open FormalRV.BQAlgo
open Matrix
open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CoherentPPM
open FormalRV.QParamPPM.ToCirc
open FormalRV.PPM.Proofs.MeasBridge
open FormalRV.PPM.Proofs.PauliProjectors
open FormalRV.PPM.Prog (PKind)
open FormalRV.Shor.ShiftBaseCom (pad_u_apply bitAt)

/-! ## §1 ★★★★ THE LEAF, AND ITS COMPILATION — pinned against the compiler, not transcribed

★ `measP2Leaf` is the FIRST measurement of every `quarterRot` gadget in the corpus: the joint axis
`Z q[·] ⊗ Z anc[0]`, recorded on `m[0]`.  §1's two pins say the `Circ` below really is what
`toCircFresh` emits for it, so §3 is a theorem about the compiler's output. -/

/-- The joint-axis `measP` leaf, with the data wire left as a parameter. -/
def measP2Leaf (q : GExpr) : PPMSymN :=
  .measP [ { qubit := q,      kind := PKind.z, reg := PReg.q }
         , { qubit := .lit 0, kind := PKind.z, reg := PReg.anc } ]
         { idx := .lit 0, reg := CReg.m }

/-- The `Circ` the compiler emits for it — `skip`s and all.  ⚠ THE RESIDUE IS KEPT ON PURPOSE:
dropping the `skip`s here would make §1's pin a theorem about a tidied-up circuit. -/
def measP2Circ (ab mb an q : GExpr) : Circ :=
  -- `measPCircAtWire` = `.seq pre (.seq lad (.seq (.measure …) (.seq unl post)))`
  .seq (.seq (.seq .skip .skip) .skip)                                            -- pre
    (.seq (.seq (.seq .skip (.CX (.add (.lit 0) q) an)) (.CX (.add ab (.lit 0)) an))  -- lad
      (.seq (.measure an (.add mb (.lit 0)))
        (.seq
          (.seq (.seq .skip (.CX (.add ab (.lit 0)) an)) (.CX (.add (.lit 0) q) an))  -- unl
          (.seq (.seq .skip .skip) .skip))))                                       -- post

/-- ★★★ **THE PIN** — the compiler's own output, by `rfl`. -/
theorem measP2Leaf_toCirc (ab mb an q : GExpr) :
    toCircFresh ab mb an (measP2Leaf q) = some (measP2Circ ab mb an q) := by rfl

/-! ## §2 THE `Com` THE `Circ` LOWERS TO -/

/-- ★★ **THE COMPILED JOINT MEASUREMENT AT THE `Com` LAYER.**  `Q` the data wire, `A` the `|Y+⟩`
resource ancilla, `M` the parity ancilla the ladder borrows, `R` the record wire.

⚠ THE `Com.cskip`s ARE THE COMPILER'S AND ARE KEPT.  They cost nothing (`c_eval` kills them by
`rfl`) and their presence is what makes §3 quotable against `measP2_lower`. -/
noncomputable def measP2Com (dim Q A M R : Nat) : BaseCom dim :=
  Com.useq (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip)
    (Com.useq
      (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT Q M)))
                (Com.embedU (BaseUCom.CNOT A M)))
      (Com.useq (Com.meas M (Com.embedU (BaseUCom.X R)) Com.cskip)
        (Com.useq
          (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT A M)))
                    (Com.embedU (BaseUCom.CNOT Q M)))
          (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip))))

/-- ★★★ **THE LOWERING.**  ⚠ `Nat.zero_add`, NOT `rfl`: `toCircFresh` wraps the data wire as
`add (lit 0) q` (the unsimplified placement offset) and `Nat.add` recurses on its SECOND argument,
so `0 + x` does not reduce.  The ancilla and record wires carry `add · (lit 0)`, which DOES. -/
theorem measP2_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab mb an q : GExpr) :
    (measP2Circ ab mb an q).toBaseCom aenv dim env 0
      = some (measP2Com dim (q.eval env aenv) (ab.eval env aenv)
                (an.eval env aenv) (mb.eval env aenv)) := by
  show some (measP2Com dim (0 + (0 + q.eval env aenv)) (0 + (ab.eval env aenv + 0))
              (0 + an.eval env aenv) (mb.eval env aenv + 0)) = _
  simp only [Nat.zero_add, Nat.add_zero]

/-! ## §3 ★★★★★★ **THE CHANNEL IDENTITY** -/

/-- ★★★★ **THE IDEAL NON-DESTRUCTIVE MEASUREMENT OF AN AXIS, WITH THE OUTCOME RECORDED.**

⚠ WRITTEN AS A SUPEROPERATOR AND NOT AS A `BaseCom`, AND THAT IS FORCED: **`Com.meas` TAKES ONE
WIRE INDEX** (`Core/QuantumGate.lean:241`).  There is no product measurement in `Com` at all, so
"the ideal gadget" has no `Com` form to compare against and the honest statement is the channel. -/
noncomputable def axisMeasWrite (dim R : Nat) (P : SAInv dim) (ρ : DensityMat dim) :
    DensityMat dim :=
  pad_u dim R σx * (P.proj true * ρ * P.proj true) * pad_u dim R σx
    + P.proj false * ρ * P.proj false

/-- `Z_a·Z_b` and `Z_b·Z_a` are the same axis — needed because the ladder argument naturally
produces the factors in the order the UNLATCH visits them. -/
theorem padZZ_swap_op (dim a b : Nat) (ha : a < dim) (hb : b < dim) (hab : a ≠ b) :
    (padZZ dim b a hb ha (Ne.symm hab)).op = (padZZ dim a b ha hb hab).op :=
  pad_u_disjoint_comm dim b a σz σz hb ha (Ne.symm hab)

/-- ★★★★★★ **THE COMPILED LADDER GADGET IS THE PROJECTIVE MEASUREMENT OF `Z_Q·Z_A`.**

Every hypothesis is a wire-distinctness side condition of the kind the parser's own `checkFile`
enforces, plus the ONE physical precondition — the parity ancilla starts clean.

★ THE PROOF SPENDS `PauliProjectors` §9–§12 AND ADDS ONLY `c_eval` BOOKKEEPING.  The two facts that
are not bookkeeping are already there: the ladder conjugates `measAnc`'s projector onto
`Z_Q·Z_A·Z_M` (§9), and the `Z_M` factor collapses on a clean ancilla (§10).

⚠ **THE LADDER AND THE UNLATCH ARE APPLIED IN OPPOSITE ORDERS**, so the branch operator the circuit
builds is `(U₁U₂) Π^M_b (U₂U₁)` — the MIRROR of what `ladder2_branch_conj` states.  It is reached by
instantiating that lemma at the SWAPPED wire pair `(A, Q)` rather than by a commutation lemma; the
axis then comes out as `Z_A·Z_Q`, which `padZZ_swap_op` turns back. -/
theorem measP2_channel (dim Q A M R : Nat)
    (hQ : Q < dim) (hA : A < dim) (hM : M < dim) (hR : R < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hAM : A ≠ M)
    (hRQ : R ≠ Q) (hRA : R ≠ A) (hRM : R ≠ M)
    (ρ : DensityMat dim) (hρ : CleanAt dim M ρ) :
    c_eval (measP2Com dim Q A M R) ρ
      = axisMeasWrite dim R (padZZ dim Q A hQ hA hQA) ρ := by
  -- ── the two ladder rungs, as matrices ────────────────────────────────────────────────────
  have hHQ : (ueval_cnot dim Q M)ᴴ = ueval_cnot dim Q M := cnot_herm dim Q M hQ hM hQM
  have hHA : (ueval_cnot dim A M)ᴴ = ueval_cnot dim A M := cnot_herm dim A M hA hM hAM
  have hSQ : ueval_cnot dim Q M * ueval_cnot dim Q M = 1 := by
    have h := ueval_cnot_unitary dim Q M hQ hM hQM; rwa [hHQ] at h
  have hSA : ueval_cnot dim A M * ueval_cnot dim A M = 1 := by
    have h := ueval_cnot_unitary dim A M hA hM hAM; rwa [hHA] at h
  have hXh : (pad_u dim R σx)ᴴ = pad_u dim R σx := by
    rw [pad_u_conjTranspose]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  have hPh : ∀ (w : Nat) (b : Bool), (BaseUCom.proj w dim b)ᴴ = BaseUCom.proj w dim b := by
    have hp0 : (proj0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.conjTranspose_apply]
    have hp1 : (proj1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, Matrix.conjTranspose_apply]
    intro w b; cases b <;> simp [BaseUCom.proj, pad_u_conjTranspose, hp0, hp1]
  -- ── the three `c_eval` steps ─────────────────────────────────────────────────────────────
  have hcQ : ∀ σ : DensityMat dim,
      c_eval (Com.embedU (BaseUCom.CNOT Q M) : BaseCom dim) σ
        = ueval_cnot dim Q M * σ * ueval_cnot dim Q M := by
    intro σ
    show ueval_cnot dim Q M * σ * (ueval_cnot dim Q M)ᴴ = _
    rw [hHQ]
  have hcA : ∀ σ : DensityMat dim,
      c_eval (Com.embedU (BaseUCom.CNOT A M) : BaseCom dim) σ
        = ueval_cnot dim A M * σ * ueval_cnot dim A M := by
    intro σ
    show ueval_cnot dim A M * σ * (ueval_cnot dim A M)ᴴ = _
    rw [hHA]
  have hmeas : ∀ σ : DensityMat dim,
      c_eval (Com.meas M (Com.embedU (BaseUCom.X R)) Com.cskip) σ
        = pad_u dim R σx
            * (BaseUCom.proj M dim true * σ * BaseUCom.proj M dim true) * pad_u dim R σx
          + BaseUCom.proj M dim false * σ * BaseUCom.proj M dim false := by
    intro σ
    show c_eval (Com.embedU (BaseUCom.X R) : BaseCom dim)
          (BaseUCom.proj M dim true * σ * (BaseUCom.proj M dim true)ᴴ)
        + (BaseUCom.proj M dim false * σ * (BaseUCom.proj M dim false)ᴴ) = _
    rw [hPh M true, hPh M false]
    show uc_eval (BaseUCom.X R : BaseUCom dim)
          * (BaseUCom.proj M dim true * σ * BaseUCom.proj M dim true)
          * (uc_eval (BaseUCom.X R : BaseUCom dim))ᴴ + _ = _
    rw [uc_eval_X_pad, hXh]
  -- ── the record write commutes with both rungs ───────────────────────────────────────────
  have hXU1 : pad_u dim R σx * ueval_cnot dim Q M
      = ueval_cnot dim Q M * pad_u dim R σx :=
    padX_comm_cnot dim Q M R hQ hM hR hRQ hRM
  have hXU2 : pad_u dim R σx * ueval_cnot dim A M
      = ueval_cnot dim A M * pad_u dim R σx :=
    padX_comm_cnot dim A M R hA hM hR hRA hRM
  -- ── the branch operator, once, for both outcomes ────────────────────────────────────────
  have hL : (ueval_cnot dim A M * ueval_cnot dim Q M)
      * (ueval_cnot dim Q M * ueval_cnot dim A M) = 1 := by
    calc (ueval_cnot dim A M * ueval_cnot dim Q M)
            * (ueval_cnot dim Q M * ueval_cnot dim A M)
        = ueval_cnot dim A M
            * ((ueval_cnot dim Q M * ueval_cnot dim Q M) * ueval_cnot dim A M) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSQ, Matrix.one_mul, hSA]
  have hR' : (ueval_cnot dim Q M * ueval_cnot dim A M)
      * (ueval_cnot dim A M * ueval_cnot dim Q M) = 1 := by
    calc (ueval_cnot dim Q M * ueval_cnot dim A M)
            * (ueval_cnot dim A M * ueval_cnot dim Q M)
        = ueval_cnot dim Q M
            * ((ueval_cnot dim A M * ueval_cnot dim A M) * ueval_cnot dim Q M) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSA, Matrix.one_mul, hSQ]
  have hH : (ueval_cnot dim Q M * ueval_cnot dim A M)ᴴ
      = ueval_cnot dim A M * ueval_cnot dim Q M := by
    rw [Matrix.conjTranspose_mul, hHQ, hHA]
  have hbranch : ∀ b : Bool,
      ueval_cnot dim Q M
          * (ueval_cnot dim A M
              * (BaseUCom.proj M dim b
                  * (ueval_cnot dim A M
                      * (ueval_cnot dim Q M * ρ * ueval_cnot dim Q M) * ueval_cnot dim A M)
                  * BaseUCom.proj M dim b)
              * ueval_cnot dim A M)
          * ueval_cnot dim Q M
        = (padZZ dim Q A hQ hA hQA).proj b * ρ * (padZZ dim Q A hQ hA hQA).proj b := by
    intro b
    have key := ladder2_branch_conj dim A Q M hA hQ hM hAM hQM (Ne.symm hQA) b ρ hρ hL hR' hH
    have hcong : (padZZ dim A Q hA hQ (Ne.symm hQA)).proj b = (padZZ dim Q A hQ hA hQA).proj b :=
      proj_congr _ _ (padZZ_swap_op dim Q A hQ hA hQA) b
    rw [hcong] at key
    calc ueval_cnot dim Q M
            * (ueval_cnot dim A M
                * (BaseUCom.proj M dim b
                    * (ueval_cnot dim A M
                        * (ueval_cnot dim Q M * ρ * ueval_cnot dim Q M) * ueval_cnot dim A M)
                    * BaseUCom.proj M dim b)
                * ueval_cnot dim A M)
            * ueval_cnot dim Q M
        = ((ueval_cnot dim Q M * ueval_cnot dim A M) * BaseUCom.proj M dim b
              * (ueval_cnot dim A M * ueval_cnot dim Q M)) * ρ
            * ((ueval_cnot dim Q M * ueval_cnot dim A M) * BaseUCom.proj M dim b
              * (ueval_cnot dim A M * ueval_cnot dim Q M)) := by
          simp only [Matrix.mul_assoc]
      _ = _ := key
  -- ── the record write floats out of the conjugation ───────────────────────────────────────
  have hfloat : ∀ Z : Square dim,
      ueval_cnot dim Q M
          * (ueval_cnot dim A M * (pad_u dim R σx * Z * pad_u dim R σx) * ueval_cnot dim A M)
          * ueval_cnot dim Q M
        = pad_u dim R σx
            * (ueval_cnot dim Q M * (ueval_cnot dim A M * Z * ueval_cnot dim A M)
                * ueval_cnot dim Q M)
            * pad_u dim R σx := by
    intro Z
    have e1 : ueval_cnot dim Q M * ueval_cnot dim A M * pad_u dim R σx
        = pad_u dim R σx * ueval_cnot dim Q M * ueval_cnot dim A M := by
      rw [Matrix.mul_assoc, ← hXU2, ← Matrix.mul_assoc, ← hXU1]
    have e2 : pad_u dim R σx * ueval_cnot dim A M * ueval_cnot dim Q M
        = ueval_cnot dim A M * ueval_cnot dim Q M * pad_u dim R σx := by
      rw [hXU2, Matrix.mul_assoc, hXU1, ← Matrix.mul_assoc]
    calc ueval_cnot dim Q M
            * (ueval_cnot dim A M * (pad_u dim R σx * Z * pad_u dim R σx) * ueval_cnot dim A M)
            * ueval_cnot dim Q M
        = (ueval_cnot dim Q M * ueval_cnot dim A M * pad_u dim R σx) * Z
            * (pad_u dim R σx * ueval_cnot dim A M * ueval_cnot dim Q M) := by
          simp only [Matrix.mul_assoc]
      _ = (pad_u dim R σx * ueval_cnot dim Q M * ueval_cnot dim A M) * Z
            * (ueval_cnot dim A M * ueval_cnot dim Q M * pad_u dim R σx) := by
          rw [e1, e2]
      _ = pad_u dim R σx
            * (ueval_cnot dim Q M * (ueval_cnot dim A M * Z * ueval_cnot dim A M)
                * ueval_cnot dim Q M)
            * pad_u dim R σx := by
          simp only [Matrix.mul_assoc]
  -- ── assembly ─────────────────────────────────────────────────────────────────────────────
  show c_eval (Com.embedU (BaseUCom.CNOT Q M) : BaseCom dim)
        (c_eval (Com.embedU (BaseUCom.CNOT A M) : BaseCom dim)
          (c_eval (Com.meas M (Com.embedU (BaseUCom.X R)) Com.cskip)
            (c_eval (Com.embedU (BaseUCom.CNOT A M) : BaseCom dim)
              (c_eval (Com.embedU (BaseUCom.CNOT Q M) : BaseCom dim) ρ)))) = _
  rw [hcQ ρ, hcA _, hmeas _, hcA _, hcQ _]
  -- the outer conjugation distributes over the two branches
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
  rw [hfloat _, hbranch true, hbranch false]
  rfl

#print axioms measP2_lower
#print axioms measP2_channel


/-! ## §4 ⚠⚠ THE ANTI-VACUITY END

★ Two things could make §3 empty: the precondition could be uninhabited, and the right-hand side
could secretly be the identity channel (in which case "the compiled gadget measures" would be an
empty claim).  Neither is. -/

/-- ⚠ THE PRECONDITION IS INHABITED — by the ancilla projector itself, i.e. exactly the `|0⟩` state
the compiler's freshening produces. -/
theorem measP2_precondition_inhabited (dim M : Nat) :
    CleanAt dim M (BaseUCom.proj M dim false) := cleanAt_proj_false dim M

/-- ⚠⚠ **THE RIGHT-HAND SIDE IS NOT THE IDENTITY CHANNEL.**  `axisMeasWrite` sends a `Z_Q·Z_A`
eigenstate of the WRONG parity to a state supported on the record wire's `|1⟩` — so a reading of §3
as "the measurement gadget does nothing" is refuted.  Stated at the `false` eigenprojector, whose
`Π₁` image is `0`, so the surviving term is the un-recorded one and the channel is idempotent there
rather than trivial. -/
theorem axisMeasWrite_kills_the_wrong_branch (dim R : Nat) (P : SAInv dim) :
    axisMeasWrite dim R P (P.proj false) = P.proj false := by
  show pad_u dim R σx * (P.proj true * P.proj false * P.proj true) * pad_u dim R σx
      + P.proj false * P.proj false * P.proj false = _
  rw [P.proj_orth, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul,
      P.proj_idem false, P.proj_idem false, zero_add]

/-- ⚠ AND IT REALLY DOES SPLIT: on the `+1` eigenstate the `true` branch contributes NOTHING, which
is what makes the outcome informative.  Together with the previous theorem this is the statement
that the two branches are not interchangeable. -/
theorem axisMeasWrite_branches_differ (dim : Nat) (P : SAInv dim) :
    P.proj true * P.proj false * P.proj true = 0 := by
  rw [P.proj_orth, Matrix.zero_mul]

#print axioms axisMeasWrite_kills_the_wrong_branch


/-! ## §5 ★★★★★★ **THE OTHER MEASUREMENT — the `X` AXIS ON THE RESOURCE ANCILLA**

★★ A `quarterRot` HAS EXACTLY TWO MEASUREMENTS, and §3 is only the first.  The second is
`measure X anc[0] -> m[1]`: a ONE-factor axis, but on the `X` axis, so `measPCircAtWire` wraps the
ladder in a BASIS CHANGE (`toZBasis .x = H`, `fromZBasis .x = H`).  §5 is that leaf, by the same
route — and the basis change costs nothing new, because `SAInv.proj_conj` (`PauliProjectors` §6) is
already the law "conjugating the axis conjugates the projector, outcome label fixed".

⇒ with §3 and §5 both measurements of every `quarterRot` in the corpus are channel-identified at
general `dim`.  ◻ WHAT IS STILL OWED for a whole gadget: the `|Y+⟩` preparation
(`QuarterRotLift.padY_fixes_prep` states it as a one-wire invariant), the two `when`-corrections,
and the four-branch assembly. -/

def measP1Leaf : PPMSymN :=
  .measP [ { qubit := .lit 0, kind := PKind.x, reg := PReg.anc } ]
         { idx := .lit 0, reg := CReg.m }

def measP1Circ (ab mb an : GExpr) : Circ :=
  .seq (.seq .skip (.H (.add ab (.lit 0))))                                       -- pre  (to Z)
    (.seq (.seq .skip (.CX (.add ab (.lit 0)) an))                                -- lad
      (.seq (.measure an (.add mb (.lit 0)))
        (.seq (.seq .skip (.CX (.add ab (.lit 0)) an))                            -- unl
          (.seq .skip (.H (.add ab (.lit 0)))))))                                 -- post (from Z)

theorem measP1Leaf_toCirc (ab mb an : GExpr) :
    toCircFresh ab mb an measP1Leaf = some (measP1Circ ab mb an) := by rfl

noncomputable def measP1Com (dim A M R : Nat) : BaseCom dim :=
  Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H A)))
    (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT A M)))
      (Com.useq (Com.meas M (Com.embedU (BaseUCom.X R)) Com.cskip)
        (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.CNOT A M)))
          (Com.useq Com.cskip (Com.embedU (BaseUCom.H A))))))

theorem measP1_lower (aenv : ArrEnv) (dim : Nat) (env : VarEnv) (ab mb an : GExpr) :
    (measP1Circ ab mb an).toBaseCom aenv dim env 0
      = some (measP1Com dim (ab.eval env aenv) (an.eval env aenv) (mb.eval env aenv)) := by
  show some (measP1Com dim (0 + (ab.eval env aenv + 0)) (0 + an.eval env aenv)
              (mb.eval env aenv + 0)) = _
  simp only [Nat.zero_add, Nat.add_zero]

/-! ### §5a THE BASIS CHANGE, IN THE PROJECTOR CALCULUS -/

/-- `uc_eval` of the `H` gate is the padded Hadamard.  ⚠ NOT `rfl`: `BaseUCom.H` is
`UCom.app1 U_H` with `U_H = R (π/2) 0 π`, so it needs `rotation_H` — the same shape as
`MeasBridge.uc_eval_X_pad`. -/
theorem uc_eval_H_pad (dim A : Nat) :
    uc_eval (BaseUCom.H A : BaseUCom dim) = pad_u dim A hMatrix := by
  show ueval_r dim A BaseUCom.U_H = _
  simp only [BaseUCom.U_H, ueval_r, rotation_H]

theorem hMatrix_conjTranspose : (hMatrix : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = hMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hMatrix, Matrix.conjTranspose_apply, map_div₀, Complex.conj_ofReal]

theorem padH_herm (dim A : Nat) : (pad_u dim A hMatrix)ᴴ = pad_u dim A hMatrix := by
  rw [pad_u_conjTranspose, hMatrix_conjTranspose]

theorem padH_sq (dim A : Nat) (hA : A < dim) :
    pad_u dim A hMatrix * pad_u dim A hMatrix = 1 := by
  rw [pad_u_mul_pad_u, hMatrix_mul_hMatrix, pad_u_id hA]

/-- ★★★★★ **THE BASIS CHANGE MOVES THE COMPUTATIONAL PROJECTOR ONTO THE `X` AXIS** — outcome label
untouched, which is the half `SAInv.proj_conj` exists to guarantee.  ⚠ A version that flipped `b`
would typecheck and would silently invert every recorded outcome downstream. -/
theorem H_conj_projZ (dim A : Nat) (hA : A < dim) (b : Bool) :
    pad_u dim A hMatrix * BaseUCom.proj A dim b * pad_u dim A hMatrix = (padX dim A hA).proj b := by
  have hHh := padH_herm dim A
  have hL : (pad_u dim A hMatrix)ᴴ * pad_u dim A hMatrix = 1 := by
    rw [hHh]; exact padH_sq dim A hA
  have hR : pad_u dim A hMatrix * (pad_u dim A hMatrix)ᴴ = 1 := by
    rw [hHh]; exact padH_sq dim A hA
  have hop : ((padZ dim A hA).conj (pad_u dim A hMatrix) hL hR).op = (padX dim A hA).op := by
    show pad_u dim A hMatrix * pad_u dim A σz * (pad_u dim A hMatrix)ᴴ = pad_u dim A σx
    rw [hHh, pad_u_mul_pad_u, pad_u_mul_pad_u, hMatrix_σz_hMatrix]
  calc pad_u dim A hMatrix * BaseUCom.proj A dim b * pad_u dim A hMatrix
      = pad_u dim A hMatrix * (padZ dim A hA).proj b * (pad_u dim A hMatrix)ᴴ := by
        rw [proj_padZ_eq dim A hA b, hHh]
    _ = ((padZ dim A hA).conj (pad_u dim A hMatrix) hL hR).proj b :=
        SAInv.proj_conj _ _ hL hR b
    _ = (padX dim A hA).proj b := proj_congr _ _ hop b

/-! ### §5b THE CHANNEL -/

/-- ★★★★★★ **THE COMPILED `X`-AXIS MEASUREMENT IS THE PROJECTIVE MEASUREMENT OF `X_A`.** -/
theorem measP1_channel (dim A M R : Nat)
    (hA : A < dim) (hM : M < dim) (hR : R < dim)
    (hAM : A ≠ M) (hRA : R ≠ A) (hRM : R ≠ M)
    (ρ : DensityMat dim) (hρ : CleanAt dim M ρ) :
    c_eval (measP1Com dim A M R) ρ = axisMeasWrite dim R (padX dim A hA) ρ := by
  have hHh := padH_herm dim A
  have hHA : (ueval_cnot dim A M)ᴴ = ueval_cnot dim A M := cnot_herm dim A M hA hM hAM
  have hXh : (pad_u dim R σx)ᴴ = pad_u dim R σx := by
    rw [pad_u_conjTranspose]
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  have hPh : ∀ (w : Nat) (b : Bool), (BaseUCom.proj w dim b)ᴴ = BaseUCom.proj w dim b := by
    have hp0 : (proj0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.conjTranspose_apply]
    have hp1 : (proj1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, Matrix.conjTranspose_apply]
    intro w b; cases b <;> simp [BaseUCom.proj, pad_u_conjTranspose, hp0, hp1]
  -- the three `c_eval` steps
  have hcH : ∀ σ : DensityMat dim,
      c_eval (Com.embedU (BaseUCom.H A) : BaseCom dim) σ
        = pad_u dim A hMatrix * σ * pad_u dim A hMatrix := by
    intro σ
    show uc_eval (BaseUCom.H A : BaseUCom dim) * σ * (uc_eval (BaseUCom.H A : BaseUCom dim))ᴴ = _
    rw [uc_eval_H_pad, hHh]
  have hcA : ∀ σ : DensityMat dim,
      c_eval (Com.embedU (BaseUCom.CNOT A M) : BaseCom dim) σ
        = ueval_cnot dim A M * σ * ueval_cnot dim A M := by
    intro σ
    show ueval_cnot dim A M * σ * (ueval_cnot dim A M)ᴴ = _
    rw [hHA]
  have hmeas : ∀ σ : DensityMat dim,
      c_eval (Com.meas M (Com.embedU (BaseUCom.X R)) Com.cskip) σ
        = pad_u dim R σx
            * (BaseUCom.proj M dim true * σ * BaseUCom.proj M dim true) * pad_u dim R σx
          + BaseUCom.proj M dim false * σ * BaseUCom.proj M dim false := by
    intro σ
    show c_eval (Com.embedU (BaseUCom.X R) : BaseCom dim)
          (BaseUCom.proj M dim true * σ * (BaseUCom.proj M dim true)ᴴ)
        + (BaseUCom.proj M dim false * σ * (BaseUCom.proj M dim false)ᴴ) = _
    rw [hPh M true, hPh M false]
    show uc_eval (BaseUCom.X R : BaseUCom dim)
          * (BaseUCom.proj M dim true * σ * BaseUCom.proj M dim true)
          * (uc_eval (BaseUCom.X R : BaseUCom dim))ᴴ + _ = _
    rw [uc_eval_X_pad, hXh]
  -- the parity ancilla stays clean through the basis change
  have hclean : CleanAt dim M (pad_u dim A hMatrix * ρ * pad_u dim A hMatrix) := by
    have hcomm : BaseUCom.proj M dim false * pad_u dim A hMatrix
        = pad_u dim A hMatrix * BaseUCom.proj M dim false :=
      projA_comm_pad dim M A hM hA (Ne.symm hAM) hMatrix
    have := cleanAt_conj dim M (pad_u dim A hMatrix) hcomm ρ hρ
    rwa [hHh] at this
  -- the record write commutes with both the ladder rung and the basis change
  have hXU : pad_u dim R σx * ueval_cnot dim A M = ueval_cnot dim A M * pad_u dim R σx :=
    padX_comm_cnot dim A M R hA hM hR hRA hRM
  have hXH : pad_u dim R σx * pad_u dim A hMatrix = pad_u dim A hMatrix * pad_u dim R σx :=
    pad_u_disjoint_comm dim R A σx hMatrix hR hA hRA
  -- the branch operator
  have hbranch : ∀ b : Bool,
      pad_u dim A hMatrix
          * (ueval_cnot dim A M
              * (BaseUCom.proj M dim b
                  * (ueval_cnot dim A M * (pad_u dim A hMatrix * ρ * pad_u dim A hMatrix)
                      * ueval_cnot dim A M)
                  * BaseUCom.proj M dim b)
              * ueval_cnot dim A M)
          * pad_u dim A hMatrix
        = (padX dim A hA).proj b * ρ * (padX dim A hA).proj b := by
    intro b
    have inner := conj_branch dim A M hA hM hAM b
      (pad_u dim A hMatrix * ρ * pad_u dim A hMatrix) hclean
    calc pad_u dim A hMatrix
            * (ueval_cnot dim A M
                * (BaseUCom.proj M dim b
                    * (ueval_cnot dim A M * (pad_u dim A hMatrix * ρ * pad_u dim A hMatrix)
                        * ueval_cnot dim A M)
                    * BaseUCom.proj M dim b)
                * ueval_cnot dim A M)
            * pad_u dim A hMatrix
        = pad_u dim A hMatrix
            * ((ueval_cnot dim A M * BaseUCom.proj M dim b * ueval_cnot dim A M)
                * (pad_u dim A hMatrix * ρ * pad_u dim A hMatrix)
                * (ueval_cnot dim A M * BaseUCom.proj M dim b * ueval_cnot dim A M))
            * pad_u dim A hMatrix := by
          simp only [Matrix.mul_assoc]
      _ = pad_u dim A hMatrix
            * (BaseUCom.proj A dim b * (pad_u dim A hMatrix * ρ * pad_u dim A hMatrix)
                * BaseUCom.proj A dim b)
            * pad_u dim A hMatrix := by rw [inner]
      _ = (pad_u dim A hMatrix * BaseUCom.proj A dim b * pad_u dim A hMatrix) * ρ
            * (pad_u dim A hMatrix * BaseUCom.proj A dim b * pad_u dim A hMatrix) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [H_conj_projZ dim A hA b]
  -- the record write floats out
  have hfloat : ∀ Z : Square dim,
      pad_u dim A hMatrix
          * (ueval_cnot dim A M * (pad_u dim R σx * Z * pad_u dim R σx) * ueval_cnot dim A M)
          * pad_u dim A hMatrix
        = pad_u dim R σx
            * (pad_u dim A hMatrix * (ueval_cnot dim A M * Z * ueval_cnot dim A M)
                * pad_u dim A hMatrix)
            * pad_u dim R σx := by
    intro Z
    have e1 : pad_u dim A hMatrix * ueval_cnot dim A M * pad_u dim R σx
        = pad_u dim R σx * pad_u dim A hMatrix * ueval_cnot dim A M := by
      rw [Matrix.mul_assoc, ← hXU, ← Matrix.mul_assoc, ← hXH]
    have e2 : pad_u dim R σx * ueval_cnot dim A M * pad_u dim A hMatrix
        = ueval_cnot dim A M * pad_u dim A hMatrix * pad_u dim R σx := by
      rw [hXU, Matrix.mul_assoc, hXH, ← Matrix.mul_assoc]
    calc pad_u dim A hMatrix
            * (ueval_cnot dim A M * (pad_u dim R σx * Z * pad_u dim R σx) * ueval_cnot dim A M)
            * pad_u dim A hMatrix
        = (pad_u dim A hMatrix * ueval_cnot dim A M * pad_u dim R σx) * Z
            * (pad_u dim R σx * ueval_cnot dim A M * pad_u dim A hMatrix) := by
          simp only [Matrix.mul_assoc]
      _ = (pad_u dim R σx * pad_u dim A hMatrix * ueval_cnot dim A M) * Z
            * (ueval_cnot dim A M * pad_u dim A hMatrix * pad_u dim R σx) := by rw [e1, e2]
      _ = pad_u dim R σx
            * (pad_u dim A hMatrix * (ueval_cnot dim A M * Z * ueval_cnot dim A M)
                * pad_u dim A hMatrix)
            * pad_u dim R σx := by simp only [Matrix.mul_assoc]
  -- assembly
  show c_eval (Com.embedU (BaseUCom.H A) : BaseCom dim)
        (c_eval (Com.embedU (BaseUCom.CNOT A M) : BaseCom dim)
          (c_eval (Com.meas M (Com.embedU (BaseUCom.X R)) Com.cskip)
            (c_eval (Com.embedU (BaseUCom.CNOT A M) : BaseCom dim)
              (c_eval (Com.embedU (BaseUCom.H A) : BaseCom dim) ρ)))) = _
  rw [hcH ρ, hcA _, hmeas _, hcA _, hcH _]
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]
  rw [hfloat _, hbranch true, hbranch false]
  rfl

#print axioms measP1_lower
#print axioms measP1_channel

/-! ## §6 ★★★★★★ **A `when m[k]` FIRES EXACTLY ON THE BRANCH THAT WROTE `m[k]`**

★★ THIS IS THE LAST UNPROVEN MECHANISM IN THE `quarterRot` ASSEMBLY.  §3 and §5 leave the state as a
SUM OVER BRANCHES, each carrying its outcome on a record wire; the gadget then runs
`when m[0]: frame Z q` — which `toBaseCom` lowers to `Com.meas R (Z_Q) cskip`, a MEASUREMENT of the
record wire.  For the correction to be the one `QuarterRotGadget.quarterRot_branch_op` assumes, that
conditional must fire on the `1`-branch and only there.

⚠ IT IS NOT AUTOMATIC, AND THE HYPOTHESES SAY WHY.  `Com.meas` re-measures; nothing in the type
says the record still holds what was written.  What makes it fire correctly is that the two branches
are SUPPORTED ON OPPOSITE EIGENSPACES of the record wire — the `0`-branch left `R` clean, the
`1`-branch flipped it — so each is annihilated by the other's projector. -/

/-- The `1`-branch condition: the record wire reads `1`, two-sided (as `CleanAt` is, and for the
same reason — `DensityMat` carries no Hermiticity field). -/
def SetAt (dim R : Nat) (ρ : DensityMat dim) : Prop :=
  BaseUCom.proj R dim true * ρ = ρ ∧ ρ * BaseUCom.proj R dim true = ρ

/-- ★★★ **WRITING THE RECORD PUTS THE BRANCH IN THE `1` EIGENSPACE.**  This is what `measP2_channel`
and `measP1_channel` hand over: their `true` summand is conjugated by `X_R`. -/
theorem setAt_of_cleanAt (dim R : Nat) (hR : R < dim) (ρ : DensityMat dim)
    (h : CleanAt dim R ρ) :
    SetAt dim R (pad_u dim R σx * ρ * pad_u dim R σx) := by
  -- ⚠ `σx_proj0_eq` / `proj0_σx_eq` live in `Corpus/Primer/StabArm.lean` and
  --   `Corpus/Lookup/ListDriver.lean`, NOT in `PauliProjectors` — and importing either would drag a
  --   whole corpus lane in for two 2×2 facts.  They are one `fin_cases` each, so they go inline.
  have hx : BaseUCom.proj R dim true * pad_u dim R σx
      = pad_u dim R σx * BaseUCom.proj R dim false := by
    show pad_u dim R (BaseUCom.bool_to_matrix true) * _
        = _ * pad_u dim R (BaseUCom.bool_to_matrix false)
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix_true, BaseUCom.bool_to_matrix_false, proj0, proj1, σx,
            Matrix.mul_apply, Fin.sum_univ_two]
  have hx' : pad_u dim R σx * BaseUCom.proj R dim true
      = BaseUCom.proj R dim false * pad_u dim R σx := by
    show _ * pad_u dim R (BaseUCom.bool_to_matrix true)
        = pad_u dim R (BaseUCom.bool_to_matrix false) * _
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix_true, BaseUCom.bool_to_matrix_false, proj0, proj1, σx,
            Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · calc BaseUCom.proj R dim true * (pad_u dim R σx * ρ * pad_u dim R σx)
        = (BaseUCom.proj R dim true * pad_u dim R σx) * ρ * pad_u dim R σx := by
          simp only [Matrix.mul_assoc]
      _ = (pad_u dim R σx * BaseUCom.proj R dim false) * ρ * pad_u dim R σx := by rw [hx]
      _ = pad_u dim R σx * (BaseUCom.proj R dim false * ρ) * pad_u dim R σx := by
          simp only [Matrix.mul_assoc]
      _ = pad_u dim R σx * ρ * pad_u dim R σx := by rw [h.1]
  · calc (pad_u dim R σx * ρ * pad_u dim R σx) * BaseUCom.proj R dim true
        = pad_u dim R σx * ρ * (pad_u dim R σx * BaseUCom.proj R dim true) := by
          simp only [Matrix.mul_assoc]
      _ = pad_u dim R σx * ρ * (BaseUCom.proj R dim false * pad_u dim R σx) := by rw [hx']
      _ = pad_u dim R σx * (ρ * BaseUCom.proj R dim false) * pad_u dim R σx := by
          simp only [Matrix.mul_assoc]
      _ = pad_u dim R σx * ρ * pad_u dim R σx := by rw [h.2]

/-- ★★★★★★ **THE CONDITIONAL SELECTS.**  `c_eval (when R: T) (τ₁ + τ₀) = T(τ₁) + τ₀` — the
correction runs on the branch that set the record, and passes the other through untouched. -/
theorem cond_on_record (dim R : Nat) (T : BaseCom dim) (τ0 τ1 : DensityMat dim)
    (h0 : CleanAt dim R τ0) (h1 : SetAt dim R τ1) :
    c_eval (Com.meas R T Com.cskip) (τ1 + τ0) = c_eval T τ1 + τ0 := by
  have hPh : ∀ b : Bool, (BaseUCom.proj R dim b)ᴴ = BaseUCom.proj R dim b := by
    have hp0 : (proj0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.conjTranspose_apply]
    have hp1 : (proj1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, Matrix.conjTranspose_apply]
    intro b; cases b <;> simp [BaseUCom.proj, pad_u_conjTranspose, hp0, hp1]
  -- the `1` projector keeps τ₁ and kills τ₀; the `0` projector does the mirror
  have k1 : BaseUCom.proj R dim true * (τ1 + τ0) * BaseUCom.proj R dim true = τ1 := by
    rw [Matrix.mul_add, Matrix.add_mul, h1.1, h1.2,
        MeasBridge.projA_true_kill dim R τ0 h0, Matrix.zero_mul, add_zero]
  have k0 : BaseUCom.proj R dim false * (τ1 + τ0) * BaseUCom.proj R dim false = τ0 := by
    have hkill : BaseUCom.proj R dim false * τ1 = 0 := by
      conv_lhs => rw [← h1.1]
      rw [← Matrix.mul_assoc, BaseUCom.proj_mul_proj_ne R dim false true (by simp),
          Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.add_mul, hkill, Matrix.zero_mul, h0.1, h0.2, zero_add]
  show c_eval T (BaseUCom.proj R dim true * (τ1 + τ0) * (BaseUCom.proj R dim true)ᴴ)
      + (BaseUCom.proj R dim false * (τ1 + τ0) * (BaseUCom.proj R dim false)ᴴ) = _
  rw [hPh true, hPh false, k1, k0]

#print axioms setAt_of_cleanAt
#print axioms cond_on_record

/-- ⚠⚠ **ANTI-VACUITY: THE TWO BRANCH CONDITIONS ARE INCOMPATIBLE**, which is exactly why the
selection works — and it means `cond_on_record` cannot be applied twice to the same summand. -/
theorem cleanAt_setAt_disjoint (dim R : Nat) (ρ : DensityMat dim)
    (hc : CleanAt dim R ρ) (hs : SetAt dim R ρ) : ρ = 0 := by
  conv_lhs => rw [← hs.1]
  rw [← hc.1, ← Matrix.mul_assoc, BaseUCom.proj_mul_proj_ne R dim true false (by simp),
      Matrix.zero_mul]

/-! ## §7 ★★★★★ **THE ANCILLA RESET IS A NO-OP WHERE THE PRECONDITION ALREADY HELD**

★★ THIS IS THE CLAIM THE 2026-08-25 COMPILER FIX RESTS ON.  `allocCircAt` now emits
`Circ.mzInto ancBase+a (mBase+base)` before EVERY `prepMagic` — including the first, where the wire
is already `|0⟩`.  Emitting it unconditionally is what removes `PrepFromZero` as a hypothesis, but
it is only sound if the reset changes nothing when the wire is already clean.  §7 proves that,
rather than asserting it in the fix's docstring.

⚠ AND IT NEEDS THE RECORD CLEAN TOO.  The reset writes its outcome to a freshly allocated slot;
if that slot were dirty the conditional would fire on the wrong branch and the "no-op" would flip
the wire.  Both hypotheses are supplied by the allocator (a fresh slot) and by the spec language
(`Ket.toVec` gives every unnamed wire `|0⟩`). -/

/-- The `Com` that `toBaseCom` produces for `Circ.mzInto A R` — the reset the fix emits. -/
noncomputable def resetCom (dim A R : Nat) : BaseCom dim :=
  Com.useq (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip)
           (Com.meas R (Com.embedU (BaseUCom.X A)) Com.cskip)

theorem reset_id_on_clean (dim A R : Nat) (ρ : DensityMat dim)
    (hA : CleanAt dim A ρ) (hR : CleanAt dim R ρ) :
    c_eval (resetCom dim A R) ρ = ρ := by
  have hPh : ∀ (w : Nat) (b : Bool), (BaseUCom.proj w dim b)ᴴ = BaseUCom.proj w dim b := by
    have hp0 : (proj0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.conjTranspose_apply]
    have hp1 : (proj1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, Matrix.conjTranspose_apply]
    intro w b; cases b <;> simp [BaseUCom.proj, pad_u_conjTranspose, hp0, hp1]
  -- each half: the `1` branch is annihilated, the `0` branch is the identity
  have half : ∀ (w : Nat) (T : BaseCom dim), CleanAt dim w ρ →
      c_eval (Com.meas w T Com.cskip) ρ = ρ := by
    intro w T hw
    show c_eval T (BaseUCom.proj w dim true * ρ * (BaseUCom.proj w dim true)ᴴ)
        + (BaseUCom.proj w dim false * ρ * (BaseUCom.proj w dim false)ᴴ) = ρ
    rw [hPh w true, hPh w false, MeasBridge.projA_true_kill dim w ρ hw, Matrix.zero_mul,
        FormalRV.Framework.BaseCom.c_eval_zero, zero_add, hw.1, hw.2]
  show c_eval (Com.meas R (Com.embedU (BaseUCom.X A)) Com.cskip)
        (c_eval (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip) ρ) = ρ
  rw [half A _ hA, half R _ hR]

#print axioms reset_id_on_clean

/-- ⚠⚠ **ANTI-VACUITY: THE RESET IS NOT THE IDENTITY IN GENERAL** — which is the whole point of
adding it.  On a wire in `|1⟩` (the `SetAt` condition, i.e. what a `quarterRot`'s X-measurement can
leave behind) the reset's conditional FIRES, so it cannot be dropped as redundant. -/
theorem reset_is_not_globally_identity (dim A R : Nat) (hRd : R < dim) (ρ : DensityMat dim)
    (hA : SetAt dim A ρ) (hR : CleanAt dim R ρ) :
    c_eval (resetCom dim A R) ρ
      = pad_u dim A σx * (pad_u dim R σx * ρ * pad_u dim R σx) * pad_u dim A σx := by
  have hPh : ∀ (w : Nat) (b : Bool), (BaseUCom.proj w dim b)ᴴ = BaseUCom.proj w dim b := by
    have hp0 : (proj0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.conjTranspose_apply]
    have hp1 : (proj1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, Matrix.conjTranspose_apply]
    intro w b; cases b <;> simp [BaseUCom.proj, pad_u_conjTranspose, hp0, hp1]
  have hXh : (pad_u dim R σx)ᴴ = pad_u dim R σx := by
    rw [pad_u_conjTranspose]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  have hXh' : (pad_u dim A σx)ᴴ = pad_u dim A σx := by
    rw [pad_u_conjTranspose]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  -- step 1: the `1` branch survives, so the record IS written
  have hkill0 : BaseUCom.proj A dim false * ρ = 0 := by
    conv_lhs => rw [← hA.1]
    rw [← Matrix.mul_assoc, BaseUCom.proj_mul_proj_ne A dim false true (by simp), Matrix.zero_mul]
  have step1 : c_eval (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip) ρ
      = pad_u dim R σx * ρ * pad_u dim R σx := by
    show c_eval (Com.embedU (BaseUCom.X R) : BaseCom dim)
          (BaseUCom.proj A dim true * ρ * (BaseUCom.proj A dim true)ᴴ)
        + (BaseUCom.proj A dim false * ρ * (BaseUCom.proj A dim false)ᴴ) = _
    rw [hPh A true, hPh A false, hkill0, Matrix.zero_mul, add_zero, hA.1, hA.2]
    show uc_eval (BaseUCom.X R : BaseUCom dim) * ρ * (uc_eval (BaseUCom.X R : BaseUCom dim))ᴴ = _
    rw [MeasBridge.uc_eval_X_pad, hXh]
  rw [show c_eval (resetCom dim A R) ρ
        = c_eval (Com.meas R (Com.embedU (BaseUCom.X A)) Com.cskip)
            (c_eval (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip) ρ) from rfl, step1]
  -- step 2: the record now reads 1, so the correction fires
  have hset : SetAt dim R (pad_u dim R σx * ρ * pad_u dim R σx) :=
    setAt_of_cleanAt dim R hRd ρ hR
  show c_eval (Com.embedU (BaseUCom.X A) : BaseCom dim)
        (BaseUCom.proj R dim true * (pad_u dim R σx * ρ * pad_u dim R σx)
          * (BaseUCom.proj R dim true)ᴴ)
      + (BaseUCom.proj R dim false * (pad_u dim R σx * ρ * pad_u dim R σx)
          * (BaseUCom.proj R dim false)ᴴ) = _
  rw [hPh R true, hPh R false, hset.1, hset.2]
  have hkillR : BaseUCom.proj R dim false * (pad_u dim R σx * ρ * pad_u dim R σx) = 0 := by
    conv_lhs => rw [← hset.1]
    rw [← Matrix.mul_assoc, BaseUCom.proj_mul_proj_ne R dim false true (by simp), Matrix.zero_mul]
  rw [hkillR, Matrix.zero_mul, add_zero]
  show uc_eval (BaseUCom.X A : BaseUCom dim) * _ * (uc_eval (BaseUCom.X A : BaseUCom dim))ᴴ = _
  rw [MeasBridge.uc_eval_X_pad, hXh']

/-! ## §8 ★★★★★★ **THE TWO MEASUREMENT CHANNELS COMPOSE — the parity ancilla survives the first**

⚠⚠ **THIS IS THE FIRST ASSEMBLY STEP, AND IT IS NOT FREE.**  §3 and §5 each carry a `CleanAt dim M`
hypothesis — the parity ancilla must be `|0⟩` *going in*.  A `quarterRot` runs them BACK TO BACK, so
§5's hypothesis has to be re-established from §3's OUTPUT, not from the gadget's input.  Without
this the two theorems cannot be chained at all and the spine does not connect.

★ WHY IT HOLDS: the ladder restores `measAnc` (that is what the second CX pair is for), so §3's
output is built from `σ` by conjugations that all COMMUTE with `M`'s projector — the axis acts on
`Q`/`A`, the record write on `R`.  `CleanAt` is preserved by such conjugations and closed under sums,
both already in `MeasBridge`. -/

/-- An `SAInv` whose OPERATOR commutes with a wire's projector has commuting eigenprojectors. -/
theorem proj_comm_of_op_comm {dim : Nat} (P : SAInv dim) (W : Nat) (b : Bool)
    (h : BaseUCom.proj W dim false * P.op = P.op * BaseUCom.proj W dim false) :
    BaseUCom.proj W dim false * P.proj b = P.proj b * BaseUCom.proj W dim false := by
  cases b
  · show _ * ((1 / 2 : ℂ) • ((1 : Square dim) + P.op))
        = ((1 / 2 : ℂ) • ((1 : Square dim) + P.op)) * _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, h]
  · show _ * ((1 / 2 : ℂ) • ((1 : Square dim) + -P.op))
        = ((1 / 2 : ℂ) • ((1 : Square dim) + -P.op)) * _
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, h]

/-- ★★★★★★ **AN AXIS MEASUREMENT LEAVES EVERY DISJOINT WIRE CLEAN.**  Instantiated at `W = M` with
`P = padZZ Q A` this is exactly "§5 may be applied to §3's output". -/
theorem axisMeasWrite_preserves_cleanAt (dim R W : Nat) (P : SAInv dim) (σ : DensityMat dim)
    (hP : BaseUCom.proj W dim false * P.op = P.op * BaseUCom.proj W dim false)
    (hR : BaseUCom.proj W dim false * pad_u dim R σx
        = pad_u dim R σx * BaseUCom.proj W dim false)
    (h : CleanAt dim W σ) :
    CleanAt dim W (axisMeasWrite dim R P σ) := by
  have hXh : (pad_u dim R σx)ᴴ = pad_u dim R σx := by
    rw [pad_u_conjTranspose]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  have cb : ∀ b : Bool, CleanAt dim W (P.proj b * σ * P.proj b) := by
    intro b
    have hc := MeasBridge.cleanAt_conj dim W (P.proj b) (proj_comm_of_op_comm P W b hP) σ h
    rwa [SAInv.proj_herm] at hc
  have c1 : CleanAt dim W
      (pad_u dim R σx * (P.proj true * σ * P.proj true) * pad_u dim R σx) := by
    have hc := MeasBridge.cleanAt_conj dim W (pad_u dim R σx) hR _ (cb true)
    rwa [hXh] at hc
  show CleanAt dim W (pad_u dim R σx * (P.proj true * σ * P.proj true) * pad_u dim R σx
      + P.proj false * σ * P.proj false)
  exact MeasBridge.cleanAt_add dim W _ _ c1 (cb false)

/-- ★★★ **THE HYPOTHESES ARE DISCHARGEABLE, AT THE WIRES THE GADGET ACTUALLY USES.**  For the joint
axis `Z_Q·Z_A` and the parity ancilla `M`, both commutations are `pad_u_disjoint_comm`. -/
theorem padZZ_comm_projM (dim Q A M : Nat) (hQ : Q < dim) (hA : A < dim) (hM : M < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hAM : A ≠ M) :
    BaseUCom.proj M dim false * (padZZ dim Q A hQ hA hQA).op
      = (padZZ dim Q A hQ hA hQA).op * BaseUCom.proj M dim false := by
  show pad_u dim M (BaseUCom.bool_to_matrix false) * (pad_u dim Q σz * pad_u dim A σz)
      = pad_u dim Q σz * pad_u dim A σz * pad_u dim M (BaseUCom.bool_to_matrix false)
  rw [← Matrix.mul_assoc,
      pad_u_disjoint_comm dim M Q _ σz hM hQ (Ne.symm hQM), Matrix.mul_assoc,
      pad_u_disjoint_comm dim M A _ σz hM hA (Ne.symm hAM), ← Matrix.mul_assoc]

#print axioms proj_comm_of_op_comm
#print axioms axisMeasWrite_preserves_cleanAt
#print axioms padZZ_comm_projM

/-! ## §9 ★★★★★★ **BOTH MEASUREMENTS OF A `quarterRot`, COMPOSED** -/

/-- ★★★★★★ **THE MEASUREMENT HALF OF A QUARTER ROTATION, AS ONE CHANNEL.**  Run back to back, the
compiled gadget's two measurements are the ideal projective measurement of `Z_Q·Z_A` followed by the
ideal one of `X_A`, each recording on its own wire — at arbitrary `dim` and arbitrary distinct wires.

★ THE ONLY HYPOTHESIS BEYOND WIRE-DISJOINTNESS IS THAT THE PARITY ANCILLA STARTS CLEAN, and it is
needed ONCE: §8 carries it across the first measurement so the second inherits it.  That is what
makes this a composite rather than two theorems side by side. -/
theorem measP_pair_channel (dim Q A M R0 R1 : Nat)
    (hQ : Q < dim) (hA : A < dim) (hM : M < dim) (hR0 : R0 < dim) (hR1 : R1 < dim)
    (hQA : Q ≠ A) (hQM : Q ≠ M) (hAM : A ≠ M)
    (hR0Q : R0 ≠ Q) (hR0A : R0 ≠ A) (hR0M : R0 ≠ M)
    (hR1A : R1 ≠ A) (hR1M : R1 ≠ M)
    (ρ : DensityMat dim) (hρ : CleanAt dim M ρ) :
    c_eval (Com.useq (measP2Com dim Q A M R0) (measP1Com dim A M R1)) ρ
      = axisMeasWrite dim R1 (padX dim A hA)
          (axisMeasWrite dim R0 (padZZ dim Q A hQ hA hQA) ρ) := by
  have hstep1 := measP2_channel dim Q A M R0 hQ hA hM hR0 hQA hQM hAM hR0Q hR0A hR0M ρ hρ
  have hclean : CleanAt dim M (axisMeasWrite dim R0 (padZZ dim Q A hQ hA hQA) ρ) :=
    axisMeasWrite_preserves_cleanAt dim R0 M _ ρ
      (padZZ_comm_projM dim Q A M hQ hA hM hQA hQM hAM)
      (MeasBridge.projA_comm_pad dim M R0 hM hR0 (Ne.symm hR0M) σx)
      hρ
  show c_eval (measP1Com dim A M R1) (c_eval (measP2Com dim Q A M R0) ρ) = _
  rw [hstep1, measP1_channel dim A M R1 hA hM hR1 hAM hR1A hR1M _ hclean]

#print axioms measP_pair_channel

/-! ## §9b ★★★★★ **WHAT THE FOUR-BRANCH FOLD NEEDS NEXT**

★★ §9 leaves the state as `axisMeasWrite R1 (X_A) (axisMeasWrite R0 (Z_Q·Z_A) σ)` — a measurement
NESTED INSIDE another.  The gadget's corrections then run `when m[0]` and `when m[1]`, and `m[0]`'s
branch structure is BURIED under the `m[1]` measurement.  Two facts unbury it, and neither is
bookkeeping:

* **additivity** — the outer measurement distributes over the inner one's two branches, so the
  `m[0]` correction can be applied to each;
* **`SetAt` survives a disjoint measurement** — the `m[0]` record still reads `1` on the branch that
  wrote it AFTER the `m[1]` measurement has run, which is what makes `cond_on_record` still fire on
  the right branch. -/

/-- ★★★ The commutation lemma, general in the commuting operator — subsumes the `proj W false`
form §8 uses and the `proj W true` form the `SetAt` side needs. -/
theorem comm_proj_of_comm_op {dim : Nat} (P : SAInv dim) (M : Square dim) (b : Bool)
    (h : M * P.op = P.op * M) : M * P.proj b = P.proj b * M := by
  cases b
  · show M * ((1 / 2 : ℂ) • ((1 : Square dim) + P.op))
        = ((1 / 2 : ℂ) • ((1 : Square dim) + P.op)) * M
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, h]
  · show M * ((1 / 2 : ℂ) • ((1 : Square dim) + -P.op))
        = ((1 / 2 : ℂ) • ((1 : Square dim) + -P.op)) * M
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, h]

/-- ★★★★ **AN AXIS MEASUREMENT IS ADDITIVE.**  It is a sum of conjugations, so it distributes over
the branch decomposition the previous measurement produced. -/
theorem axisMeasWrite_add (dim R : Nat) (P : SAInv dim) (ρ σ : DensityMat dim) :
    axisMeasWrite dim R P (ρ + σ)
      = axisMeasWrite dim R P ρ + axisMeasWrite dim R P σ := by
  -- ⚠ BOTH SIDES must be written out: left as `_`, the RHS stays folded as `axisMeasWrite …` and
  --   `abel` has nothing to match against.
  show pad_u dim R σx * (P.proj true * (ρ + σ) * P.proj true) * pad_u dim R σx
        + P.proj false * (ρ + σ) * P.proj false
      = (pad_u dim R σx * (P.proj true * ρ * P.proj true) * pad_u dim R σx
          + P.proj false * ρ * P.proj false)
        + (pad_u dim R σx * (P.proj true * σ * P.proj true) * pad_u dim R σx
          + P.proj false * σ * P.proj false)
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

/-- Conjugation by a commuting operator preserves `SetAt` — the mirror of
`MeasBridge.cleanAt_conj`, which is stated for the `false` projector only. -/
theorem setAt_conj (dim A : Nat) (U : Square dim)
    (hU : BaseUCom.proj A dim true * U = U * BaseUCom.proj A dim true)
    (ρ : DensityMat dim) (h : SetAt dim A ρ) :
    SetAt dim A (U * ρ * Uᴴ) := by
  have hPh : (BaseUCom.proj A dim true)ᴴ = BaseUCom.proj A dim true := by
    have hp1 : (proj1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, Matrix.conjTranspose_apply]
    simp [BaseUCom.proj, pad_u_conjTranspose, hp1]
  have hU' : Uᴴ * BaseUCom.proj A dim true = BaseUCom.proj A dim true * Uᴴ := by
    have hc := congrArg Matrix.conjTranspose hU
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh] at hc
  refine ⟨?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU,
        Matrix.mul_assoc U (BaseUCom.proj A dim true) ρ, h.1]
  · rw [Matrix.mul_assoc, hU', ← Matrix.mul_assoc, Matrix.mul_assoc U ρ, h.2]

/-- `SetAt` is closed under sums — the two branches of the outer measurement recombine. -/
theorem setAt_add (dim A : Nat) (ρ σ : DensityMat dim)
    (hρ : SetAt dim A ρ) (hσ : SetAt dim A σ) : SetAt dim A (ρ + σ) :=
  ⟨by rw [Matrix.mul_add, hρ.1, hσ.1], by rw [Matrix.add_mul, hρ.2, hσ.2]⟩

/-- ★★★★★★ **THE RECORD SURVIVES A DISJOINT MEASUREMENT.**  A branch that wrote `m[0]` still reads
`1` there after the `m[1]` measurement has run — so `cond_on_record` still selects it. -/
theorem axisMeasWrite_preserves_setAt (dim R W : Nat) (P : SAInv dim) (σ : DensityMat dim)
    (hP : BaseUCom.proj W dim true * P.op = P.op * BaseUCom.proj W dim true)
    (hR : BaseUCom.proj W dim true * pad_u dim R σx
        = pad_u dim R σx * BaseUCom.proj W dim true)
    (h : SetAt dim W σ) :
    SetAt dim W (axisMeasWrite dim R P σ) := by
  have hXh : (pad_u dim R σx)ᴴ = pad_u dim R σx := by
    rw [pad_u_conjTranspose]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  have sb : ∀ b : Bool, SetAt dim W (P.proj b * σ * P.proj b) := by
    intro b
    have hc := setAt_conj dim W (P.proj b) (comm_proj_of_comm_op P _ b hP) σ h
    rwa [SAInv.proj_herm] at hc
  have s1 : SetAt dim W
      (pad_u dim R σx * (P.proj true * σ * P.proj true) * pad_u dim R σx) := by
    have hc := setAt_conj dim W (pad_u dim R σx) hR _ (sb true)
    rwa [hXh] at hc
  show SetAt dim W (pad_u dim R σx * (P.proj true * σ * P.proj true) * pad_u dim R σx
      + P.proj false * σ * P.proj false)
  exact setAt_add dim W _ _ s1 (sb false)

#print axioms axisMeasWrite_add
#print axioms axisMeasWrite_preserves_setAt


/-! ## §9c ★★★★★★ **"THE ANCILLA IS FRESH EVERY TIME" IS A THEOREM, NOT AN ASSUMPTION**

⚠⚠⚠ **§7 PROVED THE WRONG HALF FOR THE CHAIN.**  `reset_id_on_clean` says the emitted reset is a
NO-OP on an already-clean wire, and `reset_is_not_globally_identity` says it fires otherwise.
Neither is what a gadget CHAIN needs.  The second `quarterRot` needs to know the wire is clean
*going in*, **whatever the first one left behind** — and nothing above says that.

★ THAT IS EXACTLY THE "assume the ancilla is fresh for the next PPM" discipline, and with the reset
emitted it does not have to be ASSUMED: the reset ESTABLISHES it, unconditionally in the input
state.  ⇒ `prep_gives_Yproj`'s `CleanAt` hypothesis is discharged at every rotation of a chain, not
just the first.

⚠ THE ONE REAL HYPOTHESIS IS ON THE RECORD SLOT, not on the ancilla: the reset writes its outcome
somewhere, and on a dirty slot the conditional would fire the wrong way and the "reset" would SET
the wire instead.  The allocator gives a fresh slot, so this is discharged by construction. -/

/-- The `b`-projector commutes with anything padded on a different wire. -/
theorem projb_comm_pad (dim A W : Nat) (hA : A < dim) (hW : W < dim) (hAW : A ≠ W) (b : Bool)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    BaseUCom.proj A dim b * pad_u dim W M = pad_u dim W M * BaseUCom.proj A dim b := by
  show pad_u dim A (BaseUCom.bool_to_matrix b) * _ = _ * pad_u dim A _
  exact pad_u_disjoint_comm dim A W _ M hA hW hAW

/-- ★★★ **`X` ON THE WIRE TURNS "reads 1" INTO "reads 0"** — the mirror of `setAt_of_cleanAt`, and
what makes the reset's correction actually clear the wire. -/
theorem cleanAt_of_setAt (dim A : Nat) (hA : A < dim) (ρ : DensityMat dim) (h : SetAt dim A ρ) :
    CleanAt dim A (pad_u dim A σx * ρ * pad_u dim A σx) := by
  have hx : BaseUCom.proj A dim false * pad_u dim A σx
      = pad_u dim A σx * BaseUCom.proj A dim true := by
    show pad_u dim A (BaseUCom.bool_to_matrix false) * _
        = _ * pad_u dim A (BaseUCom.bool_to_matrix true)
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix_true, BaseUCom.bool_to_matrix_false, proj0, proj1, σx,
            Matrix.mul_apply, Fin.sum_univ_two]
  have hx' : pad_u dim A σx * BaseUCom.proj A dim false
      = BaseUCom.proj A dim true * pad_u dim A σx := by
    show _ * pad_u dim A (BaseUCom.bool_to_matrix false)
        = pad_u dim A (BaseUCom.bool_to_matrix true) * _
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [BaseUCom.bool_to_matrix_true, BaseUCom.bool_to_matrix_false, proj0, proj1, σx,
            Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · calc BaseUCom.proj A dim false * (pad_u dim A σx * ρ * pad_u dim A σx)
        = (BaseUCom.proj A dim false * pad_u dim A σx) * ρ * pad_u dim A σx := by
          simp only [Matrix.mul_assoc]
      _ = (pad_u dim A σx * BaseUCom.proj A dim true) * ρ * pad_u dim A σx := by rw [hx]
      _ = pad_u dim A σx * (BaseUCom.proj A dim true * ρ) * pad_u dim A σx := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h.1]
  · calc (pad_u dim A σx * ρ * pad_u dim A σx) * BaseUCom.proj A dim false
        = pad_u dim A σx * ρ * (pad_u dim A σx * BaseUCom.proj A dim false) := by
          simp only [Matrix.mul_assoc]
      _ = pad_u dim A σx * ρ * (BaseUCom.proj A dim true * pad_u dim A σx) := by rw [hx']
      _ = pad_u dim A σx * (ρ * BaseUCom.proj A dim true) * pad_u dim A σx := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h.2]

/-- ★★★★★★ **AFTER THE RESET THE ANCILLA IS CLEAN — WHATEVER IT HELD BEFORE.**

This is what makes a CHAIN of `quarterRot`s work: rotation `k+1`'s `|Y+⟩` preparation gets its
`|0⟩` precondition from rotation `k`'s reset, with no assumption about what rotation `k` left on the
wire.  Before the compiler emitted this reset, that precondition was simply FALSE from the second
rotation on, and `nparH` compiled to a maximally mixed data qubit. -/
theorem reset_gives_cleanAt (dim A R : Nat) (hA : A < dim) (hR : R < dim) (hAR : A ≠ R)
    (ρ : DensityMat dim) (hRc : CleanAt dim R ρ) :
    CleanAt dim A (c_eval (resetCom dim A R) ρ) := by
  have hPh : ∀ (w : Nat) (b : Bool), (BaseUCom.proj w dim b)ᴴ = BaseUCom.proj w dim b := by
    have hp0 : (proj0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.conjTranspose_apply]
    have hp1 : (proj1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, Matrix.conjTranspose_apply]
    intro w b; cases b <;> simp [BaseUCom.proj, pad_u_conjTranspose, hp0, hp1]
  have hXhR : (pad_u dim R σx)ᴴ = pad_u dim R σx := by
    rw [pad_u_conjTranspose]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  have hXhA : (pad_u dim A σx)ᴴ = pad_u dim A σx := by
    rw [pad_u_conjTranspose]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.conjTranspose_apply]
  -- the two branches the first measurement produces
  set τ1 : DensityMat dim :=
    pad_u dim R σx * (BaseUCom.proj A dim true * ρ * BaseUCom.proj A dim true) * pad_u dim R σx
    with hτ1
  set τ0 : DensityMat dim :=
    BaseUCom.proj A dim false * ρ * BaseUCom.proj A dim false with hτ0
  have hstep1 : c_eval (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip) ρ = τ1 + τ0 := by
    show c_eval (Com.embedU (BaseUCom.X R) : BaseCom dim)
          (BaseUCom.proj A dim true * ρ * (BaseUCom.proj A dim true)ᴴ)
        + (BaseUCom.proj A dim false * ρ * (BaseUCom.proj A dim false)ᴴ) = _
    rw [hPh A true, hPh A false]
    show uc_eval (BaseUCom.X R : BaseUCom dim) * _ * (uc_eval (BaseUCom.X R : BaseUCom dim))ᴴ
        + _ = _
    rw [MeasBridge.uc_eval_X_pad, hXhR]
  -- τ₁ : the record was written, the ancilla reads 1
  have hτ1R : SetAt dim R τ1 :=
    setAt_of_cleanAt dim R hR _
      (MeasBridge.cleanAt_conj dim R (BaseUCom.proj A dim true)
        (projb_comm_pad dim R A hR hA (Ne.symm hAR) false _) ρ hRc
       |>.imp (fun h => by rwa [hPh A true] at h) (fun h => by rwa [hPh A true] at h))
  have hτ1A : SetAt dim A τ1 := by
    refine setAt_conj dim A (pad_u dim R σx) (projb_comm_pad dim A R hA hR hAR true σx) _ ?_
      |>.imp (fun h => by rwa [hXhR] at h) (fun h => by rwa [hXhR] at h)
    -- ⚠ NORMALISE THE ASSOCIATION FIRST: a hand-placed `← mul_assoc` exposes `P·(P·ρ)`, not
    --   `P·P`, and the idempotence rewrite then finds nothing.
    exact ⟨by simp only [← Matrix.mul_assoc, BaseUCom.proj_mul_proj],
           by simp only [Matrix.mul_assoc, BaseUCom.proj_mul_proj]⟩
  -- τ₀ : nothing was written, the ancilla reads 0
  have hτ0R : CleanAt dim R τ0 :=
    MeasBridge.cleanAt_conj dim R (BaseUCom.proj A dim false)
      (projb_comm_pad dim R A hR hA (Ne.symm hAR) false _) ρ hRc
    |>.imp (fun h => by rwa [hPh A false] at h) (fun h => by rwa [hPh A false] at h)
  -- ⚠ `set` made `τ0` OPAQUE, so `simp` cannot see the projectors inside it — unfold first.
  have hτ0A : CleanAt dim A τ0 := by
    rw [hτ0]
    exact ⟨by simp only [← Matrix.mul_assoc, BaseUCom.proj_mul_proj],
           by simp only [Matrix.mul_assoc, BaseUCom.proj_mul_proj]⟩
  -- the conditional selects τ₁, and `X A` clears it
  show CleanAt dim A (c_eval (Com.meas R (Com.embedU (BaseUCom.X A)) Com.cskip)
        (c_eval (Com.meas A (Com.embedU (BaseUCom.X R)) Com.cskip) ρ))
  rw [hstep1, cond_on_record dim R _ τ0 τ1 hτ0R hτ1R]
  refine MeasBridge.cleanAt_add dim A _ _ ?_ hτ0A
  show CleanAt dim A (uc_eval (BaseUCom.X A : BaseUCom dim) * τ1
      * (uc_eval (BaseUCom.X A : BaseUCom dim))ᴴ)
  rw [MeasBridge.uc_eval_X_pad, hXhA]
  exact cleanAt_of_setAt dim A hA τ1 hτ1A

#print axioms cleanAt_of_setAt
#print axioms reset_gives_cleanAt


/-! ## §9d ★★★★★★ **THE FIRST CORRECTION REACHES THROUGH THE SECOND MEASUREMENT**

★★ THIS IS THE STEP §9b WAS BUILT FOR.  After both measurements the state is
`axisMeasWrite R₁ (X_A) (axisMeasWrite R₀ (Z_Q·Z_A) σ)` — the `m[0]` branch structure BURIED under
the `m[1]` measurement.  The gadget's first correction is `when m[0]`, so it has to reach through.

★ It reaches because the outer measurement is ADDITIVE (so it distributes over the inner branches)
and because a written record SURVIVES a disjoint measurement (so the branch that set `m[0]` still
reads `1` there).  Neither is bookkeeping: without the second, the correction could fire on the
wrong branch and nothing in the types would notice. -/

theorem cond_on_nested (dim R0 R1 : Nat) (hR0 : R0 < dim)
    (P0 P1 : SAInv dim) (T : BaseCom dim) (σ : DensityMat dim)
    (hσ : CleanAt dim R0 σ)
    (hP0 : ∀ c : Bool, BaseUCom.proj R0 dim c * P0.op = P0.op * BaseUCom.proj R0 dim c)
    (hP1 : ∀ c : Bool, BaseUCom.proj R0 dim c * P1.op = P1.op * BaseUCom.proj R0 dim c)
    (hX1 : ∀ c : Bool, BaseUCom.proj R0 dim c * pad_u dim R1 σx
              = pad_u dim R1 σx * BaseUCom.proj R0 dim c) :
    c_eval (Com.meas R0 T Com.cskip) (axisMeasWrite dim R1 P1 (axisMeasWrite dim R0 P0 σ))
      = c_eval T (axisMeasWrite dim R1 P1
            (pad_u dim R0 σx * (P0.proj true * σ * P0.proj true) * pad_u dim R0 σx))
        + axisMeasWrite dim R1 P1 (P0.proj false * σ * P0.proj false) := by
  -- the inner measurement's two branches
  have hcb : ∀ b : Bool, CleanAt dim R0 (P0.proj b * σ * P0.proj b) := by
    intro b
    have hc := MeasBridge.cleanAt_conj dim R0 (P0.proj b)
      (comm_proj_of_comm_op P0 _ b (hP0 false)) σ hσ
    rwa [SAInv.proj_herm] at hc
  have hu1 : SetAt dim R0
      (pad_u dim R0 σx * (P0.proj true * σ * P0.proj true) * pad_u dim R0 σx) :=
    setAt_of_cleanAt dim R0 hR0 _ (hcb true)
  -- …and they survive the OUTER measurement, which is why the correction still selects
  have hs1 : SetAt dim R0 (axisMeasWrite dim R1 P1
      (pad_u dim R0 σx * (P0.proj true * σ * P0.proj true) * pad_u dim R0 σx)) :=
    axisMeasWrite_preserves_setAt dim R1 R0 P1 _ (hP1 true) (hX1 true) hu1
  have hs0 : CleanAt dim R0 (axisMeasWrite dim R1 P1 (P0.proj false * σ * P0.proj false)) :=
    axisMeasWrite_preserves_cleanAt dim R1 R0 P1 _ (hP1 false) (hX1 false) (hcb false)
  -- the outer measurement distributes over the inner branch decomposition
  have hsplit : axisMeasWrite dim R1 P1 (axisMeasWrite dim R0 P0 σ)
      = axisMeasWrite dim R1 P1
          (pad_u dim R0 σx * (P0.proj true * σ * P0.proj true) * pad_u dim R0 σx)
        + axisMeasWrite dim R1 P1 (P0.proj false * σ * P0.proj false) := by
    show axisMeasWrite dim R1 P1
        (pad_u dim R0 σx * (P0.proj true * σ * P0.proj true) * pad_u dim R0 σx
          + P0.proj false * σ * P0.proj false) = _
    exact axisMeasWrite_add dim R1 P1 _ _
  rw [hsplit, cond_on_record dim R0 T _ _ hs0 hs1]

#print axioms cond_on_nested

/-- ★★★★★ **THE SECOND CORRECTION SEES FOUR TERMS, NOT TWO.**  After the first correction has run,
each of the two `m[0]` branches still carries its own `m[1]` split — so the `when m[1]` conditional
faces a FOUR-term sum.  It still selects correctly because `SetAt`/`CleanAt` are closed under sums:
regroup by the `m[1]` value and `cond_on_record` applies unchanged.

⚠ THE REGROUPING IS WHERE AN ERROR WOULD HIDE.  Pairing the wrong two terms would send a branch that
wrote `m[1]` into the "no correction" group, and the result would still typecheck. -/
theorem cond_on_record_four (dim R : Nat) (T : BaseCom dim) (a1 a0 b1 b0 : DensityMat dim)
    (ha1 : SetAt dim R a1) (hb1 : SetAt dim R b1)
    (ha0 : CleanAt dim R a0) (hb0 : CleanAt dim R b0) :
    c_eval (Com.meas R T Com.cskip) ((a1 + a0) + (b1 + b0))
      = c_eval T (a1 + b1) + (a0 + b0) := by
  have hre : (a1 + a0) + (b1 + b0) = (a1 + b1) + (a0 + b0) := by abel
  rw [hre]
  exact cond_on_record dim R T (a0 + b0) (a1 + b1)
    (MeasBridge.cleanAt_add dim R _ _ ha0 hb0) (setAt_add dim R _ _ ha1 hb1)

#print axioms cond_on_record_four

/-! ## §9e ★★★★★ **HOW "THIS WIRE IS CLEAN" SURVIVES EACH `Com` CONSTRUCTOR**

★★ `ExactLowering.foldl_useq_CEqOn_range`'s per-trip obligation is *the cell PRESERVES the
invariant*, and a cell is a `Com` built from `useq`, `embedU` and `meas`.  §9e is the three
composition rules that discharge it by structural recursion, so a caller never reasons about a whole
gadget at once.

⚠⚠ **A CLAIM I MADE HERE AND THEN REFUTED.**  I first wrote that `cleanAt_meas`'s commutation
hypothesis is a DISJOINTNESS fact, load-bearing, and the place a gadget measuring its own clean wire
would be caught.  **That is false.**  Projectors on the SAME wire commute, so the hypothesis holds
at `R = W` too — and the rule is still TRUE there, for a different reason: on a clean wire the `1`
branch is annihilated, so the measurement is the `0` branch alone.
⇒ the hypothesis is a genuine side condition (it fails for a non-commuting `R`), but it is NOT what
rules out self-measurement, and nothing here should be read as ruling that out. -/

theorem cleanAt_useq (dim W : Nat) (C₁ C₂ : BaseCom dim)
    (h₁ : ∀ ρ, CleanAt dim W ρ → CleanAt dim W (c_eval C₁ ρ))
    (h₂ : ∀ ρ, CleanAt dim W ρ → CleanAt dim W (c_eval C₂ ρ))
    (ρ : DensityMat dim) (h : CleanAt dim W ρ) :
    CleanAt dim W (c_eval (Com.useq C₁ C₂) ρ) :=
  h₂ _ (h₁ ρ h)

theorem cleanAt_embedU (dim W : Nat) (u : BaseUCom dim)
    (hu : BaseUCom.proj W dim false * uc_eval u = uc_eval u * BaseUCom.proj W dim false)
    (ρ : DensityMat dim) (h : CleanAt dim W ρ) :
    CleanAt dim W (c_eval (Com.embedU u) ρ) :=
  MeasBridge.cleanAt_conj dim W (uc_eval u) hu ρ h

/-- ★★★★ **A MEASUREMENT ON ANOTHER WIRE LEAVES THIS ONE CLEAN.**  Both branches are conjugations by
a projector that commutes with `W`'s, and `CleanAt` is closed under sums. -/
theorem cleanAt_meas (dim W R : Nat) (T E : BaseCom dim)
    (hc : ∀ b : Bool, BaseUCom.proj W dim false * BaseUCom.proj R dim b
            = BaseUCom.proj R dim b * BaseUCom.proj W dim false)
    (hT : ∀ ρ, CleanAt dim W ρ → CleanAt dim W (c_eval T ρ))
    (hE : ∀ ρ, CleanAt dim W ρ → CleanAt dim W (c_eval E ρ))
    (ρ : DensityMat dim) (h : CleanAt dim W ρ) :
    CleanAt dim W (c_eval (Com.meas R T E) ρ) := by
  have hPh : ∀ b : Bool, (BaseUCom.proj R dim b)ᴴ = BaseUCom.proj R dim b := by
    have hp0 : (proj0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj0, Matrix.conjTranspose_apply]
    have hp1 : (proj1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = proj1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [proj1, Matrix.conjTranspose_apply]
    intro b; cases b <;> simp [BaseUCom.proj, pad_u_conjTranspose, hp0, hp1]
  show CleanAt dim W (c_eval T (BaseUCom.proj R dim true * ρ * (BaseUCom.proj R dim true)ᴴ)
      + c_eval E (BaseUCom.proj R dim false * ρ * (BaseUCom.proj R dim false)ᴴ))
  refine MeasBridge.cleanAt_add dim W _ _ (hT _ ?_) (hE _ ?_)
  · exact MeasBridge.cleanAt_conj dim W (BaseUCom.proj R dim true) (hc true) ρ h
  · exact MeasBridge.cleanAt_conj dim W (BaseUCom.proj R dim false) (hc false) ρ h

#print axioms cleanAt_useq
#print axioms cleanAt_meas

/-- ★★★★★★ **THE CORRECTION FIRES ON THE MEASUREMENT'S `1`-BRANCH, AND ONLY THERE.**

★ This is §6 met with §3/§5: an axis measurement hands over `τ₁ + τ₀` where `τ₁` carries the record
at `|1⟩` and `τ₀` leaves it clean, which is exactly `cond_on_record`'s shape.  Stated as a corollary
so a `quarterRot` row never has to re-derive the branch bookkeeping.

⚠ `hP` IS THE DISJOINTNESS THE GADGET REALLY HAS — the measured axis lives on the data and resource
wires, the record on its own; `padZZ_comm_projM`-style facts discharge it. -/
theorem cond_on_axisMeasWrite (dim R : Nat) (hR : R < dim) (P : SAInv dim) (T : BaseCom dim)
    (σ : DensityMat dim) (hσ : CleanAt dim R σ)
    (hP : BaseUCom.proj R dim false * P.op = P.op * BaseUCom.proj R dim false) :
    c_eval (Com.meas R T Com.cskip) (axisMeasWrite dim R P σ)
      = c_eval T (pad_u dim R σx * (P.proj true * σ * P.proj true) * pad_u dim R σx)
        + P.proj false * σ * P.proj false := by
  have cb : ∀ b : Bool, CleanAt dim R (P.proj b * σ * P.proj b) := by
    intro b
    have hc := MeasBridge.cleanAt_conj dim R (P.proj b) (proj_comm_of_op_comm P R b hP) σ hσ
    rwa [SAInv.proj_herm] at hc
  exact cond_on_record dim R T _ _ (cb false) (setAt_of_cleanAt dim R hR _ (cb true))

#print axioms cond_on_axisMeasWrite

/-- ⚠⚠ **THE TWO LEAVES REALLY DO MEASURE DIFFERENT AXES.**  Without this, §3 and §5 could be read
as one theorem stated twice.  ★ The argument is ANTICOMMUTATION, so it is uniform in `A` and `dim`
and needs no entry indexing: if `Z_A = X_A` then that operator would anticommute with itself. -/
theorem the_two_axes_differ (dim A : Nat) (hA : A < dim) :
    (padZ dim A hA).op ≠ (padX dim A hA).op := by
  intro h
  -- ★ THE ARGUMENT IS ANTICOMMUTATION, NOT AN ENTRY COMPARISON — so it is uniform in `A` and `dim`.
  --   If the two axes were ONE operator `P` then `P·P = −(P·P)`, and `P·P = 1`.
  have hzx : pad_u dim A σz * pad_u dim A σx = -(pad_u dim A σx * pad_u dim A σz) := by
    rw [pad_u_mul_pad_u, pad_u_mul_pad_u, ← pad_u_neg']
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [σz, σx, Matrix.mul_apply, Fin.sum_univ_two]
  have hZ : pad_u dim A σz = (padZ dim A hA).op := rfl
  have hX : pad_u dim A σx = (padX dim A hA).op := rfl
  rw [hZ, hX, h, (padX dim A hA).invol] at hzx
  have hone := congrArg (fun M => M ⟨0, by positivity⟩ ⟨0, by positivity⟩) hzx
  simp only [Matrix.one_apply_eq, Matrix.neg_apply] at hone
  exact absurd hone (by norm_num)

end FormalRV.PPM.Proofs.MeasPChannel
