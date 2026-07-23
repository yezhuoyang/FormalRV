/-
  FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegFaithful
  ════════════════════════════════════════════════════════════════════════════
  THE TWO-REGISTER RECYCLED FAITHFUL OBJECT + its channel-level extraction.

  Frame: `dim = 1 + ((a+b) + t)` — wire `0` the ONE shared reused control, `[1, 1+a)` the
  A-records, `[1+a, 1+a+b)` the B-records, `[1+a+b, 1+a+b+t)` the work.  The object
  `recTwoRegFaithful` runs register A's faithful recycled countdown FIRST (stages `k = a-1 … 0`,
  records at `recG 1`, phase-kicks `pkA` lifted over the B-record band by `skipB`/`skipLift`),
  THEN register B's (stages `k = b-1 … 0`, records at `recG (1+a)`, kicks `pkB`).
  Wiring numerically locked by `.recycle_design/validate_8c.py` (worst 7e-16, incl. fully-general
  non-controlled pk cores).

  ENDPOINT (`recTwoReg_channel_extract`): on the fresh input `|0⟩_0 ⊗ |0…0⟩_{a+b} ⊗ ρ_w`
  (GENERAL work density), the recycled two-register circuit equals
    [H on ALL `a+b` records] ; [A's pk-prep, descending] ; [B's pk-prep, descending] ;
    [bare `semiClassicalCountdownAt` A at base `1`] ; [bare `semiClassicalCountdownAt` B at base `1+a`].

  Assembly: STAGE 1 = two instances of the base-generalized `recCountdownG_eq_dist`
  (`RecycledFaithfulBased`), with the NEW band projector-commutation
  `proj_comm_distCohStageMatG_band` carrying B's `BitFixed` facts through A's distinct countdown
  (A's `pkCohG ∘ skipLift` composite SKIPS the B-record band — the load-bearing new fact).
  STAGE 2 = two instances of `distCountdownG_prefix_extract`, then the INTERCHANGE (B's two prep
  channels defer LEFT past A's bare countdown via `uComm_defers`, engine `UComm`-of-freshness) and
  the H-MERGE `coherentPrepHG 1 (a+b) = coherentPrepHG (1+a) b · coherentPrepHG 1 a` (with the
  B-H's sliding past A's pk-prep by band freshness).

  Kernel-clean: no `sorry` / `native_decide` / `admit` / new axiom; `#verify_clean` every theorem.
-/
import FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulBased
import FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegFaithful

open FormalRV.Framework
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT (recCountdownFaithful coherentPrepPk)
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulBased
  (recG embRecG embCohG pkRecG pkCohG distCountdownG distCohStageMatG RecInvariantG
   recCountdownG_eq_dist distCountdownG_prefix_extract bitFixed_distCountdownG_outside
   proj_comm_distCohStageMatG not_mem_embCohG_of_le coherentPrepHG coherentPrepPkUG
   coherentPrepPkG_eq_embedU)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
  (scLadderAt scStageAt semiClassicalCountdownAt crzFoldMatAt ladderAngleAt UComm uComm_defers
   uComm_foldl_useq map_qubits_comp_local proj_comm_crzFold_H_At)
open FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify (proj_comm_H_disjoint)
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase)
open FormalRV.QFT.RecycledQFT.Support.SwapRelocation (BitFixed)
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulCrux
  (angCanon freshInput freshRecords bitFixed_zero_kronSq_proj0 bitFixed_kronSq_shift
   freshRecords_bitFixed is_fresh_map_qubits_of_not_mem proj_comm_map_qubits)
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge (wellTyped_map_qubits_of_bound)
open FormalRV.SQIRPort (map_qubits pad_u_comm_uc_eval_of_fresh)
open FormalRV.Shor.ShiftBaseCom (kronSq)
open scoped Matrix

/-! ### §1 — the skip embedding, the lifted A-kick, and THE OBJECT.

`skipB b` embeds the `1+t` kick core into the `1+(b+t)` core that register A's `embRecG 1 a`
expects: control `0 ↦ 0`, core work wire `i+1 ↦ (b+i)+1` — written `b + i + 1` (left-assoc, so the
`match`-reduction `b+i+1 ≡ Nat.succ (b+i)` is definitional) — so that
`embRecG 1 a (skipB b (i+1)) = 1 + a + (b+i)`, the ambient TRUE-work wire, SKIPPING the B-record
band `[1+a, 1+a+b)`. -/

/-- The core-`(1+t)` → core-`(1+(b+t))` skip embedding: `0 ↦ 0`, `i+1 ↦ b+i+1`. -/
def skipB (b : Nat) : Nat → Nat := fun j =>
  match j with
  | 0 => 0
  | i + 1 => b + i + 1

/-- Register A's phase-kick, lifted over the `b` B-record slots of the shared work core. -/
noncomputable def skipLift (b t : Nat) (pk : Nat → BaseUCom (1 + t)) (k : Nat) :
    BaseUCom (1 + (b + t)) :=
  map_qubits (skipB b) (pk k)

/-- **THE TWO-REGISTER RECYCLED FAITHFUL OBJECT** on `dim = 1 + ((a+b) + t)`: register A's faithful
    recycled countdown FIRST (`Com.useq c₁ c₂` runs `c₁` first), then register B's — ONE shared
    reused wire `0`, A-records `[1, 1+a)`, B-records `[1+a, 1+a+b)`, work `[1+a+b, ·)`.  Matches
    `.recycle_design/validate_8c.py` exactly. -/
noncomputable def recTwoRegFaithful (a b t : Nat) (pkA pkB : Nat → BaseUCom (1 + t)) :
    BaseCom (1 + ((a + b) + t)) :=
  Com.useq
    (recCountdownFaithful (dim := 1 + ((a + b) + t)) a angCanon (recG 1)
      (pkRecG (dim := 1 + ((a + b) + t)) 1 a (skipLift b t pkA)) a)
    (recCountdownFaithful (dim := 1 + ((a + b) + t)) b angCanon (recG (1 + a))
      (pkRecG (dim := 1 + ((a + b) + t)) (1 + a) b pkB) b)

/-- Well-typedness of the lifted A-kick: `skipB b` is bounded (`0 < 1+(b+t)`,
    `b+i+1 < 1+(b+t)` for `i < t`) and injective on `[0, 1+t)`. -/
theorem skipLift_wellTyped (b t : Nat) (pk : Nat → BaseUCom (1 + t))
    (hwt : ∀ i, UCom.WellTyped (1 + t) (pk i)) (i : Nat) :
    UCom.WellTyped (1 + (b + t)) (skipLift b t pk i) := by
  unfold skipLift
  apply wellTyped_map_qubits_of_bound (skipB b) (pk i) (hwt i)
  · intro n hn
    cases n with
    | zero => show (0 : Nat) < 1 + (b + t); omega
    | succ m => show b + m + 1 < 1 + (b + t); omega
  · intro m n hm hn hmn
    cases m with
    | zero =>
      cases n with
      | zero => rfl
      | succ n' => exfalso; have h : (0 : Nat) = b + n' + 1 := hmn; omega
    | succ m' =>
      cases n with
      | zero => exfalso; have h : b + m' + 1 = (0 : Nat) := hmn; omega
      | succ n' => have h : b + m' + 1 = b + n' + 1 := hmn; omega

/-- **THE COMPOSITE-MAP COLLAPSE**: register A's ambient coherent kick
    `pkCohG 1 a (skipLift b t pkA) k` is ONE `map_qubits` by the pointwise composite
    `embCohG 1 a k ∘ skipB b` — image `{1+k} ∪ {1+a+(b+i) : i}`, SKIPPING the B-record band. -/
theorem pkCohG_skipLift_collapse {dim : Nat} (a b t k : Nat) (pkA : Nat → BaseUCom (1 + t)) :
    pkCohG (dim := dim) 1 a (skipLift b t pkA) k
      = map_qubits (fun q => embCohG 1 a k (skipB b q)) (pkA k) := by
  show map_qubits (embCohG 1 a k) (map_qubits (skipB b) (pkA k))
      = map_qubits (fun q => embCohG 1 a k (skipB b q)) (pkA k)
  exact map_qubits_comp_local (embCohG 1 a k) (skipB b) (pkA k)

/-- **`q` is outside the composite image `embCohG 1 a k ∘ skipB b`** whenever `q ≠ 1+k` and
    `q < 1+a+b`.  Covers wire `0`, every record `1+jc` (`jc ≠ k`), and the WHOLE B-record band
    `[1+a, 1+a+b)` — the band case is the new content vs `not_mem_embCohG_of_le`. -/
theorem not_mem_skipComp (a b k q : Nat) (hq1 : q ≠ 1 + k) (hq2 : q < 1 + a + b) :
    ∀ n, q ≠ embCohG 1 a k (skipB b n) := by
  intro n
  cases n with
  | zero => exact hq1
  | succ i => show q ≠ 1 + a + (b + i); omega

#verify_clean skipLift_wellTyped
#verify_clean pkCohG_skipLift_collapse
#verify_clean not_mem_skipComp

/-! ### §2 — the BAND projector commutation (the ONE new proj-comm obligation).

For `t' ∈ [1+a, 1+a+b)` — INSIDE register A's nominal work band, so
`RecycledFaithfulBased.proj_comm_distCohStageMatG` does NOT apply — `proj t'` still commutes with
A's distinct coherent-core stage matrix, because the ACTUAL kick `pkCohG 1 a (skipLift b t pkA) n`
skips the band (`pkCohG_skipLift_collapse` + `not_mem_skipComp`). -/

/-- **`proj t'` commutes with `distCohStageMatG dim 1 a (b+t) (skipLift b t pkA) n`** for any
    B-record-band wire `t' ∈ [1+a, 1+a+b)`.  Factors: `H(1+n)·crzFoldMatAt` via
    `proj_comm_crzFold_H_At` (`t' ≠ 1+n`), bare `H(1+n)` via `proj_comm_H_disjoint`, and the kick
    via the composite collapse + `proj_comm_map_qubits` (band not-mem). -/
theorem proj_comm_distCohStageMatG_band {dim : Nat} (a b t : Nat) (pkA : Nat → BaseUCom (1 + t))
    (n t' : Nat) (hn : n < a) (hfit : 1 + a + (b + t) ≤ dim) (ht'1 : 1 + a ≤ t')
    (ht'2 : t' < 1 + a + b) (b' : Bool) :
    BaseUCom.proj t' dim b' * distCohStageMatG dim 1 a (b + t) (skipLift b t pkA) n
      = distCohStageMatG dim 1 a (b + t) (skipLift b t pkA) n * BaseUCom.proj t' dim b' := by
  set P := BaseUCom.proj t' dim b' with hP
  have ht' : t' < dim := by omega
  have hkd : 1 + n < dim := by omega
  have hHfold : P * (uc_eval (BaseUCom.H (1 + n) : BaseUCom dim) * crzFoldMatAt dim 1 a n)
      = (uc_eval (BaseUCom.H (1 + n) : BaseUCom dim) * crzFoldMatAt dim 1 a n) * P := by
    rw [hP]
    have := proj_comm_crzFold_H_At (dim := dim) t' 1 a n (by omega) ht' hkd (by omega) b'
    simpa using this
  have hH : P * uc_eval (BaseUCom.H (1 + n) : BaseUCom dim)
      = uc_eval (BaseUCom.H (1 + n) : BaseUCom dim) * P := by
    rw [hP]
    exact proj_comm_H_disjoint t' (1 + n) ht' hkd (by omega) b'
  have hpk : P * uc_eval (pkCohG (dim := dim) 1 a (skipLift b t pkA) n)
      = uc_eval (pkCohG (dim := dim) 1 a (skipLift b t pkA) n) * P := by
    rw [hP, pkCohG_skipLift_collapse]
    exact proj_comm_map_qubits (dim := dim) (fun q => embCohG 1 a n (skipB b q)) t'
      (not_mem_skipComp a b n t' (by omega) ht'2) (pkA n) b'
  unfold distCohStageMatG
  set A := uc_eval (BaseUCom.H (1 + n) : BaseUCom dim) with hAdef
  set F := crzFoldMatAt dim 1 a n with hFdef
  set C := uc_eval (pkCohG (dim := dim) 1 a (skipLift b t pkA) n) with hCdef
  calc P * (A * F * C * A)
      = (P * (A * F)) * C * A := by simp only [Matrix.mul_assoc]
    _ = ((A * F) * P) * C * A := by rw [hHfold]
    _ = (A * F) * (P * C) * A := by simp only [Matrix.mul_assoc]
    _ = (A * F) * (C * P) * A := by rw [hpk]
    _ = (A * F * C) * (P * A) := by simp only [Matrix.mul_assoc]
    _ = (A * F * C) * (A * P) := by rw [hH]
    _ = A * F * C * A * P := by simp only [Matrix.mul_assoc]

#verify_clean proj_comm_distCohStageMatG_band

/-! ### §3 — fresh-input facts + the B-facts carried through A's distinct countdown. -/

/-- The fresh two-register input satisfies register A's level-`a` invariant (base `1`, width `a`):
    wire `0` and every A-record `1+jc` (`jc < a ≤ a+b`) are `|0⟩`-fixed; `MeasFixed` vacuous. -/
theorem freshInput_recInvariantG_A (a b t : Nat) (ρw : Square t) :
    RecInvariantG (1 + ((a + b) + t)) 1 a a (freshInput (a + b) t ρw) := by
  unfold RecInvariantG freshInput
  refine ⟨?_, ?_, ?_⟩
  · exact bitFixed_zero_kronSq_proj0 (freshRecords (a + b) t ρw)
  · intro jc hjc
    exact bitFixed_kronSq_shift (w := a + b) (T := t) proj0 jc false (freshRecords (a + b) t ρw)
      (freshRecords_bitFixed (a + b) t ρw jc (by omega))
  · intro jc h1 h2
    exact absurd h2 (by omega)

/-- Every B-record `1+a+jc` (`jc < b`) of the fresh input is `|0⟩`-fixed: record `a+jc < a+b` of
    `freshRecords`, shifted one wire up, with the `1+(a+jc) = 1+a+jc` Nat reassociation. -/
theorem freshInput_bitFixed_bandB (a b t : Nat) (ρw : Square t) (jc : Nat) (hjc : jc < b) :
    BitFixed (1 + a + jc) false (freshInput (a + b) t ρw) := by
  have h := bitFixed_kronSq_shift (w := a + b) (T := t) proj0 (a + jc) false
    (freshRecords (a + b) t ρw) (freshRecords_bitFixed (a + b) t ρw (a + jc) (by omega))
  rw [show (1 : Nat) + (a + jc) = 1 + a + jc from by omega] at h
  unfold freshInput
  exact h

/-- **Wire `0` stays `|0⟩`-fixed through A's DISTINCT countdown** (measures included) — feeds
    register B's `recCountdownG_eq_dist`.  `bitFixed_distCountdownG_outside` at `t' = 0`; the
    per-stage commutation is `proj_comm_distCohStageMatG` (wire `0 < 1+a`, `≠ 1+n`). -/
theorem sigma1_bitFixed_zero (a b t : Nat) (pkA : Nat → BaseUCom (1 + t)) (ρw : Square t) :
    BitFixed 0 false
      (BaseCom.c_eval (distCountdownG (1 + ((a + b) + t)) 1 a (b + t) (skipLift b t pkA) a)
        (freshInput (a + b) t ρw)) := by
  have hcomm : ∀ n, n < a → ∀ b' : Bool,
      BaseUCom.proj 0 (1 + ((a + b) + t)) b'
          * distCohStageMatG (1 + ((a + b) + t)) 1 a (b + t) (skipLift b t pkA) n
        = distCohStageMatG (1 + ((a + b) + t)) 1 a (b + t) (skipLift b t pkA) n
          * BaseUCom.proj 0 (1 + ((a + b) + t)) b' := by
    intro n hn b'
    exact proj_comm_distCohStageMatG 1 a n 0 hn (by omega) (by omega) (by omega)
      (not_mem_embCohG_of_le 1 a n 0 (by omega) (by omega)) (skipLift b t pkA) b'
  exact bitFixed_distCountdownG_outside 1 a (le_refl 1) (by omega) (skipLift b t pkA) 0 false
    (by omega) (fun n _ => by omega) hcomm a (le_refl a) (freshInput (a + b) t ρw)
    (freshInput_recInvariantG_A a b t ρw) (freshInput_recInvariantG_A a b t ρw).1

/-- **Every B-record `1+a+jc` stays `|0⟩`-fixed through A's DISTINCT countdown** — the band
    commutation `proj_comm_distCohStageMatG_band` is the load-bearing new obligation here. -/
theorem sigma1_bitFixed_bandB (a b t : Nat) (pkA : Nat → BaseUCom (1 + t)) (ρw : Square t)
    (jc : Nat) (hjc : jc < b) :
    BitFixed (1 + a + jc) false
      (BaseCom.c_eval (distCountdownG (1 + ((a + b) + t)) 1 a (b + t) (skipLift b t pkA) a)
        (freshInput (a + b) t ρw)) := by
  have hcomm : ∀ n, n < a → ∀ b' : Bool,
      BaseUCom.proj (1 + a + jc) (1 + ((a + b) + t)) b'
          * distCohStageMatG (1 + ((a + b) + t)) 1 a (b + t) (skipLift b t pkA) n
        = distCohStageMatG (1 + ((a + b) + t)) 1 a (b + t) (skipLift b t pkA) n
          * BaseUCom.proj (1 + a + jc) (1 + ((a + b) + t)) b' := by
    intro n hn b'
    exact proj_comm_distCohStageMatG_band a b t pkA n (1 + a + jc) hn (by omega) (by omega)
      (by omega) b'
  exact bitFixed_distCountdownG_outside 1 a (le_refl 1) (by omega) (skipLift b t pkA)
    (1 + a + jc) false (by omega) (fun n _ => by omega) hcomm a (le_refl a)
    (freshInput (a + b) t ρw) (freshInput_recInvariantG_A a b t ρw)
    (freshInput_bitFixed_bandB a b t ρw jc hjc)

#verify_clean freshInput_recInvariantG_A
#verify_clean freshInput_bitFixed_bandB
#verify_clean sigma1_bitFixed_zero
#verify_clean sigma1_bitFixed_bandB

/-! ### §4 — STAGE 1: recycled two-register = distinct ∘ distinct. -/

/-- **★★ STAGE 1 — the recycled two-register circuit = A's distinct countdown then B's**, as density
    channels on the fresh input.  Two instances of the base-generalized `recCountdownG_eq_dist`
    (base `1` width `a` core `b+t`; base `1+a` width `b` core `t`), the second fed the carried
    `BitFixed` facts of §3. -/
theorem recTwoReg_eq_distDist (a b t : Nat) (pkA pkB : Nat → BaseUCom (1 + t))
    (hwtA : ∀ i, UCom.WellTyped (1 + t) (pkA i)) (hwtB : ∀ i, UCom.WellTyped (1 + t) (pkB i))
    (ρw : Square t) :
    BaseCom.c_eval (recTwoRegFaithful a b t pkA pkB) (freshInput (a + b) t ρw)
      = BaseCom.c_eval (distCountdownG (1 + ((a + b) + t)) (1 + a) b t pkB b)
          (BaseCom.c_eval (distCountdownG (1 + ((a + b) + t)) 1 a (b + t) (skipLift b t pkA) a)
            (freshInput (a + b) t ρw)) := by
  obtain ⟨h0, hlow, -⟩ := freshInput_recInvariantG_A a b t ρw
  have hA := recCountdownG_eq_dist (dim := 1 + ((a + b) + t)) 1 a (b + t) (le_refl 1) (by omega)
    (skipLift b t pkA) (fun i => skipLift_wellTyped b t pkA hwtA i) (freshInput (a + b) t ρw)
    h0 (fun jc hjc => hlow jc hjc)
  have hB := recCountdownG_eq_dist (dim := 1 + ((a + b) + t)) (1 + a) b t (by omega) (by omega)
    pkB hwtB
    (BaseCom.c_eval (distCountdownG (1 + ((a + b) + t)) 1 a (b + t) (skipLift b t pkA) a)
      (freshInput (a + b) t ρw))
    (sigma1_bitFixed_zero a b t pkA ρw)
    (fun jc hjc => sigma1_bitFixed_bandB a b t pkA ρw jc hjc)
  show BaseCom.c_eval
      (recCountdownFaithful (dim := 1 + ((a + b) + t)) b angCanon (recG (1 + a))
        (pkRecG (dim := 1 + ((a + b) + t)) (1 + a) b pkB) b)
      (BaseCom.c_eval
        (recCountdownFaithful (dim := 1 + ((a + b) + t)) a angCanon (recG 1)
          (pkRecG (dim := 1 + ((a + b) + t)) 1 a (skipLift b t pkA)) a)
        (freshInput (a + b) t ρw)) = _
  rw [hA, hB]

#verify_clean recTwoReg_eq_distDist

/-! ### §5 — the generic INTERCHANGE engine: a unitary fresh on `[base, base+w)` defers past the
whole bare offset semi-classical countdown (measures included).  Abstract-`V` mirror of the
`uComm_sc*_prefG` ladder of `RecycledFaithfulBased` §10, driven purely by `is_fresh`. -/

/-- `uc_eval U` commutes with a `pad_u` leaf on a wire fresh in `U`. -/
theorem uc_eval_comm_pad_of_fresh {dim : Nat} (U : BaseUCom dim) (q : Nat)
    (hfr : BaseUCom.is_fresh q U) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    uc_eval U * pad_u dim q M = pad_u dim q M * uc_eval U :=
  (pad_u_comm_uc_eval_of_fresh q U hfr M).symm

/-- `uc_eval U` commutes with `proj q b` on a wire fresh in `U`
    (`proj q dim b = pad_u dim q (bool_to_matrix b)` definitionally). -/
theorem uc_eval_comm_proj_of_fresh {dim : Nat} (U : BaseUCom dim) (q : Nat)
    (hfr : BaseUCom.is_fresh q U) (b : Bool) :
    uc_eval U * BaseUCom.proj q dim b = BaseUCom.proj q dim b * uc_eval U :=
  uc_eval_comm_pad_of_fresh U q hfr (BaseUCom.bool_to_matrix b)

/-- `UComm (uc_eval U) (scCPhase jc (base+k) θ)` for body wires `jc, base+k ∈ [base, base+w)`,
    from freshness of every body wire in `U`. -/
theorem uComm_scCPhase_of_fresh {dim : Nat} (U : BaseUCom dim) (base w : Nat)
    (hfr : ∀ q, base ≤ q → q < base + w → BaseUCom.is_fresh q U)
    (k jc : Nat) (hjc1 : base + k + 1 ≤ jc) (hjc2 : jc < base + w) (θ : ℝ) :
    UComm (uc_eval U) (scCPhase jc (base + k) θ : BaseCom dim) := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · exact uc_eval_comm_proj_of_fresh U jc (hfr jc (by omega) hjc2) false
  · exact uc_eval_comm_proj_of_fresh U jc (hfr jc (by omega) hjc2) true
  · show uc_eval U * uc_eval (BaseUCom.Rz θ (base + k) : BaseUCom dim) = _
    show uc_eval U * pad_u dim (base + k) (rotation 0 0 θ) = _
    exact uc_eval_comm_pad_of_fresh U (base + k) (hfr (base + k) (by omega) (by omega))
      (rotation 0 0 θ)

/-- `UComm (uc_eval U) (scLadderAt dim base w k)` for `k < w`, from body-wire freshness. -/
theorem uComm_scLadderAt_of_fresh {dim : Nat} (U : BaseUCom dim) (base w : Nat)
    (hfr : ∀ q, base ≤ q → q < base + w → BaseUCom.is_fresh q U)
    (k : Nat) (hk : k < w) :
    UComm (uc_eval U) (scLadderAt dim base w k : BaseCom dim) := by
  refine ⟨?_, ?_⟩
  · apply uComm_foldl_useq
    intro jc hjc
    rw [List.mem_range'] at hjc
    obtain ⟨i, hi, hje⟩ := hjc
    exact uComm_scCPhase_of_fresh U base w hfr k jc (by omega) (by omega)
      (ladderAngleAt base k jc)
  · show uc_eval U * uc_eval (BaseUCom.H (base + k) : BaseUCom dim) = _
    show uc_eval U * pad_u dim (base + k) (rotation (Real.pi / 2) 0 Real.pi) = _
    exact uc_eval_comm_pad_of_fresh U (base + k) (hfr (base + k) (by omega) (by omega))
      (rotation (Real.pi / 2) 0 Real.pi)

/-- `UComm (uc_eval U) (scStageAt dim base w k)` for `k < w` — the stage measure included. -/
theorem uComm_scStageAt_of_fresh {dim : Nat} (U : BaseUCom dim) (base w : Nat)
    (hfr : ∀ q, base ≤ q → q < base + w → BaseUCom.is_fresh q U)
    (k : Nat) (hk : k < w) :
    UComm (uc_eval U) (scStageAt dim base w k : BaseCom dim) := by
  refine ⟨uComm_scLadderAt_of_fresh U base w hfr k hk, ?_, ?_, trivial, trivial⟩
  · exact uc_eval_comm_proj_of_fresh U (base + k) (hfr (base + k) (by omega) (by omega)) false
  · exact uc_eval_comm_proj_of_fresh U (base + k) (hfr (base + k) (by omega) (by omega)) true

/-- `UComm (uc_eval U) (semiClassicalCountdownAt dim base w n)` for `n ≤ w`. -/
theorem uComm_semiClassicalCountdownAt_of_fresh {dim : Nat} (U : BaseUCom dim) (base w : Nat)
    (hfr : ∀ q, base ≤ q → q < base + w → BaseUCom.is_fresh q U) :
    ∀ n, n ≤ w → UComm (uc_eval U) (semiClassicalCountdownAt dim base w n : BaseCom dim) := by
  intro n
  induction n with
  | zero => intro _; exact trivial
  | succ k ih =>
    intro hk
    exact ⟨uComm_scStageAt_of_fresh U base w hfr k (by omega), ih (by omega)⟩

/-- **★ THE INTERCHANGE ENGINE (channel form)**: a unitary channel fresh on the WHOLE body block
    `[base, base+w)` commutes past the bare offset semi-classical countdown — measures included.
    `uComm_defers` fed the `UComm`-of-freshness ladder. -/
theorem embedU_defers_scCountdownAt {dim : Nat} (U : BaseUCom dim) (base w n : Nat) (hn : n ≤ w)
    (hfr : ∀ q, base ≤ q → q < base + w → BaseUCom.is_fresh q U) (σ : DensityMat dim) :
    BaseCom.c_eval (Com.embedU U) (BaseCom.c_eval (semiClassicalCountdownAt dim base w n) σ)
      = BaseCom.c_eval (semiClassicalCountdownAt dim base w n)
          (BaseCom.c_eval (Com.embedU U) σ) := by
  show uc_eval U * (BaseCom.c_eval (semiClassicalCountdownAt dim base w n) σ)
        * (uc_eval U).conjTranspose
      = BaseCom.c_eval (semiClassicalCountdownAt dim base w n)
          (uc_eval U * σ * (uc_eval U).conjTranspose)
  exact uComm_defers (uc_eval U) (semiClassicalCountdownAt dim base w n)
    (uComm_semiClassicalCountdownAt_of_fresh U base w hfr n hn) σ

#verify_clean uc_eval_comm_pad_of_fresh
#verify_clean uc_eval_comm_proj_of_fresh
#verify_clean uComm_scCPhase_of_fresh
#verify_clean uComm_scLadderAt_of_fresh
#verify_clean uComm_scStageAt_of_fresh
#verify_clean uComm_semiClassicalCountdownAt_of_fresh
#verify_clean embedU_defers_scCountdownAt

/-! ### §6 — freshness of the prep unitaries + the H-merge. -/

/-- Wires outside the H-block: `q ≠ 0` and `q ≠ base + k` for all `k < j` ⇒ `q` fresh in
    `coherentPrepHG base j`. -/
theorem is_fresh_coherentPrepHG_out {dim : Nat} (base q : Nat) (hq0 : q ≠ 0) :
    ∀ j, (∀ k, k < j → q ≠ base + k) →
      BaseUCom.is_fresh q (coherentPrepHG base j : BaseUCom dim) := by
  intro j
  induction j with
  | zero => intro _; show q ≠ 0; exact hq0
  | succ k ih =>
    intro hq
    exact ⟨hq k (by omega), ih (fun k' hk' => hq k' (by omega))⟩

/-- LOW wires (`0 < q < base`) are fresh in the WHOLE pk-prep `coherentPrepPkUG base w pkCore j`
    (each `pkCohG` image is `{base+k} ∪ [base+w, ·)`, missing `q`). -/
theorem is_fresh_low_coherentPrepPkUG {dim T : Nat} (base w : Nat)
    (pkCore : Nat → BaseUCom (1 + T)) (q : Nat) (hq0 : q ≠ 0) (hq : q < base) :
    ∀ j, BaseUCom.is_fresh q (coherentPrepPkUG (dim := dim) base w pkCore j) := by
  intro j
  induction j with
  | zero => show q ≠ 0; exact hq0
  | succ k ih =>
    refine ⟨?_, ih⟩
    show BaseUCom.is_fresh q (pkCohG (dim := dim) base w pkCore k)
    unfold pkCohG
    exact is_fresh_map_qubits_of_not_mem (embCohG base w k) q
      (not_mem_embCohG_of_le base w k q (by omega) (by omega)) (pkCore k)

/-- **B-record-band wires `q ∈ [1+a, 1+a+b)` are fresh in register A's WHOLE pk-prep**
    `coherentPrepPkUG 1 a (skipLift b t pkA) j` (`j ≤ a`) — because A's composite kick image
    SKIPS the band (`pkCohG_skipLift_collapse` + `not_mem_skipComp`). -/
theorem is_fresh_band_coherentPrepPkUG_skipLift {dim : Nat} (a b t : Nat)
    (pkA : Nat → BaseUCom (1 + t)) (q : Nat) (hq1 : 1 + a ≤ q) (hq2 : q < 1 + a + b) :
    ∀ j, j ≤ a → BaseUCom.is_fresh q (coherentPrepPkUG (dim := dim) 1 a (skipLift b t pkA) j) := by
  intro j
  induction j with
  | zero => intro _; show q ≠ 0; omega
  | succ k ih =>
    intro hk
    refine ⟨?_, ih (by omega)⟩
    show BaseUCom.is_fresh q (pkCohG (dim := dim) 1 a (skipLift b t pkA) k)
    rw [pkCohG_skipLift_collapse]
    exact is_fresh_map_qubits_of_not_mem (fun q' => embCohG 1 a k (skipB b q')) q
      (not_mem_skipComp a b k q (by omega) hq2) (pkA k)

/-- **The H-block matrix commutes with any unitary fresh on its wires**: if `base' + k'` is fresh
    in `U` for every `k' < j`, then `uc_eval (coherentPrepHG base' j)` and `uc_eval U` commute.
    Abstract-`U` mirror of `RecycledFaithfulBased.coherentPrepHG_comm_pkCohG`. -/
theorem coherentPrepHG_comm_of_fresh {dim : Nat} (base' : Nat) (U : BaseUCom dim)
    (hdim : 0 < dim) :
    ∀ j, (∀ k', k' < j → BaseUCom.is_fresh (base' + k') U) →
      uc_eval (coherentPrepHG base' j : BaseUCom dim) * uc_eval U
        = uc_eval U * uc_eval (coherentPrepHG base' j : BaseUCom dim) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hskip : (uc_eval (coherentPrepHG base' 0 : BaseUCom dim) : Square dim) = 1 := by
      show pad_u dim 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id hdim]
    rw [hskip, Matrix.one_mul, Matrix.mul_one]
  | succ k ih =>
    intro hfr
    simp only [coherentPrepHG, uc_eval_seq]
    have hH : uc_eval (BaseUCom.H (base' + k) : BaseUCom dim)
        = pad_u dim (base' + k) (rotation (Real.pi / 2) 0 Real.pi) := rfl
    rw [hH, Matrix.mul_assoc,
        pad_u_comm_uc_eval_of_fresh (base' + k) U (hfr k (by omega))
          (rotation (Real.pi / 2) 0 Real.pi),
        ← Matrix.mul_assoc, ih (fun k' hk' => hfr k' (by omega)), Matrix.mul_assoc]

/-- **★ THE H-MERGE**: `uc_eval (coherentPrepHG 1 (a+j)) = uc_eval (coherentPrepHG (1+a) j) ·
    uc_eval (coherentPrepHG 1 a)` — the H's on ALL `a+j` records split as the B-block times the
    A-block (disjoint pads commute; wire reconciliation `1+(a+j) = 1+a+j` by `omega`). -/
theorem coherentPrepHG_merge {dim : Nat} (a : Nat) (hdim : 0 < dim) :
    ∀ j, uc_eval (coherentPrepHG 1 (a + j) : BaseUCom dim)
      = uc_eval (coherentPrepHG (1 + a) j : BaseUCom dim)
          * uc_eval (coherentPrepHG 1 a : BaseUCom dim) := by
  intro j
  induction j with
  | zero =>
    have hskip : (uc_eval (coherentPrepHG (1 + a) 0 : BaseUCom dim) : Square dim) = 1 := by
      show pad_u dim 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id hdim]
    rw [hskip, Matrix.one_mul]
    rfl
  | succ j ih =>
    show uc_eval (UCom.seq (BaseUCom.H (1 + (a + j))) (coherentPrepHG 1 (a + j)) : BaseUCom dim)
        = uc_eval (UCom.seq (BaseUCom.H (1 + a + j)) (coherentPrepHG (1 + a) j) : BaseUCom dim)
          * uc_eval (coherentPrepHG 1 a : BaseUCom dim)
    rw [uc_eval_seq, uc_eval_seq, ih,
        show (1 : Nat) + (a + j) = 1 + a + j from by omega]
    have hcomm : uc_eval (coherentPrepHG 1 a : BaseUCom dim)
        * uc_eval (BaseUCom.H (1 + a + j) : BaseUCom dim)
      = uc_eval (BaseUCom.H (1 + a + j) : BaseUCom dim)
        * uc_eval (coherentPrepHG 1 a : BaseUCom dim) := by
      show uc_eval (coherentPrepHG 1 a : BaseUCom dim)
          * pad_u dim (1 + a + j) (rotation (Real.pi / 2) 0 Real.pi) = _
      exact uc_eval_comm_pad_of_fresh (coherentPrepHG 1 a) (1 + a + j)
        (is_fresh_coherentPrepHG_out 1 (1 + a + j) (by omega) a (fun k _ => by omega))
        (rotation (Real.pi / 2) 0 Real.pi)
    rw [Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]

/-- Two `embedU` channels swap when their matrices commute. -/
theorem embedU_channel_swap {dim : Nat} (U V : BaseUCom dim)
    (h : uc_eval U * uc_eval V = uc_eval V * uc_eval U) (σ : DensityMat dim) :
    BaseCom.c_eval (Com.embedU U) (BaseCom.c_eval (Com.embedU V) σ)
      = BaseCom.c_eval (Com.embedU V) (BaseCom.c_eval (Com.embedU U) σ) := by
  simp only [BaseCom.c_eval_embedU]
  calc uc_eval U * (uc_eval V * σ * (uc_eval V).conjTranspose) * (uc_eval U).conjTranspose
      = (uc_eval U * uc_eval V) * σ * (uc_eval U * uc_eval V).conjTranspose := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = (uc_eval V * uc_eval U) * σ * (uc_eval V * uc_eval U).conjTranspose := by rw [h]
    _ = uc_eval V * (uc_eval U * σ * (uc_eval U).conjTranspose) * (uc_eval V).conjTranspose := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- Two `embedU` channels merge into the channel of the matrix product. -/
theorem embedU_channel_merge {dim : Nat} (U V W : BaseUCom dim)
    (h : uc_eval U * uc_eval V = uc_eval W) (σ : DensityMat dim) :
    BaseCom.c_eval (Com.embedU U) (BaseCom.c_eval (Com.embedU V) σ)
      = BaseCom.c_eval (Com.embedU W) σ := by
  simp only [BaseCom.c_eval_embedU]
  rw [← h, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

#verify_clean is_fresh_coherentPrepHG_out
#verify_clean is_fresh_low_coherentPrepPkUG
#verify_clean is_fresh_band_coherentPrepPkUG_skipLift
#verify_clean coherentPrepHG_comm_of_fresh
#verify_clean coherentPrepHG_merge
#verify_clean embedU_channel_swap
#verify_clean embedU_channel_merge

/-! ### §7 — ★★★ THE ROUND TARGET. -/

/-- **★★★ THE TWO-REGISTER CHANNEL EXTRACTION.**  On the fresh input
    `|0⟩_0 ⊗ |0…0⟩_{a+b} ⊗ ρ_w` (GENERAL work density `ρw`), the recycled two-register circuit
    `recTwoRegFaithful` (ONE shared reused wire, register A then register B) equals:
    [H on ALL `a+b` records] ; [A's pk-prep, descending] ; [B's pk-prep, descending] ;
    [bare semiclassical countdown A at base `1`] ; [bare semiclassical countdown B at base `1+a`].
    STAGE 1 (`recTwoReg_eq_distDist`) + per-register prefix extraction
    (`distCountdownG_prefix_extract`) + the interchange (§5) + the band-slide/H-merge (§6). -/
theorem recTwoReg_channel_extract (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (pkA pkB : Nat → BaseUCom (1 + t))
    (hwtA : ∀ i, UCom.WellTyped (1 + t) (pkA i)) (hwtB : ∀ i, UCom.WellTyped (1 + t) (pkB i))
    (ρw : Square t) :
    BaseCom.c_eval (recTwoRegFaithful a b t pkA pkB) (freshInput (a + b) t ρw)
      = BaseCom.c_eval (semiClassicalCountdownAt (1 + ((a + b) + t)) (1 + a) b b)
          (BaseCom.c_eval (semiClassicalCountdownAt (1 + ((a + b) + t)) 1 a a)
            (BaseCom.c_eval
              (coherentPrepPk (pkCohG (dim := 1 + ((a + b) + t)) (1 + a) b pkB) b)
              (BaseCom.c_eval
                (coherentPrepPk (pkCohG (dim := 1 + ((a + b) + t)) 1 a (skipLift b t pkA)) a)
                (BaseCom.c_eval
                  (Com.embedU (coherentPrepHG 1 (a + b) : BaseUCom (1 + ((a + b) + t))))
                  (freshInput (a + b) t ρw))))) := by
  -- STAGE 1: recycled → distinct ∘ distinct
  rw [recTwoReg_eq_distDist a b t pkA pkB hwtA hwtB ρw]
  -- STAGE 2a: A's prefix extraction (inner)
  rw [distCountdownG_prefix_extract 1 a (b + t) (le_refl 1) (by omega) (skipLift b t pkA)
    (fun i => skipLift_wellTyped b t pkA hwtA i) (freshInput (a + b) t ρw)]
  -- STAGE 2b: B's prefix extraction (outer)
  rw [distCountdownG_prefix_extract (1 + a) b t (by omega) (by omega) pkB hwtB]
  -- STAGE 2c-i: B's H-prep defers left past A's bare countdown
  have hHBdef : ∀ σ : DensityMat (1 + ((a + b) + t)),
      BaseCom.c_eval (Com.embedU (coherentPrepHG (1 + a) b : BaseUCom (1 + ((a + b) + t))))
          (BaseCom.c_eval (semiClassicalCountdownAt (1 + ((a + b) + t)) 1 a a) σ)
        = BaseCom.c_eval (semiClassicalCountdownAt (1 + ((a + b) + t)) 1 a a)
            (BaseCom.c_eval
              (Com.embedU (coherentPrepHG (1 + a) b : BaseUCom (1 + ((a + b) + t)))) σ) :=
    fun σ => embedU_defers_scCountdownAt (coherentPrepHG (1 + a) b) 1 a a (le_refl a)
      (fun q hq1 hq2 =>
        is_fresh_coherentPrepHG_out (1 + a) q (by omega) b (fun k _ => by omega)) σ
  -- STAGE 2c-ii: B's pk-prep defers left past A's bare countdown
  have hPkBdef : ∀ σ : DensityMat (1 + ((a + b) + t)),
      BaseCom.c_eval (coherentPrepPk (pkCohG (dim := 1 + ((a + b) + t)) (1 + a) b pkB) b)
          (BaseCom.c_eval (semiClassicalCountdownAt (1 + ((a + b) + t)) 1 a a) σ)
        = BaseCom.c_eval (semiClassicalCountdownAt (1 + ((a + b) + t)) 1 a a)
            (BaseCom.c_eval
              (coherentPrepPk (pkCohG (dim := 1 + ((a + b) + t)) (1 + a) b pkB) b) σ) := by
    intro σ
    rw [coherentPrepPkG_eq_embedU (1 + a) b (by omega) (by omega) pkB b,
        coherentPrepPkG_eq_embedU (1 + a) b (by omega) (by omega) pkB b]
    exact embedU_defers_scCountdownAt (coherentPrepPkUG (1 + a) b pkB b) 1 a a (le_refl a)
      (fun q hq1 hq2 =>
        is_fresh_low_coherentPrepPkUG (1 + a) b pkB q (by omega) hq2 b) σ
  -- STAGE 2d-i: B's H-prep slides past A's pk-prep (band freshness)
  have hswap : BaseCom.c_eval
      (Com.embedU (coherentPrepHG (1 + a) b : BaseUCom (1 + ((a + b) + t))))
      (BaseCom.c_eval
        (coherentPrepPk (pkCohG (dim := 1 + ((a + b) + t)) 1 a (skipLift b t pkA)) a)
        (BaseCom.c_eval (Com.embedU (coherentPrepHG 1 a : BaseUCom (1 + ((a + b) + t))))
          (freshInput (a + b) t ρw)))
    = BaseCom.c_eval
        (coherentPrepPk (pkCohG (dim := 1 + ((a + b) + t)) 1 a (skipLift b t pkA)) a)
        (BaseCom.c_eval (Com.embedU (coherentPrepHG (1 + a) b : BaseUCom (1 + ((a + b) + t))))
          (BaseCom.c_eval (Com.embedU (coherentPrepHG 1 a : BaseUCom (1 + ((a + b) + t))))
            (freshInput (a + b) t ρw))) := by
    rw [coherentPrepPkG_eq_embedU 1 a (le_refl 1) (by omega) (skipLift b t pkA) a,
        coherentPrepPkG_eq_embedU 1 a (le_refl 1) (by omega) (skipLift b t pkA) a]
    exact embedU_channel_swap (coherentPrepHG (1 + a) b)
      (coherentPrepPkUG 1 a (skipLift b t pkA) a)
      (coherentPrepHG_comm_of_fresh (1 + a) (coherentPrepPkUG 1 a (skipLift b t pkA) a)
        (by omega) b
        (fun k' hk' => is_fresh_band_coherentPrepPkUG_skipLift a b t pkA (1 + a + k')
          (by omega) (by omega) a (le_refl a))) _
  -- STAGE 2d-ii: the two H-blocks merge into H on ALL a+b records
  have hmerge : BaseCom.c_eval
      (Com.embedU (coherentPrepHG (1 + a) b : BaseUCom (1 + ((a + b) + t))))
      (BaseCom.c_eval (Com.embedU (coherentPrepHG 1 a : BaseUCom (1 + ((a + b) + t))))
        (freshInput (a + b) t ρw))
    = BaseCom.c_eval (Com.embedU (coherentPrepHG 1 (a + b) : BaseUCom (1 + ((a + b) + t))))
        (freshInput (a + b) t ρw) :=
    embedU_channel_merge (coherentPrepHG (1 + a) b) (coherentPrepHG 1 a)
      (coherentPrepHG 1 (a + b))
      ((coherentPrepHG_merge (dim := 1 + ((a + b) + t)) a (by omega) b).symm) _
  rw [hHBdef, hPkBdef, hswap, hmerge]

#verify_clean recTwoReg_channel_extract

end FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegFaithful

/-! ═══════════════════════════════════════════════════════════════════════════
    APPENDED ROUND — THE TWO-REGISTER BORN BRIDGE to the repo's `liftedTwoRegQFT`.

    From the closed channel extraction (`recTwoReg_channel_extract`), the fibre-summed diagonal
    record marginal of the RECYCLED two-register circuit on the fresh pure input
    `|0⟩ ⊗ |0…0⟩_{a+b} ⊗ ψ_w` equals `prob_partial_meas` of outcome `s` on the `a+b` record wires
    of the REAL two-register circuit `liftedTwoRegQFT ∘ BR_A ∘ BR_B` run on the base-0
    two-register phase-kicked prep `prepVec0Two`.  Numerically locked by
    `.recycle_design/validate_8c.py` (worst 7e-16).

    Mirrors STEP 8b (`RecycledFaithfulIQFTBridge`) at register width `a+b`:
      A.  `bitFixed_zero_twoReg` — the recycled output density is wire-`0`-`|0⟩`-supported
          (register B's `recH2FoldFaithful` + `recCohCountdownFaithful_factorization`, fed the
          band `BitFixed` facts of §3 transported through `recCountdownG_eq_dist`).
      B.  `twoRegPrepInput_pure` (purity) + `scAB_join_diag` (the sc→coherent JOIN, via the two
          `h2foldAt`s and the §5 deferral engine on the `map (1+a+·)`-twin of coherent-B).
      C.  `twoReg_prepVec1_strip` — every base-1 factor is `map (1+·)` of a base-0 factor;
          `uc_eval_map_qubits_shift_kron_vec` (m := 1) strips the wire-0 spectator.
      D.  `twoReg_qft_reassembly` — the four bricks (two disjoint-region commutes, two mapped
          bit-reversal involutions) reconstruct the REAL `liftedTwoRegQFT ∘ BR_A ∘ BR_B`.

    Kernel-clean: no `sorry` / `native_decide` / `admit` / new axiom; `#verify_clean` each. -/

namespace FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegFaithful

open FormalRV.Framework
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT
  (recCountdownFaithful coherentPrepPk recH2FoldFaithful recCohCountdownFaithful_factorization)
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulBased
  (recG embRecG embCohG pkRecG pkCohG distCountdownG coherentPrepHG
   basejc_not_mem_embRecG recCountdownG_eq_dist)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
  (semiClassicalCountdownAt coherentCountdownAt h2foldAt uc_eval_map_qubits_countdown
   uc_eval_map_qubits_IQFT_decomp is_fresh_map_qubits_add coherentTwoRegU_eq_lifted map_qubits_H)
open FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify (MeasFixed)
open FormalRV.QFT.RecycledQFT.Support.SwapRelocation (BitFixed)
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulCrux
  (angCanon freshInput freshRecords bitFixed_zero_kronSq_proj0 ptrace_diag_of_bitFixed0
   measFixed_of_bitFixed proj_comm_map_qubits)
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge
  (prepFoldU coherentPrepH0 lift_partial_meas_index prob_partial_meas_strip_wire0
   freshRecords_pure proj0_outer c_eval_coherentPrepPk_conj uc_eval_prepFoldU_shift
   map_qubits_comp_funext wellTyped_prepFoldU wellTyped_map_qubits_of_bound
   countdown_wellTyped br_br_eq_one br_mapped_involution)
open FormalRV.QFT.SemiClassical.DenIIIBornBridge (prob_partial_meas_eq_embed_density_diagonal)
open FormalRV.SQIRPort
  (map_qubits partial_meas_index prob_partial_meas IQFT bit_reversal_swaps real_QFTinv_layer
   bit_reversal_swaps_well_typed iqft_wellTyped pad_u_comm_uc_eval_of_fresh
   uc_eval_control_register_circuit_kron_vec matrix_eq_of_f_to_vec_action)
open FormalRV.Shor.ShiftBaseCom (kronSq kron_vec_outer_mul_conjTranspose)
open FormalRV.Core.DensityPtrace (ptraceFirst)
open FormalRV.QFT.TwoRegisterQFT (uc_eval_map_qubits_shift_kron_vec)
open scoped Matrix

/-! ### §8 — TASK A: the recycled two-register output is wire-`0`-`|0⟩`-supported. -/

/-- **★ THE LHS BitFixed-0 FACT (two-register).**  `c_eval (recTwoRegFaithful …) (freshInput …)` is
    `BitFixed 0 false` (`b > 0`).  The OUTER register-B recycled countdown coincides with its
    faithful coherent countdown on the intermediate state (`recH2FoldFaithful` at base `1+a`, whose
    `MeasFixed` inputs are the §3 band facts `sigma1_bitFixed_bandB` transported from the DISTINCT
    A-evolution through `recCountdownG_eq_dist`), which then factors wire `0` out as a clean
    `|0⟩⟨0|` (`recCohCountdownFaithful_factorization`, stage `0` = the last recording reset). -/
theorem bitFixed_zero_twoReg (a b t : Nat) (hb : 0 < b)
    (pkA pkB : Nat → BaseUCom (1 + t))
    (hwtA : ∀ i, UCom.WellTyped (1 + t) (pkA i)) (ρw : Square t) :
    BitFixed 0 false
      (BaseCom.c_eval (recTwoRegFaithful a b t pkA pkB) (freshInput (a + b) t ρw)) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  -- expose the useq composition (A's recycled countdown first, then B's)
  show BitFixed 0 false
    (BaseCom.c_eval
      (recCountdownFaithful (dim := 1 + ((a + (b' + 1)) + t)) (b' + 1) angCanon (recG (1 + a))
        (pkRecG (dim := 1 + ((a + (b' + 1)) + t)) (1 + a) (b' + 1) pkB) (b' + 1))
      (BaseCom.c_eval
        (recCountdownFaithful (dim := 1 + ((a + (b' + 1)) + t)) a angCanon (recG 1)
          (pkRecG (dim := 1 + ((a + (b' + 1)) + t)) 1 a (skipLift (b' + 1) t pkA)) a)
        (freshInput (a + (b' + 1)) t ρw)))
  -- A's recycled countdown = A's distinct countdown on the fresh input
  obtain ⟨h0, hlow, -⟩ := freshInput_recInvariantG_A a (b' + 1) t ρw
  have hA := recCountdownG_eq_dist (dim := 1 + ((a + (b' + 1)) + t)) 1 a ((b' + 1) + t)
    (le_refl 1) (by omega) (skipLift (b' + 1) t pkA)
    (fun i => skipLift_wellTyped (b' + 1) t pkA hwtA i) (freshInput (a + (b' + 1)) t ρw)
    h0 (fun jc hjc => hlow jc hjc)
  -- the recH2Fold hypotheses at base 1+a
  have hdim : 0 < 1 + ((a + (b' + 1)) + t) := by omega
  have hrange : ∀ jc, jc < b' + 1 →
      recG (1 + a) jc < 1 + ((a + (b' + 1)) + t) ∧ recG (1 + a) jc ≠ 0 := by
    intro jc _
    have hrec : recG (1 + a) jc = 1 + a + jc := rfl
    rw [hrec]
    exact ⟨by omega, by omega⟩
  have hinj : ∀ jc jc', jc < b' + 1 → jc' < b' + 1 →
      recG (1 + a) jc = recG (1 + a) jc' → jc = jc' := by
    intro jc jc' _ _ he
    have h1 : recG (1 + a) jc = 1 + a + jc := rfl
    have h2 : recG (1 + a) jc' = 1 + a + jc' := rfl
    rw [h1, h2] at he
    omega
  have hpk_comm : ∀ k jc, jc < b' + 1 → ∀ bb,
      BaseUCom.proj (recG (1 + a) jc) (1 + ((a + (b' + 1)) + t)) bb
          * uc_eval (pkRecG (dim := 1 + ((a + (b' + 1)) + t)) (1 + a) (b' + 1) pkB k)
        = uc_eval (pkRecG (dim := 1 + ((a + (b' + 1)) + t)) (1 + a) (b' + 1) pkB k)
          * BaseUCom.proj (recG (1 + a) jc) (1 + ((a + (b' + 1)) + t)) bb := by
    intro k jc hjc bb
    have hrec : recG (1 + a) jc = 1 + a + jc := rfl
    rw [hrec]
    show BaseUCom.proj (1 + a + jc) (1 + ((a + (b' + 1)) + t)) bb
        * uc_eval (map_qubits (embRecG (1 + a) (b' + 1)) (pkB k)) = _
    exact proj_comm_map_qubits (dim := 1 + ((a + (b' + 1)) + t)) (embRecG (1 + a) (b' + 1))
      (1 + a + jc) (basejc_not_mem_embRecG (1 + a) (b' + 1) jc (by omega) hjc) (pkB k) bb
  have hmf : ∀ jj, jj < b' + 1 →
      MeasFixed (recG (1 + a) jj)
        (BaseCom.c_eval
          (recCountdownFaithful (dim := 1 + ((a + (b' + 1)) + t)) a angCanon (recG 1)
            (pkRecG (dim := 1 + ((a + (b' + 1)) + t)) 1 a (skipLift (b' + 1) t pkA)) a)
          (freshInput (a + (b' + 1)) t ρw)) := by
    intro jj hjj
    have hrec : recG (1 + a) jj = 1 + a + jj := rfl
    rw [hrec, hA]
    exact measFixed_of_bitFixed (1 + a + jj) false _
      (sigma1_bitFixed_bandB a (b' + 1) t pkA ρw jj hjj)
  rw [recH2FoldFaithful (dim := 1 + ((a + (b' + 1)) + t)) (b' + 1) angCanon (recG (1 + a))
    (pkRecG (dim := 1 + ((a + (b' + 1)) + t)) (1 + a) (b' + 1) pkB) hdim hrange hinj hpk_comm
    (BaseCom.c_eval
      (recCountdownFaithful (dim := 1 + ((a + (b' + 1)) + t)) a angCanon (recG 1)
        (pkRecG (dim := 1 + ((a + (b' + 1)) + t)) 1 a (skipLift (b' + 1) t pkA)) a)
      (freshInput (a + (b' + 1)) t ρw)) hmf]
  have hr : recG (1 + a) 0 < 1 + ((a + (b' + 1)) + t) := by
    have h : recG (1 + a) 0 = 1 + a := rfl
    rw [h]; omega
  have hr0 : (0 : Nat) ≠ recG (1 + a) 0 := by
    have h : recG (1 + a) 0 = 1 + a := rfl
    rw [h]; omega
  rw [recCohCountdownFaithful_factorization (t := (a + (b' + 1)) + t) (b' + 1) angCanon
    (recG (1 + a)) (pkRecG (dim := 1 + ((a + (b' + 1)) + t)) (1 + a) (b' + 1) pkB) hr hr0 b'
    (BaseCom.c_eval
      (recCountdownFaithful (dim := 1 + ((a + (b' + 1)) + t)) a angCanon (recG 1)
        (pkRecG (dim := 1 + ((a + (b' + 1)) + t)) 1 a (skipLift (b' + 1) t pkA)) a)
      (freshInput (a + (b' + 1)) t ρw))]
  exact bitFixed_zero_kronSq_proj0 _

#verify_clean bitFixed_zero_twoReg

/-! ### §9 — TASK B (purity): the prep chain on the pure work input is a pure density. -/

/-- The two-register base-1 phase-kicked prep VECTOR: B's pk-fold, then A's (skip-lifted) pk-fold,
    then H on all `a+b` records, applied to `|0⟩₀ ⊗ |0…0⟩_{a+b} ⊗ ψ_w` — the pure-state form of the
    `recTwoReg_channel_extract` prep chain. -/
noncomputable def prepVecTwo1 (a b t : Nat) (pkA pkB : Nat → BaseUCom (1 + t))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ) : Matrix (Fin (2 ^ (1 + ((a + b) + t)))) (Fin 1) ℂ :=
  uc_eval (prepFoldU (pkCohG (dim := 1 + ((a + b) + t)) (1 + a) b pkB) b)
    * (uc_eval (prepFoldU (pkCohG (dim := 1 + ((a + b) + t)) 1 a (skipLift b t pkA)) a)
      * (uc_eval (coherentPrepHG 1 (a + b) : BaseUCom (1 + ((a + b) + t)))
        * kron_vec (basis_vector (2 ^ 1) 0)
            (kron_vec (basis_vector (2 ^ (a + b)) 0) ψw)))

/-- **PURITY of the two-register prep chain.**  On the pure work density `ψ_w ψ_wᴴ`, the
    `recTwoReg_channel_extract` prep chain (H-block ; A's pk-prep ; B's pk-prep) is the pure density
    of `prepVecTwo1`.  Reuses 8b: `freshRecords_pure` (w := a+b), `proj0_outer`,
    `kron_vec_outer_mul_conjTranspose`, `c_eval_coherentPrepPk_conj` (family-parametric, twice). -/
theorem twoRegPrepInput_pure (a b t : Nat) (pkA pkB : Nat → BaseUCom (1 + t))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ) :
    BaseCom.c_eval (coherentPrepPk (pkCohG (dim := 1 + ((a + b) + t)) (1 + a) b pkB) b)
      (BaseCom.c_eval
        (coherentPrepPk (pkCohG (dim := 1 + ((a + b) + t)) 1 a (skipLift b t pkA)) a)
        (BaseCom.c_eval (Com.embedU (coherentPrepHG 1 (a + b) : BaseUCom (1 + ((a + b) + t))))
          (freshInput (a + b) t (ψw * ψw.conjTranspose))))
      = prepVecTwo1 a b t pkA pkB ψw * (prepVecTwo1 a b t pkA pkB ψw).conjTranspose := by
  unfold freshInput prepVecTwo1
  rw [freshRecords_pure (a + b) t ψw, proj0_outer, ← kron_vec_outer_mul_conjTranspose,
      BaseCom.c_eval_embedU,
      c_eval_coherentPrepPk_conj (show 0 < 1 + ((a + b) + t) by omega)
        (pkCohG (dim := 1 + ((a + b) + t)) 1 a (skipLift b t pkA)) a,
      c_eval_coherentPrepPk_conj (show 0 < 1 + ((a + b) + t) by omega)
        (pkCohG (dim := 1 + ((a + b) + t)) (1 + a) b pkB) b]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

#verify_clean twoRegPrepInput_pure

/-! ### §10 — TASK B (the JOIN): scA ; scB ≡ one coherent `embedU`, diagonally. -/

/-- **★ THE TWO-COUNTDOWN JOIN (diagonal).**  For every input `σ` and index, the two bare offset
    semi-classical countdowns (A at base `1`, then B at base `1+a`) have the SAME diagonal as the
    SINGLE coherent channel `embedU (CC_B ; CC_A)`.  Route: (i) `h2foldAt` (base `1+a`) on the
    OUTER application; (ii) the coherent-B channel equals its `map (1+a+·)`-mapped-countdown twin
    (`uc_eval_map_qubits_countdown`, same conjugation), which DEFERS past scA by the §5 engine
    (`embedU_defers_scCountdownAt` + `is_fresh_map_qubits_add`, all B-wires `≥ 1+a`);
    (iii) `h2foldAt` (base `1`) on the now-outer scA; (iv) the two `embedU`s merge. -/
theorem scAB_join_diag (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (σ : DensityMat (1 + ((a + b) + t))) (idx : Fin (2 ^ (1 + ((a + b) + t)))) :
    (BaseCom.c_eval (semiClassicalCountdownAt (1 + ((a + b) + t)) (1 + a) b b)
        (BaseCom.c_eval (semiClassicalCountdownAt (1 + ((a + b) + t)) 1 a a) σ)) idx idx
      = (BaseCom.c_eval
          (Com.embedU (UCom.seq (coherentCountdownAt (1 + ((a + b) + t)) (1 + a) b b)
            (coherentCountdownAt (1 + ((a + b) + t)) 1 a a)))
          σ) idx idx := by
  have hfitB : 1 + a + b ≤ 1 + ((a + b) + t) := by omega
  have hfitA : 1 + a ≤ 1 + ((a + b) + t) := by omega
  have hdimD : 0 < 1 + ((a + b) + t) := by omega
  -- (i) the OUTER register-B countdown coherent-izes diagonally
  rw [h2foldAt (1 + a) b hfitB hdimD
      (BaseCom.c_eval (semiClassicalCountdownAt (1 + ((a + b) + t)) 1 a a) σ) idx]
  -- (ii) trade coherent-B for its mapped-countdown twin and DEFER it past scA
  have hucB : (uc_eval (map_qubits (fun r => 1 + a + r)
      (real_QFTinv_layer.countdown b b : BaseUCom b) : BaseUCom (1 + ((a + b) + t)))
        : Square (1 + ((a + b) + t)))
      = uc_eval (coherentCountdownAt (1 + ((a + b) + t)) (1 + a) b b) :=
    uc_eval_map_qubits_countdown (1 + a) b hb (by omega) b (le_refl b)
  have hch : ∀ τ : DensityMat (1 + ((a + b) + t)),
      BaseCom.c_eval (Com.embedU (coherentCountdownAt (1 + ((a + b) + t)) (1 + a) b b)) τ
        = BaseCom.c_eval (Com.embedU (map_qubits (fun r => 1 + a + r)
            (real_QFTinv_layer.countdown b b : BaseUCom b)
              : BaseUCom (1 + ((a + b) + t)))) τ := by
    intro τ
    simp only [BaseCom.c_eval_embedU, hucB]
  rw [hch,
      embedU_defers_scCountdownAt
        (map_qubits (fun r => 1 + a + r)
          (real_QFTinv_layer.countdown b b : BaseUCom b) : BaseUCom (1 + ((a + b) + t)))
        1 a a (le_refl a)
        (fun q _ hq2 => is_fresh_map_qubits_add (1 + a) q hq2 (real_QFTinv_layer.countdown b b))
        σ,
      ← hch]
  -- (iii) the INNER register-A countdown coherent-izes diagonally
  rw [h2foldAt 1 a hfitA hdimD
      (BaseCom.c_eval (Com.embedU (coherentCountdownAt (1 + ((a + b) + t)) (1 + a) b b)) σ) idx]
  -- (iv) merge the two coherent channels into ONE embedU
  rw [show BaseCom.c_eval (Com.embedU (coherentCountdownAt (1 + ((a + b) + t)) 1 a a))
        (BaseCom.c_eval (Com.embedU (coherentCountdownAt (1 + ((a + b) + t)) (1 + a) b b)) σ)
      = BaseCom.c_eval
          (Com.embedU (UCom.seq (coherentCountdownAt (1 + ((a + b) + t)) (1 + a) b b)
            (coherentCountdownAt (1 + ((a + b) + t)) 1 a a))) σ
    from congrFun
      (BaseCom.c_equiv_useq_embedU_embedU (coherentCountdownAt (1 + ((a + b) + t)) (1 + a) b b)
        (coherentCountdownAt (1 + ((a + b) + t)) 1 a a)) σ]

#verify_clean scAB_join_diag

/-! ### §11 — TASK C: the base-0 two-register prep objects and the wire-0 STRIP. -/

/-- Register A's base-0 core embedding at stage `k`: core control `0 ↦ k` (A-record wire `k`), core
    work wire `i+1 ↦ (a+b)+i` (the shared work block). -/
def embA0 (a b : Nat) (k : Nat) : Nat → Nat := fun j =>
  match j with
  | 0 => k
  | i + 1 => (a + b) + i

/-- Register B's base-0 core embedding at stage `k`: core control `0 ↦ a+k` (B-record wire `a+k`),
    core work wire `i+1 ↦ (a+b)+i` (the SAME shared work block). -/
def embB0 (a b : Nat) (k : Nat) : Nat → Nat := fun j =>
  match j with
  | 0 => a + k
  | i + 1 => (a + b) + i

/-- Register A's base-0 relocated phase-kick at stage `k`. -/
noncomputable def pkA0 (a b t : Nat) (pkA : Nat → BaseUCom (1 + t)) (k : Nat) :
    BaseUCom ((a + b) + t) :=
  map_qubits (embA0 a b k) (pkA k)

/-- Register B's base-0 relocated phase-kick at stage `k`. -/
noncomputable def pkB0 (a b t : Nat) (pkB : Nat → BaseUCom (1 + t)) (k : Nat) :
    BaseUCom ((a + b) + t) :=
  map_qubits (embB0 a b k) (pkB k)

/-- **The base-0 two-register phase-kicked prep state** on `(a+b)+t` wires: H on all `a+b` records,
    then A's pk-fold (descending), then B's pk-fold (descending), on `|0…0⟩_{a+b} ⊗ ψ_w` — matching
    `psi_prep0` of `validate_8c.py`. -/
noncomputable def prepVec0Two (a b t : Nat) (pkA pkB : Nat → BaseUCom (1 + t))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ) : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ :=
  uc_eval (prepFoldU (pkB0 a b t pkB) b)
    * (uc_eval (prepFoldU (pkA0 a b t pkA) a)
      * (uc_eval (coherentPrepH0 (a + b) : BaseUCom ((a + b) + t))
        * kron_vec (basis_vector (2 ^ (a + b)) 0) ψw))

/-- `coherentPrepHG base` is the `prepFoldU` of the base-`base` H stages (mirror of 8b's
    `coherentPrepH_eq_fold`). -/
theorem coherentPrepHG_eq_fold {dim : Nat} (base : Nat) :
    ∀ k, (coherentPrepHG base k : BaseUCom dim)
      = prepFoldU (fun j => BaseUCom.H (base + j)) k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    show UCom.seq (BaseUCom.H (base + k)) (coherentPrepHG base k)
        = UCom.seq (BaseUCom.H (base + k)) (prepFoldU (fun j => BaseUCom.H (base + j)) k)
    rw [ih]

#verify_clean coherentPrepHG_eq_fold

/-- **★ THE FULL WIRE-0 STRIP (two-register).**  The coherent two-countdown matrix applied to the
    base-1 prep vector factors as `|0⟩ ⊗ (base-0 countdowns · prepVec0Two)`: every one of the FIVE
    base-1 factors (H-block, A-pk-fold, B-pk-fold, coherent-B, coherent-A) is the `map (1+·)` of its
    base-0 analog, and `uc_eval_map_qubits_shift_kron_vec` (m := 1) strips wire `0` through all. -/
theorem twoReg_prepVec1_strip (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (pkA pkB : Nat → BaseUCom (1 + t))
    (hwtA : ∀ i, UCom.WellTyped (1 + t) (pkA i)) (hwtB : ∀ i, UCom.WellTyped (1 + t) (pkB i))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ) :
    uc_eval (UCom.seq (coherentCountdownAt (1 + ((a + b) + t)) (1 + a) b b)
        (coherentCountdownAt (1 + ((a + b) + t)) 1 a a))
        * prepVecTwo1 a b t pkA pkB ψw
      = kron_vec (basis_vector (2 ^ 1) 0)
          (uc_eval (map_qubits (fun q => 0 + q)
              (real_QFTinv_layer.countdown a a : BaseUCom a) : BaseUCom ((a + b) + t))
            * (uc_eval (map_qubits (fun q => a + q)
                (real_QFTinv_layer.countdown b b : BaseUCom b) : BaseUCom ((a + b) + t))
              * prepVec0Two a b t pkA pkB ψw)) := by
  have h1d : 1 < 1 + ((a + b) + t) := by omega
  -- (a) H-prep bridge + well-typedness
  have hH : (uc_eval (coherentPrepHG 1 (a + b) : BaseUCom (1 + ((a + b) + t)))
      : Square (1 + ((a + b) + t)))
      = uc_eval (map_qubits (fun q => 1 + q)
          (coherentPrepH0 (a + b) : BaseUCom ((a + b) + t)) : BaseUCom (1 + ((a + b) + t))) := by
    rw [coherentPrepHG_eq_fold]
    exact uc_eval_prepFoldU_shift h1d (fun j => BaseUCom.H j) (fun j => BaseUCom.H (1 + j))
      (fun k => by
        show (uc_eval (map_qubits (fun q => 1 + q)
            (BaseUCom.H k : BaseUCom ((a + b) + t)) : BaseUCom (1 + ((a + b) + t)))
            : Square (1 + ((a + b) + t)))
          = uc_eval (BaseUCom.H (1 + k) : BaseUCom (1 + ((a + b) + t)))
        rw [map_qubits_H]) (a + b)
  have hwtH0 : UCom.WellTyped ((a + b) + t) (coherentPrepH0 (a + b) : BaseUCom ((a + b) + t)) :=
    wellTyped_prepFoldU _ (by omega) (a + b)
      (fun j hj => UCom.WellTyped.app1 (show j < (a + b) + t by omega))
  -- (b) A-kick fold bridge (composite-map collapse) + well-typedness
  have hstageA : ∀ k, (uc_eval (map_qubits (fun q => 1 + q)
      (pkA0 a b t pkA k) : BaseUCom (1 + ((a + b) + t))) : Square (1 + ((a + b) + t)))
        = uc_eval (pkCohG (dim := 1 + ((a + b) + t)) 1 a (skipLift b t pkA) k) := by
    intro k
    have hterm : (map_qubits (fun q => 1 + q)
        (pkA0 a b t pkA k) : BaseUCom (1 + ((a + b) + t)))
          = pkCohG (dim := 1 + ((a + b) + t)) 1 a (skipLift b t pkA) k := by
      rw [pkCohG_skipLift_collapse]
      exact map_qubits_comp_funext (fun q => 1 + q) (embA0 a b k)
        (fun q => embCohG 1 a k (skipB b q))
        (fun j => by
          cases j with
          | zero => rfl
          | succ i => show 1 + ((a + b) + i) = 1 + a + (b + i); omega)
        (pkA k)
    rw [hterm]
  have hPkA : (uc_eval (prepFoldU (pkCohG (dim := 1 + ((a + b) + t)) 1 a (skipLift b t pkA)) a)
      : Square (1 + ((a + b) + t)))
      = uc_eval (map_qubits (fun q => 1 + q)
          (prepFoldU (pkA0 a b t pkA) a) : BaseUCom (1 + ((a + b) + t))) :=
    uc_eval_prepFoldU_shift h1d (pkA0 a b t pkA)
      (pkCohG (dim := 1 + ((a + b) + t)) 1 a (skipLift b t pkA)) hstageA a
  have hwtPkA0 : UCom.WellTyped ((a + b) + t) (prepFoldU (pkA0 a b t pkA) a) :=
    wellTyped_prepFoldU (pkA0 a b t pkA) (by omega) a
      (fun j hj =>
        wellTyped_map_qubits_of_bound (embA0 a b j) (pkA j) (hwtA j)
          (fun n hn => by
            cases n with
            | zero => show j < (a + b) + t; omega
            | succ i => show (a + b) + i < (a + b) + t; omega)
          (fun m n hm hn hmn => by
            cases m with
            | zero =>
              cases n with
              | zero => rfl
              | succ n' => exfalso; have h : j = (a + b) + n' := hmn; omega
            | succ m' =>
              cases n with
              | zero => exfalso; have h : (a + b) + m' = j := hmn; omega
              | succ n' => have h : (a + b) + m' = (a + b) + n' := hmn; omega))
  -- (c) B-kick fold bridge + well-typedness
  have hstageB : ∀ k, (uc_eval (map_qubits (fun q => 1 + q)
      (pkB0 a b t pkB k) : BaseUCom (1 + ((a + b) + t))) : Square (1 + ((a + b) + t)))
        = uc_eval (pkCohG (dim := 1 + ((a + b) + t)) (1 + a) b pkB k) := by
    intro k
    have hterm : (map_qubits (fun q => 1 + q)
        (pkB0 a b t pkB k) : BaseUCom (1 + ((a + b) + t)))
          = pkCohG (dim := 1 + ((a + b) + t)) (1 + a) b pkB k := by
      show (map_qubits (fun q => 1 + q)
          (map_qubits (embB0 a b k) (pkB k)) : BaseUCom (1 + ((a + b) + t)))
        = map_qubits (embCohG (1 + a) b k) (pkB k)
      exact map_qubits_comp_funext (fun q => 1 + q) (embB0 a b k) (embCohG (1 + a) b k)
        (fun j => by
          cases j with
          | zero => show 1 + (a + k) = 1 + a + k; omega
          | succ i => show 1 + ((a + b) + i) = 1 + a + b + i; omega)
        (pkB k)
    rw [hterm]
  have hPkB : (uc_eval (prepFoldU (pkCohG (dim := 1 + ((a + b) + t)) (1 + a) b pkB) b)
      : Square (1 + ((a + b) + t)))
      = uc_eval (map_qubits (fun q => 1 + q)
          (prepFoldU (pkB0 a b t pkB) b) : BaseUCom (1 + ((a + b) + t))) :=
    uc_eval_prepFoldU_shift h1d (pkB0 a b t pkB)
      (pkCohG (dim := 1 + ((a + b) + t)) (1 + a) b pkB) hstageB b
  have hwtPkB0 : UCom.WellTyped ((a + b) + t) (prepFoldU (pkB0 a b t pkB) b) :=
    wellTyped_prepFoldU (pkB0 a b t pkB) (by omega) b
      (fun j hj =>
        wellTyped_map_qubits_of_bound (embB0 a b j) (pkB j) (hwtB j)
          (fun n hn => by
            cases n with
            | zero => show a + j < (a + b) + t; omega
            | succ i => show (a + b) + i < (a + b) + t; omega)
          (fun m n hm hn hmn => by
            cases m with
            | zero =>
              cases n with
              | zero => rfl
              | succ n' => exfalso; have h : a + j = (a + b) + n' := hmn; omega
            | succ m' =>
              cases n with
              | zero => exfalso; have h : (a + b) + m' = a + j := hmn; omega
              | succ n' => have h : (a + b) + m' = (a + b) + n' := hmn; omega))
  -- (d) countdown bridges + well-typedness
  have hCA : (uc_eval (coherentCountdownAt (1 + ((a + b) + t)) 1 a a)
      : Square (1 + ((a + b) + t)))
      = uc_eval (map_qubits (fun q => 1 + q)
          (map_qubits (fun q => 0 + q)
            (real_QFTinv_layer.countdown a a : BaseUCom a) : BaseUCom ((a + b) + t))
        : BaseUCom (1 + ((a + b) + t))) := by
    rw [map_qubits_comp_funext (fun q => 1 + q) (fun q => 0 + q) (fun r => 1 + r)
      (fun q => by show 1 + (0 + q) = 1 + q; omega) (real_QFTinv_layer.countdown a a)]
    exact (uc_eval_map_qubits_countdown 1 a ha (by omega) a (le_refl a)).symm
  have hCB : (uc_eval (coherentCountdownAt (1 + ((a + b) + t)) (1 + a) b b)
      : Square (1 + ((a + b) + t)))
      = uc_eval (map_qubits (fun q => 1 + q)
          (map_qubits (fun q => a + q)
            (real_QFTinv_layer.countdown b b : BaseUCom b) : BaseUCom ((a + b) + t))
        : BaseUCom (1 + ((a + b) + t))) := by
    rw [map_qubits_comp_funext (fun q => 1 + q) (fun q => a + q) (fun r => 1 + a + r)
      (fun q => by show 1 + (a + q) = 1 + a + q; omega) (real_QFTinv_layer.countdown b b)]
    exact (uc_eval_map_qubits_countdown (1 + a) b hb (by omega) b (le_refl b)).symm
  have hwtCdA0 : UCom.WellTyped ((a + b) + t)
      (map_qubits (fun q => 0 + q) (real_QFTinv_layer.countdown a a : BaseUCom a)
        : BaseUCom ((a + b) + t)) :=
    wellTyped_map_qubits_of_bound (fun q => 0 + q) (real_QFTinv_layer.countdown a a)
      (countdown_wellTyped a ha) (fun n hn => by show 0 + n < (a + b) + t; omega)
      (fun m n hm hn he => by
        have h2 : 0 + m = 0 + n := he
        omega)
  have hwtCdB0 : UCom.WellTyped ((a + b) + t)
      (map_qubits (fun q => a + q) (real_QFTinv_layer.countdown b b : BaseUCom b)
        : BaseUCom ((a + b) + t)) :=
    wellTyped_map_qubits_of_bound (fun q => a + q) (real_QFTinv_layer.countdown b b)
      (countdown_wellTyped b hb) (fun n hn => by show a + n < (a + b) + t; omega)
      (fun m n hm hn he => by
        have h2 : a + m = a + n := he
        omega)
  -- assemble: peel the seq, right-associate, strip wire 0 through all five factors
  rw [uc_eval_seq, Matrix.mul_assoc]
  unfold prepVecTwo1 prepVec0Two
  rw [hH, uc_eval_map_qubits_shift_kron_vec (coherentPrepH0 (a + b) : BaseUCom ((a + b) + t))
        hwtH0 (basis_vector (2 ^ 1) 0) (kron_vec (basis_vector (2 ^ (a + b)) 0) ψw),
      hPkA, uc_eval_map_qubits_shift_kron_vec (prepFoldU (pkA0 a b t pkA) a) hwtPkA0
        (basis_vector (2 ^ 1) 0) _,
      hPkB, uc_eval_map_qubits_shift_kron_vec (prepFoldU (pkB0 a b t pkB) b) hwtPkB0
        (basis_vector (2 ^ 1) 0) _,
      hCB, uc_eval_map_qubits_shift_kron_vec
        (map_qubits (fun q => a + q) (real_QFTinv_layer.countdown b b : BaseUCom b)
          : BaseUCom ((a + b) + t)) hwtCdB0 (basis_vector (2 ^ 1) 0) _,
      hCA, uc_eval_map_qubits_shift_kron_vec
        (map_qubits (fun q => 0 + q) (real_QFTinv_layer.countdown a a : BaseUCom a)
          : BaseUCom ((a + b) + t)) hwtCdA0 (basis_vector (2 ^ 1) 0) _]

#verify_clean twoReg_prepVec1_strip

/-! ### §12 — TASK D: the four bricks and the RHS reassembly. -/

/-- `uc_eval (map (a+·) c_b)` commutes with a register-A `pad_u` leaf (wire `q < a`, any `M`) —
    generic-`c_b` mirror of `UB_comm_padA` via `is_fresh_map_qubits_add`. -/
theorem mapShift_comm_pad {dim' dimB : Nat} (a : Nat) (c_b : BaseUCom dimB) (q : Nat)
    (hq : q < a) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    uc_eval (map_qubits (fun r => a + r) c_b : BaseUCom dim') * pad_u dim' q M
      = pad_u dim' q M * uc_eval (map_qubits (fun r => a + r) c_b : BaseUCom dim') :=
  (pad_u_comm_uc_eval_of_fresh q (map_qubits (fun r => a + r) c_b : BaseUCom dim')
    (is_fresh_map_qubits_add a q hq c_b) M).symm

/-- `uc_eval (map (a+·) c_b)` commutes with a register-A CNOT leaf (both wires `< a`) —
    generic-`c_b` mirror of `UB_comm_padctrlA`. -/
theorem mapShift_comm_padctrl {dim' dimB : Nat} (a : Nat) (c_b : BaseUCom dimB) (m n : Nat)
    (hm : m < a) (hn : n < a) :
    uc_eval (map_qubits (fun r => a + r) c_b : BaseUCom dim') * pad_ctrl dim' m n σx
      = pad_ctrl dim' m n σx * uc_eval (map_qubits (fun r => a + r) c_b : BaseUCom dim') := by
  unfold pad_ctrl
  rw [Matrix.mul_add, Matrix.add_mul, mapShift_comm_pad a c_b m hm proj0,
      ← Matrix.mul_assoc, mapShift_comm_pad a c_b m hm proj1, Matrix.mul_assoc,
      mapShift_comm_pad a c_b n hn σx, ← Matrix.mul_assoc]

/-- **★ The generic DISJOINT-REGION circuit commute**: `uc_eval (map (a+·) c_b)` (all wires `≥ a`)
    commutes with `uc_eval (map id c_a)` for any WELL-TYPED `c_a : BaseUCom a` (all wires `< a`).
    Generic-`c_b` mirror of `UB_comm_regA0` (which is `IQFT b`-specific), by induction on `c_a`. -/
theorem mapShift_comm_mapId {dim' dimB : Nat} (a : Nat) (c_b : BaseUCom dimB)
    (c_a : BaseUCom a) (hwt : UCom.WellTyped a c_a) :
    uc_eval (map_qubits (fun r => a + r) c_b : BaseUCom dim')
        * uc_eval (map_qubits (fun q => q) c_a : BaseUCom dim')
      = uc_eval (map_qubits (fun q => q) c_a : BaseUCom dim')
        * uc_eval (map_qubits (fun r => a + r) c_b : BaseUCom dim') := by
  induction c_a with
  | seq c₁ c₂ ih₁ ih₂ =>
    cases hwt with
    | seq h₁ h₂ =>
      show uc_eval (map_qubits (fun r => a + r) c_b : BaseUCom dim')
            * (uc_eval (map_qubits (fun q => q) c₂ : BaseUCom dim')
              * uc_eval (map_qubits (fun q => q) c₁ : BaseUCom dim'))
          = (uc_eval (map_qubits (fun q => q) c₂ : BaseUCom dim')
              * uc_eval (map_qubits (fun q => q) c₁ : BaseUCom dim'))
            * uc_eval (map_qubits (fun r => a + r) c_b : BaseUCom dim')
      rw [← Matrix.mul_assoc, ih₂ h₂, Matrix.mul_assoc, ih₁ h₁, ← Matrix.mul_assoc]
  | app1 u n =>
    cases hwt with
    | app1 hn =>
      cases u with
      | R θ φ lam =>
        show uc_eval (map_qubits (fun r => a + r) c_b : BaseUCom dim')
              * pad_u dim' n (rotation θ φ lam) = _
        exact mapShift_comm_pad a c_b n hn (rotation θ φ lam)
  | app2 u m n =>
    cases hwt with
    | app2 hm hn hmn =>
      cases u
      show uc_eval (map_qubits (fun r => a + r) c_b : BaseUCom dim')
            * pad_ctrl dim' m n σx = _
      exact mapShift_comm_padctrl a c_b m n hm hn
  | app3 u m n p => cases hwt with | app3 _ _ _ _ _ _ => cases u

/-- **The identity-mapped involution LIFT** (generalization of 8b's `br_mapped_involution` from
    `bit_reversal_swaps` to ANY self-inverse well-typed circuit `c` on the top `m` wires of
    `m + T`). -/
theorem mapped_invol_lift {m T : Nat} (c : BaseUCom m) (hwt : UCom.WellTyped m c)
    (hinv : uc_eval c * uc_eval c = 1) :
    uc_eval (map_qubits (fun q => q) c : BaseUCom (m + T))
        * uc_eval (map_qubits (fun q => q) c : BaseUCom (m + T)) = 1 := by
  apply matrix_eq_of_f_to_vec_action
  intro f
  rw [Matrix.one_mul, Matrix.mul_assoc, f_to_vec_kron_split m T f,
      uc_eval_control_register_circuit_kron_vec c hwt (f_to_vec m f)
        (f_to_vec T (fun j => f (m + j))),
      uc_eval_control_register_circuit_kron_vec c hwt (uc_eval c * f_to_vec m f)
        (f_to_vec T (fun j => f (m + j))),
      ← Matrix.mul_assoc, hinv, Matrix.one_mul, ← f_to_vec_kron_split m T f]

/-- **The `a`-SHIFTED bit-reversal involution at dim `a + b`** — the offset analog of 8b's
    `br_mapped_involution`, via `uc_eval_map_qubits_shift_kron_vec` (m := a) on the
    `f_to_vec_kron_split a b` decomposition + `br_br_eq_one`. -/
theorem br_shift_involution (a b : Nat) (hb : 0 < b) :
    uc_eval (map_qubits (fun q => a + q) (bit_reversal_swaps b) : BaseUCom (a + b))
        * uc_eval (map_qubits (fun q => a + q) (bit_reversal_swaps b) : BaseUCom (a + b)) = 1 := by
  apply matrix_eq_of_f_to_vec_action
  intro f
  rw [Matrix.one_mul, Matrix.mul_assoc, f_to_vec_kron_split a b f,
      uc_eval_map_qubits_shift_kron_vec (bit_reversal_swaps b)
        (bit_reversal_swaps_well_typed b hb) (f_to_vec a f) (f_to_vec b (fun j => f (a + j))),
      uc_eval_map_qubits_shift_kron_vec (bit_reversal_swaps b)
        (bit_reversal_swaps_well_typed b hb) (f_to_vec a f)
        (uc_eval (bit_reversal_swaps b : BaseUCom b) * f_to_vec b (fun j => f (a + j))),
      ← Matrix.mul_assoc, br_br_eq_one b hb, Matrix.one_mul, ← f_to_vec_kron_split a b f]

/-- The pure matrix ALGEBRA of the reassembly: with `Ra`/`Rb` commuting with `B`/each other and
    both involutive, `((A·Ra)·(B·Rb))·(Ra·(Rb·ψ)) = A·(B·ψ)`. -/
theorem qft_reassembly_algebra {N : Nat} (A B Ra Rb : Square N)
    (ψ : Matrix (Fin (2 ^ N)) (Fin 1) ℂ)
    (hRaB : Ra * B = B * Ra) (hRbRa : Rb * Ra = Ra * Rb)
    (hRaRa : Ra * Ra = 1) (hRbRb : Rb * Rb = 1) :
    ((A * Ra) * (B * Rb)) * (Ra * (Rb * ψ)) = A * (B * ψ) := by
  calc ((A * Ra) * (B * Rb)) * (Ra * (Rb * ψ))
      = A * ((Ra * B) * (Rb * (Ra * (Rb * ψ)))) := by simp only [Matrix.mul_assoc]
    _ = A * ((B * Ra) * (Rb * (Ra * (Rb * ψ)))) := by rw [hRaB]
    _ = A * (B * (Ra * ((Rb * Ra) * (Rb * ψ)))) := by simp only [Matrix.mul_assoc]
    _ = A * (B * (Ra * ((Ra * Rb) * (Rb * ψ)))) := by rw [hRbRa]
    _ = A * (B * ((Ra * Ra) * ((Rb * Rb) * ψ))) := by simp only [Matrix.mul_assoc]
    _ = A * (B * ψ) := by
        rw [hRaRa, hRbRb, Matrix.one_mul, Matrix.one_mul]

/-- **★★ THE RHS REASSEMBLY.**  At the `(a+b)+t` frame, the REAL two-register circuit
    `liftedTwoRegQFT ∘ BR_A ∘ BR_B` applied to any `ψ'` equals the bare coherent two-countdown
    `CC⁰_A · CC⁰_B · ψ'`: `coherentTwoRegU_eq_lifted` + the two base-decompositions
    (`uc_eval_map_qubits_IQFT_decomp` at bases `0` and `a`) + the four bricks (disjoint-region
    commutes `mapShift_comm_mapId`, involutions `mapped_invol_lift`/`br_shift_involution`). -/
theorem twoReg_qft_reassembly (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (ψ' : Matrix (Fin (2 ^ ((a + b) + t))) (Fin 1) ℂ) :
    uc_eval (FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT a b t)
        * (uc_eval (map_qubits (fun q => q)
              (bit_reversal_swaps a) : BaseUCom ((a + b) + t))
          * (uc_eval (map_qubits (fun q => a + q)
                (bit_reversal_swaps b) : BaseUCom ((a + b) + t))
            * ψ'))
      = uc_eval (coherentCountdownAt ((a + b) + t) 0 a a)
          * (uc_eval (coherentCountdownAt ((a + b) + t) a b b) * ψ') := by
  -- brick 1: BR_A commutes with coherent-B (disjoint regions, through the mapped-countdown twin)
  have hRaB : uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a) : BaseUCom ((a + b) + t))
        * uc_eval (coherentCountdownAt ((a + b) + t) a b b)
      = uc_eval (coherentCountdownAt ((a + b) + t) a b b)
        * uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a) : BaseUCom ((a + b) + t)) := by
    rw [← uc_eval_map_qubits_countdown (dim := (a + b) + t) a b hb (by omega) b (le_refl b)]
    exact (mapShift_comm_mapId a (real_QFTinv_layer.countdown b b) (bit_reversal_swaps a)
      (bit_reversal_swaps_well_typed a ha)).symm
  -- brick 2: BR_B commutes with BR_A (disjoint regions)
  have hRbRa : uc_eval (map_qubits (fun q => a + q)
        (bit_reversal_swaps b) : BaseUCom ((a + b) + t))
        * uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a) : BaseUCom ((a + b) + t))
      = uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a) : BaseUCom ((a + b) + t))
        * uc_eval (map_qubits (fun q => a + q)
            (bit_reversal_swaps b) : BaseUCom ((a + b) + t)) :=
    mapShift_comm_mapId a (bit_reversal_swaps b) (bit_reversal_swaps a)
      (bit_reversal_swaps_well_typed a ha)
  -- brick 3: BR_A is an involution at (a+b)+t
  have hwtRa' : UCom.WellTyped (a + b)
      (map_qubits (fun q => q) (bit_reversal_swaps a) : BaseUCom (a + b)) :=
    wellTyped_map_qubits_of_bound (fun q => q) (bit_reversal_swaps a)
      (bit_reversal_swaps_well_typed a ha) (fun n hn => by show n < a + b; omega)
      (fun m n _ _ h => h)
  have hRaRa : uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a) : BaseUCom ((a + b) + t))
        * uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a) : BaseUCom ((a + b) + t))
      = 1 := by
    rw [show (map_qubits (fun q => q) (bit_reversal_swaps a) : BaseUCom ((a + b) + t))
        = (map_qubits (fun q => q)
            ((map_qubits (fun q => q) (bit_reversal_swaps a)) : BaseUCom (a + b))
          : BaseUCom ((a + b) + t)) from
      (map_qubits_comp_funext (fun q => q) (fun q => q) (fun q => q) (fun _ => rfl)
        (bit_reversal_swaps a)).symm]
    exact mapped_invol_lift
      ((map_qubits (fun q => q) (bit_reversal_swaps a)) : BaseUCom (a + b)) hwtRa'
      (br_mapped_involution a b ha)
  -- brick 4: BR_B is an involution at (a+b)+t
  have hwtRb' : UCom.WellTyped (a + b)
      (map_qubits (fun q => a + q) (bit_reversal_swaps b) : BaseUCom (a + b)) :=
    wellTyped_map_qubits_of_bound (fun q => a + q) (bit_reversal_swaps b)
      (bit_reversal_swaps_well_typed b hb) (fun n hn => by show a + n < a + b; omega)
      (fun m n hm hn he => by
        have h2 : a + m = a + n := he
        omega)
  have hRbRb : uc_eval (map_qubits (fun q => a + q)
        (bit_reversal_swaps b) : BaseUCom ((a + b) + t))
        * uc_eval (map_qubits (fun q => a + q)
            (bit_reversal_swaps b) : BaseUCom ((a + b) + t))
      = 1 := by
    rw [show (map_qubits (fun q => a + q) (bit_reversal_swaps b) : BaseUCom ((a + b) + t))
        = (map_qubits (fun q => q)
            ((map_qubits (fun q => a + q) (bit_reversal_swaps b)) : BaseUCom (a + b))
          : BaseUCom ((a + b) + t)) from
      (map_qubits_comp_funext (fun q => q) (fun q => a + q) (fun q => a + q) (fun _ => rfl)
        (bit_reversal_swaps b)).symm]
    exact mapped_invol_lift
      ((map_qubits (fun q => a + q) (bit_reversal_swaps b)) : BaseUCom (a + b)) hwtRb'
      (br_shift_involution a b hb)
  -- the lifted two-register QFT as (CC⁰_A · BR_A) · (CC⁰_B · BR_B)
  have hfun0 : (fun r : Nat => 0 + r) = (fun q : Nat => q) := funext fun q => Nat.zero_add q
  have hlift : uc_eval (FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT a b t)
      = (uc_eval (coherentCountdownAt ((a + b) + t) 0 a a)
          * uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a) : BaseUCom ((a + b) + t)))
        * (uc_eval (coherentCountdownAt ((a + b) + t) a b b)
          * uc_eval (map_qubits (fun q => a + q)
              (bit_reversal_swaps b) : BaseUCom ((a + b) + t))) := by
    rw [← coherentTwoRegU_eq_lifted a b t ha hb]
    show uc_eval (map_qubits (fun r => 0 + r) (IQFT a) : BaseUCom ((a + b) + t))
        * uc_eval (map_qubits (fun r => a + r) (IQFT b) : BaseUCom ((a + b) + t)) = _
    rw [uc_eval_map_qubits_IQFT_decomp (dim := (a + b) + t) 0 a ha (by omega),
        uc_eval_map_qubits_IQFT_decomp (dim := (a + b) + t) a b hb (by omega), hfun0]
  rw [hlift]
  exact qft_reassembly_algebra
    (uc_eval (coherentCountdownAt ((a + b) + t) 0 a a))
    (uc_eval (coherentCountdownAt ((a + b) + t) a b b))
    (uc_eval (map_qubits (fun q => q) (bit_reversal_swaps a) : BaseUCom ((a + b) + t)))
    (uc_eval (map_qubits (fun q => a + q) (bit_reversal_swaps b) : BaseUCom ((a + b) + t)))
    ψ' hRaB hRbRa hRaRa hRbRb

#verify_clean mapShift_comm_pad
#verify_clean mapShift_comm_padctrl
#verify_clean mapShift_comm_mapId
#verify_clean mapped_invol_lift
#verify_clean br_shift_involution
#verify_clean qft_reassembly_algebra
#verify_clean twoReg_qft_reassembly

/-! ### §13 — ★★★ THE HEADLINE. -/

/-- **★★★ THE TWO-REGISTER RECYCLED → `liftedTwoRegQFT` BORN BRIDGE.**  The fibre-summed diagonal
    record marginal (`s` on the `a+b` records, reused wire `0` traced out) of the RECYCLED
    two-register circuit `recTwoRegFaithful` on the fresh pure input `|0⟩ ⊗ |0…0⟩_{a+b} ⊗ ψ_w`
    equals `prob_partial_meas` of outcome `s` on the record register of the REAL circuit
    `liftedTwoRegQFT a b t ∘ BR_A ∘ BR_B` run on the base-0 two-register phase-kicked prep
    `prepVec0Two`.  NUMERICALLY LOCKED (`validate_8c.py`, worst 7e-16).

    PROOF: `bitFixed_zero_twoReg` + `ptrace_diag_of_bitFixed0` + `lift_partial_meas_index` lift the
    marginal diagonals to full diagonals; `recTwoReg_channel_extract` + `twoRegPrepInput_pure` +
    `scAB_join_diag` turn the recycled circuit into ONE coherent `embedU` on the pure prep; the
    DEN-iii Born bridge (REVERSED, `m_dim = 2^(1+(a+b))`) converts the fibre sum to
    `prob_partial_meas`; `twoReg_prepVec1_strip` + `prob_partial_meas_strip_wire0` drop the wire-0
    spectator; `uc_eval_map_qubits_countdown` (bases `0`, `a`) + `twoReg_qft_reassembly`
    reconstruct the REAL `liftedTwoRegQFT ∘ BR_A ∘ BR_B` circuit. -/
theorem recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob
    (a b t : Nat) (ha : 0 < a) (hb : 0 < b)
    (pkA pkB : Nat → BaseUCom (1 + t))
    (hwtA : ∀ i, UCom.WellTyped (1 + t) (pkA i)) (hwtB : ∀ i, UCom.WellTyped (1 + t) (pkB i))
    (ψw : Matrix (Fin (2 ^ t)) (Fin 1) ℂ)
    (s : Nat) (hs : s < 2 ^ (a + b)) (h_dvd : 2 ^ (a + b) ∣ 2 ^ ((a + b) + t)) :
    (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
        ((ptraceFirst 1 ((a + b) + t)
            (BaseCom.c_eval (recTwoRegFaithful a b t pkA pkB)
              (freshInput (a + b) t (ψw * ψw.conjTranspose))))
          (partial_meas_index h_dvd ⟨s, hs⟩ y) (partial_meas_index h_dvd ⟨s, hs⟩ y)).re)
      = prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (a + b)) s)
          (uc_eval (FormalRV.QFT.TwoRegisterQFT.liftedTwoRegQFT a b t)
            * (uc_eval (map_qubits (fun q => q)
                  (FormalRV.SQIRPort.bit_reversal_swaps a) : BaseUCom ((a + b) + t))
              * (uc_eval (map_qubits (fun q => a + q)
                    (FormalRV.SQIRPort.bit_reversal_swaps b) : BaseUCom ((a + b) + t))
                * prepVec0Two a b t pkA pkB ψw))) := by
  have hs' : s < 2 ^ (1 + (a + b)) :=
    lt_of_lt_of_le hs (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdvd' : (2 : Nat) ^ (1 + (a + b)) ∣ 2 ^ (1 + ((a + b) + t)) := pow_dvd_pow 2 (by omega)
  have hq2 : (2 : Nat) ^ ((a + b) + t) / 2 ^ (a + b) = 2 ^ t := by
    rw [Nat.pow_div (by omega) (by norm_num)]
    congr 1
    omega
  have hq3 : (2 : Nat) ^ (1 + ((a + b) + t)) / 2 ^ (1 + (a + b)) = 2 ^ t := by
    rw [Nat.pow_div (by omega) (by norm_num)]
    congr 1
    omega
  have hq : (2 : Nat) ^ ((a + b) + t) / 2 ^ (a + b)
      = 2 ^ (1 + ((a + b) + t)) / 2 ^ (1 + (a + b)) := hq2.trans hq3.symm
  have hbf := bitFixed_zero_twoReg a b t hb pkA pkB hwtA (ψw * ψw.conjTranspose)
  -- STEPS 1–3: marginal fibre-sum = prob of the coherent two-countdown run on the pure prep
  have hstep : (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
        ((ptraceFirst 1 ((a + b) + t)
            (BaseCom.c_eval (recTwoRegFaithful a b t pkA pkB)
              (freshInput (a + b) t (ψw * ψw.conjTranspose))))
          (partial_meas_index h_dvd ⟨s, hs⟩ y) (partial_meas_index h_dvd ⟨s, hs⟩ y)).re)
      = prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (1 + (a + b))) s)
          (uc_eval (UCom.seq (coherentCountdownAt (1 + ((a + b) + t)) (1 + a) b b)
              (coherentCountdownAt (1 + ((a + b) + t)) 1 a a))
            * prepVecTwo1 a b t pkA pkB ψw) := by
    calc (∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
          ((ptraceFirst 1 ((a + b) + t)
              (BaseCom.c_eval (recTwoRegFaithful a b t pkA pkB)
                (freshInput (a + b) t (ψw * ψw.conjTranspose))))
            (partial_meas_index h_dvd ⟨s, hs⟩ y) (partial_meas_index h_dvd ⟨s, hs⟩ y)).re)
        = ∑ y : Fin (2 ^ ((a + b) + t) / 2 ^ (a + b)),
            ((BaseCom.c_eval
                (Com.embedU (UCom.seq (coherentCountdownAt (1 + ((a + b) + t)) (1 + a) b b)
                  (coherentCountdownAt (1 + ((a + b) + t)) 1 a a)))
                (prepVecTwo1 a b t pkA pkB ψw * (prepVecTwo1 a b t pkA pkB ψw).conjTranspose))
              (partial_meas_index hdvd' ⟨s, hs'⟩ (Fin.cast hq y))
              (partial_meas_index hdvd' ⟨s, hs'⟩ (Fin.cast hq y))).re :=
          Finset.sum_congr rfl (fun y _ => by
            rw [ptrace_diag_of_bitFixed0 _ hbf (partial_meas_index h_dvd ⟨s, hs⟩ y),
                lift_partial_meas_index (a + b) t s hs h_dvd hdvd' hs' hq y,
                recTwoReg_channel_extract a b t ha hb pkA pkB hwtA hwtB
                  (ψw * ψw.conjTranspose),
                twoRegPrepInput_pure a b t pkA pkB ψw,
                scAB_join_diag a b t ha hb
                  (prepVecTwo1 a b t pkA pkB ψw * (prepVecTwo1 a b t pkA pkB ψw).conjTranspose)
                  (partial_meas_index hdvd' ⟨s, hs'⟩ (Fin.cast hq y))])
      _ = ∑ y' : Fin (2 ^ (1 + ((a + b) + t)) / 2 ^ (1 + (a + b))),
            ((BaseCom.c_eval
                (Com.embedU (UCom.seq (coherentCountdownAt (1 + ((a + b) + t)) (1 + a) b b)
                  (coherentCountdownAt (1 + ((a + b) + t)) 1 a a)))
                (prepVecTwo1 a b t pkA pkB ψw * (prepVecTwo1 a b t pkA pkB ψw).conjTranspose))
              (partial_meas_index hdvd' ⟨s, hs'⟩ y')
              (partial_meas_index hdvd' ⟨s, hs'⟩ y')).re :=
          Equiv.sum_comp (Fin.castOrderIso hq).toEquiv
            (fun y' => ((BaseCom.c_eval
                (Com.embedU (UCom.seq (coherentCountdownAt (1 + ((a + b) + t)) (1 + a) b b)
                  (coherentCountdownAt (1 + ((a + b) + t)) 1 a a)))
                (prepVecTwo1 a b t pkA pkB ψw * (prepVecTwo1 a b t pkA pkB ψw).conjTranspose))
              (partial_meas_index hdvd' ⟨s, hs'⟩ y')
              (partial_meas_index hdvd' ⟨s, hs'⟩ y')).re)
      _ = prob_partial_meas (FormalRV.SQIRPort.basis_vector (2 ^ (1 + (a + b))) s)
            (uc_eval (UCom.seq (coherentCountdownAt (1 + ((a + b) + t)) (1 + a) b b)
                (coherentCountdownAt (1 + ((a + b) + t)) 1 a a))
              * prepVecTwo1 a b t pkA pkB ψw) :=
          (prob_partial_meas_eq_embed_density_diagonal
            (UCom.seq (coherentCountdownAt (1 + ((a + b) + t)) (1 + a) b b)
              (coherentCountdownAt (1 + ((a + b) + t)) 1 a a))
            (prepVecTwo1 a b t pkA pkB ψw) s hs' hdvd').symm
  -- STEPS 4–6: strip wire 0, identify the base-0 countdowns, reconstruct the real circuit
  rw [hstep, twoReg_prepVec1_strip a b t ha hb pkA pkB hwtA hwtB ψw,
      prob_partial_meas_strip_wire0 (a + b) t s hs _,
      uc_eval_map_qubits_countdown (dim := (a + b) + t) 0 a ha (by omega) a (le_refl a),
      uc_eval_map_qubits_countdown (dim := (a + b) + t) a b hb (by omega) b (le_refl b),
      twoReg_qft_reassembly a b t ha hb (prepVec0Two a b t pkA pkB ψw)]

#verify_clean recycledTwoReg_marginal_eq_liftedTwoRegQFT_prob

end FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegFaithful
