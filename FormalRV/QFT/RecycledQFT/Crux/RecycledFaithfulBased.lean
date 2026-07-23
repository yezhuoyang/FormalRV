/-
  FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulBased
  ════════════════════════════════════════════════════════════════════════════
  BASE-GENERALIZED mirror ("G-chain") of the spatial half of the recycled-faithful crux chain
  (`RecycledFaithfulCrux`), for the TWO-REGISTER assembly: ambient `dim` FREE, records at wires
  `[base, base+w)` (`base ≥ 1`), work at `[base+w, base+w+T)` (`base+w+T ≤ dim`), reused wire `0`,
  everything else (wires in `(0, base)` and `[base+w+T, dim)`) spectator.

  The recycled-side OBJECTS (`recStageFaithful`, `recCountdownFaithful`, `recCohStageMatFaithful`)
  are already fully parametric in `(dim, ang, rec, pk)` and are NOT redefined — only the
  DISTINCT-side objects (`distStageG`, `distCountdownG`, `distCohStageMatG`) and the proofs are
  mirrored, with `1+k → base+k`, `w+j → base+w+j`, `1 → base`.  The `match`-form embeddings
  `embRecG`/`embCohG` avoid Nat subtraction.  The stage-indexed angles `angCanon` are kept
  UNCHANGED; the base-side `ladderAngleAt base k (base+j)` is reconciled propositionally
  (`ladderAngleAt_base_eq_angCanon`, an `omega` Nat-sub equality — NOT defeq for symbolic `base`).

  ENDPOINT (`recCountdownG_eq_dist`): on an ARBITRARY `ρ` with only `BitFixed 0 false ρ` and
  `BitFixed (base+jc) false ρ` for the `w` records — strictly more general than the crux's
  freshInput-specialized theorem (register B runs after register A has measured its records, so
  B's input is not a fresh product).  Numerically validated (`.recycle_design/validate_8c.py`,
  worst 7e-16, incl. fully-general non-controlled pk cores).

  Kernel-clean: no `sorry` / `native_decide` / `admit` / new axiom; `#verify_clean` every theorem.
-/
import FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulCrux
import FormalRV.Verifier.ProofGate

namespace FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulBased

open FormalRV.Framework
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulQFT
open FormalRV.QFT.RecycledQFT.Support.RecycledLadderCapstone (recCrzFold recCrzFold_eq_crzFoldMatAt)
open FormalRV.QFT.RecycledQFT.Support.RecycledTwoRegCapstone (recCohStageMat)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
  (scStageAt scStageAt_coherent crzFoldMatAt ladderAngleAt map_qubits_comp_local
   proj_comm_crzFold_H_At)
open FormalRV.QFT.SemiClassical.SemiClassicalQFTIQFTIdentify
  (MeasFixed measFixed_conj proj_comm_H_disjoint measFixed_of_measure measFixed_measure_other)
open FormalRV.QFT.RecycledQFT.Support.SwapRelocation
  (BitFixed swapFn swap_involution swap_self_adjoint swap_conj_H swap_conj_controlled_Rz
   swap_conj_map_qubits swap_fixes_bitFixed_zero swap_measure_relocate)
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulCrux
  (angCanon conjInsert foldlConj map_qubits_inrange_wellTyped is_fresh_map_qubits_of_not_mem
   proj_comm_map_qubits proj_comm_recCrzFold recordReset_eq_swap_measure bitFixed_conj_mat
   measFixed_conj_mat bitFixed_measure_other)
open FormalRV.SQIRPort (map_qubits controlled_Rz)
open scoped Matrix

/-! ### §1 — the base-generalized layout, embeddings, and DISTINCT-side objects.

The full frame is an ambient `dim` with the record block `[base, base+w)` and the work block
`[base+w, base+w+T)`; the reused control is wire `0`.  The `match`-form embeddings send the local
`1+T` core frame into the ambient frame: core control `0 ↦ 0` (recycled) / `0 ↦ base+k` (coherent,
stage `k`), core work wire `1+i ↦ base+w+i`. -/

/-- The base-generalized record layout: stage `k`'s record wire is `base + k`. -/
def recG (base : Nat) : Nat → Nat := fun k => base + k

/-- The RECYCLED wire embedding of the `1+T` core into the ambient frame: control `0 ↦ 0`,
    core work wire `j'+1 ↦ base+w+j'`.  `match`-form (no Nat subtraction). -/
def embRecG (base w : Nat) : Nat → Nat := fun j =>
  match j with
  | 0 => 0
  | j' + 1 => base + w + j'

/-- The COHERENT wire embedding (stage `k`): control `0 ↦ base+k` (the record/control wire for
    stage `k`), core work wire `j'+1 ↦ base+w+j'` (the SAME work block). -/
def embCohG (base w k : Nat) : Nat → Nat := fun j =>
  match j with
  | 0 => base + k
  | j' + 1 => base + w + j'

/-- The RECYCLED phase-kick on the ambient frame: `pkCore k` reindexed by `embRecG` (control stays
    wire `0`, work at `[base+w, base+w+T)`). -/
noncomputable def pkRecG {dim T : Nat} (base w : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (k : Nat) : BaseUCom dim :=
  map_qubits (embRecG base w) (pkCore k)

/-- The COHERENT phase-kick on the ambient frame: `pkCore k` reindexed by `embCohG … k` (control
    relocated to record wire `base+k`). -/
noncomputable def pkCohG {dim T : Nat} (base w : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (k : Nat) : BaseUCom dim :=
  map_qubits (embCohG base w k) (pkCore k)

/-- One DISTINCT-WIRE faithful stage at base `base`:
    `H (base+k) ; embedU (pkCohG … k) ; scStageAt dim base w k`.  Mirror of
    `RecycledFaithfulCrux.distStageFaithful` with `1+k → base+k`, `1 → base`. -/
noncomputable def distStageG (dim base w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) :
    BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H (base + k)))
    (Com.useq (Com.embedU (pkCohG (dim := dim) base w pkCore k)) (scStageAt dim base w k))

/-- The DISTINCT-WIRE faithful COUNTDOWN at base `base`: stages `k = n-1 … 0` in countdown order.
    Mirror of `RecycledFaithfulCrux.distCountdownFaithful`. -/
noncomputable def distCountdownG (dim base w T : Nat) (pkCore : Nat → BaseUCom (1 + T)) :
    Nat → BaseCom dim
  | 0 => Com.cskip
  | k + 1 => Com.useq (distStageG dim base w T pkCore k) (distCountdownG dim base w T pkCore k)

/-- **The DISTINCT-WIRE coherent-core stage matrix** at base `base`: the coherent ladder on the
    record wires at base `base` (target `base+k`, controls `[base+k+1, base+w)`), the relocated
    phase-kick `pkCohG k`, sandwiched by `H (base+k)`.  Mirror of
    `RecycledFaithfulCrux.distCohStageMat`. -/
noncomputable def distCohStageMatG (dim base w T : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (k : Nat) : Square dim :=
  uc_eval (BaseUCom.H (base + k) : BaseUCom dim)
    * crzFoldMatAt dim base w k
    * uc_eval (pkCohG (dim := dim) base w pkCore k)
    * uc_eval (BaseUCom.H (base + k) : BaseUCom dim)

/-- **The base-generalized countdown invariant at level `n`.**  About to run stages `n-1 … 0`: the
    reused control wire `0` is fresh (`BitFixed 0 false`), records `< n` are still `|0⟩`
    (`BitFixed (base+jc) false`, unprocessed), and records `[n, w)` are already processed/measured
    (`MeasFixed (base+jc)`).  Mirror of `RecycledFaithfulCrux.RecInvariant`. -/
def RecInvariantG (dim base w n : Nat) (ρ : DensityMat dim) : Prop :=
  BitFixed 0 false ρ
    ∧ (∀ jc, jc < n → BitFixed (base + jc) false ρ)
    ∧ (∀ jc, n ≤ jc → jc < w → MeasFixed (base + jc) ρ)

/-! ### §2 — the angle reconciliation (the NAMED Nat-sub risk).

`angCanon k j = ladderAngleAt 1 k (1+j) = -(π / 2^((1+j)-(1+k)))`, while the distinct side at base
`base` uses `ladderAngleAt base k (base+j) = -(π / 2^((base+j)-(base+k)))`.  The exponents agree by
an `omega` Nat-sub equality — PROPOSITIONAL, not defeq for symbolic `base`. -/

/-- **`ladderAngleAt base k (base+j) = angCanon k j`.**  The one-line reconciliation of the
    base-`base` ladder angle with the stage-indexed canonical angle: both are
    `-(π / 2^(j−k))`, via the Nat-sub identity `(base+j)−(base+k) = (1+j)−(1+k)` (`omega`). -/
theorem ladderAngleAt_base_eq_angCanon (base k j : Nat) :
    ladderAngleAt base k (base + j) = angCanon k j := by
  show ladderAngleAt base k (base + j) = ladderAngleAt 1 k (1 + j)
  unfold FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT.ladderAngleAt
  rw [show base + j - (base + k) = 1 + j - (1 + k) from by omega]

#verify_clean ladderAngleAt_base_eq_angCanon

/-! ### §3 — not-mem / injectivity of the `match`-form embeddings (mirror of the crux `oneplus_…`
lemmas; proofs by `cases` on the core wire + `omega`, no `split_ifs`). -/

/-- `embRecG base w` is injective (needs `1 ≤ base`: at `base = w = 0` the work image collides
    with the control image `0`). -/
theorem embRecG_injective (base w : Nat) (hbase : 1 ≤ base) :
    Function.Injective (embRecG base w) := by
  intro x y hxy
  cases x with
  | zero =>
    cases y with
    | zero => rfl
    | succ y' =>
      exfalso
      have h : (0 : Nat) = base + w + y' := hxy
      omega
  | succ x' =>
    cases y with
    | zero =>
      exfalso
      have h : base + w + x' = (0 : Nat) := hxy
      omega
    | succ y' =>
      have h : base + w + x' = base + w + y' := hxy
      omega

/-- **`base + jc` is outside `embRecG base w`'s image** for `jc < w`, `1 ≤ base` (the record block
    `[base, base+w)` misses both the control image `0` and the work image `[base+w, ∞)`).  Mirror of
    `oneplus_not_mem_embRec`/`oneplusk_not_mem_embRec` (one lemma covers both uses). -/
theorem basejc_not_mem_embRecG (base w jc : Nat) (hbase : 1 ≤ base) (hjc : jc < w) :
    ∀ n, base + jc ≠ embRecG base w n := by
  intro n
  cases n with
  | zero => show base + jc ≠ 0; omega
  | succ n' => show base + jc ≠ base + w + n'; omega

/-- **`base + jc` is outside `embCohG base w k`'s image** for `jc ≠ k`, `jc < w`
    (`base+jc ≠ base+k` and `base+jc < base+w ≤ base+w+n`).  Mirror of `oneplus_not_mem_embCoh`
    (generalized: any `jc ≠ k`, not only `jc > k`). -/
theorem basejc_not_mem_embCohG (base w k jc : Nat) (hne : jc ≠ k) (hjc : jc < w) :
    ∀ n, base + jc ≠ embCohG base w k n := by
  intro n
  cases n with
  | zero => show base + jc ≠ base + k; omega
  | succ n' => show base + jc ≠ base + w + n'; omega

/-- **`t` outside `embCohG base w k`'s image** whenever `t ≠ base+k` and `t < base+w` (covers wire
    `0`, the spectator wires `(0, base)`, and every record other than the stage-`k` control).
    Mirror of `not_mem_embCoh_of_le`. -/
theorem not_mem_embCohG_of_le (base w k t : Nat) (htk : t ≠ base + k) (htw : t < base + w) :
    ∀ n, t ≠ embCohG base w k n := by
  intro n
  cases n with
  | zero => exact htk
  | succ n' => show t ≠ base + w + n'; omega

/-- **`swapFn 0 (base+k) ∘ embRecG base w = embCohG base w k`** for `k < w`, `1 ≤ base`.  Core wire
    `0 ↦ swapFn 0 (base+k) 0 = base+k` (the record/control wire); core work wire `j'+1 ↦ base+w+j'`,
    fixed by the swap (`base+w+j' ≠ 0` by `hbase`, `base+w+j' ≠ base+k` by `k < w`).  Mirror of
    `swapFn_comp_embRec`. -/
theorem swapFn_comp_embRecG (base w k : Nat) (hbase : 1 ≤ base) (hk : k < w) :
    (fun q => swapFn 0 (base + k) (embRecG base w q)) = embCohG base w k := by
  funext j
  cases j with
  | zero =>
    show swapFn 0 (base + k) 0 = base + k
    unfold swapFn
    rw [if_pos rfl]
  | succ j' =>
    show swapFn 0 (base + k) (base + w + j') = base + w + j'
    unfold swapFn
    rw [if_neg (by omega), if_neg (by omega)]

#verify_clean embRecG_injective
#verify_clean basejc_not_mem_embRecG
#verify_clean basejc_not_mem_embCohG
#verify_clean not_mem_embCohG_of_le
#verify_clean swapFn_comp_embRecG

/-! ### §4 — the swap-relocation block (mirror of crux §9, `SWAP 0 (base+k)`). -/

/-- **Per-element factor relocation** (mirror of `recCrzFactor_swap_reloc`).  For a fold element
    `jc ∈ range' (k+1) (w-(k+1))`, conjugating `controlled_Rz (recG base jc) 0 (angCanon k jc)` by
    `SWAP 0 (base+k)` relocates it to the corresponding `crzFoldMatAt` factor
    `controlled_Rz (base+jc) (base+k) (ladderAngleAt base k (base+jc))` — the angle reconciled by
    `ladderAngleAt_base_eq_angCanon` (propositional, NOT defeq here). -/
theorem recCrzFactor_swap_relocG {dim : Nat} (base w k jc : Nat) (hbase : 1 ≤ base) (hk : k < w)
    (hwd : base + w ≤ dim) (hmem : jc ∈ List.range' (k + 1) (w - (k + 1))) :
    uc_eval (BaseUCom.SWAP 0 (base + k) : BaseUCom dim)
        * uc_eval (controlled_Rz (recG base jc) 0 (angCanon k jc) : BaseUCom dim)
        * uc_eval (BaseUCom.SWAP 0 (base + k) : BaseUCom dim)
      = uc_eval (controlled_Rz (base + jc) (base + k)
          (ladderAngleAt base k (base + jc)) : BaseUCom dim) := by
  rw [List.mem_range'_1] at hmem
  have h0d : (0 : Nat) < dim := by omega
  have hkd : base + k < dim := by omega
  have hbjc0 : (base : Nat) + jc ≠ 0 := by omega
  have hbjcd : base + jc < dim := by omega
  have hrec : recG base jc = base + jc := rfl
  have hang : angCanon k jc = ladderAngleAt base k (base + jc) :=
    (ladderAngleAt_base_eq_angCanon base k jc).symm
  rw [hrec, hang, swap_conj_controlled_Rz 0 (base + k) (base + jc) 0 h0d hkd (by omega) hbjcd h0d
        hbjc0 (ladderAngleAt base k (base + jc))]
  have hs1 : swapFn 0 (base + k) (base + jc) = base + jc := by
    unfold swapFn
    rw [if_neg (by omega), if_neg (by omega)]
  have hs2 : swapFn 0 (base + k) 0 = base + k := by unfold swapFn; rw [if_pos rfl]
  rw [hs1, hs2]

/-- **★ THE `recCrzFold` FACTOR RELOCATES TO `crzFoldMatAt` at base `base`** (mirror of
    `recCrzFold_swap_reloc`).  `foldlConj` pushes the conjugation onto each factor,
    `List.foldl_ext` + `recCrzFactor_swap_relocG` relocate each `controlled_Rz`, and the reindexed
    fold is LITERALLY the base-`base` instance of `recCrzFold_eq_crzFoldMatAt` — which IS
    base-parametric, reused as-is. -/
theorem recCrzFold_swap_relocG {dim : Nat} (base w k : Nat) (hbase : 1 ≤ base) (hk : k < w)
    (hwd : base + w ≤ dim) :
    uc_eval (BaseUCom.SWAP 0 (base + k) : BaseUCom dim)
      * recCrzFold (recG base) 0 (angCanon k) (List.range' (k + 1) (w - (k + 1)))
      * uc_eval (BaseUCom.SWAP 0 (base + k) : BaseUCom dim)
    = crzFoldMatAt dim base w k := by
  set S := uc_eval (BaseUCom.SWAP 0 (base + k) : BaseUCom dim) with hSdef
  have h0d : (0 : Nat) < dim := by omega
  have hkd : base + k < dim := by omega
  have hSS : S * S = 1 := by rw [hSdef]; exact swap_involution 0 (base + k) h0d hkd (by omega)
  unfold recCrzFold
  rw [foldlConj S hSS (fun jc => uc_eval (controlled_Rz (recG base jc) 0 (angCanon k jc)))]
  have hfold : (List.foldl (fun M jc =>
        (S * uc_eval (controlled_Rz (recG base jc) 0 (angCanon k jc)) * S) * M) 1
          (List.range' (k + 1) (w - (k + 1))))
      = recCrzFold (fun jc => base + jc) (base + k)
          (fun jc => ladderAngleAt base k (base + jc)) (List.range' (k + 1) (w - (k + 1))) := by
    unfold recCrzFold
    apply List.foldl_ext
    intro acc jc hjc
    rw [hSdef] at *
    rw [recCrzFactor_swap_relocG base w k jc hbase hk hwd hjc]
  rw [hfold, recCrzFold_eq_crzFoldMatAt (dim := dim) base w k]

/-- **★ THE `pkRecG` FACTOR RELOCATES TO `pkCohG`** (mirror of `pkRec_swap_reloc`).
    `swap_conj_map_qubits` (typing via `map_qubits_inrange_wellTyped` + `embRecG_injective`),
    `map_qubits_comp_local` composes the relabelings, and `swapFn_comp_embRecG` identifies the
    composite with `embCohG base w k`. -/
theorem pkRecG_swap_reloc {dim T : Nat} (base w k : Nat) (hbase : 1 ≤ base) (hk : k < w)
    (hfit : base + w + T ≤ dim) (pkCore : Nat → BaseUCom (1 + T))
    (hwt : UCom.WellTyped (1 + T) (pkCore k)) :
    uc_eval (BaseUCom.SWAP 0 (base + k) : BaseUCom dim)
      * uc_eval (pkRecG (dim := dim) base w pkCore k)
      * uc_eval (BaseUCom.SWAP 0 (base + k) : BaseUCom dim)
    = uc_eval (pkCohG (dim := dim) base w pkCore k) := by
  have h0d : (0 : Nat) < dim := by omega
  have hkd : base + k < dim := by omega
  have hembd : ∀ q, q < 1 + T → embRecG base w q < dim := by
    intro q hq
    cases q with
    | zero => show (0 : Nat) < dim; omega
    | succ q' => show base + w + q' < dim; omega
  have hwtRec : UCom.WellTyped dim (pkRecG (dim := dim) base w pkCore k) := by
    unfold pkRecG
    exact map_qubits_inrange_wellTyped (embRecG base w) hembd (embRecG_injective base w hbase)
      (pkCore k) hwt
  rw [swap_conj_map_qubits 0 (base + k) (pkRecG (dim := dim) base w pkCore k) hwtRec h0d hkd
        (by omega)]
  unfold pkRecG pkCohG
  rw [map_qubits_comp_local (swapFn 0 (base + k)) (embRecG base w) (pkCore k)]
  rw [swapFn_comp_embRecG base w k hbase hk]

/-- **★★ THE PER-STAGE SWAP RELOCATION at base `base`** (mirror of
    `recCohStageMatFaithful_swap_reloc`).  Conjugating the recycled coherent-core stage matrix
    `recCohStageMatFaithful w k angCanon (recG base) (pkRecG base w pkCore)` by `SWAP 0 (base+k)`
    yields the DISTINCT-wire coherent-core stage matrix `distCohStageMatG`.  Four-factor split via
    `conjInsert` + `S·S = 1`; each factor relocates (`swap_conj_H` / `recCrzFold_swap_relocG` /
    `pkRecG_swap_reloc`). -/
theorem recCohStageMatFaithfulG_swap_reloc {dim T : Nat} (base w k : Nat) (hbase : 1 ≤ base)
    (hk : k < w) (hfit : base + w + T ≤ dim) (pkCore : Nat → BaseUCom (1 + T))
    (hwt : ∀ i, UCom.WellTyped (1 + T) (pkCore i)) :
    uc_eval (BaseUCom.SWAP 0 (base + k) : BaseUCom dim)
      * recCohStageMatFaithful w k angCanon (recG base) (pkRecG (dim := dim) base w pkCore)
      * uc_eval (BaseUCom.SWAP 0 (base + k) : BaseUCom dim)
      = distCohStageMatG dim base w T pkCore k := by
  set S := uc_eval (BaseUCom.SWAP 0 (base + k) : BaseUCom dim) with hSdef
  have h0d : (0 : Nat) < dim := by omega
  have hkd : base + k < dim := by omega
  have hab : (0 : Nat) ≠ base + k := by omega
  have hSS : S * S = 1 := by rw [hSdef]; exact swap_involution 0 (base + k) h0d hkd hab
  have hunfold : recCohStageMatFaithful w k angCanon (recG base) (pkRecG (dim := dim) base w pkCore)
      = uc_eval (BaseUCom.H 0 : BaseUCom dim)
          * recCrzFold (recG base) 0 (angCanon k) (List.range' (k + 1) (w - (k + 1)))
          * uc_eval (pkRecG (dim := dim) base w pkCore k)
          * uc_eval (BaseUCom.H 0 : BaseUCom dim) := by
    unfold recCohStageMatFaithful recCohStageMat
    rfl
  rw [hunfold]
  have hH0 : swapFn 0 (base + k) 0 = base + k := by unfold swapFn; rw [if_pos rfl]
  have hSHS : S * uc_eval (BaseUCom.H 0 : BaseUCom dim) * S
      = uc_eval (BaseUCom.H (base + k) : BaseUCom dim) := by
    rw [hSdef, swap_conj_H 0 (base + k) 0 h0d hkd hab h0d, hH0]
  have hSBS : S * recCrzFold (recG base) 0 (angCanon k) (List.range' (k + 1) (w - (k + 1))) * S
      = crzFoldMatAt dim base w k := by
    rw [hSdef]; exact recCrzFold_swap_relocG base w k hbase hk (by omega)
  have hSCS : S * uc_eval (pkRecG (dim := dim) base w pkCore k) * S
      = uc_eval (pkCohG (dim := dim) base w pkCore k) := by
    rw [hSdef]; exact pkRecG_swap_reloc base w k hbase hk hfit pkCore (hwt k)
  set A := uc_eval (BaseUCom.H 0 : BaseUCom dim) with hAdef
  set B := recCrzFold (recG base) 0 (angCanon k) (List.range' (k + 1) (w - (k + 1))) with hBdef
  set C := uc_eval (pkRecG (dim := dim) base w pkCore k) with hCdef
  have hsplit : S * (A * B * C * A) * S
      = (S * A * S) * (S * B * S) * (S * C * S) * (S * A * S) := by
    have e1 : A * B * C * A = A * (B * (C * A)) := by simp only [Matrix.mul_assoc]
    rw [e1, conjInsert S A _ hSS, conjInsert S B _ hSS, conjInsert S C _ hSS]
    simp only [Matrix.mul_assoc]
  rw [hsplit, hSHS, hSBS, hSCS]
  unfold distCohStageMatG
  simp only [Matrix.mul_assoc]

#verify_clean recCrzFactor_swap_relocG
#verify_clean recCrzFold_swap_relocG
#verify_clean pkRecG_swap_reloc
#verify_clean recCohStageMatFaithfulG_swap_reloc

/-! ### §5 — `BitFixed (base+k)` preservation through the recycled coherent core (mirror of
crux `bitFixed_oneplusk_conj_M`). -/

/-- **`M := recCohStageMatFaithful … (recG base) (pkRecG …)` does not touch record wire `base+k`.**
    Hence `BitFixed (base+k) false` is preserved by conjugation `ρ ↦ M ρ Mᴴ`.  `proj (base+k)`
    commutes with each of the four factors (`H 0` disjoint, the fold's controls `≠ 0` target,
    `pkRecG`'s image `embRecG` missing `base+k`), then the `BitFixed` sandwich absorbs. -/
theorem bitFixed_basek_conj_M {dim T : Nat} (base w k : Nat) (hbase : 1 ≤ base) (hk : k < w)
    (hwd : base + w ≤ dim) (pkCore : Nat → BaseUCom (1 + T)) (ρ : DensityMat dim)
    (h : BitFixed (base + k) false ρ) :
    BitFixed (dim := dim) (base + k) false
        (recCohStageMatFaithful w k angCanon (recG base) (pkRecG (dim := dim) base w pkCore) * ρ
          * (recCohStageMatFaithful w k angCanon (recG base)
              (pkRecG (dim := dim) base w pkCore)).conjTranspose) := by
  set P := BaseUCom.proj (base + k) dim false with hP
  set M := recCohStageMatFaithful w k angCanon (recG base) (pkRecG (dim := dim) base w pkCore)
    with hM
  have hd : (0 : Nat) < dim := by omega
  have hkd : base + k < dim := by omega
  have hPcomm : P * M = M * P := by
    have hunfold : M = uc_eval (BaseUCom.H 0 : BaseUCom dim)
        * recCrzFold (recG base) 0 (angCanon k) (List.range' (k + 1) (w - (k + 1)))
        * uc_eval (pkRecG (dim := dim) base w pkCore k)
        * uc_eval (BaseUCom.H 0 : BaseUCom dim) := by
      rw [hM]; unfold recCohStageMatFaithful recCohStageMat; rfl
    rw [hunfold]
    have hPH : P * uc_eval (BaseUCom.H 0 : BaseUCom dim)
        = uc_eval (BaseUCom.H 0 : BaseUCom dim) * P := by
      rw [hP]
      exact proj_comm_H_disjoint (base + k) 0 hkd hd (by omega) false
    have hPfold : P * recCrzFold (recG base) 0 (angCanon k) (List.range' (k + 1) (w - (k + 1)))
        = recCrzFold (recG base) 0 (angCanon k) (List.range' (k + 1) (w - (k + 1))) * P := by
      rw [hP]
      exact proj_comm_recCrzFold (dim := dim) (base + k) 0 hkd hd false (recG base) (angCanon k)
        (List.range' (k + 1) (w - (k + 1)))
        (fun jc hjc => by
          rw [List.mem_range'_1] at hjc
          have hrec : recG base jc = base + jc := rfl
          rw [hrec]; omega)
        (fun jc _ => by
          have hrec : recG base jc = base + jc := rfl
          rw [hrec]; omega)
    have hPpk : P * uc_eval (pkRecG (dim := dim) base w pkCore k)
        = uc_eval (pkRecG (dim := dim) base w pkCore k) * P := by
      rw [hP]; unfold pkRecG
      exact proj_comm_map_qubits (dim := dim) (embRecG base w) (base + k)
        (basejc_not_mem_embRecG base w k hbase hk) (pkCore k) false
    set A := uc_eval (BaseUCom.H 0 : BaseUCom dim) with hAdef
    set B := recCrzFold (recG base) 0 (angCanon k) (List.range' (k + 1) (w - (k + 1))) with hBdef
    set C := uc_eval (pkRecG (dim := dim) base w pkCore k) with hCdef
    calc P * (A * B * C * A)
        = ((P * A) * B * C * A) := by simp only [Matrix.mul_assoc]
      _ = ((A * P) * B * C * A) := by rw [hPH]
      _ = (A * (P * B) * C * A) := by simp only [Matrix.mul_assoc]
      _ = (A * (B * P) * C * A) := by rw [hPfold]
      _ = (A * B * (P * C) * A) := by simp only [Matrix.mul_assoc]
      _ = (A * B * (C * P) * A) := by rw [hPpk]
      _ = (A * B * C * (P * A)) := by simp only [Matrix.mul_assoc]
      _ = (A * B * C * (A * P)) := by rw [hPH]
      _ = (A * B * C * A * P) := by simp only [Matrix.mul_assoc]
  have hPself : P.conjTranspose = P :=
    FormalRV.QFT.SemiClassical.SemiClassicalQFTMarginal.proj_conjTranspose (base + k) false
  simp only [FormalRV.QFT.RecycledQFT.Support.SwapRelocation.BitFixed] at h ⊢
  rw [← hP] at h ⊢
  calc P * (M * ρ * M.conjTranspose) * P.conjTranspose
      = (P * M) * ρ * (M.conjTranspose * P.conjTranspose) := by simp only [Matrix.mul_assoc]
    _ = (M * P) * ρ * (P.conjTranspose * M.conjTranspose) := by
        rw [hPcomm]; congr 1
        rw [← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul, hPcomm]
    _ = M * (P * ρ * P.conjTranspose) * M.conjTranspose := by simp only [Matrix.mul_assoc]
    _ = M * ρ * M.conjTranspose := by rw [h]

#verify_clean bitFixed_basek_conj_M

/-! ### §6 — the DISTINCT stage coherentizes (mirror of crux `distStageFaithful_coherent`;
proved FIRST here so the per-stage theorem can reuse it — the crux duplicated this derivation). -/

/-- **The DISTINCT-WIRE faithful stage coherentizes** at base `base`.  Under the higher-record
    `MeasFixed` invariant, `c_eval (distStageG …) ρ` equals
    `measure (base+k) (distCohStageMatG · ρ · distCohStageMatGᴴ)`.  Assembly: the prefix
    `H (base+k) ; pkCohG k` conjugations preserve the higher-record `MeasFixed`
    (`proj_comm_H_disjoint` / `proj_comm_map_qubits` + `basejc_not_mem_embCohG`), then
    `scStageAt_coherent` (already base-generic) fires and matrix algebra folds the prefixes in. -/
theorem distStageG_coherent {dim T : Nat} (base w k : Nat) (hk : k < w)
    (hfit : base + w + T ≤ dim) (pkCore : Nat → BaseUCom (1 + T)) (ρ : DensityMat dim)
    (hmfhi : ∀ jc, k + 1 ≤ jc → jc < w → MeasFixed (base + jc) ρ) :
    BaseCom.c_eval (distStageG dim base w T pkCore k) ρ
      = BaseCom.c_eval (BaseCom.measure (base + k))
          (distCohStageMatG dim base w T pkCore k * ρ
            * (distCohStageMatG dim base w T pkCore k).conjTranspose) := by
  set σ' : DensityMat dim :=
    BaseCom.c_eval (Com.embedU (pkCohG (dim := dim) base w pkCore k))
      (BaseCom.c_eval (Com.embedU (BaseUCom.H (base + k) : BaseUCom dim)) ρ) with hσ'
  have hfitw : base + w ≤ dim := by omega
  have hk' : base + k < dim := by omega
  have h' : ∀ jc, base + k + 1 ≤ jc → jc < base + w → MeasFixed jc σ' := by
    intro jc hjc1 hjc2
    obtain ⟨jc', rfl⟩ : ∃ jc', jc = base + jc' := ⟨jc - base, by omega⟩
    have hjc'1 : k + 1 ≤ jc' := by omega
    have hjc'2 : jc' < w := by omega
    have hmfρ : MeasFixed (base + jc') ρ := hmfhi jc' hjc'1 hjc'2
    have hjc'd : base + jc' < dim := by omega
    have hH : MeasFixed (base + jc')
        (BaseCom.c_eval (Com.embedU (BaseUCom.H (base + k) : BaseUCom dim)) ρ) :=
      measFixed_conj (base + jc') (BaseUCom.H (base + k)) ρ hmfρ
        (proj_comm_H_disjoint (base + jc') (base + k) hjc'd hk' (by omega) false)
        (proj_comm_H_disjoint (base + jc') (base + k) hjc'd hk' (by omega) true)
    rw [hσ']
    exact measFixed_conj (base + jc') (pkCohG (dim := dim) base w pkCore k) _ hH
      (by unfold pkCohG
          exact proj_comm_map_qubits (dim := dim) (embCohG base w k) (base + jc')
            (basejc_not_mem_embCohG base w k jc' (by omega) hjc'2) (pkCore k) false)
      (by unfold pkCohG
          exact proj_comm_map_qubits (dim := dim) (embCohG base w k) (base + jc')
            (basejc_not_mem_embCohG base w k jc' (by omega) hjc'2) (pkCore k) true)
  have hsc := scStageAt_coherent (dim := dim) base w k hfitw hk' σ' h'
  unfold distStageG
  rw [BaseCom.c_eval_useq, BaseCom.c_eval_useq]
  show BaseCom.c_eval (scStageAt dim base w k) σ' = _
  rw [hsc, hσ']
  simp only [BaseCom.c_eval_embedU]
  unfold distCohStageMatG
  congr 1
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

#verify_clean distStageG_coherent

/-! ### §7 — the per-stage channel equality (mirror of crux STEP 4b,
`recStageFaithful_eq_distStageFaithful`). -/

open FormalRV.QFT.RecycledQFT.Support.SwapRelocation (swap_measure_relocate)

/-- **★★★ THE PER-STAGE CHANNEL EQUALITY at base `base`.**  ONE recycled faithful stage (on the
    reused wire `0`, records at `recG base`) equals ONE DISTINCT-wire faithful stage at base
    `base`, as density channels, on a fresh-enough input.  Assembly mirrors the crux STEP 4b:
    (1) `recStageFaithful_eq_cohStage` (parametric, reused) coherentizes the recycled stage, then
    F1 (`recordReset_eq_swap_measure`, fed `bitFixed_basek_conj_M`) turns it into
    `S · measure 0 (M ρ Mᴴ) · S` with `S := SWAP 0 (base+k)`; (2) `distStageG_coherent`
    coherentizes the distinct stage; (3) the swap relocation (`recCohStageMatFaithfulG_swap_reloc`)
    + F4 (`swap_fixes_bitFixed_zero`) + F3 (`swap_measure_relocate`) identify the two channels. -/
theorem recStageG_eq_distStageG {dim T : Nat} (base w k : Nat) (hbase : 1 ≤ base) (hk : k < w)
    (hfit : base + w + T ≤ dim) (pkCore : Nat → BaseUCom (1 + T))
    (hwt : ∀ i, UCom.WellTyped (1 + T) (pkCore i)) (ρ : DensityMat dim)
    (h0 : BitFixed 0 false ρ) (hkfresh : BitFixed (base + k) false ρ)
    (hmfhi : ∀ jc, k + 1 ≤ jc → jc < w → MeasFixed (base + jc) ρ) :
    BaseCom.c_eval (recStageFaithful w k angCanon (recG base) (pkRecG (dim := dim) base w pkCore)) ρ
      = BaseCom.c_eval (distStageG dim base w T pkCore k) ρ := by
  have hd : (0 : Nat) < dim := by omega
  have hkd : base + k < dim := by omega
  have hab : (0 : Nat) ≠ base + k := by omega
  set M := recCohStageMatFaithful w k angCanon (recG base) (pkRecG (dim := dim) base w pkCore)
    with hM
  set S := uc_eval (BaseUCom.SWAP 0 (base + k) : BaseUCom dim) with hSdef
  -- ═══ (1) recycled stage → S · measure 0 (M ρ Mᴴ) · S ═══
  have hrec0 : ∀ jc, k + 1 ≤ jc → jc < w → recG base jc < dim ∧ recG base jc ≠ 0 := by
    intro jc hjc1 hjc2
    have hrec : recG base jc = base + jc := rfl
    rw [hrec]; exact ⟨by omega, by omega⟩
  have hpk_comm : ∀ jc, k + 1 ≤ jc → jc < w → ∀ b,
      BaseUCom.proj (recG base jc) dim b * uc_eval (pkRecG (dim := dim) base w pkCore k)
        = uc_eval (pkRecG (dim := dim) base w pkCore k)
            * BaseUCom.proj (recG base jc) dim b := by
    intro jc hjc1 hjc2 b
    have hrec : recG base jc = base + jc := rfl
    rw [hrec]; unfold pkRecG
    exact proj_comm_map_qubits (dim := dim) (embRecG base w) (base + jc)
      (basejc_not_mem_embRecG base w jc hbase hjc2) (pkCore k) b
  have hmf : ∀ jc, k + 1 ≤ jc → jc < w → MeasFixed (recG base jc) ρ := by
    intro jc hjc1 hjc2
    have hrec : recG base jc = base + jc := rfl
    rw [hrec]; exact hmfhi jc hjc1 hjc2
  have hrec_coh := recStageFaithful_eq_cohStage (dim := dim) w k angCanon (recG base)
    (pkRecG (dim := dim) base w pkCore) hd hrec0 ρ hmf hpk_comm
  have hBF_M : BitFixed (dim := dim) (base + k) false (M * ρ * M.conjTranspose) :=
    bitFixed_basek_conj_M base w k hbase hk (by omega) pkCore ρ hkfresh
  have hF1 := recordReset_eq_swap_measure (dim := dim) (base + k) hd hkd hab
    (M * ρ * M.conjTranspose) hBF_M
  have hLHS : BaseCom.c_eval
        (recStageFaithful w k angCanon (recG base) (pkRecG (dim := dim) base w pkCore)) ρ
      = BaseCom.c_eval (Com.embedU (BaseUCom.SWAP 0 (base + k) : BaseUCom dim))
          (BaseCom.c_eval (BaseCom.measure 0) (M * ρ * M.conjTranspose)) := by
    rw [hrec_coh, hM]
    exact hF1
  -- ═══ (2) distinct stage → measure (base+k) (distCohStageMatG ρ distCohStageMatGᴴ) ═══
  have hRHS := distStageG_coherent base w k hk hfit pkCore ρ hmfhi
  -- ═══ (3) relocate the distinct channel to the recycled form ═══
  have hSS : S * S = 1 := by rw [hSdef]; exact swap_involution 0 (base + k) hd hkd hab
  have h4a : distCohStageMatG dim base w T pkCore k = S * M * S := by
    have hreloc := recCohStageMatFaithfulG_swap_reloc base w k hbase hk hfit pkCore hwt
    rw [← hM, ← hSdef] at hreloc
    exact hreloc.symm
  have hSself : S.conjTranspose = S := by
    rw [hSdef]; exact swap_self_adjoint 0 (base + k) hd hkd hab
  have hSρS : BaseCom.c_eval (Com.embedU (BaseUCom.SWAP 0 (base + k) : BaseUCom dim)) ρ = ρ :=
    swap_fixes_bitFixed_zero 0 (base + k) hd hkd hab ρ h0 hkfresh
  have hSρS' : S * ρ * S = ρ := by
    have hcopy := hSρS
    rw [BaseCom.c_eval_embedU, ← hSdef, hSself] at hcopy
    exact hcopy
  have hF3 := swap_measure_relocate (dim := dim) 0 (base + k) hd hkd hab
    (distCohStageMatG dim base w T pkCore k * ρ
      * (distCohStageMatG dim base w T pkCore k).conjTranspose)
  have hinner : BaseCom.c_eval (Com.embedU (BaseUCom.SWAP 0 (base + k) : BaseUCom dim))
      (distCohStageMatG dim base w T pkCore k * ρ
        * (distCohStageMatG dim base w T pkCore k).conjTranspose)
        = M * ρ * M.conjTranspose := by
    rw [BaseCom.c_eval_embedU, ← hSdef, hSself, h4a]
    calc S * ((S * M * S) * ρ * (S * M * S).conjTranspose) * S
        = (S * S) * M * (S * ρ * S) * (M.conjTranspose * (S * S)) := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSself]
          simp only [Matrix.mul_assoc]
      _ = M * (S * ρ * S) * M.conjTranspose := by
          rw [hSS, Matrix.one_mul, Matrix.mul_one]
      _ = M * ρ * M.conjTranspose := by rw [hSρS']
  have hRHS2 : BaseCom.c_eval (distStageG dim base w T pkCore k) ρ
      = BaseCom.c_eval (Com.embedU (BaseUCom.SWAP 0 (base + k) : BaseUCom dim))
          (BaseCom.c_eval (BaseCom.measure 0) (M * ρ * M.conjTranspose)) := by
    rw [hRHS, hF3, hinner]
  rw [hLHS, hRHS2]

#verify_clean recStageG_eq_distStageG

/-! ### §8 — invariant preservation across one DISTINCT stage (mirror of crux §11.2–§11.4). -/

/-- **`proj t` commutes with `distCohStageMatG`** when `t ≠ base+k` and `t` is outside the image of
    `embCohG base w k` (mirror of `proj_comm_distCohStageMat`).  `proj t` slides past each factor:
    `H(base+k) · crzFoldMatAt` via `proj_comm_crzFold_H_At` (base-generic, reused), the bare
    `H(base+k)` via `proj_comm_H_disjoint`, and `pkCohG` via `proj_comm_map_qubits`. -/
theorem proj_comm_distCohStageMatG {dim T : Nat} (base w k t : Nat) (hk : k < w)
    (hwd : base + w ≤ dim) (ht : t < dim) (htk : t ≠ base + k)
    (htimg : ∀ n, t ≠ embCohG base w k n) (pkCore : Nat → BaseUCom (1 + T)) (b : Bool) :
    BaseUCom.proj t dim b * distCohStageMatG dim base w T pkCore k
      = distCohStageMatG dim base w T pkCore k * BaseUCom.proj t dim b := by
  set P := BaseUCom.proj t dim b with hP
  have hkd : base + k < dim := by omega
  have hHfold : P * (uc_eval (BaseUCom.H (base + k) : BaseUCom dim) * crzFoldMatAt dim base w k)
      = (uc_eval (BaseUCom.H (base + k) : BaseUCom dim) * crzFoldMatAt dim base w k) * P := by
    rw [hP]
    have := proj_comm_crzFold_H_At (dim := dim) t base w k hwd ht hkd htk b
    simpa using this
  have hH : P * uc_eval (BaseUCom.H (base + k) : BaseUCom dim)
      = uc_eval (BaseUCom.H (base + k) : BaseUCom dim) * P := by
    rw [hP]
    exact proj_comm_H_disjoint t (base + k) ht hkd htk b
  have hpk : P * uc_eval (pkCohG (dim := dim) base w pkCore k)
      = uc_eval (pkCohG (dim := dim) base w pkCore k) * P := by
    rw [hP]; unfold pkCohG
    exact proj_comm_map_qubits (dim := dim) (embCohG base w k) t htimg (pkCore k) b
  unfold distCohStageMatG
  set A := uc_eval (BaseUCom.H (base + k) : BaseUCom dim) with hAdef
  set F := crzFoldMatAt dim base w k with hFdef
  set C := uc_eval (pkCohG (dim := dim) base w pkCore k) with hCdef
  calc P * (A * F * C * A)
      = (P * (A * F)) * C * A := by simp only [Matrix.mul_assoc]
    _ = ((A * F) * P) * C * A := by rw [hHfold]
    _ = (A * F) * (P * C) * A := by simp only [Matrix.mul_assoc]
    _ = (A * F) * (C * P) * A := by rw [hpk]
    _ = (A * F * C) * (P * A) := by simp only [Matrix.mul_assoc]
    _ = (A * F * C) * (A * P) := by rw [hH]
    _ = A * F * C * A * P := by simp only [Matrix.mul_assoc]

#verify_clean proj_comm_distCohStageMatG

/-- **★ INVARIANT PRESERVATION across one DISTINCT stage at base `base`** (mirror of
    `recInvariant_preserved`).  If `RecInvariantG dim base w (n+1) σ` and `n+1 ≤ w`, then after the
    DISTINCT stage `n` the level drops to `n`.  Computed on the coherentized stage
    (`distStageG_coherent`): the channel is `measure (base+n) ∘ (distCohStageMatG n conj)`, which
    touches only wire `base+n` and the `embCohG` image; every OTHER fixed wire survives by
    `bitFixed_conj_mat`/`measFixed_conj_mat` + `bitFixed_measure_other`/`measFixed_measure_other`,
    and the freshly measured `base+n` becomes `MeasFixed` via `measFixed_of_measure`. -/
theorem recInvariantG_preserved {dim T : Nat} (base w n : Nat) (hbase : 1 ≤ base)
    (hn1 : n + 1 ≤ w) (hfit : base + w + T ≤ dim) (pkCore : Nat → BaseUCom (1 + T))
    (σ : DensityMat dim) (hInv : RecInvariantG dim base w (n + 1) σ) :
    RecInvariantG dim base w n (BaseCom.c_eval (distStageG dim base w T pkCore n) σ) := by
  obtain ⟨h0, hlow, hhi⟩ := hInv
  have hnw : n < w := by omega
  have hmfhi : ∀ jc, n + 1 ≤ jc → jc < w → MeasFixed (base + jc) σ := fun jc h1 h2 => hhi jc h1 h2
  have hcoh := distStageG_coherent base w n hnw hfit pkCore σ hmfhi
  set M := distCohStageMatG dim base w T pkCore n with hM
  have hcomm : ∀ t, t < dim → t ≠ base + n → t < base + w → ∀ b,
      BaseUCom.proj t dim b * M = M * BaseUCom.proj t dim b := by
    intro t htd htn htw b
    rw [hM]
    exact proj_comm_distCohStageMatG base w n t hnw (by omega) htd htn
      (not_mem_embCohG_of_le base w n t htn htw) pkCore b
  refine ⟨?_, ?_, ?_⟩
  · -- BitFixed 0 false: 0 ≠ base+n, 0 < base+w  (both via hbase)
    rw [hcoh]
    have hbfM : BitFixed 0 false (M * σ * M.conjTranspose) :=
      bitFixed_conj_mat 0 false M σ h0 (hcomm 0 (by omega) (by omega) (by omega) false)
    exact bitFixed_measure_other 0 (base + n) false (by omega) (by omega) (by omega)
      (M * σ * M.conjTranspose) hbfM
  · -- BitFixed (base+jc) false for jc < n
    intro jc hjc
    rw [hcoh]
    have hbfσ : BitFixed (base + jc) false σ := hlow jc (by omega)
    have hbfM : BitFixed (base + jc) false (M * σ * M.conjTranspose) :=
      bitFixed_conj_mat (base + jc) false M σ hbfσ
        (hcomm (base + jc) (by omega) (by omega) (by omega) false)
    exact bitFixed_measure_other (base + jc) (base + n) false (by omega) (by omega) (by omega)
      (M * σ * M.conjTranspose) hbfM
  · -- MeasFixed (base+jc) for n ≤ jc < w
    intro jc hjcn hjcw
    rw [hcoh]
    rcases eq_or_lt_of_le hjcn with hjceq | hjcgt
    · -- jc = n: freshly measured
      subst hjceq
      exact measFixed_of_measure (base + n) (M * σ * M.conjTranspose)
    · -- jc > n: survives the stage
      have hmfσ : MeasFixed (base + jc) σ := hhi jc (by omega) hjcw
      have hmfM : MeasFixed (base + jc) (M * σ * M.conjTranspose) :=
        measFixed_conj_mat (base + jc) M σ hmfσ
          (hcomm (base + jc) (by omega) (by omega) (by omega) false)
          (hcomm (base + jc) (by omega) (by omega) (by omega) true)
      exact measFixed_measure_other (base + jc) (base + n) (by omega) (by omega) (by omega)
        (M * σ * M.conjTranspose) hmfM

#verify_clean recInvariantG_preserved

/-! ### §9 — the countdown induction + the MINIMAL-HYPOTHESIS ENDPOINT (mirror of crux §11.5,
generalized: arbitrary `ρ` with only the two `BitFixed` hypotheses — the `MeasFixed` clause of the
level-`w` invariant is vacuous). -/

/-- **★★ THE COUNTDOWN INDUCTION (aux) at base `base`** (mirror of
    `recCountdownFaithful_eq_dist_aux`).  For every `n ≤ w` and every density `σ` satisfying the
    level-`n` invariant, the recycled faithful countdown at `(recG base, pkRecG base w pkCore)`
    equals the DISTINCT countdown `distCountdownG` as density channels.  Per-stage bridge =
    `recStageG_eq_distStageG`; level drop = `recInvariantG_preserved`. -/
theorem recCountdownG_eq_dist_aux {dim T : Nat} (base w : Nat) (hbase : 1 ≤ base)
    (hfit : base + w + T ≤ dim) (pkCore : Nat → BaseUCom (1 + T))
    (hwt : ∀ i, UCom.WellTyped (1 + T) (pkCore i)) :
    ∀ n, n ≤ w → ∀ (σ : DensityMat dim), RecInvariantG dim base w n σ →
      BaseCom.c_eval
          (recCountdownFaithful (dim := dim) w angCanon (recG base)
            (pkRecG (dim := dim) base w pkCore) n) σ
        = BaseCom.c_eval (distCountdownG dim base w T pkCore n) σ := by
  intro n
  induction n with
  | zero =>
    intro _ σ _
    show BaseCom.c_eval (Com.cskip : BaseCom dim) σ = BaseCom.c_eval (Com.cskip : BaseCom dim) σ
    rfl
  | succ k ih =>
    intro hk σ hInv
    obtain ⟨h0, hlow, hhi⟩ := hInv
    have hkw : k < w := by omega
    have hkfresh : BitFixed (base + k) false σ := hlow k (by omega)
    have hmfhi : ∀ jc, k + 1 ≤ jc → jc < w → MeasFixed (base + jc) σ :=
      fun jc h1 h2 => hhi jc h1 h2
    have hstage : BaseCom.c_eval
          (recStageFaithful w k angCanon (recG base) (pkRecG (dim := dim) base w pkCore)) σ
        = BaseCom.c_eval (distStageG dim base w T pkCore k) σ :=
      recStageG_eq_distStageG base w k hbase hkw hfit pkCore hwt σ h0 hkfresh hmfhi
    have hpres : RecInvariantG dim base w k
        (BaseCom.c_eval (distStageG dim base w T pkCore k) σ) :=
      recInvariantG_preserved base w k hbase (by omega) hfit pkCore σ ⟨h0, hlow, hhi⟩
    show BaseCom.c_eval
          (recCountdownFaithful (dim := dim) w angCanon (recG base)
            (pkRecG (dim := dim) base w pkCore) k)
          (BaseCom.c_eval
            (recStageFaithful w k angCanon (recG base) (pkRecG (dim := dim) base w pkCore)) σ)
        = BaseCom.c_eval (distCountdownG dim base w T pkCore k)
            (BaseCom.c_eval (distStageG dim base w T pkCore k) σ)
    rw [hstage, ih (by omega) _ hpres]

#verify_clean recCountdownG_eq_dist_aux

/-- **★★★ THE BASE-GENERALIZED COUNTDOWN ENDPOINT (minimal hypotheses).**  On an ARBITRARY input
    density `ρ` whose reused wire `0` and record wires `[base, base+w)` are `|0⟩`-fixed
    (`BitFixed … false` — NO fresh-product assumption, as required for register B running after
    register A has measured its records), the recycled faithful countdown at
    `(recG base, pkRecG base w pkCore)` equals the DISTINCT-wire faithful countdown
    `distCountdownG dim base w T pkCore w`, as a full density equality.  Instantiates the aux at
    `n = w`; the `MeasFixed` clause of the level-`w` invariant is vacuous.  Numerically validated
    (`.recycle_design/validate_8c.py`, worst 7e-16). -/
theorem recCountdownG_eq_dist {dim : Nat} (base w T : Nat) (hbase : 1 ≤ base)
    (hfit : base + w + T ≤ dim) (pkCore : Nat → BaseUCom (1 + T))
    (hwt : ∀ i, UCom.WellTyped (1 + T) (pkCore i)) (ρ : DensityMat dim)
    (h0 : BitFixed 0 false ρ) (hrec : ∀ jc, jc < w → BitFixed (base + jc) false ρ) :
    BaseCom.c_eval
        (recCountdownFaithful (dim := dim) w angCanon (recG base) (pkRecG base w pkCore) w) ρ
      = BaseCom.c_eval (distCountdownG dim base w T pkCore w) ρ :=
  recCountdownG_eq_dist_aux base w hbase hfit pkCore hwt w (le_refl w) ρ
    ⟨h0, fun jc hjc => hrec jc hjc, fun jc h1 h2 => absurd h2 (by omega)⟩

#verify_clean recCountdownG_eq_dist

/-! ### §10 — TEMPORAL HALF, part 1: prefix gathering (mirror of crux §12/§12.1).

The DISTINCT-wire countdown `distCountdownG dim base w T pkCore w` interleaves, per stage `k`, a
coherent PREFIX `H (base+k) ; pkCohG k` (on wire `base+k` and the work block) with the BARE offset
semi-classical body `scStageAt dim base w k` (on wires `[base+k, base+w)`).  For `k' < k` a lower
prefix's wires `{base+k'} ∪ work` are DISJOINT from the body's wires `[base+k, base+w)`, so the
bodies commute past the lower prefixes and ALL prefixes gather to the front.  Engine =
`SemiClassicalTwoRegIQFT.uComm_defers` (generic, reused).  Mirrors of crux `prefixUnitary` …
`distCountdownFaithful_prefix_extract_aux` with `1+k → base+k`, work `w+j → base+w+j'` (match-form
`embCohG`), dim `1+(w+T) → dim` via `hbase`/`hfit`. -/

open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT
  (scLadderAt semiClassicalCountdownAt UComm uComm_defers uComm_foldl_useq)
open FormalRV.QFT.SemiClassical.SemiClassicalQFT (scCPhase)
open FormalRV.SQIRPort (pad_u_comm_uc_eval_of_fresh)

/-- **The coherent H-prep over the record wires `[base, base+w)`** — the base-generalized mirror of
    `RecycledFaithfulQFT.coherentPrepH` (which hard-codes wires `1+k`): a fold of
    `BaseUCom.H (base + k)` for the `w` record wires, applied FIRST in the coherent prep. -/
noncomputable def coherentPrepHG {dim : Nat} (base : Nat) : Nat → BaseUCom dim
  | 0 => BaseUCom.SKIP
  | k + 1 => UCom.seq (BaseUCom.H (base + k)) (coherentPrepHG base k)

/-- The coherent PREFIX for stage `k` as a `BaseUCom`: `H (base+k)` FIRST, then the relocated
    phase-kick `pkCohG k`.  As a `uc_eval` matrix this is `uc_eval (pkCohG k) · uc_eval (H (base+k))`
    (seq applies the second component last).  Wires: `{base+k}` (the H) and the image of
    `embCohG base w k` (the pkCohG).  Mirror of crux `prefixUnitary`. -/
noncomputable def prefixUnitaryG {dim T : Nat} (base w : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (k : Nat) : BaseUCom dim :=
  UCom.seq (BaseUCom.H (base + k)) (pkCohG (dim := dim) base w pkCore k)

/-- The gathered PREFIXES of stages `n-1 … 0` as a single `BaseUCom`: stage `k`'s prefix applied
    FIRST (highest first, matching the countdown order).  Mirror of crux `prefixesUpTo`. -/
noncomputable def prefixesUpToG {dim T : Nat} (base w : Nat) (pkCore : Nat → BaseUCom (1 + T)) :
    Nat → BaseUCom dim
  | 0 => BaseUCom.SKIP
  | k + 1 => UCom.seq (prefixUnitaryG (dim := dim) base w pkCore k) (prefixesUpToG base w pkCore k)

/-- **Body wire `q` (`base+k ≤ q < base+w`) is fresh in a LOWER stage's prefix**
    (`prefixUnitaryG k'`, `k' < k`): the H wire is `base+k' < base+k ≤ q`, and `pkCohG k'`'s image
    misses `q` by `not_mem_embCohG_of_le` (`q ≠ base+k'`, `q < base+w`).  Mirror of
    `is_fresh_prefixUnitary`. -/
theorem is_fresh_prefixUnitaryG {dim T : Nat} (base w : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (k k' q : Nat) (hk'k : k' < k) (hq1 : base + k ≤ q) (hq2 : q < base + w) :
    BaseUCom.is_fresh q (prefixUnitaryG (dim := dim) base w pkCore k') := by
  refine ⟨?_, ?_⟩
  · show q ≠ base + k'; omega
  · exact is_fresh_map_qubits_of_not_mem (embCohG base w k') q
      (not_mem_embCohG_of_le base w k' q (by omega) hq2) (pkCore k')

/-- **Body wire `q` (`base+k ≤ q < base+w`) is fresh in the whole gathered prefix
    `prefixesUpToG k`.**  Induction on `k`: base `SKIP` needs `q ≠ 0` (from `q ≥ base ≥ 1`); step
    conjoins `is_fresh_prefixUnitaryG` with the IH.  Mirror of `is_fresh_prefixesUpTo` (`hbase`
    replaces the crux's built-in `1+`-offset for the base case). -/
theorem is_fresh_prefixesUpToG {dim T : Nat} (base w : Nat) (hbase : 1 ≤ base)
    (pkCore : Nat → BaseUCom (1 + T)) :
    ∀ (k q : Nat), base + k ≤ q → q < base + w →
      BaseUCom.is_fresh q (prefixesUpToG (dim := dim) base w pkCore k) := by
  intro k
  induction k with
  | zero => intro q hq1 _; show q ≠ 0; omega
  | succ k ih =>
    intro q hq1 hq2
    refine ⟨?_, ?_⟩
    · exact is_fresh_prefixUnitaryG base w pkCore (k + 1) k q (by omega) hq1 hq2
    · exact ih q (by omega) hq2

/-- **The prefix product `V := uc_eval (prefixesUpToG k)` commutes with a body leaf** `pad_u q M`
    for any body wire `q` (`base+k ≤ q < base+w`).  Mirror of `V_comm_pad`. -/
theorem V_comm_padG {dim T : Nat} (base w : Nat) (hbase : 1 ≤ base)
    (pkCore : Nat → BaseUCom (1 + T)) (k q : Nat) (hq1 : base + k ≤ q) (hq2 : q < base + w)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    uc_eval (prefixesUpToG (dim := dim) base w pkCore k) * pad_u dim q M
      = pad_u dim q M * uc_eval (prefixesUpToG (dim := dim) base w pkCore k) :=
  (pad_u_comm_uc_eval_of_fresh q (prefixesUpToG (dim := dim) base w pkCore k)
    (is_fresh_prefixesUpToG base w hbase pkCore k q hq1 hq2) M).symm

/-- Local abbreviation for the prefix product matrix `V_k := uc_eval (prefixesUpToG k)`. -/
noncomputable abbrev VprefG {dim T : Nat} (base w : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (k : Nat) : Square dim := uc_eval (prefixesUpToG (dim := dim) base w pkCore k)

/-- `V_k` commutes with `proj q b` for any body wire `q` (`base+k ≤ q < base+w`).  Mirror of
    `Vpref_comm_proj` (`proj q b = pad_u q (bool_to_matrix b)`). -/
theorem VprefG_comm_proj {dim T : Nat} (base w : Nat) (hbase : 1 ≤ base)
    (pkCore : Nat → BaseUCom (1 + T)) (k q : Nat) (hq1 : base + k ≤ q) (hq2 : q < base + w)
    (b : Bool) :
    VprefG (dim := dim) base w pkCore k * BaseUCom.proj q dim b
      = BaseUCom.proj q dim b * VprefG (dim := dim) base w pkCore k :=
  V_comm_padG base w hbase pkCore k q hq1 hq2 (BaseUCom.bool_to_matrix b)

/-- `UComm (V_k) (scCPhase jc (base+k) θ)` for a body control `jc` (`base+k+1 ≤ jc < base+w`): the
    measure wire `jc` commutes (proj) and the `Rz θ (base+k)` leaf commutes (`pad_u` at a body
    wire).  Mirror of `uComm_scCPhase_pref`. -/
theorem uComm_scCPhase_prefG {dim T : Nat} (base w : Nat) (hbase : 1 ≤ base)
    (pkCore : Nat → BaseUCom (1 + T)) (k jc : Nat) (hk : k < w)
    (hjc1 : base + k + 1 ≤ jc) (hjc2 : jc < base + w) (θ : ℝ) :
    UComm (VprefG (dim := dim) base w pkCore k) (scCPhase jc (base + k) θ : BaseCom dim) := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · exact VprefG_comm_proj base w hbase pkCore k jc (by omega) hjc2 false
  · exact VprefG_comm_proj base w hbase pkCore k jc (by omega) hjc2 true
  · show VprefG (dim := dim) base w pkCore k * uc_eval (BaseUCom.Rz θ (base + k) : BaseUCom dim) = _
    show VprefG (dim := dim) base w pkCore k * pad_u dim (base + k) (rotation 0 0 θ) = _
    exact V_comm_padG base w hbase pkCore k (base + k) (by omega) (by omega) (rotation 0 0 θ)

/-- `UComm (V_k) (scLadderAt dim base w k)` for `k < w`: controls `jc ∈ [base+k+1, base+w)` are body
    wires (`uComm_scCPhase_prefG`), and the final `H (base+k)` is a `pad_u` body leaf.  Mirror of
    `uComm_scLadderAt_pref`. -/
theorem uComm_scLadderAt_prefG {dim T : Nat} (base w : Nat) (hbase : 1 ≤ base)
    (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) (hk : k < w) :
    UComm (VprefG (dim := dim) base w pkCore k) (scLadderAt dim base w k : BaseCom dim) := by
  refine ⟨?_, ?_⟩
  · apply uComm_foldl_useq
    intro jc hjc
    rw [List.mem_range'] at hjc
    obtain ⟨i, hi, hje⟩ := hjc
    have hjc1 : base + k + 1 ≤ jc := by omega
    have hjc2 : jc < base + w := by omega
    exact uComm_scCPhase_prefG base w hbase pkCore k jc hk hjc1 hjc2 (ladderAngleAt base k jc)
  · show VprefG (dim := dim) base w pkCore k * uc_eval (BaseUCom.H (base + k) : BaseUCom dim) = _
    show VprefG (dim := dim) base w pkCore k
        * pad_u dim (base + k) (rotation (Real.pi / 2) 0 Real.pi) = _
    exact V_comm_padG base w hbase pkCore k (base + k) (by omega) (by omega)
      (rotation (Real.pi / 2) 0 Real.pi)

/-- **★ `UComm (V_k) (scStageAt dim base w k)`.**  Stage = `scLadderAt ; measure (base+k)`; the
    ladder by `uComm_scLadderAt_prefG`, the freshly-measured body wire `base+k` by
    `VprefG_comm_proj`.  Mirror of `uComm_scStageAt_pref`. -/
theorem uComm_scStageAt_prefG {dim T : Nat} (base w : Nat) (hbase : 1 ≤ base)
    (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) (hk : k < w) :
    UComm (VprefG (dim := dim) base w pkCore k) (scStageAt dim base w k : BaseCom dim) := by
  refine ⟨uComm_scLadderAt_prefG base w hbase pkCore k hk, ?_, ?_, trivial, trivial⟩
  · exact VprefG_comm_proj base w hbase pkCore k (base + k) (by omega) (by omega) false
  · exact VprefG_comm_proj base w hbase pkCore k (base + k) (by omega) (by omega) true

#verify_clean is_fresh_prefixUnitaryG
#verify_clean is_fresh_prefixesUpToG
#verify_clean V_comm_padG
#verify_clean VprefG_comm_proj
#verify_clean uComm_scCPhase_prefG
#verify_clean uComm_scLadderAt_prefG
#verify_clean uComm_scStageAt_prefG

/-- **★★ THE BODY DEFERS PAST THE GATHERED LOWER PREFIXES** (mirror of `prefixesUpTo_defers_body`).
    The prefix product channel (wires `< base+k` or `≥ base+w`) commutes past the bare body channel
    `scStageAt dim base w k` (wires `[base+k, base+w)`) — its measure INCLUDED — via
    `uComm_defers` fed `uComm_scStageAt_prefG`. -/
theorem prefixesUpToG_defers_body {dim T : Nat} (base w : Nat) (hbase : 1 ≤ base)
    (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) (hk : k < w) (σ : DensityMat dim) :
    BaseCom.c_eval (Com.embedU (prefixesUpToG (dim := dim) base w pkCore k))
        (BaseCom.c_eval (scStageAt dim base w k) σ)
      = BaseCom.c_eval (scStageAt dim base w k)
          (BaseCom.c_eval (Com.embedU (prefixesUpToG (dim := dim) base w pkCore k)) σ) := by
  show VprefG (dim := dim) base w pkCore k * (BaseCom.c_eval (scStageAt dim base w k) σ)
        * (VprefG (dim := dim) base w pkCore k).conjTranspose
      = BaseCom.c_eval (scStageAt dim base w k)
          (VprefG (dim := dim) base w pkCore k * σ
            * (VprefG (dim := dim) base w pkCore k).conjTranspose)
  exact uComm_defers (VprefG (dim := dim) base w pkCore k) (scStageAt dim base w k)
    (uComm_scStageAt_prefG base w hbase pkCore k hk) σ

#verify_clean prefixesUpToG_defers_body

/-- **★★ THE PREFIX-EXTRACTION INDUCTION at base `base`** (mirror of
    `distCountdownFaithful_prefix_extract_aux`).  For every `n ≤ w` and every input `σ`, the
    DISTINCT-wire countdown of the first `n` stages equals the BARE offset semi-classical countdown
    run AFTER gathering the prefixes to the front.  Induction on `n`: peel the top stage `k` (its
    prefix is already at the FRONT), apply the IH, commute the bare body past the gathered LOWER
    prefixes (`prefixesUpToG_defers_body`), reassemble. -/
theorem distCountdownG_prefix_extract_aux {dim T : Nat} (base w : Nat) (hbase : 1 ≤ base)
    (hfit : base + w + T ≤ dim) (pkCore : Nat → BaseUCom (1 + T)) :
    ∀ n, n ≤ w → ∀ (σ : DensityMat dim),
      BaseCom.c_eval (distCountdownG dim base w T pkCore n) σ
        = BaseCom.c_eval (semiClassicalCountdownAt dim base w n)
            (BaseCom.c_eval (Com.embedU (prefixesUpToG (dim := dim) base w pkCore n)) σ) := by
  intro n
  induction n with
  | zero =>
    intro _ σ
    show BaseCom.c_eval (Com.cskip : BaseCom dim) σ
        = BaseCom.c_eval (Com.cskip : BaseCom dim)
            (BaseCom.c_eval (Com.embedU (BaseUCom.SKIP : BaseUCom dim)) σ)
    have hskip : (uc_eval (BaseUCom.SKIP : BaseUCom dim) : Square dim) = 1 := by
      show pad_u dim 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id (by omega)]
    simp only [BaseCom.c_eval_skip, BaseCom.c_eval_embedU, hskip, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_one]
  | succ k ih =>
    intro hk σ
    have hkw : k < w := by omega
    show BaseCom.c_eval (distCountdownG dim base w T pkCore k)
          (BaseCom.c_eval (scStageAt dim base w k)
            (BaseCom.c_eval (Com.embedU (pkCohG (dim := dim) base w pkCore k))
              (BaseCom.c_eval (Com.embedU (BaseUCom.H (base + k) : BaseUCom dim)) σ)))
        = BaseCom.c_eval (semiClassicalCountdownAt dim base w (k + 1))
            (BaseCom.c_eval (Com.embedU (prefixesUpToG (dim := dim) base w pkCore (k + 1))) σ)
    have hpref_k : BaseCom.c_eval (Com.embedU (pkCohG (dim := dim) base w pkCore k))
          (BaseCom.c_eval (Com.embedU (BaseUCom.H (base + k) : BaseUCom dim)) σ)
        = BaseCom.c_eval (Com.embedU (prefixUnitaryG (dim := dim) base w pkCore k)) σ := by
      show BaseCom.c_eval (Com.embedU (pkCohG (dim := dim) base w pkCore k))
            (BaseCom.c_eval (Com.embedU (BaseUCom.H (base + k))) σ)
          = BaseCom.c_eval
              (Com.embedU
                (UCom.seq (BaseUCom.H (base + k)) (pkCohG (dim := dim) base w pkCore k))) σ
      exact (congrFun
        (BaseCom.c_equiv_useq_embedU_embedU (BaseUCom.H (base + k))
          (pkCohG (dim := dim) base w pkCore k)) σ)
    rw [hpref_k]
    rw [ih (by omega)]
    rw [prefixesUpToG_defers_body base w hbase pkCore k hkw]
    show BaseCom.c_eval (semiClassicalCountdownAt dim base w k)
          (BaseCom.c_eval (scStageAt dim base w k)
            (BaseCom.c_eval (Com.embedU (prefixesUpToG (dim := dim) base w pkCore k))
              (BaseCom.c_eval (Com.embedU (prefixUnitaryG (dim := dim) base w pkCore k)) σ)))
        = BaseCom.c_eval (semiClassicalCountdownAt dim base w k)
            (BaseCom.c_eval (scStageAt dim base w k)
              (BaseCom.c_eval (Com.embedU (prefixesUpToG (dim := dim) base w pkCore (k + 1))) σ))
    congr 2
    show BaseCom.c_eval (Com.embedU (prefixesUpToG (dim := dim) base w pkCore k))
          (BaseCom.c_eval (Com.embedU (prefixUnitaryG (dim := dim) base w pkCore k)) σ)
        = BaseCom.c_eval
            (Com.embedU (UCom.seq (prefixUnitaryG (dim := dim) base w pkCore k)
              (prefixesUpToG (dim := dim) base w pkCore k))) σ
    exact (congrFun
      (BaseCom.c_equiv_useq_embedU_embedU (prefixUnitaryG (dim := dim) base w pkCore k)
        (prefixesUpToG (dim := dim) base w pkCore k)) σ)

#verify_clean distCountdownG_prefix_extract_aux

/-! ### §11 — TEMPORAL HALF, part 2: the reorder
`prefixesUpToG w = coherentPrepPk (pkCohG …) w ; coherentPrepHG base w` (mirror of crux §12.2).

`coherentPrepPk` (RecycledFaithfulQFT) is ALREADY parametric in the pk family — reused with
`pkCohG base w pkCore`, NOT redefined.  Only the crux's `coherentPrepPkU` (which bakes in the crux
`pkCoh`) is mirrored, as `coherentPrepPkUG`. -/

/-- `coherentPrepPk (pkCohG …)` as a SINGLE `BaseUCom` (fold of `pkCohG k`, `pkCohG k` FIRST).
    Mirror of crux `coherentPrepPkU` (which is NOT family-parametric, so it is re-instantiated). -/
noncomputable def coherentPrepPkUG {dim T : Nat} (base w : Nat)
    (pkCore : Nat → BaseUCom (1 + T)) : Nat → BaseUCom dim
  | 0 => BaseUCom.SKIP
  | k + 1 => UCom.seq (pkCohG (dim := dim) base w pkCore k) (coherentPrepPkUG base w pkCore k)

/-- `c_eval (coherentPrepPk (pkCohG …) k) = c_eval (embedU (coherentPrepPkUG k))` — the fold of
    `embedU`'s is the `embedU` of the folded unitary.  Mirror of `coherentPrepPk_eq_embedU`. -/
theorem coherentPrepPkG_eq_embedU {dim T : Nat} (base w : Nat) (hbase : 1 ≤ base)
    (hfit : base + w + T ≤ dim) (pkCore : Nat → BaseUCom (1 + T)) :
    ∀ (k : Nat) (σ : DensityMat dim),
      BaseCom.c_eval (coherentPrepPk (pkCohG (dim := dim) base w pkCore) k) σ
        = BaseCom.c_eval (Com.embedU (coherentPrepPkUG (dim := dim) base w pkCore k)) σ := by
  intro k
  induction k with
  | zero =>
    intro σ
    show BaseCom.c_eval (Com.cskip : BaseCom dim) σ
        = BaseCom.c_eval (Com.embedU (BaseUCom.SKIP : BaseUCom dim)) σ
    have hskip : (uc_eval (BaseUCom.SKIP : BaseUCom dim) : Square dim) = 1 := by
      show pad_u dim 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id (by omega)]
    simp only [BaseCom.c_eval_skip, BaseCom.c_eval_embedU, hskip, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_one]
  | succ k ih =>
    intro σ
    show BaseCom.c_eval (coherentPrepPk (pkCohG (dim := dim) base w pkCore) k)
          (BaseCom.c_eval (Com.embedU (pkCohG (dim := dim) base w pkCore k)) σ)
        = BaseCom.c_eval
            (Com.embedU (UCom.seq (pkCohG (dim := dim) base w pkCore k)
              (coherentPrepPkUG (dim := dim) base w pkCore k))) σ
    rw [ih]
    exact (congrFun
      (BaseCom.c_equiv_useq_embedU_embedU (pkCohG (dim := dim) base w pkCore k)
        (coherentPrepPkUG (dim := dim) base w pkCore k)) σ)

/-- **`H (base+k')` is fresh in `pkCohG k`** for `k' < k < w` — `pkCohG k`'s image
    `{base+k} ∪ [base+w, base+w+T)` misses `base+k'` (`basejc_not_mem_embCohG`).  Mirror of
    `is_fresh_H_pkCoh`. -/
theorem is_fresh_H_pkCohG {dim T : Nat} (base w : Nat) (pkCore : Nat → BaseUCom (1 + T))
    (k k' : Nat) (hk'k : k' < k) (hkw : k < w) :
    BaseUCom.is_fresh (base + k') (pkCohG (dim := dim) base w pkCore k) := by
  unfold pkCohG
  exact is_fresh_map_qubits_of_not_mem (embCohG base w k) (base + k')
    (basejc_not_mem_embCohG base w k k' (by omega) (by omega)) (pkCore k)

/-- **`uc_eval (coherentPrepHG base j)` commutes with `uc_eval (pkCohG k)`** for `j ≤ k < w`:
    product of `H (base+j')` (`j' < j ≤ k`) each on a wire fresh in `pkCohG k`
    (`is_fresh_H_pkCohG`); induction folding `pad_u_comm_uc_eval_of_fresh`.  Mirror of
    `coherentPrepH_comm_pkCoh`. -/
theorem coherentPrepHG_comm_pkCohG {dim T : Nat} (base w : Nat) (hbase : 1 ≤ base)
    (hfit : base + w + T ≤ dim) (pkCore : Nat → BaseUCom (1 + T)) (k : Nat) (hkw : k < w) :
    ∀ j, j ≤ k →
      uc_eval (coherentPrepHG base j : BaseUCom dim)
          * uc_eval (pkCohG (dim := dim) base w pkCore k)
        = uc_eval (pkCohG (dim := dim) base w pkCore k)
            * uc_eval (coherentPrepHG base j : BaseUCom dim) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hskip : (uc_eval (coherentPrepHG base 0 : BaseUCom dim) : Square dim) = 1 := by
      show pad_u dim 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id (by omega)]
    rw [hskip, Matrix.one_mul, Matrix.mul_one]
  | succ j ih =>
    intro hj
    simp only [coherentPrepHG, uc_eval_seq]
    have hH : uc_eval (BaseUCom.H (base + j) : BaseUCom dim)
        = pad_u dim (base + j) (rotation (Real.pi / 2) 0 Real.pi) := rfl
    rw [hH, Matrix.mul_assoc,
        pad_u_comm_uc_eval_of_fresh (base + j) (pkCohG (dim := dim) base w pkCore k)
          (is_fresh_H_pkCohG base w pkCore k j (by omega) hkw) (rotation (Real.pi / 2) 0 Real.pi),
        ← Matrix.mul_assoc, ih (by omega), Matrix.mul_assoc]

/-- **★ THE REORDER (matrix identity)** at base `base`: `uc_eval (prefixesUpToG n) =
    uc_eval (coherentPrepPkUG n) · uc_eval (coherentPrepHG base n)` for `n ≤ w` — all H's gathered
    to the right (applied first), all phase-kicks to the left.  Mirror of
    `prefixesUpTo_eq_reorder`; the new stage's `Hprod_n` slides past `uc_eval (pkCohG n)` by
    `coherentPrepHG_comm_pkCohG`. -/
theorem prefixesUpToG_eq_reorder {dim T : Nat} (base w : Nat) (hbase : 1 ≤ base)
    (hfit : base + w + T ≤ dim) (pkCore : Nat → BaseUCom (1 + T)) :
    ∀ n, n ≤ w →
      uc_eval (prefixesUpToG (dim := dim) base w pkCore n)
        = uc_eval (coherentPrepPkUG (dim := dim) base w pkCore n)
            * uc_eval (coherentPrepHG base n : BaseUCom dim) := by
  intro n
  induction n with
  | zero =>
    intro _
    have hskip : (uc_eval (BaseUCom.SKIP : BaseUCom dim) : Square dim) = 1 := by
      show pad_u dim 0 (rotation 0 0 0) = 1
      rw [rotation_I, pad_u_id (by omega)]
    show uc_eval (BaseUCom.SKIP : BaseUCom dim)
        = uc_eval (BaseUCom.SKIP : BaseUCom dim) * uc_eval (BaseUCom.SKIP : BaseUCom dim)
    rw [hskip, Matrix.one_mul]
  | succ k ih =>
    intro hk
    have hkw : k < w := by omega
    simp only [prefixesUpToG, prefixUnitaryG, coherentPrepPkUG, coherentPrepHG, uc_eval_seq]
    rw [ih (by omega)]
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
        coherentPrepHG_comm_pkCohG base w hbase hfit pkCore k hkw k (le_refl k)]

/-- **★★ THE PREFIX CHANNEL SPLITS as `coherentPrepPk (pkCohG …) ; embedU (coherentPrepHG base)`.**
    Lifts the matrix reorder to the density channel.  Mirror of `prefixesUpTo_channel_split`. -/
theorem prefixesUpToG_channel_split {dim T : Nat} (base w : Nat) (hbase : 1 ≤ base)
    (hfit : base + w + T ≤ dim) (pkCore : Nat → BaseUCom (1 + T)) (n : Nat) (hn : n ≤ w)
    (σ : DensityMat dim) :
    BaseCom.c_eval (Com.embedU (prefixesUpToG (dim := dim) base w pkCore n)) σ
      = BaseCom.c_eval (coherentPrepPk (pkCohG (dim := dim) base w pkCore) n)
          (BaseCom.c_eval (Com.embedU (coherentPrepHG base n : BaseUCom dim)) σ) := by
  rw [coherentPrepPkG_eq_embedU base w hbase hfit pkCore n]
  show uc_eval (prefixesUpToG (dim := dim) base w pkCore n) * σ
        * (uc_eval (prefixesUpToG (dim := dim) base w pkCore n)).conjTranspose
      = uc_eval (coherentPrepPkUG (dim := dim) base w pkCore n)
          * (uc_eval (coherentPrepHG base n : BaseUCom dim) * σ
            * (uc_eval (coherentPrepHG base n : BaseUCom dim)).conjTranspose)
          * (uc_eval (coherentPrepPkUG (dim := dim) base w pkCore n)).conjTranspose
  rw [prefixesUpToG_eq_reorder base w hbase hfit pkCore n hn, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

#verify_clean coherentPrepPkG_eq_embedU
#verify_clean is_fresh_H_pkCohG
#verify_clean coherentPrepHG_comm_pkCohG
#verify_clean prefixesUpToG_eq_reorder
#verify_clean prefixesUpToG_channel_split

/-! ### §12 — ★★★ the two temporal-half ENDPOINTS. -/

/-- **★★★ DELIVERABLE 1 — THE PREFIX-EXTRACTION CHANNEL IDENTITY at base `base`** (exact mirror of
    crux `distCountdownFaithful_prefix_extract`).  For ANY input `σ` (a pure disjoint-wire circuit
    commutation, numerically validated for general `pkCore`), the whole DISTINCT-wire countdown
    `distCountdownG dim base w T pkCore w` equals the BARE offset semi-classical countdown
    `semiClassicalCountdownAt dim base w w` run on the coherently-prepped input
    `coherentPrepPk (pkCohG …) w ; embedU (coherentPrepHG base w)` — all `H;pkCohG` prefixes
    gathered to the front.  PROOF: `distCountdownG_prefix_extract_aux` at `n = w` (peel-and-defer
    induction, engine `SemiClassicalTwoRegIQFT.uComm_defers`) then `prefixesUpToG_channel_split`
    at `n = w`. -/
theorem distCountdownG_prefix_extract {dim : Nat} (base w T : Nat) (hbase : 1 ≤ base)
    (hfit : base + w + T ≤ dim) (pkCore : Nat → BaseUCom (1 + T))
    (hwt : ∀ i, UCom.WellTyped (1 + T) (pkCore i)) (σ : DensityMat dim) :
    BaseCom.c_eval (distCountdownG dim base w T pkCore w) σ
      = BaseCom.c_eval (semiClassicalCountdownAt dim base w w)
          (BaseCom.c_eval (coherentPrepPk (pkCohG (dim := dim) base w pkCore) w)
            (BaseCom.c_eval (Com.embedU (coherentPrepHG base w : BaseUCom dim)) σ)) := by
  rw [distCountdownG_prefix_extract_aux base w hbase hfit pkCore w (le_refl w) σ,
      prefixesUpToG_channel_split base w hbase hfit pkCore w (le_refl w) σ]

#verify_clean distCountdownG_prefix_extract

/-- **★★★ DELIVERABLE 2 — FOOTPRINT PRESERVATION (hypothesis-form)**: any wire `t'` OUTSIDE the
    record block (`t' ≠ base+n` for all stages `n < w`) whose projector commutes with every
    DISTINCT coherent-core stage matrix (`hcomm` — supplied by the caller, e.g. for spectator or
    work-external wires) keeps its `BitFixed t' b` through the WHOLE `distCountdownG` — measures
    included.  Induction on `n`: per stage, `distStageG_coherent` (the invariant supplies the
    `MeasFixed`-hi part) coherentizes the stage, `bitFixed_conj_mat` (with `hcomm`) survives the
    matrix conjugation, `bitFixed_measure_other` (with `htn`) survives the stage measure, and
    `recInvariantG_preserved` carries the invariant down for the IH. -/
theorem bitFixed_distCountdownG_outside {dim T : Nat} (base w : Nat) (hbase : 1 ≤ base)
    (hfit : base + w + T ≤ dim) (pkCore : Nat → BaseUCom (1 + T)) (t' : Nat) (b : Bool)
    (ht : t' < dim) (htn : ∀ n, n < w → t' ≠ base + n)
    (hcomm : ∀ n, n < w → ∀ b' : Bool,
      BaseUCom.proj t' dim b' * distCohStageMatG dim base w T pkCore n
        = distCohStageMatG dim base w T pkCore n * BaseUCom.proj t' dim b') :
    ∀ n, n ≤ w → ∀ (ρ : DensityMat dim), RecInvariantG dim base w n ρ → BitFixed t' b ρ →
      BitFixed t' b (BaseCom.c_eval (distCountdownG dim base w T pkCore n) ρ) := by
  intro n
  induction n with
  | zero =>
    intro _ ρ _ hbf
    show BitFixed t' b (BaseCom.c_eval (Com.cskip : BaseCom dim) ρ)
    rw [BaseCom.c_eval_skip]
    exact hbf
  | succ k ih =>
    intro hk ρ hInv hbf
    have hkw : k < w := by omega
    obtain ⟨h0, hlow, hhi⟩ := hInv
    have hmfhi : ∀ jc, k + 1 ≤ jc → jc < w → MeasFixed (base + jc) ρ :=
      fun jc h1 h2 => hhi jc h1 h2
    have hcoh := distStageG_coherent base w k hkw hfit pkCore ρ hmfhi
    have hbfM : BitFixed t' b
        (distCohStageMatG dim base w T pkCore k * ρ
          * (distCohStageMatG dim base w T pkCore k).conjTranspose) :=
      bitFixed_conj_mat t' b (distCohStageMatG dim base w T pkCore k) ρ hbf (hcomm k hkw b)
    have hbfStage : BitFixed t' b (BaseCom.c_eval (distStageG dim base w T pkCore k) ρ) := by
      rw [hcoh]
      exact bitFixed_measure_other t' (base + k) b ht (by omega) (htn k hkw) _ hbfM
    have hpres : RecInvariantG dim base w k
        (BaseCom.c_eval (distStageG dim base w T pkCore k) ρ) :=
      recInvariantG_preserved base w k hbase (by omega) hfit pkCore ρ ⟨h0, hlow, hhi⟩
    show BitFixed t' b
        (BaseCom.c_eval (distCountdownG dim base w T pkCore k)
          (BaseCom.c_eval (distStageG dim base w T pkCore k) ρ))
    exact ih (by omega) _ hpres hbfStage

#verify_clean bitFixed_distCountdownG_outside

end FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulBased
