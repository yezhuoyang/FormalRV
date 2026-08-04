/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation
  ══════════════════════════════════════════════════════════════════════════════
  ★★★★★★ **RESIDUE R1, CLOSED — the mirror IS conjugation by the bit reversal.**

  `ReadIsTwoRegQFT` §7 named one obligation and proved it exactly sufficient:

      MirrorIsBitReversalConjugation dim gb W :
        uc_eval (map_qubits (mirrorWire gb W) (countdown W W))
          = BR * uc_eval (map_qubits (gb+·) (countdown W W)) * BR
        where BR = uc_eval (map_qubits (gb+·) (bit_reversal_swaps W)).

  It is PROVED here at ARBITRARY `dim`, `gb`, `W`, under `0 < W` and the fit condition
  `gb + W ≤ dim` — and the two §7 consequences are re-exported UNCONDITIONALLY (no `hR1`):

    * `readStage_is_conjugated_countdown`      — measured check **C8a**: `BR · countdown · BR`.
    * `readStage_is_bitReversal_after_IQFT`    — measured check **C1**: `ladder = BR ∘ IQFT`.

  Both are instantiated at the two shipped Ekerå–Håstad groups (`gb = 400` and `gb = 404`, `W = 2`).

  ## The proof, and what it REUSES (nothing here re-derives a relabelling law)

  `bit_reversal_swaps W` is the SWAP cascade `loop 0`, `loop i = SWAP i (W-1-i) ⨟ loop (i+1)`.
  Conjugation by ONE swap is already a theorem: `SwapRelocation.swap_conj_map_qubits`
  (`S · U · S = uc_eval (map_qubits (swapFn a b) U)`, for `UCom.WellTyped dim U`).  The whole
  content added here is the ITERATION, which needs one non-obvious step:

    §2  `swap_fixes_deeper_loop` — `SWAP (gb+i) (gb+(W-1-i))` fixes the DEEPER cascade
        `loop (i+1)` (its wires all sit strictly inside the transposed pair), hence
    §2  `swap_comm_deeper_loop`  — the head swap COMMUTES with the tail cascade.  This is what
        lets `BR = tail · S = S · tail` be split for a nested conjugation; without it the
        induction step `BR · U · BR` does not factor.

  §3 then runs the induction, `revWireFrom gb W j` being the partial reversal of the window
  `[gb+j, gb+(W-1-j)]`, and §4 instantiates at `j = 0` on the repo's own `countdown W W`.

  Reused, NOT rebuilt (searched by name and by shape first):
    `SwapRelocation.swapFn` / `swap_involution` / `swap_conj_map_qubits`;
    `RecycledFaithfulIQFTBridge.countdown_wellTyped` / `wellTyped_map_qubits_of_bound` /
    `map_qubits_comp_funext`; `SemiClassicalTwoRegIQFT.map_qubits_comp_local`;
    `IQFTRecursiveArbitrary.bit_reversal_swaps_loop_well_typed`;
    `CountdownDecomposition.bit_reversal_loop_step` / `bit_reversal_loop_base`;
    `ReadIsTwoRegQFT.readStageU_is_mirrored_countdown` and its two §7 consequences.

  Only §0 is new — `map_qubits_id_eq`, `map_qubits_congr_on_wires` (five-line inductions; the repo
  has neither: a search for `map_qubits_congr` / `map_qubits_ext` / `map_qubits_id` / by the shape
  "`… = map_qubits g c`" returns nothing, and `map_qubits_comp_funext` needs its maps to agree at
  EVERY `Nat`, which the non-injective mirror does not) and `uc_eval_map_qubits_skip` (a two-line
  wrapper of `rotation_I` + `pad_u_id`).

  ## ANTI-VACUITY (§6) — the hypotheses are load-bearing and the conclusion is not trivial

  * `revWire_ne_id_of_two_le` — for `2 ≤ W` the conjugating relabelling MOVES a wire, so the
    statement is not "conjugation by the identity".
  * `mirror_conjugation_at_zero_width` — at `W = 0` R1 holds for FREE (both sides are the same
    single `pad_u` of the identity), and `ReadIsTwoRegQFT.readStageU_at_zero_width_has_no_named_gate`
    shows the stage it would be about carries no gate.  So `0 < W` is what buys content.
  * `mirror_conjugation_is_zero_when_it_does_not_fit` — at `dim = 1, gb = 1, W = 1` BOTH the
    mirrored countdown and `BR` are the ZERO matrix, so R1 without `gb + W ≤ dim` degenerates to
    `0 = 0 * X * 0`.  ⚠ This is a DEGENERACY exhibit, not a refutation: R1 is not claimed false
    when the fit fails, it is claimed empty.

  Kernel-clean: no `sorry` / `admit` / `decide` / `native_decide` / new axiom;
  `#verify_clean` every deliverable.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT
import FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation

open FormalRV.Framework
open FormalRV.Framework.BaseUCom (SWAP)
open FormalRV.SQIRPort (map_qubits IQFT bit_reversal_swaps real_QFTinv_layer
  bit_reversal_loop_step bit_reversal_loop_base bit_reversal_swaps_loop_well_typed
  countdown_zero countdown_succ)
open FormalRV.QFT.RecycledQFT.Support.SwapRelocation (swapFn swap_involution swap_conj_map_qubits)
open FormalRV.QFT.RecycledQFT.Crux.RecycledFaithfulIQFTBridge
  (countdown_wellTyped wellTyped_map_qubits_of_bound map_qubits_comp_funext)
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT (map_qubits_comp_local)
open FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.ReadIsTwoRegQFT
  (mirrorWire MirrorIsBitReversalConjugation readStageU UHas
   readStage_is_conjugated_countdown_of_R1 readStage_is_bitReversal_after_IQFT_of_R1
   readStage_identity_is_vacuous_when_it_does_not_fit
   readStageU_contains_H readStageU_contains_CNOT)
open scoped Matrix

set_option autoImplicit false

/-! ## §0. Two `map_qubits` structural facts the repo does not have

Searched for under `map_qubits_congr`, `map_qubits_ext`, `map_qubits_id`, `map_qubits_self` and by
shape (`… = map_qubits g c`): absent.  `map_qubits_comp_local` / `map_qubits_comp_funext` cover
COMPOSITION, but `map_qubits_comp_funext` needs its two maps to agree at EVERY `Nat`, and the
mirror `q ↦ gb + (W-1-q)` is not injective off the window — so a wire-restricted congruence is
genuinely required. -/

/-- `map_qubits` by the identity is the identity (same dimension). -/
theorem map_qubits_id_eq {Uty : Nat → Type} {d : Nat} (c : FormalRV.Framework.UCom Uty d) :
    (map_qubits (fun q => q) c : FormalRV.Framework.UCom Uty d) = c := by
  induction c with
  | seq c₁ c₂ ih₁ ih₂ =>
      show (UCom.seq (map_qubits (fun q => q) c₁) (map_qubits (fun q => q) c₂)
            : FormalRV.Framework.UCom Uty d) = UCom.seq c₁ c₂
      rw [ih₁, ih₂]
  | app1 u n => rfl
  | app2 u m n => rfl
  | app3 u m n p => rfl

/-- **Wire-restricted congruence.**  Two relabellings that agree on `[0, d)` give the same image of
a `WellTyped d` circuit.  (The `WellTyped` hypothesis is exactly what confines the wires.) -/
theorem map_qubits_congr_on_wires {Uty : Nat → Type} {d d' : Nat} (f g : Nat → Nat)
    (c : FormalRV.Framework.UCom Uty d) (hwt : UCom.WellTyped d c)
    (hfg : ∀ q, q < d → f q = g q) :
    (map_qubits f c : FormalRV.Framework.UCom Uty d') = map_qubits g c := by
  induction hwt with
  | seq h₁ h₂ ih₁ ih₂ =>
      rename_i c₁ c₂
      show (UCom.seq (map_qubits f c₁) (map_qubits f c₂) : FormalRV.Framework.UCom Uty d')
        = UCom.seq (map_qubits g c₁) (map_qubits g c₂)
      rw [ih₁, ih₂]
  | app1 hn =>
      rename_i u n
      show (UCom.app1 u (f n) : FormalRV.Framework.UCom Uty d') = UCom.app1 u (g n)
      rw [hfg n hn]
  | app2 hm hn hmn =>
      rename_i u m n
      show (UCom.app2 u (f m) (f n) : FormalRV.Framework.UCom Uty d') = UCom.app2 u (g m) (g n)
      rw [hfg m hm, hfg n hn]
  | app3 hm hn hp hmn hnp hmp =>
      rename_i u m n p
      show (UCom.app3 u (f m) (f n) (f p) : FormalRV.Framework.UCom Uty d')
        = UCom.app3 u (g m) (g n) (g p)
      rw [hfg m hm, hfg n hn, hfg p hp]

/-- A relocated `SKIP` is the identity matrix as soon as its (single) wire is in range. -/
theorem uc_eval_map_qubits_skip {W dim : Nat} (f : Nat → Nat) (h : f 0 < dim) :
    (uc_eval (map_qubits f (BaseUCom.SKIP : BaseUCom W) : BaseUCom dim) : Square dim) = 1 := by
  show (pad_u dim (f 0) (rotation 0 0 0) : Square dim) = 1
  rw [rotation_I, pad_u_id h]

/-! ## §1. THE WIRE MAP — the partial reversal of the window `[gb, gb+W)` -/

/-- **The reversal of the window `[gb+j, gb+(W-1-j)]`**, identity elsewhere.  `j` is the depth
already consumed by the SWAP cascade: `j = 0` is the full window reversal, and once the cascade
terminates (`¬ j+j+1 < W`) this collapses to the identity (`revWireFrom_eq_id_of_done`). -/
def revWireFrom (gb W j : Nat) : Nat → Nat := fun q =>
  if gb + j ≤ q then (if q ≤ gb + (W - 1 - j) then gb + (W - 1 - (q - gb)) else q) else q

/-- **The full window reversal** — the relabelling that conjugation by `bit_reversal_swaps W`,
relocated to base `gb`, performs. -/
def revWire (gb W : Nat) : Nat → Nat := revWireFrom gb W 0

/-- Where the cascade stops, the partial reversal is already the identity. -/
theorem revWireFrom_eq_id_of_done (gb W j : Nat) (hdone : ¬ j + j + 1 < W) :
    revWireFrom gb W j = (fun q => q) := by
  funext q
  unfold revWireFrom
  split_ifs <;> omega

/-- **The peel.**  One cascade step of the partial reversal is the head transposition composed with
the next partial reversal — i.e. `revWireFrom` really is the cascade's permutation. -/
theorem revWireFrom_step (gb W j : Nat) (hj : j + j + 1 < W) (q : Nat) :
    swapFn (gb + j) (gb + (W - 1 - j)) (revWireFrom gb W (j + 1) q) = revWireFrom gb W j q := by
  unfold revWireFrom swapFn
  split_ifs <;> omega

/-- The partial reversal keeps wires in range (this is where the FIT condition enters). -/
theorem revWireFrom_lt {dim : Nat} (gb W j : Nat) (hW : 0 < W) (hfit : gb + W ≤ dim)
    (q : Nat) (hq : q < dim) : revWireFrom gb W j q < dim := by
  unfold revWireFrom
  split_ifs <;> omega

/-- The partial reversal is an involution, hence injective. -/
theorem revWireFrom_involutive (gb W j : Nat) (q : Nat) :
    revWireFrom gb W j (revWireFrom gb W j q) = q := by
  unfold revWireFrom
  split_ifs <;> omega

/-- On the window, the FULL reversal composed with the relocation `q ↦ gb + q` IS `mirrorWire`. -/
theorem revWire_apply_shift (gb W q : Nat) (hq : q < W) :
    revWire gb W (gb + q) = mirrorWire gb W q := by
  show revWireFrom gb W 0 (gb + q) = gb + (W - 1 - q)
  unfold revWireFrom
  split_ifs <;> omega

/-! ## §2. THE CASCADE — the head swap commutes with the tail

`swap_conj_map_qubits` conjugates by ONE swap.  To iterate it over `bit_reversal_swaps` the head
`SWAP (gb+j) (gb+(W-1-j))` must be movable through the tail `loop (j+1)`, whose wires all lie
STRICTLY between the transposed pair.  That is §2. -/

/-- The cascade `bit_reversal_swaps.loop W j`, relocated to the window based at `gb`. -/
noncomputable def brFrom (dim gb W j : Nat) : BaseUCom dim :=
  map_qubits (fun q => gb + q)
    (FormalRV.SQIRPort.bit_reversal_swaps.loop W j : BaseUCom W)

/-- `brFrom … 0` is the relocated `bit_reversal_swaps W` (definitionally). -/
theorem brFrom_zero (dim gb W : Nat) :
    brFrom dim gb W 0
      = map_qubits (fun q => gb + q) (bit_reversal_swaps W : BaseUCom W) := rfl

/-- The relocated cascade is `WellTyped` at `dim` (fit condition). -/
theorem brFrom_wellTyped (dim gb W j : Nat) (hW : 0 < W) (hfit : gb + W ≤ dim) :
    UCom.WellTyped dim (brFrom dim gb W j) :=
  wellTyped_map_qubits_of_bound (fun q => gb + q) _
    (bit_reversal_swaps_loop_well_typed W hW (W - 2 * j) j rfl)
    (fun n hn => by show gb + n < dim; omega)
    (fun a b _ _ h => by have h' : gb + a = gb + b := h; omega)

/-- One cascade step, at the matrix level: the tail LEFT-multiplies the head swap. -/
theorem uc_eval_brFrom_step (dim gb W j : Nat) (hj : j + j + 1 < W) :
    (uc_eval (brFrom dim gb W j) : Square dim)
      = uc_eval (brFrom dim gb W (j + 1))
        * uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim) := by
  show (uc_eval (map_qubits (fun q => gb + q)
      (FormalRV.SQIRPort.bit_reversal_swaps.loop W j : BaseUCom W) : BaseUCom dim)
        : Square dim) = _
  rw [bit_reversal_loop_step W j hj]
  rfl

/-- **★ THE HEAD SWAP FIXES THE DEEPER CASCADE.**  Every wire of `loop W j` for `j > i` is one of
`gb+j`, `gb+(W-1-j)` with `i < j < W-1-j < W-1-i`, so the transposition `(gb+i) ↔ (gb+(W-1-i))`
leaves them all alone; the terminal `SKIP` is a relocated identity, so its wire may move without
changing the matrix. -/
theorem swap_fixes_deeper_loop (dim gb W i : Nat) (hW : 0 < W) (hfit : gb + W ≤ dim)
    (hi : i + i + 1 < W) :
    ∀ (m j : Nat), W - j ≤ m → i < j →
      (uc_eval (map_qubits (fun q => swapFn (gb + i) (gb + (W - 1 - i)) (gb + q))
          (FormalRV.SQIRPort.bit_reversal_swaps.loop W j : BaseUCom W) : BaseUCom dim)
        : Square dim)
        = uc_eval (map_qubits (fun q => gb + q)
          (FormalRV.SQIRPort.bit_reversal_swaps.loop W j : BaseUCom W) : BaseUCom dim) := by
  have hbase : ∀ j : Nat, ¬ j + j + 1 < W →
      (uc_eval (map_qubits (fun q => swapFn (gb + i) (gb + (W - 1 - i)) (gb + q))
          (FormalRV.SQIRPort.bit_reversal_swaps.loop W j : BaseUCom W) : BaseUCom dim)
        : Square dim)
        = uc_eval (map_qubits (fun q => gb + q)
          (FormalRV.SQIRPort.bit_reversal_swaps.loop W j : BaseUCom W) : BaseUCom dim) := by
    intro j hdone
    rw [bit_reversal_loop_base W j hdone,
      uc_eval_map_qubits_skip (W := W) (dim := dim)
        (fun q => swapFn (gb + i) (gb + (W - 1 - i)) (gb + q))
        (by show swapFn (gb + i) (gb + (W - 1 - i)) (gb + 0) < dim
            unfold swapFn; split_ifs <;> omega),
      uc_eval_map_qubits_skip (W := W) (dim := dim) (fun q => gb + q)
        (by show gb + 0 < dim; omega)]
  intro m
  induction m with
  | zero => intro j hm hij; exact hbase j (by omega)
  | succ m ih =>
      intro j hm hij
      by_cases hj : j + j + 1 < W
      · have hfj : swapFn (gb + i) (gb + (W - 1 - i)) (gb + j) = gb + j := by
          unfold swapFn; split_ifs <;> omega
        have hfj' : swapFn (gb + i) (gb + (W - 1 - i)) (gb + (W - 1 - j)) = gb + (W - 1 - j) := by
          unfold swapFn; split_ifs <;> omega
        rw [bit_reversal_loop_step W j hj]
        show (uc_eval (map_qubits (fun q => swapFn (gb + i) (gb + (W - 1 - i)) (gb + q))
              (FormalRV.SQIRPort.bit_reversal_swaps.loop W (j + 1) : BaseUCom W) : BaseUCom dim)
            * uc_eval (SWAP (swapFn (gb + i) (gb + (W - 1 - i)) (gb + j))
                (swapFn (gb + i) (gb + (W - 1 - i)) (gb + (W - 1 - j))) : BaseUCom dim)
              : Square dim)
          = uc_eval (map_qubits (fun q => gb + q)
              (FormalRV.SQIRPort.bit_reversal_swaps.loop W (j + 1) : BaseUCom W) : BaseUCom dim)
            * uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim)
        rw [hfj, hfj', ih (j + 1) (by omega) (by omega)]
      · exact hbase j hj

/-- **★ …hence the head swap COMMUTES with the tail cascade.**  `S · T · S = T` (previous lemma
through `swap_conj_map_qubits`) plus `S · S = 1` gives `S · T = T · S`.  This is the step that
makes `BR · U · BR` factor as `S · (T · U · T) · S`. -/
theorem swap_comm_deeper_loop (dim gb W j : Nat) (hW : 0 < W) (hfit : gb + W ≤ dim)
    (hj : j + j + 1 < W) :
    (uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim) : Square dim)
        * uc_eval (brFrom dim gb W (j + 1))
      = uc_eval (brFrom dim gb W (j + 1))
        * uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim) := by
  have hSS : (uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim) : Square dim)
      * uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim) = 1 :=
    swap_involution (gb + j) (gb + (W - 1 - j)) (by omega) (by omega) (by omega)
  have hfix : (uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim) : Square dim)
      * uc_eval (brFrom dim gb W (j + 1))
      * uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim)
      = uc_eval (brFrom dim gb W (j + 1)) := by
    rw [swap_conj_map_qubits (gb + j) (gb + (W - 1 - j)) (brFrom dim gb W (j + 1))
        (brFrom_wellTyped dim gb W (j + 1) hW hfit) (by omega) (by omega) (by omega)]
    show (uc_eval (map_qubits (swapFn (gb + j) (gb + (W - 1 - j)))
        (map_qubits (fun q => gb + q)
          (FormalRV.SQIRPort.bit_reversal_swaps.loop W (j + 1) : BaseUCom W) : BaseUCom dim)
        : BaseUCom dim) : Square dim) = _
    rw [map_qubits_comp_local (swapFn (gb + j) (gb + (W - 1 - j))) (fun q => gb + q)
      (FormalRV.SQIRPort.bit_reversal_swaps.loop W (j + 1) : BaseUCom W)]
    exact swap_fixes_deeper_loop dim gb W j hW hfit hj (W - (j + 1)) (j + 1) (by omega) (by omega)
  calc (uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim) : Square dim)
        * uc_eval (brFrom dim gb W (j + 1))
      = (uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim)
          * uc_eval (brFrom dim gb W (j + 1)))
        * ((uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim))
          * uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim)) := by
        rw [hSS, Matrix.mul_one]
    _ = (uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim)
          * uc_eval (brFrom dim gb W (j + 1))
          * uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim))
        * uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim) := by
        simp only [Matrix.mul_assoc]
    _ = uc_eval (brFrom dim gb W (j + 1))
        * uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim) := by rw [hfix]

/-! ## §3. THE ITERATED CONJUGATION -/

/-- **★★★ CONJUGATION BY THE (PARTIAL) CASCADE IS RELABELLING BY THE (PARTIAL) REVERSAL.**

Induction on the cascade depth.  Base: the cascade has terminated, so it is a relocated `SKIP`
(the identity matrix, by the fit condition) and the partial reversal is the identity map.  Step:
`brFrom j = brFrom (j+1) · S = S · brFrom (j+1)` (§2), so the conjugation nests, the inner one is
the IH, and the outer one is `swap_conj_map_qubits`; the two wire maps compose by
`revWireFrom_step`. -/
theorem brFrom_conj (dim gb W : Nat) (hW : 0 < W) (hfit : gb + W ≤ dim) :
    ∀ (m j : Nat), W - j ≤ m → ∀ U : BaseUCom dim, UCom.WellTyped dim U →
      (uc_eval (brFrom dim gb W j) : Square dim) * uc_eval U * uc_eval (brFrom dim gb W j)
        = uc_eval (map_qubits (revWireFrom gb W j) U) := by
  have hbase : ∀ j : Nat, ¬ j + j + 1 < W → ∀ U : BaseUCom dim,
      (uc_eval (brFrom dim gb W j) : Square dim) * uc_eval U * uc_eval (brFrom dim gb W j)
        = uc_eval (map_qubits (revWireFrom gb W j) U) := by
    intro j hdone U
    have hskip : (uc_eval (brFrom dim gb W j) : Square dim) = 1 := by
      show (uc_eval (map_qubits (fun q => gb + q)
        (FormalRV.SQIRPort.bit_reversal_swaps.loop W j : BaseUCom W) : BaseUCom dim)
          : Square dim) = 1
      rw [bit_reversal_loop_base W j hdone]
      exact uc_eval_map_qubits_skip (W := W) (dim := dim) (fun q => gb + q)
        (by show gb + 0 < dim; omega)
    rw [hskip, Matrix.one_mul, Matrix.mul_one, revWireFrom_eq_id_of_done gb W j hdone,
      map_qubits_id_eq U]
  intro m
  induction m with
  | zero => intro j hm U _; exact hbase j (by omega) U
  | succ m ih =>
      intro j hm U hU
      by_cases hj : j + j + 1 < W
      · have hwtU' : UCom.WellTyped dim
            (map_qubits (revWireFrom gb W (j + 1)) U : BaseUCom dim) :=
          wellTyped_map_qubits_of_bound (revWireFrom gb W (j + 1)) U hU
            (fun n hn => revWireFrom_lt gb W (j + 1) hW hfit n hn)
            (fun a b _ _ h => by
              have := revWireFrom_involutive gb W (j + 1) a
              rw [h, revWireFrom_involutive gb W (j + 1) b] at this
              exact this.symm)
        calc (uc_eval (brFrom dim gb W j) : Square dim)
              * uc_eval U * uc_eval (brFrom dim gb W j)
            = (uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim)
                * uc_eval (brFrom dim gb W (j + 1))) * uc_eval U
              * (uc_eval (brFrom dim gb W (j + 1))
                * uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim)) := by
              rw [uc_eval_brFrom_step dim gb W j hj, swap_comm_deeper_loop dim gb W j hW hfit hj]
          _ = uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim)
              * (uc_eval (brFrom dim gb W (j + 1)) * uc_eval U
                * uc_eval (brFrom dim gb W (j + 1)))
              * uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim) := by
              simp only [Matrix.mul_assoc]
          _ = uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim)
              * uc_eval (map_qubits (revWireFrom gb W (j + 1)) U : BaseUCom dim)
              * uc_eval (SWAP (gb + j) (gb + (W - 1 - j)) : BaseUCom dim) := by
              rw [ih (j + 1) (by omega) U hU]
          _ = uc_eval (map_qubits (swapFn (gb + j) (gb + (W - 1 - j)))
                (map_qubits (revWireFrom gb W (j + 1)) U : BaseUCom dim) : BaseUCom dim) :=
              swap_conj_map_qubits (gb + j) (gb + (W - 1 - j)) _ hwtU'
                (by omega) (by omega) (by omega)
          _ = uc_eval (map_qubits (revWireFrom gb W j) U) := by
              rw [map_qubits_comp_funext (swapFn (gb + j) (gb + (W - 1 - j)))
                (revWireFrom gb W (j + 1)) (revWireFrom gb W j)
                (fun q => revWireFrom_step gb W j hj q) U]
      · exact hbase j hj U

/-- **★★★★ CONJUGATION BY THE RELOCATED BIT REVERSAL, at any `WellTyped` circuit.** -/
theorem br_conj (dim gb W : Nat) (hW : 0 < W) (hfit : gb + W ≤ dim)
    (U : BaseUCom dim) (hU : UCom.WellTyped dim U) :
    (uc_eval (map_qubits (fun q => gb + q) (bit_reversal_swaps W : BaseUCom W) : BaseUCom dim)
        : Square dim)
      * uc_eval U
      * uc_eval (map_qubits (fun q => gb + q) (bit_reversal_swaps W : BaseUCom W) : BaseUCom dim)
    = uc_eval (map_qubits (revWire gb W) U) := by
  have h := brFrom_conj dim gb W hW hfit W 0 (by omega) U hU
  rw [brFrom_zero dim gb W] at h
  exact h

/-! ## §4. ★★★★★★ RESIDUE R1, PROVED -/

/-- **★★★★★★ R1 — `MirrorIsBitReversalConjugation`, PROVED at arbitrary `dim`, `gb`, `W`.**

The mirror `q ↦ gb + (W-1-q)` applied to the repo's own inverse-QFT countdown is conjugation of the
relocated countdown by the relocated bit-reversal cascade.  This is `ReadIsTwoRegQFT` §7's one open
obligation; with it, §7's two theorems become unconditional (§5).

Hypotheses: `0 < W` (a width-`0` window makes the statement free — `mirror_conjugation_at_zero_width`)
and `gb + W ≤ dim` (an undersized frame makes BOTH sides the zero matrix —
`mirror_conjugation_is_zero_when_it_does_not_fit`). -/
theorem mirror_is_bitReversal_conjugation (dim gb W : Nat) (hW : 0 < W) (hfit : gb + W ≤ dim) :
    MirrorIsBitReversalConjugation dim gb W := by
  have hwtC : UCom.WellTyped W (real_QFTinv_layer.countdown W W : BaseUCom W) :=
    countdown_wellTyped W hW
  have hwtV : UCom.WellTyped dim (map_qubits (fun q => gb + q)
      (real_QFTinv_layer.countdown W W : BaseUCom W) : BaseUCom dim) :=
    wellTyped_map_qubits_of_bound (fun q => gb + q) _ hwtC
      (fun n hn => by show gb + n < dim; omega)
      (fun a b _ _ h => by have h' : gb + a = gb + b := h; omega)
  have hmain := br_conj dim gb W hW hfit _ hwtV
  have hrw : (map_qubits (revWire gb W) (map_qubits (fun q => gb + q)
        (real_QFTinv_layer.countdown W W : BaseUCom W) : BaseUCom dim) : BaseUCom dim)
      = map_qubits (mirrorWire gb W) (real_QFTinv_layer.countdown W W : BaseUCom W) := by
    rw [map_qubits_comp_local (revWire gb W) (fun q => gb + q)
      (real_QFTinv_layer.countdown W W : BaseUCom W)]
    exact map_qubits_congr_on_wires _ _ _ hwtC (fun q hq => revWire_apply_shift gb W q hq)
  show (uc_eval (map_qubits (mirrorWire gb W)
      (real_QFTinv_layer.countdown W W : BaseUCom W) : BaseUCom dim) : Square dim) = _
  rw [← hrw, ← hmain]

/-! ## §5. THE TWO §7 CONSEQUENCES, NOW UNCONDITIONAL -/

/-- **★★★★★★ MEASURED CHECK C8a, AS A THEOREM.**  The shipped ideal-read stage's unitary is
`BR · countdown · BR` — the two-sided form the numerics report, on the program's own lowering.
(`ReadIsTwoRegQFT.readStage_is_conjugated_countdown_of_R1`, discharged.) -/
theorem readStage_is_conjugated_countdown {dim : Nat} (gb W : Nat) (hW : 0 < W)
    (hfit : gb + W ≤ dim) :
    (uc_eval (readStageU dim gb W) : Square dim)
      = uc_eval (map_qubits (fun q => gb + q) (bit_reversal_swaps W) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => gb + q)
            (real_QFTinv_layer.countdown W W : BaseUCom W) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => gb + q) (bit_reversal_swaps W) : BaseUCom dim) :=
  readStage_is_conjugated_countdown_of_R1 gb W hW hfit
    (mirror_is_bitReversal_conjugation dim gb W hW hfit)

/-- **★★★★★★ MEASURED CHECK C1, AS A THEOREM.**  The shipped ladder IS the relocated
`SQIRPort.IQFT W` pre-composed with the relocated bit reversal.
(`ReadIsTwoRegQFT.readStage_is_bitReversal_after_IQFT_of_R1`, discharged.) -/
theorem readStage_is_bitReversal_after_IQFT {dim : Nat} (gb W : Nat) (hW : 0 < W)
    (hfit : gb + W ≤ dim) :
    (uc_eval (readStageU dim gb W) : Square dim)
      = uc_eval (map_qubits (fun q => gb + q) (bit_reversal_swaps W) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => gb + q) (IQFT W : BaseUCom W) : BaseUCom dim) :=
  readStage_is_bitReversal_after_IQFT_of_R1 gb W hW hfit
    (mirror_is_bitReversal_conjugation dim gb W hW hfit)

/-! ### §5a. AT THE SHIPPED EKERÅ–HÅSTAD GROUPS (`wExp = 2`; block A at `400`, block B at `404`) -/

/-- C8a at shipped group `0` (block A, wires `400, 401`). -/
theorem readStage_is_conjugated_countdown_at_shipped_group0 (dim : Nat) (hdim : 402 ≤ dim) :
    (uc_eval (readStageU dim 400 2) : Square dim)
      = uc_eval (map_qubits (fun q => 400 + q) (bit_reversal_swaps 2) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => 400 + q)
            (real_QFTinv_layer.countdown 2 2 : BaseUCom 2) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => 400 + q) (bit_reversal_swaps 2) : BaseUCom dim) :=
  readStage_is_conjugated_countdown 400 2 (by omega) (by omega)

/-- C8a at shipped group `2` (block B, wires `404, 405`). -/
theorem readStage_is_conjugated_countdown_at_shipped_group2 (dim : Nat) (hdim : 406 ≤ dim) :
    (uc_eval (readStageU dim 404 2) : Square dim)
      = uc_eval (map_qubits (fun q => 404 + q) (bit_reversal_swaps 2) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => 404 + q)
            (real_QFTinv_layer.countdown 2 2 : BaseUCom 2) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => 404 + q) (bit_reversal_swaps 2) : BaseUCom dim) :=
  readStage_is_conjugated_countdown 404 2 (by omega) (by omega)

/-- C1 at shipped group `0`. -/
theorem readStage_is_bitReversal_after_IQFT_at_shipped_group0 (dim : Nat) (hdim : 402 ≤ dim) :
    (uc_eval (readStageU dim 400 2) : Square dim)
      = uc_eval (map_qubits (fun q => 400 + q) (bit_reversal_swaps 2) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => 400 + q) (IQFT 2 : BaseUCom 2) : BaseUCom dim) :=
  readStage_is_bitReversal_after_IQFT 400 2 (by omega) (by omega)

/-- C1 at shipped group `2`. -/
theorem readStage_is_bitReversal_after_IQFT_at_shipped_group2 (dim : Nat) (hdim : 406 ≤ dim) :
    (uc_eval (readStageU dim 404 2) : Square dim)
      = uc_eval (map_qubits (fun q => 404 + q) (bit_reversal_swaps 2) : BaseUCom dim)
        * uc_eval (map_qubits (fun q => 404 + q) (IQFT 2 : BaseUCom 2) : BaseUCom dim) :=
  readStage_is_bitReversal_after_IQFT 404 2 (by omega) (by omega)

/-! ## §6. ⚠ ANTI-VACUITY — the hypotheses are load-bearing -/

/-- **The conjugation is not by the identity.**  As soon as the window holds two wires the
relabelling MOVES the base wire, so `revWire` is a genuine permutation, not `id`. -/
theorem revWire_ne_id_of_two_le (gb W : Nat) (hW : 2 ≤ W) : revWire gb W ≠ (fun q => q) := by
  intro h
  have : revWire gb W gb = gb := by rw [h]
  have h2 : revWire gb W gb = gb + (W - 1 - 0) := by
    show revWireFrom gb W 0 gb = _
    unfold revWireFrom
    split_ifs <;> omega
  omega

/-- ⚠ **CONTROL — `W = 0` makes R1 FREE.**  At width `0` both `countdown 0 0` and
`bit_reversal_swaps 0` are the relocated `SKIP`, so R1 holds for EVERY `dim`, `gb`, with no fit
condition at all: it is `P = P * P * P` at a `pad_u` of the identity (which is `1` in range and `0`
out of range).  So `0 < W` is what buys the theorem its content — and
`ReadIsTwoRegQFT.readStageU_at_zero_width_has_no_named_gate` shows the stage it would be about
carries neither named gate. -/
theorem mirror_conjugation_at_zero_width (dim gb : Nat) :
    MirrorIsBitReversalConjugation dim gb 0 := by
  show (uc_eval (map_qubits (mirrorWire gb 0)
      (real_QFTinv_layer.countdown 0 0 : BaseUCom 0) : BaseUCom dim) : Square dim) = _
  have hL : (uc_eval (map_qubits (mirrorWire gb 0)
      (real_QFTinv_layer.countdown 0 0 : BaseUCom 0) : BaseUCom dim) : Square dim)
      = pad_u dim gb (rotation 0 0 0) := by
    rw [countdown_zero 0]
    rfl
  have hR : (uc_eval (map_qubits (fun q => gb + q)
      (bit_reversal_swaps 0 : BaseUCom 0) : BaseUCom dim) : Square dim)
      = pad_u dim gb (rotation 0 0 0) := by
    show (uc_eval (map_qubits (fun q => gb + q)
      (FormalRV.SQIRPort.bit_reversal_swaps.loop 0 0 : BaseUCom 0) : BaseUCom dim)
        : Square dim) = _
    rw [bit_reversal_loop_base 0 0 (by omega)]
    rfl
  have hM : (uc_eval (map_qubits (fun q => gb + q)
      (real_QFTinv_layer.countdown 0 0 : BaseUCom 0) : BaseUCom dim) : Square dim)
      = pad_u dim gb (rotation 0 0 0) := by
    rw [countdown_zero 0]
    rfl
  rw [hL, hR, hM]
  rcases Nat.lt_or_ge gb dim with hgb | hgb
  · rw [rotation_I, pad_u_id hgb, Matrix.one_mul, Matrix.one_mul]
  · rw [pad_u_ill_typed _ hgb, Matrix.zero_mul, Matrix.zero_mul]

/-- ⚠ **CONTROL — the FIT condition `gb + W ≤ dim` is load-bearing.**  At `dim = 1`, `gb = 1`,
`W = 1` (so `gb + W = 2 > 1`) BOTH the mirrored countdown and the conjugating `BR` are the ZERO
matrix, so the R1 equation degenerates to `0 = 0 * X * 0`: true, and empty.

⚠ Stated honestly: this DEGENERATES R1 off the fit condition, it does not REFUTE it.  The first
conjunct is `ReadIsTwoRegQFT.readStage_identity_is_vacuous_when_it_does_not_fit`'s second half,
reused rather than re-proved. -/
theorem mirror_conjugation_is_zero_when_it_does_not_fit :
    (uc_eval (map_qubits (mirrorWire 1 1)
        (real_QFTinv_layer.countdown 1 1 : BaseUCom 1) : BaseUCom 1) : Square 1) = 0
    ∧ (uc_eval (map_qubits (fun q => 1 + q)
        (bit_reversal_swaps 1 : BaseUCom 1) : BaseUCom 1) : Square 1) = 0 := by
  refine ⟨readStage_identity_is_vacuous_when_it_does_not_fit.2, ?_⟩
  show (uc_eval (map_qubits (fun q => 1 + q)
    (FormalRV.SQIRPort.bit_reversal_swaps.loop 1 0 : BaseUCom 1) : BaseUCom 1) : Square 1) = 0
  rw [bit_reversal_loop_base 1 0 (by omega)]
  show (pad_u 1 (1 + 0) (rotation 0 0 0) : Square 1) = 0
  exact pad_u_ill_typed _ (by omega)

/-- ⚠ **…and the CONTRAST that makes the fit condition load-bearing.**  WITH `gb + W ≤ dim` BOTH
sides of R1 are UNITARY (`Aᴴ · A = 1`), hence nonzero, so the equation relates genuine circuit
matrices.  WITHOUT it (previous theorem) they are the ZERO matrix, where `Aᴴ · A = 0 ≠ 1`.  That
is precisely the difference between a theorem and `0 = 0`. -/
theorem mirror_conjugation_sides_are_unitary (dim gb W : Nat) (hW : 0 < W) (hfit : gb + W ≤ dim) :
    (uc_eval (map_qubits (mirrorWire gb W)
        (real_QFTinv_layer.countdown W W : BaseUCom W) : BaseUCom dim) : Square dim).conjTranspose
        * uc_eval (map_qubits (mirrorWire gb W)
          (real_QFTinv_layer.countdown W W : BaseUCom W) : BaseUCom dim) = 1
    ∧ (uc_eval (map_qubits (fun q => gb + q)
        (bit_reversal_swaps W : BaseUCom W) : BaseUCom dim) : Square dim).conjTranspose
        * uc_eval (map_qubits (fun q => gb + q)
          (bit_reversal_swaps W : BaseUCom W) : BaseUCom dim) = 1 :=
  ⟨uc_eval_unitary_of_wellTyped _
      (wellTyped_map_qubits_of_bound (mirrorWire gb W) _ (countdown_wellTyped W hW)
        (fun n hn => by show gb + (W - 1 - n) < dim; omega)
        (fun a b ha hb h => by
          have h' : gb + (W - 1 - a) = gb + (W - 1 - b) := h
          omega)),
    uc_eval_unitary_of_wellTyped _ (brFrom_wellTyped dim gb W 0 hW hfit)⟩

/-! ## §7. THE LEDGER -/

/-- **★ WHAT R1 BUYS, IN ONE STATEMENT, ON THE SHIPPED STAGE.**  At shipped group `0` the ideal
read's unitary is simultaneously `BR · countdown · BR` (C8a) and `BR ∘ IQFT` (C1); the relabelling
being conjugated by is not the identity; and the stage carries two named gates a degenerate loop
could not supply (`ReadIsTwoRegQFT`'s own non-degeneracy witnesses, reused). -/
theorem mirrorConjugation_ledger (dim : Nat) (hdim : 402 ≤ dim) :
    (uc_eval (readStageU dim 400 2) : Square dim)
        = uc_eval (map_qubits (fun q => 400 + q) (bit_reversal_swaps 2) : BaseUCom dim)
          * uc_eval (map_qubits (fun q => 400 + q)
              (real_QFTinv_layer.countdown 2 2 : BaseUCom 2) : BaseUCom dim)
          * uc_eval (map_qubits (fun q => 400 + q) (bit_reversal_swaps 2) : BaseUCom dim)
    ∧ (uc_eval (readStageU dim 400 2) : Square dim)
        = uc_eval (map_qubits (fun q => 400 + q) (bit_reversal_swaps 2) : BaseUCom dim)
          * uc_eval (map_qubits (fun q => 400 + q) (IQFT 2 : BaseUCom 2) : BaseUCom dim)
    ∧ revWire 400 2 ≠ (fun q => q)
    ∧ UHas (BaseUCom.H 401 : BaseUCom dim) (readStageU dim 400 2)
    ∧ UHas (BaseUCom.CNOT 400 401 : BaseUCom dim) (readStageU dim 400 2) :=
  ⟨readStage_is_conjugated_countdown_at_shipped_group0 dim hdim,
    readStage_is_bitReversal_after_IQFT_at_shipped_group0 dim hdim,
    revWire_ne_id_of_two_le 400 2 (by omega),
    readStageU_contains_H 400 2 1 (by omega),
    readStageU_contains_CNOT 400 2 0 1 (by omega) (by omega)⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.map_qubits_id_eq
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.map_qubits_congr_on_wires
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.uc_eval_map_qubits_skip
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.revWireFrom_eq_id_of_done
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.revWireFrom_step
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.revWireFrom_lt
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.revWireFrom_involutive
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.revWire_apply_shift
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.brFrom_zero
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.brFrom_wellTyped
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.uc_eval_brFrom_step
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.swap_fixes_deeper_loop
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.swap_comm_deeper_loop
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.brFrom_conj
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.br_conj
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.mirror_is_bitReversal_conjugation
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.readStage_is_conjugated_countdown
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.readStage_is_bitReversal_after_IQFT
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.readStage_is_conjugated_countdown_at_shipped_group0
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.readStage_is_conjugated_countdown_at_shipped_group2
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.readStage_is_bitReversal_after_IQFT_at_shipped_group0
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.readStage_is_bitReversal_after_IQFT_at_shipped_group2
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.revWire_ne_id_of_two_le
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.mirror_conjugation_at_zero_width
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.mirror_conjugation_is_zero_when_it_does_not_fit
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.mirror_conjugation_sides_are_unitary
#verify_clean
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation.mirrorConjugation_ledger

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.MirrorConjugation
