/-
  FormalRV.Audit.GidneyEkera2021.EHCosetBandSwapWireBridge — the ENDIANNESS BRIDGE (gap 3).
  ════════════════════════════════════════════════════════════════════════════════════════════

  The measured-EH density weld's `h_post` needs the `permState (cosetBandSwapVMul …)` DIGIT-VALUE
  block-swap stage realized as a `uc_eval` gate.  `WirePermSwapNetwork.wirePermSwapGate_uc_eval`
  realizes ANY `permState (wireBasisPerm dim π).symm` as a real SWAP-network circuit — but that
  needs the DIGIT-VALUE-SWAP ⇄ BIT-POSITION-WIRE-SWAP identity

      `cosetBandSwapVMul wEmax wMmax bits Le = (wireBasisPerm dim π_rot).symm`

  This file proves that identity HONESTLY, as an `Equiv.Perm` equality (so `permState` agrees on ALL
  states, not just `f_to_vec` basis vectors), for the concrete cyclic wire rotation

      `π_rot j = (j + eBaseDefaultVMul wEmax wMmax bits) % dim`   on   `Fin dim`,  `dim = eB + Le`,

  then delivers the `permState (cosetBandSwapVMul …) s = uc_eval (wirePermSwapGate dim π_rot) * s`
  realization (`permState_cosetBandSwapVMul_eq_uc_eval`) that `h_post` consumes.

  ─── ENDIANNESS AUDIT (the crux the reviewer scrutinizes) ─────────────────────────────────────────
  `funbool_to_nat` is MSB-FIRST: `funbool_to_nat (k+1) f = 2·funbool_to_nat k f + (f k ? 1 : 0)`, so
  wire index `k` is the LEAST significant bit and index `0` the MOST significant — position `j` carries
  weight `2^(dim-1-j)`.  `cosetBandSwapVMul` is (by def) the VALUE map `digitSwapFun eB Le v =
  (v % 2^eB)·2^Le + v/2^eB`: it lifts the low `eB`-value-block (wire positions `[Le,dim)`) up to the
  high value slot and drops the high `Le`-value-block (positions `[0,Le)`) down.

  `wireBasisPerm dim π` acts on a value `v = funboolEquiv φ` by `v ↦ funboolEquiv (φ ∘ π)` (precompose
  the wire indices).  A DIRECT `#eval` brute-force over `dim = 3, eB = 2, Le = 1` (recorded in the round
  log) pins the correct wire permutation to the CYCLIC ROTATION `π_rot j = (j+eB) % dim` — NOT the naive
  non-cyclic block map `j ↦ (j<eB ? j+Le : j-eB)`, which gives the WRONG value map.  Here `core_val`
  PROVES the identity in general (all `dim`, `eB`, `Le`) via `funbool_to_nat_block_split`; the `#eval`
  only guided the choice, the theorem stands on the value algebra.

  Kernel-clean: no `sorry`, no `native_decide`, no axioms beyond the prelude.
-/
import FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork
import FormalRV.Audit.GidneyEkera2021.Modexp.MulCoset.EHMulTwoCoset
import FormalRV.Verifier.ProofGate

namespace FormalRV.Audit.GidneyEkera2021.EHCosetBandSwapWireBridge

open FormalRV.Framework FormalRV.Framework.Gate FormalRV.BQAlgo
open FormalRV.Framework
  (uc_eval f_to_vec funbool_to_nat funbool_to_nat_block_split funbool_to_nat_lt funbool_to_nat_congr)
open FormalRV.Shor.GidneyInPlace.GatePerm (funboolEquiv funboolNat extendBool funbool_to_nat_agree)
open FormalRV.Shor.SelectedCosetFootprintSuperposition (wireBasisPerm wireBoolPerm)
open FormalRV.Shor.GidneyInPlace.ApproxOp (permState)
open FormalRV.Audit.GidneyEkera2021.ExpWindowPassReduced (digitSwapFun)
open FormalRV.Audit.GidneyEkera2021.EHMulTwoCoset (expTopIdxVMul eBaseDefaultVMul cosetBandSwapVMul)
open FormalRV.QFT.RecycledQFT.Support.WirePermSwapNetwork
  (wirePermSwapGate wirePermSwapGate_uc_eval)

noncomputable section

/-! ### §1. The cyclic block-rotation wire permutation. -/

/-- **The cyclic wire rotation by `s` positions on `Fin dim`.**  `j ↦ (j + s) % dim` — the group
    translation `Equiv.addRight` in the additive group `Fin dim` (`NeZero dim`).  For the block swap we
    use `s = eB`, so the low `eB`-value-block cycles up to the high positions (see `core_val`). -/
def rotPerm (dim s : Nat) [NeZero dim] : Equiv.Perm (Fin dim) :=
  Equiv.addRight (⟨s % dim, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne dim))⟩ : Fin dim)

/-- The value action of `rotPerm`: `(rotPerm dim s j).val = (j.val + s) % dim`. -/
theorem rotPerm_val (dim s : Nat) [NeZero dim] (j : Fin dim) :
    (rotPerm dim s j).val = (j.val + s) % dim := by
  show (j + (⟨s % dim, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne dim))⟩ : Fin dim)).val = _
  rw [Fin.add_def]
  show (j.val + s % dim) % dim = (j.val + s) % dim
  rw [Nat.add_mod j.val (s % dim), Nat.mod_mod_of_dvd s (dvd_refl dim), ← Nat.add_mod]

/-! ### §2. Value characterizations of the funbool coordinatization. -/

/-- **`wireBasisPerm` acts on a value by wire-precomposition.**  Its `.val` is the `funbool_to_nat` of
    the value's bit-function `(funboolEquiv dim).symm v` precomposed with the wire permutation `π`. -/
theorem wireBasisPerm_val (dim : Nat) (π : Equiv.Perm (Fin dim)) (v : Fin (2 ^ dim)) :
    ((wireBasisPerm dim π) v).val
      = funbool_to_nat dim (extendBool dim (((funboolEquiv dim).symm v) ∘ π)) := by
  show ((funboolEquiv dim).permCongr (wireBoolPerm dim π) v).val = _
  rw [Equiv.permCongr_apply, FormalRV.Shor.GidneyInPlace.GatePerm.funboolEquiv_val]
  rfl

/-- **The `funboolEquiv.symm` round-trip:** `funbool_to_nat` of the extended bit-function of `symm v` is
    `v.val`. -/
theorem funboolEquiv_symm_extendBool (dim : Nat) (v : Fin (2 ^ dim)) :
    funbool_to_nat dim (extendBool dim ((funboolEquiv dim).symm v)) = v.val := by
  have h2 : ((funboolEquiv dim) ((funboolEquiv dim).symm v)).val = v.val :=
    congrArg Fin.val (Equiv.apply_symm_apply _ _)
  rwa [FormalRV.Shor.GidneyInPlace.GatePerm.funboolEquiv_val] at h2

/-! ### §3. THE ENDIANNESS CORE — the value identity. -/

/-- **★ THE ENDIANNESS CORE.**  The `π_rot = rotPerm dim eB` wire rotation acts on any value `v` exactly
    as the INVERSE digit-block swap `digitSwapFun Le eB v = (v % 2^Le)·2^eB + v/2^Le` — i.e. it lifts the
    low `Le`-value-block up (`·2^eB`) and drops the high `eB`-value-block down.  Proved by splitting
    `funbool_to_nat` into `Le` and `eB` blocks (`funbool_to_nat_block_split`) and matching each rotated
    wire block to the corresponding value block via `rotPerm_val` (`(k+eB)%dim` and `(Le+k+eB)%dim`). -/
theorem core_val (eB Le : Nat) [NeZero (eB + Le)] (v : Fin (2 ^ (eB + Le))) :
    ((wireBasisPerm (eB + Le) (rotPerm (eB + Le) eB)) v).val = digitSwapFun Le eB v.val := by
  have hpos : 0 < eB + Le := Nat.pos_of_ne_zero (NeZero.ne (eB + Le))
  rw [wireBasisPerm_val]
  set φ := (funboolEquiv (eB + Le)).symm v with hφ
  set g : Nat → Bool := extendBool (eB + Le) (φ ∘ (rotPerm (eB + Le) eB)) with hg
  have hvsplit : v.val = funbool_to_nat eB (extendBool (eB + Le) φ) * 2 ^ Le
                  + funbool_to_nat Le (fun j => extendBool (eB + Le) φ (eB + j)) := by
    rw [← funbool_to_nat_block_split eB Le (extendBool (eB + Le) φ)]
    exact (funboolEquiv_symm_extendBool (eB + Le) v).symm
  have hlo : funbool_to_nat Le (fun j => extendBool (eB + Le) φ (eB + j)) < 2 ^ Le :=
    funbool_to_nat_lt _ _
  have hdiv : v.val / 2 ^ Le = funbool_to_nat eB (extendBool (eB + Le) φ) := by
    rw [hvsplit, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos Le), Nat.div_eq_of_lt hlo,
        Nat.zero_add]
  have hmod : v.val % 2 ^ Le = funbool_to_nat Le (fun j => extendBool (eB + Le) φ (eB + j)) := by
    rw [hvsplit, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]
  have hLeeB : eB + Le = Le + eB := by omega
  rw [show funbool_to_nat (eB + Le) g = funbool_to_nat (Le + eB) g by rw [hLeeB],
      funbool_to_nat_block_split Le eB g]
  unfold digitSwapFun
  rw [hdiv, hmod]
  congr 1
  · congr 1
    refine funbool_to_nat_congr Le g _ (fun k hk => ?_)
    rw [hg]
    have hkd : k < eB + Le := by omega
    have hebk : eB + k < eB + Le := by omega
    show extendBool (eB + Le) (φ ∘ (rotPerm (eB + Le) eB)) k = extendBool (eB + Le) φ (eB + k)
    simp only [extendBool, dif_pos hkd, dif_pos hebk, Function.comp_apply]
    congr 1
    apply Fin.ext
    rw [rotPerm_val]
    show (k + eB) % (eB + Le) = eB + k
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · refine funbool_to_nat_congr eB _ _ (fun k hk => ?_)
    rw [hg]
    have hlek : Le + k < eB + Le := by omega
    have hkd : k < eB + Le := by omega
    show extendBool (eB + Le) (φ ∘ (rotPerm (eB + Le) eB)) (Le + k) = extendBool (eB + Le) φ k
    simp only [extendBool, dif_pos hlek, dif_pos hkd, Function.comp_apply]
    congr 1
    apply Fin.ext
    rw [rotPerm_val]
    show (Le + k + eB) % (eB + Le) = k
    rw [show Le + k + eB = (eB + Le) + k by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-! ### §4. THE ENDIANNESS BRIDGE — `cosetBandSwapVMul` as the `.symm` of a wire permutation. -/

/-- `NeZero (expTopIdxVMul …)`: `expTopIdxVMul = 1 + … ≥ 1`. -/
instance neZero_expTopIdxVMul (wEmax wMmax bits Le : Nat) :
    NeZero (expTopIdxVMul wEmax wMmax bits Le) :=
  ⟨by unfold expTopIdxVMul; omega⟩

/-- `NeZero (eBaseDefaultVMul … + Le)` — the same Nat as `expTopIdxVMul` (needed because `rotPerm` is
    typed at `eB + Le`). -/
instance neZero_eBaseDefaultVMul_add (wEmax wMmax bits Le : Nat) :
    NeZero (eBaseDefaultVMul wEmax wMmax bits + Le) :=
  ⟨by unfold eBaseDefaultVMul; omega⟩

/-- **★★ THE ENDIANNESS BRIDGE.**  The digit-value block-swap `cosetBandSwapVMul` IS the `.symm` of the
    induced basis permutation of the cyclic wire rotation `rotPerm dim eB` — a HONEST digit-value ⇄
    bit-position-wire identity, proven as an `Equiv.Perm` equality (so it transports through `permState`
    on ANY state).

    Direction check: `cosetBandSwapVMul` has value map `digitSwapFun eB Le`; its `.symm` (invFun) has
    value map `digitSwapFun Le eB`.  `core_val` shows `wireBasisPerm dim (rotPerm dim eB)` also has value
    map `digitSwapFun Le eB`, so `wireBasisPerm dim (rotPerm dim eB) = cosetBandSwapVMul.symm`, whence
    `(wireBasisPerm dim (rotPerm dim eB)).symm = cosetBandSwapVMul`. -/
theorem cosetBandSwapVMul_eq_wireBasisPerm_symm (wEmax wMmax bits Le : Nat) :
    cosetBandSwapVMul wEmax wMmax bits Le
      = (wireBasisPerm (expTopIdxVMul wEmax wMmax bits Le)
          (rotPerm (expTopIdxVMul wEmax wMmax bits Le) (eBaseDefaultVMul wEmax wMmax bits))).symm := by
  -- suffices: wireBasisPerm dim (rotPerm dim eB) = cosetBandSwapVMul.symm, then take .symm.
  rw [← Equiv.symm_symm (cosetBandSwapVMul wEmax wMmax bits Le)]
  congr 1
  apply Equiv.ext
  intro v
  apply Fin.ext
  symm
  -- Goal: ((wireBasisPerm dim (rotPerm dim eB)) v).val = (cosetBandSwapVMul.symm v).val
  -- `expTopIdxVMul = eBaseDefaultVMul + Le` defeq, so `core_val` applies at this `v`.
  refine (core_val (eBaseDefaultVMul wEmax wMmax bits) Le v).trans ?_
  -- cosetBandSwapVMul.symm v = ⟨digitSwapFun Le eB v.val, _⟩ (from the invFun of the def), so `.val = digitSwapFun …`.
  rfl

/-! ### §5. THE `uc_eval` REALIZATION — `h_post`'s permState stage as a circuit. -/

/-- **★★★ THE `permState (cosetBandSwapVMul …)` → `uc_eval` REALIZATION.**  Applying the real
    swap-network gate `wirePermSwapGate dim (rotPerm dim eB)` to ANY state `s` acts EXACTLY as
    `permState (cosetBandSwapVMul …) s`.  Composes `wirePermSwapGate_uc_eval`
    (`= permState (wireBasisPerm dim π).symm s`) with the endianness bridge
    (`cosetBandSwapVMul = (wireBasisPerm dim (rotPerm dim eB)).symm`).  This is the circuit the
    measured-density `h_post` needs for the `permState` stage. -/
theorem permState_cosetBandSwapVMul_eq_uc_eval (wEmax wMmax bits Le : Nat)
    (s : Matrix (Fin (2 ^ expTopIdxVMul wEmax wMmax bits Le)) (Fin 1) ℂ) :
    permState (cosetBandSwapVMul wEmax wMmax bits Le) s
      = uc_eval (Gate.toUCom (expTopIdxVMul wEmax wMmax bits Le)
            (wirePermSwapGate (expTopIdxVMul wEmax wMmax bits Le)
              (Nat.pos_of_ne_zero (NeZero.ne _))
              (rotPerm (expTopIdxVMul wEmax wMmax bits Le) (eBaseDefaultVMul wEmax wMmax bits))))
          * s := by
  rw [wirePermSwapGate_uc_eval (expTopIdxVMul wEmax wMmax bits Le) (Nat.pos_of_ne_zero (NeZero.ne _))
        (rotPerm (expTopIdxVMul wEmax wMmax bits Le) (eBaseDefaultVMul wEmax wMmax bits)) s,
      cosetBandSwapVMul_eq_wireBasisPerm_symm wEmax wMmax bits Le]

end

/-! ### §6. Kernel-cleanliness gates. -/

#verify_clean FormalRV.Audit.GidneyEkera2021.EHCosetBandSwapWireBridge.rotPerm_val
#verify_clean FormalRV.Audit.GidneyEkera2021.EHCosetBandSwapWireBridge.wireBasisPerm_val
#verify_clean FormalRV.Audit.GidneyEkera2021.EHCosetBandSwapWireBridge.funboolEquiv_symm_extendBool
#verify_clean FormalRV.Audit.GidneyEkera2021.EHCosetBandSwapWireBridge.core_val
#verify_clean FormalRV.Audit.GidneyEkera2021.EHCosetBandSwapWireBridge.cosetBandSwapVMul_eq_wireBasisPerm_symm
#verify_clean FormalRV.Audit.GidneyEkera2021.EHCosetBandSwapWireBridge.permState_cosetBandSwapVMul_eq_uc_eval

end FormalRV.Audit.GidneyEkera2021.EHCosetBandSwapWireBridge
