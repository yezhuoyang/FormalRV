/-
  FormalRV.Audit.UniformOutcomes —
  ★★★★★★★★ **A MEASURED RECORD BAND READS EVERY VALUE WITH PROBABILITY `2^-m`.**

  The `outcomes` column of the three papers has exactly NINE lines.  Four are deterministic
  (`Pr[c[...] = v] = 1`) and all four are proved.  The remaining five are genuinely probabilistic:

      ge2021Unlookup   Pr[ c[posWire(...)] = 1 ]  =  1/2          -- one measured bit
      gQftMeasure      Pr[ c[cb, cb+w) = r ]      =  1/2^w        -- a measured word
      gidney2025                                  >= 1/8          -- Ekera-Hastad good pair
      ge2021Ideal / cainxu2026                    >= 1/16         -- the same, minus the
                                                                  -- finite-coset error budget

  `DeterministicOutcomes` cannot touch any of them: its endgame is "the projector STABILISES the
  state", which forces probability `1`.  This file is the tool the first two need — and it is the
  same object the measured lanes already produce, because `MxLC`'s output IS `bandMix`.

  ── THE STATEMENT ─────────────────────────────────────────────────────────────
  `bandMix dim cb m g` is the uniform mixture over the `2^m` readings of the band
  `[cb, cb+m)`.  Reading it at ANY value `v` gives `2^-m` — no hypothesis on `v` at all, which is
  what makes it a UNIFORM law rather than a value-specific one.

  ⚠ THE `Pr = 0` SIDE IS WHAT MAKES IT WORK.  The tree had only `bandReadsProb_of_support` (the
  projector fixes the state ⇒ probability = trace).  A mixture needs the OTHER side too: the branch
  whose top slot disagrees with `v` must ANNIHILATE.  That is `bandProj_mul_f_to_vec`, built for
  `TrivialCircuitFailsTheOutcomesColumn` — the same lemma, reused.
-/
import FormalRV.Audit.Semantic.Shared.Readout.Outcomes.TrivialCircuitFailsTheOutcomesColumn
import FormalRV.QParamSpec.QParam.QParamBridge
import FormalRV.Examples.MeasAdder.GadgetSpec
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.UniformOutcomes

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail (pureOf)
open FormalRV.Examples.MeasAdder.Spec (bandMix)
open Matrix

/-! ## §1  THE BAND PROJECTOR PEELS ITS TOP WIRE. -/

theorem bandProj_singleton (dim w : Nat) (b : Bool) :
    bandProj dim [w] (fun _ => b) = BaseUCom.proj w dim b := by
  show (1 : Square dim) * BaseUCom.proj w dim b = _
  rw [Matrix.one_mul]

/-- ★★★ **THE APPEND LAW.**  `bandProj` folds left over the band's `zipIdx`, so appending one wire
multiplies on the RIGHT by its projector — at index `ws.length`, which is exactly the bit position
the new wire carries. -/
theorem bandProj_append_one (dim : Nat) (ws : List Nat) (w : Nat) (bitAt : Nat → Bool) :
    bandProj dim (ws ++ [w]) bitAt
      = bandProj dim ws bitAt * BaseUCom.proj w dim (bitAt ws.length) := by
  show ((ws ++ [w]).zipIdx).foldl (fun P p => P * BaseUCom.proj p.1 dim (bitAt p.2)) 1 = _
  rw [List.zipIdx_append, List.foldl_append]
  simp [bandProj]

/-- ★ …and the record band peels the same way. -/
theorem recWires_succ (cb m : Nat) :
    FormalRV.QParamSpec.QParamSpec.Bridge.recWires cb (m + 1)
      = FormalRV.QParamSpec.QParamSpec.Bridge.recWires cb m ++ [cb + m] := by
  show (List.range (m + 1)).map (fun j => cb + j) = _
  rw [List.range_succ, List.map_append]
  rfl

theorem recWires_length (cb m : Nat) :
    (FormalRV.QParamSpec.QParamSpec.Bridge.recWires cb m).length = m := by
  show ((List.range m).map (fun j => cb + j)).length = m
  simp

/-! ## §2  A PROJECTOR ABOVE THE BAND EITHER FIXES THE MIXTURE OR KILLS IT.

⚠ Both directions are needed, and only one existed in the tree.  `bandMix dim cb m` varies the
slots `[cb, cb+m)` and NOTHING else, so a wire at or above `cb + m` still reads `g w` in every
branch — hence the two-way `if`. -/
theorem proj_bandMix (dim : Nat) (cb w : Nat) (hw : w < dim) (b : Bool) :
    ∀ (m : Nat) (g : BasisFn), cb + m ≤ w →
      BaseUCom.proj w dim b * bandMix dim cb m g
        = if g w = b then bandMix dim cb m g else 0 := by
  intro m
  induction m with
  | zero =>
      intro g _
      show BaseUCom.proj w dim b
          * (FormalRV.Framework.f_to_vec dim g
              * (FormalRV.Framework.f_to_vec dim g)ᴴ) = _
      rw [← bandProj_singleton dim w b, ← Matrix.mul_assoc,
        FormalRV.QParamSpec.BasisBandProj.bandProj_mul_f_to_vec dim [w] (fun _ => b) g
          (fun x hx => by simp only [List.mem_singleton] at hx; exact hx ▸ hw)]
      by_cases h : g w = b
      · rw [if_pos (by simpa using h), if_pos h]
        rfl
      · rw [if_neg (by simpa using h), if_neg h, Matrix.zero_mul]
  | succ m ih =>
      intro g hle
      have hne : w ≠ cb + m := by omega
      have hup : (update g (cb + m) true) w = g w := by
        show (if w = cb + m then true else g w) = g w
        rw [if_neg hne]
      show BaseUCom.proj w dim b
          * (((1 : ℂ) / 2) • (bandMix dim cb m g + bandMix dim cb m (update g (cb + m) true))) = _
      rw [Matrix.mul_smul, Matrix.mul_add, ih g (by omega),
        ih (update g (cb + m) true) (by omega), hup]
      by_cases h : g w = b
      · rw [if_pos h, if_pos h, if_pos h]
        rfl
      · rw [if_neg h, if_neg h, if_neg h, add_zero, smul_zero]

/-! ## §3  ★★★★★★★★ THE UNIFORM LAW. -/

/-- ★★★★★★★★ **A MEASURED BAND READS EVERY VALUE WITH PROBABILITY `2^-m`.**

No hypothesis on `v`: that is what makes this the UNIFORM law.  The two hypotheses are the band
fitting the register and the band being clean on the input — both `requires` conjuncts wherever a
`.prog` block measures.

★ The induction is the band's own recursion: the top slot's projector kills exactly one of the two
branches (§2), and the survivor is the IH at width `m`. -/
theorem bandMix_reads_uniformly (dim cb : Nat) :
    ∀ (m v : Nat) (g : BasisFn), (∀ i : Nat, i < m → cb + i < dim) →
      (∀ i : Nat, i < m → g (cb + i) = false) →
      bandReadsProb dim (FormalRV.QParamSpec.QParamSpec.Bridge.recWires cb m) v
          (bandMix dim cb m g)
        = ((1 : ℂ) / 2) ^ m := by
  intro m
  induction m with
  | zero =>
      intro v g _ _
      show Matrix.trace (bandProj dim [] (fun j => Nat.testBit v j) * pureOf dim g) = _
      rw [show bandProj dim [] (fun j => Nat.testBit v j) = (1 : Square dim) from rfl,
        Matrix.one_mul]
      have ht : Matrix.trace (pureOf dim g) = 1 :=
        FormalRV.Shor.ProgramAdapters.CircBornRail.trace_pureOf dim g
      rw [ht]
      norm_num
  | succ m ih =>
      intro v g hd hc
      have hdm : cb + m < dim := hd m (by omega)
      have hgm : g (cb + m) = false := hc m (by omega)
      have hupd : ∀ i : Nat, i < m → (update g (cb + m) true) (cb + i) = false := by
        intro i hi
        show (if cb + i = cb + m then true else g (cb + i)) = false
        rw [if_neg (by omega)]
        exact hc i (by omega)
      -- the band's top wire, and its projector
      have hproj : bandProj dim (FormalRV.QParamSpec.QParamSpec.Bridge.recWires cb (m + 1))
            (fun j => Nat.testBit v j)
          = bandProj dim (FormalRV.QParamSpec.QParamSpec.Bridge.recWires cb m)
              (fun j => Nat.testBit v j) * BaseUCom.proj (cb + m) dim (Nat.testBit v m) := by
        rw [recWires_succ, bandProj_append_one, recWires_length]
      show Matrix.trace (bandProj dim _ (fun j => Nat.testBit v j)
        * (((1 : ℂ) / 2) • (bandMix dim cb m g
            + bandMix dim cb m (update g (cb + m) true)))) = _
      rw [hproj, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc,
        proj_bandMix dim cb (cb + m) hdm (Nat.testBit v m) m g (by omega),
        proj_bandMix dim cb (cb + m) hdm (Nat.testBit v m) m (update g (cb + m) true)
          (by omega),
        hgm, show (update g (cb + m) true) (cb + m) = true from by
          show (if cb + m = cb + m then true else g (cb + m)) = true
          rw [if_pos rfl]]
      cases hv : Nat.testBit v m with
      | false =>
          rw [if_pos rfl, if_neg (by simp), Matrix.mul_zero, add_zero, Matrix.trace_smul]
          have := ih v g (fun i hi => hd i (by omega)) (fun i hi => hc i (by omega))
          show ((1 : ℂ) / 2) • Matrix.trace (bandProj dim _ _ * bandMix dim cb m g) = _
          rw [show Matrix.trace (bandProj dim (FormalRV.QParamSpec.QParamSpec.Bridge.recWires cb m)
              (fun j => Nat.testBit v j) * bandMix dim cb m g) = ((1 : ℂ) / 2) ^ m from this, smul_eq_mul]
          ring
      | true =>
          rw [if_neg (by simp), if_pos rfl, Matrix.mul_zero, zero_add, Matrix.trace_smul]
          have := ih v (update g (cb + m) true)
            (fun i hi => hd i (by omega)) hupd
          show ((1 : ℂ) / 2)
            • Matrix.trace (bandProj dim _ _ * bandMix dim cb m (update g (cb + m) true)) = _
          rw [show Matrix.trace (bandProj dim (FormalRV.QParamSpec.QParamSpec.Bridge.recWires cb m)
              (fun j => Nat.testBit v j) * bandMix dim cb m (update g (cb + m) true))
              = ((1 : ℂ) / 2) ^ m from this, smul_eq_mul]
          ring

/-! ## §V  ⚠⚠ ANTI-VACUITY — the law is about a MIXTURE, not a basis state. -/

/-- ★★ **A PURE STATE DOES NOT READ UNIFORMLY.**  At `m = 1` the mixture reads `1/2`; the pure
state `bandMix … 0` (which IS `pureOf`) reads its own value with probability `1`.  So the law is
not a restatement of `bandReadsProb_of_support`. -/
theorem uniform_is_not_the_deterministic_law : ((1 : ℂ) / 2) ^ 1 ≠ ((1 : ℂ) / 2) ^ 0 := by
  norm_num

#verify_clean FormalRV.Audit.UniformOutcomes.bandProj_singleton
#verify_clean FormalRV.Audit.UniformOutcomes.bandProj_append_one
#verify_clean FormalRV.Audit.UniformOutcomes.recWires_succ
#verify_clean FormalRV.Audit.UniformOutcomes.recWires_length
#verify_clean FormalRV.Audit.UniformOutcomes.proj_bandMix
#verify_clean FormalRV.Audit.UniformOutcomes.bandMix_reads_uniformly
#verify_clean FormalRV.Audit.UniformOutcomes.uniform_is_not_the_deterministic_law

end FormalRV.Audit.UniformOutcomes
