import FormalRV.QEC.Kernel.ShorResource
import FormalRV.Verifier.ProofGate

/-!
# Shor seam counts read off the compiled circuit

This module identifies the seam figures of `ShorResource` with `Resource.progMerges` of the program
the compiler emits, `Compile.compileK L d` applied to `ShorIndexed.shorI`. It proves that one
Toffoli emits 8 seams (`toffoli_grounded`), a depth-weighted rotation `2k` (`rotation_grounded`),
row `i` of the IQFT `i² − i` (`row_grounded`), the modular exponentiation `R·A·T·8`
(`modexp_grounded`) and the ladder `Σ_{i<R} (i² − i)` (`iqft_grounded`, equal to `iqftSeamsN` by
`iqft_sum_is_iqftSeamsN`), and assembles them in `shor_grounded` and the RSA-2048 numeral
`shor_seams_rsa2048`. It settles the seam count only; a comparison with GE2021 also depends on the
magic architecture, the `d`-rounds clock and `W = 5n`.
-/

namespace FormalRV.QEC.Kernel.ShorGrounded

open FormalRV.Core
open FormalRV.QEC.Parametric
open FormalRV.QEC.Kernel
open FormalRV.QEC.Kernel.Resource
open FormalRV.QEC.Kernel.ShorIndexed
open FormalRV.QEC.Kernel.ShorResource

/-! ## §1. Sum machinery. -/

/-- `sumOver` from the tail — the shape induction on a closed form needs. -/
theorem sumOver_snoc (f : Nat → Nat) : ∀ (n s : Nat),
    sumOver s (n + 1) f = sumOver s n f + f (s + n)
  | 0, s => by simp [sumOver]
  | n + 1, s => by
      rw [sumOver_succ, sumOver_snoc f n (s + 1), sumOver_succ]
      have : s + 1 + n = s + (n + 1) := by omega
      rw [this]
      omega

/-- `Σ_{k<n} 2k`, additively so no `Nat` monus appears. -/
theorem sumOver_two_k : ∀ (n s : Nat),
    sumOver s n (fun k => 2 * k) + n = 2 * s * n + n * n
  | 0, _ => by simp [sumOver]
  | n + 1, s => by
      rw [sumOver_succ]
      have ih := sumOver_two_k n (s + 1)
      have e : 2 * (s + 1) * n = 2 * s * n + 2 * n := by ring
      rw [e] at ih
      have : (2 : Nat) * s * (n + 1) + (n + 1) * (n + 1)
           = 2 * s + (2 * s * n + n * n + 2 * n + 1) := by ring
      rw [this]
      omega

/-- ...hence `Σ_{k<n} 2k = n² − n`. -/
theorem sumOver_two_k_closed (n : Nat) : sumOver 0 n (fun k => 2 * k) = n * n - n := by
  have h := sumOver_two_k n 0
  simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add] at h
  omega

/-- The `forRange` arm of `progMerges`, as a rewrite that unfolds exactly one level. -/
theorem progMerges_forRange_exact (env : String → Nat) (v : String) (lo hi : IdxExpr)
    (b : QECProg) : Resource.progMerges env (.forRange v lo hi b)
      = sumOver (lo.eval env) (hi.eval env - lo.eval env)
          (fun i => Resource.progMerges (Symbolic.Env.update env v i) b) := rfl

/-! ## §2. The pieces, grounded. -/

/-- **One Toffoli of the indexed program emits eight seams**, at every layout, distance,
environment and wire triple — read off the compiled `QECProg`, not asserted. -/
theorem toffoli_grounded (L : Compile.Layout) (d : IdxExpr) (env : String → Nat) (j t a : IdxExpr) :
    progMerges env (Compile.compileK L d (toffoliAt j t a)) = 8 :=
  Compile.compileStmt_merge_count L d env _

/-- One `|T⟩` injection is one seam. -/
theorem magicT_grounded (L : Compile.Layout) (d : IdxExpr) (env : String → Nat) (q m : IdxExpr) :
    progMerges env (Compile.compileK L d (.stmt (.magicT q m))) = 1 :=
  Compile.compileStmt_merge_count L d env _

/-- **A rotation at ladder position `k` emits `2k` seams.**  Its body is a loop of
`rotWeight (k+1) = 2k` `|T⟩` injections, one seam each — so the depth weight reaches the emitted
circuit rather than living only in the cost model. -/
theorem rotation_grounded (L : Compile.Layout) (d : IdxExpr) (env : String → Nat) (i : IdxExpr)
    (k : Nat) (hk : env "k" = k) :
    progMerges env (Compile.compileK L d (rotationAt i (.var "k"))) = 2 * k := by
  rw [rotationAt, Compile.compileK,
      progMerges_forRange_uniform env "%u" (.lit 0) (rotWeight (rotDepth i (.var "k")))
        (Compile.compileK L d (.stmt (.magicT (xw i) (mw 0)))) 1
        (fun n => magicT_grounded L d _ _ _)]
  simp only [rotWeight, rotDepth, nexpr_eval, hk, Nat.mul_one]
  omega

/-! ## §3. The ladder. -/

/-- **Row `i` of the IQFT emits `i² − i` seams** — the inner loop summed exactly, with no
uniformity shortcut, because the rotation weight varies with `k`. -/
theorem row_grounded (L : Compile.Layout) (d : IdxExpr) (env : String → Nat) (i : Nat)
    (hi : env "i" = i) :
    progMerges env
        (Compile.compileK L d (.forRange "k" (.lit 0) (.var "i")
        (rotationAt (.var "i") (.var "k"))))
      = i * i - i := by
  rw [show Compile.compileK L d
        (.forRange "k" (.lit 0) (.var "i") (rotationAt (.var "i") (.var "k")))
      = .forRange "k" (.lit 0) (.var "i")
          (Compile.compileK L d (rotationAt (.var "i") (.var "k"))) from rfl,
      progMerges_forRange_exact]
  simp only [nexpr_eval, hi, Nat.sub_zero]
  have hf : (fun n => Resource.progMerges (Symbolic.Env.update env "k" n)
      (Compile.compileK L d (rotationAt (.var "i") (.var "k"))))
      = fun n => 2 * n := by
    funext n
    exact rotation_grounded L d (Symbolic.Env.update env "k" n) (.var "i") n
      (by simp [Symbolic.Env.update])
  rw [hf, sumOver_two_k_closed]

/-! ## §4. The whole program. -/

/-- **The modular exponentiation emits `R·A·T·8` seams**, from the compiled circuit. -/
theorem modexp_grounded (L : Compile.Layout) (d : IdxExpr) (env : String → Nat) (R A T : Nat)
    (hR : env "R" = R) (hA : env "A" = A) (hT : env "T" = T) :
    progMerges env (Compile.compileK L d modExpI) = R * (A * (T * 8)) := by
  have hAdd : ∀ (ε : String → Nat), ε "T" = T → ∀ j a : IdxExpr,
      progMerges ε (Compile.compileK L d (modAddAt j a)) = T * 8 := by
    intro ε hTe j a
    rw [modAddAt, Compile.compileK,
        Resource.progMerges_forRange_uniform ε "t" (.lit 0) (.var "T") _ 8
          (fun n => toffoli_grounded L d _ _ _ _)]
    simp [nexpr_eval, hTe]
  have hMul : ∀ (ε : String → Nat), ε "T" = T → ε "A" = A → ∀ j : IdxExpr,
      progMerges ε (Compile.compileK L d (modMulAt j)) = A * (T * 8) := by
    intro ε hTe hAe j
    rw [modMulAt, Compile.compileK,
        Resource.progMerges_forRange_uniform ε "a" (.lit 0) (.var "A") _ (T * 8)
          (fun n => hAdd _ (by simp [Symbolic.Env.update, hTe]) j (.var "a"))]
    simp [nexpr_eval, hAe]
  rw [modExpI, Compile.compileK,
      Resource.progMerges_forRange_uniform env "j" (.lit 0) Rreg _ (A * (T * 8))
        (fun n => hMul _ (by simp [Symbolic.Env.update, hT]) (by simp [Symbolic.Env.update, hA])
        (.var "j"))]
  simp [Rreg, nexpr_eval, hR]

/-- **The IQFT ladder emits `Σ_{i<R} (i² − i)` seams**, from the compiled circuit — the
triangular nest summed exactly. -/
theorem iqft_grounded (L : Compile.Layout) (d : IdxExpr) (env : String → Nat) (R : Nat)
    (hR : env "R" = R) :
    progMerges env (Compile.compileK L d iqftI) = sumOver 0 R (fun i => i * i - i) := by
  rw [iqftI, Compile.compileK, progMerges_forRange_exact]
  simp only [Rreg, nexpr_eval, hR, Nat.sub_zero]
  have hf : (fun n => Resource.progMerges (Symbolic.Env.update env "i" n)
      (Compile.compileK L d (.forRange "k" (.lit 0) (.var "i") (rotationAt (.var "i") (.var "k")))))
      = fun n => n * n - n := by
    funext n
    exact row_grounded L d (Symbolic.Env.update env "i" n) n (by simp [Symbolic.Env.update])
  rw [hf]

/-- **And the ladder's sum is `iqftSeamsN`** — the closed form `ShorResource` uses, now identified
with the walk over the compiled circuit rather than assumed equal to it. -/
theorem iqft_sum_is_iqftSeamsN : ∀ R : Nat, sumOver 0 R (fun i => i * i - i) = iqftSeamsN R
  | 0 => rfl
  | R + 1 => by
      rw [sumOver_snoc, iqft_sum_is_iqftSeamsN R, iqftSeamsN, Nat.zero_add]
      cases R with
      | zero => rfl
      | succ j =>
          have e : (j + 1) * (j + 1) = (j + 1) * j + (j + 1) := by ring
          simp only [rowSeams, e]
          omega

/-- **The whole program's seam count, from the syntax.**

`progMerges` of the compiled `ShorIndexed.shorI` equals `ShorResource.totalSeamsN R A T`.  Every
number in the comparison with GE2021 now descends from this. -/
theorem shor_grounded (L : Compile.Layout) (d : IdxExpr) (env : String → Nat) (R A T : Nat)
    (hR : env "R" = R) (hA : env "A" = A) (hT : env "T" = T) :
    progMerges env (Compile.compileK L d shorI) = totalSeamsN R A T := by
  simp only [shorI, Compile.compileK, Resource.progMerges]
  rw [modexp_grounded L d env R A T hR hA hT,
      iqft_grounded L d env R hR, iqft_sum_is_iqftSeamsN,
      totalSeamsN, totalSeamsAt, modexpSeamsAt, cainXuSeamsPerToffoli]

/-! ## §5. The RSA-2048 numeral, grounded. -/

/-- **297 700 515 840 seams at RSA-2048 — read off the compiled circuit.**

This is the figure the comparison table reports, now proved to be `progMerges` of the `QECProg` the
compiler emits, not a `Nat` function chosen to match. -/
theorem shor_seams_rsa2048 (L : Compile.Layout) (d : IdxExpr) :
    progMerges (envI 4096 2048 2048 4095) (Compile.compileK L d shorI) = 297700515840 := by
  rw [shor_grounded L d _ 4096 2048 4095 (by simp [envI]) (by simp [envI]) (by simp [envI])]
  exact total_seams_2048

/-- **And the count reads the parameters** — a smaller modulus gives strictly fewer seams, so the
figure is not a constant that happens to match. -/
theorem seams_read_the_modulus (L : Compile.Layout) (d : IdxExpr) :
    progMerges (envI 2048 1024 1024 2047) (Compile.compileK L d shorI)
      < progMerges (envI 4096 2048 2048 4095) (Compile.compileK L d shorI) := by
  rw [shor_grounded L d _ 2048 1024 2047 (by simp [envI]) (by simp [envI]) (by simp [envI]),
      shor_grounded L d _ 4096 2048 4095 (by simp [envI]) (by simp [envI]) (by simp [envI]),
      total_seams_1024, total_seams_2048]
  decide

/-! ## §6. The gate. -/

#verify_clean sumOver_snoc
#verify_clean sumOver_two_k
#verify_clean sumOver_two_k_closed
#verify_clean toffoli_grounded
#verify_clean magicT_grounded
#verify_clean rotation_grounded
#verify_clean row_grounded
#verify_clean modexp_grounded
#verify_clean iqft_grounded
#verify_clean iqft_sum_is_iqftSeamsN
#verify_clean shor_grounded
#verify_clean shor_seams_rsa2048
#verify_clean seams_read_the_modulus

end FormalRV.QEC.Kernel.ShorGrounded
