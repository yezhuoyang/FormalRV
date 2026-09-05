/-
  # THE ORBIT ROUTE TO `50_Shor.prog`'s `outcomes` COLUMN

  `vanillaShor_outcomes_row_of_bound` (`RequiresDecode.lean`) reduces the parsed `outcomes` column
  to ONE obligation: a lower bound on the record-band Born read of `c_eval C`.  There are two ways
  to supply it.

  * **Route (b) — the eigenbasis route.**  Identify the lowered program with
    `uc_eval (QPE_var_lsb …)` and quote the shipped orbit chain
    (`QPE_var_lsb_on_Shor_initial_raw`, `Shor/PostQFT/PostQFTCompletion.lean:58`).  That chain is
    fully proved and axiom-clean; reaching it needs a `c_eval`-level circuit identity.

    ⚠⚠ **CORRECTION (2026-09-01).**  An earlier version of this docstring said route (b) was
    BLOCKED on **(G2-1)** — "`Com.control?` has no semantics", citing
    `Core/ControlCompile.lean:246-249` and `ProgramRow.lean:1183`.  **That is false and the
    citation is stale.**  `channelDecomp_control?` / `c_eval_control?_eq`
    (`Audit/Vanilla/ControlMatrixLift.lean:300`, `:310`, over `comMat_control?` `:263`) PROVE
    `Com.control? q C = some C' → ∀ ρ, c_eval C' ρ = M ρ Mᴴ` with
    `M = pad_u dim q proj0 + pad_u dim q proj1 * comMat C` — exactly the `useq` matrix lift that
    `ProgramRow.lean:1183` names as the missing step, with freshness and measurement-freeness
    DERIVED from the compile and only `Com.LeafWT C` extra.  `Core/ControlCompile.lean:250-266`
    was amended 2026-08-29 and now says so itself.  Route (b) is therefore NOT blocked.

    Route (c) is still the route taken here — it is shorter and never needs the circuit identity —
    but it is a choice, not a forced move, and this file must not be read as evidence that (G2-1)
    is open.

  * **Route (c) — the coefficient route, and the one this file takes.**  `RowClose` already gives
    the post-IQFT state of the REAL lowered program in closed form
    (`qftInv_on_the_loop_output`, `RowClose.lean:557`).  Resolve the equal-`modexpAcc` indicator
    into `ℤ/r` characters ON THE SCALAR COEFFICIENTS.  This never mentions `QPE_var_lsb`, so it
    does not touch (G2-1) at all.

  ⚠ Route (c) supplies a BOUND, not an equality with `probability_of_success` — which is exactly
  why `vanillaShor_outcomes_row_of_bound` exists and why the older equality-shaped
  `vanillaShor_outcomes_row` is now DERIVED from it rather than the other way round.

  ## §1 — the carried value IS a power

  The first step of every route, and it was recorded nowhere in the tree: the modexp loop's carried
  value is `a` raised to the BIT-REVERSED control word.

  Trip `k` multiplies by `mcpCst m N a k = a ^ 2^(m-1-k)` exactly when `Nat.testBit x k`, so the
  accumulated exponent is `∑_{k : bit k of x set} 2^(m-1-k)` — and that sum IS `revBitsN k m x`,
  by the very recursion `revBitsN` is defined on.

  ★ The consequence that matters downstream: the SAME `revN` appears in the exponent and in the
  IQFT kernel, so the two bit-reversals CANCEL.  That is also why the artifact's predicate
  `rFound(o,m,r,a,N)` applies `rev` while SQIR's `r_found` does not — `x_SQIR = revN m o_prog`.
  The endianness is a `revN_revN` rewrite, not a gap.
-/
import FormalRV.Audit.Vanilla.RowClose
import FormalRV.Shor.OrderFinding.Eigenstate
-- ⚠ NOT reachable from `RowClose`'s chain; acyclic (`QPEAmplitude` imports Mathlib only).
import FormalRV.QPE.QPEAmplitude
-- ★ for `bandProj_mul_f_to_vec`, the per-basis-state keep-or-kill.  Acyclic: TrivialFails imports
-- SemanticEnforcement / ShorSucceedsWithBoundedProbability / ProgramSatisfiesItsSpec, none of
-- which reaches `Audit.Vanilla` (checked).
import FormalRV.Audit.TrivialCircuitFailsTheOutcomesColumn
open FormalRV.QParamSpec.BasisTransport

namespace FormalRV.QParamSpec.CorpusShorRow.OutcomesOrbit

open FormalRV.QParamSpec.CorpusShor (revBitsN revN)
open FormalRV.QParamSpec.CorpusShorRow.Modexp (mcpCst modexpAcc)
open FormalRV.QParamSpec.BasisRail (bitN)
open FormalRV.SQIRPort (Order a_pow_mod_periodic_in_n modmult_orbit_injective
  fourier_orthogonality_fin exp_mod_r_shift_pos)
open FormalRV.QParamSpec.CorpusShorRow.Modexp (mcpState mcpState_below mcpState_above)
open FormalRV.BQAlgo (encodeDataZeroAnc encodeDataZeroAnc_ext sqir_modmult_rev_anc)
open FormalRV.Examples.Grover.Spec.Read (testBit_ext)
open FormalRV.QParamSpec.CorpusShor.QftInv (ph revN_lt revN_revN)
open FormalRV.Framework (qpe_amp qpe_prob)
open FormalRV.SQIRPort (character_vector character_vector_diagonal_norm_sum
  character_vector_orthogonality)

/-- ★★★★★ **THE CARRIED VALUE IS A POWER OF `a` AT THE BIT-REVERSED WORD.**

⚠ Stated at a GENERAL trip count `k`, not at `k = m`.  The induction is on `k` while the
bit-reversal width stays `m`, so specialising the statement to `k = m` up front would not carry —
the same trap `revBitsN_eq_fb` (`Proof.lean:4333`) documents for its own descending recursion. -/
theorem modexpAcc_eq_pow_revBitsN (m N a : Nat) (hN : 1 < N) (x : Nat) :
    ∀ k, modexpAcc m N a k x = a ^ (revBitsN k m x) % N := by
  intro k
  induction k with
  | zero =>
      show (1 : Nat) = a ^ (revBitsN 0 m x) % N
      simp only [revBitsN, pow_zero]
      exact (Nat.mod_eq_of_lt hN).symm
  | succ k ih =>
      show (if Nat.testBit x k then (mcpCst m N a k * modexpAcc m N a k x) % N
            else modexpAcc m N a k x)
          = a ^ (revBitsN k m x + (bitN x k) * 2 ^ (m - 1 - k)) % N
      by_cases hb : Nat.testBit x k
      · rw [if_pos hb, ih]
        simp only [mcpCst, bitN, if_pos hb, one_mul]
        rw [← Nat.mul_mod, ← pow_add, Nat.add_comm (2 ^ (m - 1 - k)) (revBitsN k m x)]
      · rw [if_neg hb, ih]
        simp only [bitN, if_neg hb, zero_mul, Nat.add_zero]

/-- The `k = m` instance — the form the coefficient read-off actually consumes. -/
theorem modexpAcc_eq_pow_revN (m N a : Nat) (hN : 1 < N) (x : Nat) :
    modexpAcc m N a m x = a ^ (revN m x) % N :=
  modexpAcc_eq_pow_revBitsN m N a hN x m

#print axioms modexpAcc_eq_pow_revBitsN
#print axioms modexpAcc_eq_pow_revN

/-! ## §2 — the fibre of the carried value IS a residue class mod `r`

`modexpAcc_eq_pow_revN` turns the loop's fibre `{x : modexpAcc m N a m x = u}` into
`{w : a ^ w % N = u}`.  §2 turns THAT into a residue class mod `r`, which is the only shape the
character resolution of §3 can act on.

Both halves already existed in the SQIRPort lane as separate facts; the EQUIVALENCE did not. -/

/-- ★★★★ **`a^w ≡ a^w' (mod N)` IFF `w ≡ w' (mod r)`** — under `Order a r N`.

`(⇐)` is periodicity (`a_pow_mod_periodic_in_n`); `(⇒)` reduces both exponents below `r` and
applies `modmult_orbit_injective`.  The minimality clause of `Order` is what the forward direction
needs — without it `r` need not be THE order and the fibre could be a union of classes. -/
theorem pow_mod_eq_iff_mod_order (a r N : Nat) (hord : Order a r N) (hN : 1 < N) (w w' : Nat) :
    a ^ w % N = a ^ w' % N ↔ w % r = w' % r := by
  obtain ⟨hrpos, harN, hmin⟩ := hord
  have hper : ∀ n : Nat, a ^ (n % r) % N = a ^ n % N :=
    fun n => a_pow_mod_periodic_in_n a N r n harN
  constructor
  · intro h
    have hinj := modmult_orbit_injective a r N hrpos harN hmin hN
    have key : (fun j : Fin r => a ^ j.val % N) ⟨w % r, Nat.mod_lt _ hrpos⟩
             = (fun j : Fin r => a ^ j.val % N) ⟨w' % r, Nat.mod_lt _ hrpos⟩ := by
      simpa using (hper w).trans (h.trans (hper w').symm)
    exact congrArg Fin.val (hinj key)
  · intro h
    rw [← hper w, ← hper w', h]

/-- The form §3 consumes: the fibre over `a ^ w₀ % N` is exactly the residue class of `w₀`. -/
theorem modexpAcc_fibre_eq_residue_class (m N a r : Nat) (hord : Order a r N) (hN : 1 < N)
    (w₀ x : Nat) :
    modexpAcc m N a m x = a ^ w₀ % N ↔ (revN m x) % r = w₀ % r := by
  rw [modexpAcc_eq_pow_revN m N a hN x]
  exact pow_mod_eq_iff_mod_order a r N hord hN _ w₀

#print axioms pow_mod_eq_iff_mod_order
#print axioms modexpAcc_fibre_eq_residue_class

/-! ## §3 — the loop's basis labels are DISTINCT

`qftInv_on_the_loop_output` (`RowClose.lean:557`) is an equation between matrices built as a double
sum of `f_to_vec dim (mcpState m bits · ·)`.  To speak of "the coefficient at control value `z` and
data value `u`" at all, that family must be a family of DISTINCT standard basis vectors — otherwise
terms of the double sum collide and the read-off is not well defined.

⚠ Stated as agreement on a BOUND `D ≥ m + bits`, not as function equality: the only injectivity the
basis index gives (`funbool_to_nat_inj_lt`) delivers agreement on `[0, dim)` and nothing past it. -/

/-- ★★★★ **THE CONTROL AND DATA LABELS ARE BOTH PINNED** by agreement on the first `D` wires.

Control band `[0, m)` is `Nat.testBit z` (`mcpState_below`); data band `[m, m + bits)` is the
big-endian encoding of `u` (`mcpState_above`).  Each band is separated by its OWN extensionality
lemma, so no bit-order reconciliation is needed here. -/
theorem mcpState_agree_inj (m bits D z z' u u' : Nat)
    (hfit : m + bits ≤ D)
    (hz : z < 2 ^ m) (hz' : z' < 2 ^ m)
    (hu : u < 2 ^ bits) (hu' : u' < 2 ^ bits)
    (hagree : ∀ i, i < D → mcpState m bits z u i = mcpState m bits z' u' i) :
    z = z' ∧ u = u' := by
  refine ⟨testBit_ext m z z' hz hz' (fun i hi => ?_),
          encodeDataZeroAnc_ext (anc := sqir_modmult_rev_anc bits) hu hu' (fun j hj => ?_)⟩
  · rw [← mcpState_below m bits z u i hi, ← mcpState_below m bits z' u' i hi]
    exact hagree i (by omega)
  · rw [← mcpState_above m bits z u j, ← mcpState_above m bits z' u' j]
    exact hagree (m + j) (by omega)

/-- The unbounded corollary at `D = m + bits`. -/
theorem mcpState_inj (m bits z z' u u' : Nat)
    (hz : z < 2 ^ m) (hz' : z' < 2 ^ m) (hu : u < 2 ^ bits) (hu' : u' < 2 ^ bits)
    (h : mcpState m bits z u = mcpState m bits z' u') :
    z = z' ∧ u = u' :=
  mcpState_agree_inj m bits (m + bits) z z' u u' (Nat.le_refl _) hz hz' hu hu'
    (fun i _ => congrFun h i)

#print axioms mcpState_agree_inj
#print axioms mcpState_inj

/-! ## §4 — the orbit indicator IS a `ℤ/r` character sum

This is the only place `qpe_amp` can enter.  The filtered orbit sum is NOT a `qpe_amp` at any
parameters — re-indexing it by the orbit gives a PARTIAL geometric sum whose length depends on the
representative and equals `2^m / r` only when `r ∣ 2^m`, which is false in general
(`N² < 2^m ≤ 2N²`, `r < N`).  Resolving the indicator into characters converts it instead into a
`1/r`-weighted combination of exactly `r` GENUINE `qpe_amp`s at `θ = s/r`.

★ Stated over a **ℕ** exponent `n`, not as a `ℂ` difference `(w : ℂ) - (w₀ : ℂ)`.  The caller
instantiates `n := w + (r - w₀)`.  Keeping the statement at ℕ means no subtraction appears here at
all, so the ℕ-truncation trap (`w - w₀` is `0` whenever `w < w₀`, which would make the identity
FALSE on exactly the residues the sum must cancel) cannot arise. -/

/-- ★★★★★★ **THE CHARACTER RESOLUTION.**  `(1/r) ∑_{s<r} e^{2πi·n·s/r}` is the indicator of
`r ∣ n`.  Pure `ℂ` algebra over `Fin r` — no circuit content, no Shor content. -/
theorem character_sum_eq_indicator (r n : Nat) (hr : 0 < r) :
    (1 / (r : ℂ)) * ∑ s : Fin r,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (s.val : ℂ)) / (r : ℂ))
      = if n % r = 0 then (1 : ℂ) else 0 := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hterm : ∀ s : Fin r,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * (s.val : ℂ)) / (r : ℂ))
        = Complex.exp (2 * (Real.pi : ℂ) * Complex.I
            * (((n % r : Nat) : ℂ) * (s.val : ℂ)) / (r : ℂ)) :=
    fun s => (exp_mod_r_shift_pos r hr s n).symm
  rw [Finset.sum_congr rfl (fun s _ => hterm s),
      fourier_orthogonality_fin r hr ⟨n % r, Nat.mod_lt _ hr⟩]
  by_cases h : n % r = 0
  · simp [h, hrC]
  · simp [h]

#print axioms character_sum_eq_indicator

/-- ★★★ **THE COMPLEMENT TRICK, AT ℕ.**  `(a + (r - b)) % r = 0 ↔ a = b` for `a, b < r`.

This is what lets §4 be stated over a ℕ exponent: the caller turns the fibre condition
`a = b` into the divisibility `r ∣ n` that the character sum detects, WITHOUT ever forming
`a - b` (which ℕ would truncate to `0` whenever `a < b`).

⚠ Not an `omega` goal — the modulus `r` is a variable, and `omega` does not support `%` at a
variable modulus.  Routed through `Nat.dvd_of_mod_eq_zero` and a two-sided bound on the quotient
instead: `0 < a + (r - b) < 2r` pins `k = 1`. -/
theorem add_sub_mod_eq_zero_iff (r a b : Nat) (ha : a < r) (hb : b < r) :
    (a + (r - b)) % r = 0 ↔ a = b := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    have hpos : 0 < r * k := by omega
    have hlt2 : r * k < r * 2 := by omega
    have hk2 : k < 2 := Nat.lt_of_mul_lt_mul_left hlt2
    have hk0 : k ≠ 0 := by rintro rfl; omega
    have hk1 : k = 1 := by omega
    subst hk1
    omega
  · rintro rfl
    rw [Nat.add_sub_cancel' ha.le]
    exact Nat.mod_self r

/-- ★★★★★ **THE ORBIT FIBRE INDICATOR, IN CHARACTER FORM.**  §2 + §4 + the complement trick: the
indicator that `x` lies in the fibre of `aa ^ w₀ % N` under the loop's carried value is a
`ℤ/r` character sum in `revN m x`. -/
theorem pow_fibre_indicator_eq_character_sum
    (N aa r w₀ w : Nat) (hord : Order aa r N) (hN : 1 < N) (hw₀ : w₀ < r) :
    (if aa ^ w % N = aa ^ w₀ % N then (1 : ℂ) else 0)
      = (1 / (r : ℂ)) * ∑ s : Fin r,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I
            * (((w % r + (r - w₀) : Nat) : ℂ) * (s.val : ℂ)) / (r : ℂ)) := by
  have hr : 0 < r := hord.1
  -- ⚠ the two `if`s carry DIFFERENT `Decidable` instances, so a direct `rw` on the condition
  --   produces an ill-typed motive.  Prove the conditions equivalent first, then `if_congr`.
  have hcond : (aa ^ w % N = aa ^ w₀ % N) ↔ ((w % r + (r - w₀)) % r = 0) := by
    rw [add_sub_mod_eq_zero_iff r (w % r) w₀ (Nat.mod_lt _ hr) hw₀,
        pow_mod_eq_iff_mod_order aa r N hord hN w w₀,
        Nat.mod_eq_of_lt hw₀]
  rw [character_sum_eq_indicator r _ hr]
  exact if_congr hcond rfl rfl

/-- The same at the loop's carried value — §1 rewrites `modexpAcc` into a power, then the previous
lemma applies at `w := revN m x`.  ★ DERIVED, not re-proved: one canonical character argument. -/
theorem modexpAcc_fibre_indicator_eq_character_sum
    (m N aa r w₀ x : Nat) (hord : Order aa r N) (hN : 1 < N) (hw₀ : w₀ < r) :
    (if modexpAcc m N aa m x = aa ^ w₀ % N then (1 : ℂ) else 0)
      = (1 / (r : ℂ)) * ∑ s : Fin r,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I
            * (((revN m x % r + (r - w₀) : Nat) : ℂ) * (s.val : ℂ)) / (r : ℂ)) := by
  have hc : (modexpAcc m N aa m x = aa ^ w₀ % N)
          ↔ (aa ^ (revN m x) % N = aa ^ w₀ % N) := by
    rw [modexpAcc_eq_pow_revN m N aa hN x]
  rw [if_congr hc rfl rfl]
  exact pow_fibre_indicator_eq_character_sum N aa r w₀ (revN m x) hord hN hw₀

#print axioms add_sub_mod_eq_zero_iff
#print axioms modexpAcc_fibre_indicator_eq_character_sum

/-! ## §5 — the two bit-reversals cancel

`revN m` is an involution on `Finset.range (2 ^ m)` (`revN_revN` + `revN_lt`), so summing a
function of `revN m x` over the range is the same as summing it over the range directly.

★ This is where the reversal in the CARRIED EXPONENT (§1) meets the reversal in the IQFT KERNEL.
They are the same `revN`, so one substitution removes both. -/

/-- ★★★ **`revN m` PERMUTES `Finset.range (2 ^ m)`.** -/
theorem sum_range_revN {M : Type*} [AddCommMonoid M] (m : Nat) (F : Nat → M) :
    ∑ x ∈ Finset.range (2 ^ m), F (revN m x) = ∑ w ∈ Finset.range (2 ^ m), F w := by
  refine Finset.sum_nbij' (fun x => revN m x) (fun w => revN m w) ?_ ?_ ?_ ?_ ?_
  · intro a ha; exact Finset.mem_range.mpr (revN_lt m a)
  · intro b hb; exact Finset.mem_range.mpr (revN_lt m b)
  · intro a ha; exact revN_revN m a (Finset.mem_range.mp ha)
  · intro b hb; exact revN_revN m b (Finset.mem_range.mp hb)
  · intro a _; rfl

#print axioms sum_range_revN

/-- ★★★ **THE COMPLEMENT FACTOR IS THE ORBIT CHARACTER.**  The `(r - w₀)` introduced by the
complement trick contributes exactly `e^{-2πi·s·w₀/r}` — the Shor character vector's weight at the
orbit representative `w₀` — because `e^{2πi·s} = 1` for natural `s`. -/
theorem exp_compl_eq_character (r w₀ : Nat) (hr : 0 < r) (hw₀ : w₀ < r) (s : Fin r) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((r - w₀ : Nat) : ℂ) * (s.val : ℂ)) / (r : ℂ))
      = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((s.val : ℂ) * (w₀ : ℂ))) / (r : ℂ)) := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I * (((r - w₀ : Nat) : ℂ) * (s.val : ℂ)) / (r : ℂ)
      = ((s.val : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
        + -(2 * (Real.pi : ℂ) * Complex.I * ((s.val : ℂ) * (w₀ : ℂ))) / (r : ℂ) := by
    rw [Nat.cast_sub hw₀.le]
    field_simp
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

/-- The `θ = s/r` coercion: `qpe_amp` takes `θ : ℝ`, the character algebra lives in `ℂ`. -/
theorem theta_cast (r : Nat) (s : Fin r) :
    (((s.val : ℝ) / (r : ℝ) : ℝ) : ℂ) = (s.val : ℂ) / (r : ℂ) := by
  push_cast; ring

#print axioms exp_compl_eq_character
#print axioms theta_cast

/-- ★★★★★ **ONE TERM OF THE CHARACTER SUM, FUSED WITH THE IQFT KERNEL.**

The character exponent (in `w % r`) and the IQFT phase `ph (y * w) m` combine into exactly the
`qpe_amp` summand at `θ = s/r`, times the orbit character at `w₀`.  Periodicity in `w % r` is what
lets the `w`-dependence become the FULL `2^m`-term geometric sum `qpe_amp` needs. -/
theorem character_ph_term (m r y w₀ w : Nat) (hr : 0 < r) (hw₀ : w₀ < r) (s : Fin r) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I
        * (((w % r + (r - w₀) : Nat) : ℂ) * (s.val : ℂ)) / (r : ℂ)) * ph (y * w) m
      = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((s.val : ℂ) * (w₀ : ℂ))) / (r : ℂ))
        * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)
            * ((s.val : ℂ) / (r : ℂ) - (y : ℂ) / (2 ^ m : ℂ))) := by
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have h2m : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsplit : 2 * (Real.pi : ℂ) * Complex.I
        * (((w % r + (r - w₀) : Nat) : ℂ) * (s.val : ℂ)) / (r : ℂ)
      = 2 * (Real.pi : ℂ) * Complex.I * (((w % r : Nat) : ℂ) * (s.val : ℂ)) / (r : ℂ)
        + 2 * (Real.pi : ℂ) * Complex.I * (((r - w₀ : Nat) : ℂ) * (s.val : ℂ)) / (r : ℂ) := by
    push_cast [Nat.cast_sub hw₀.le]
    field_simp
  have hkey : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((w : ℂ) * (s.val : ℂ)) / (r : ℂ))
        * ph (y * w) m
      = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)
          * ((s.val : ℂ) / (r : ℂ) - (y : ℂ) / (2 ^ m : ℂ))) := by
    rw [ph, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  rw [hsplit, Complex.exp_add, exp_mod_r_shift_pos r hr s w,
      exp_compl_eq_character r w₀ hr hw₀ s, mul_right_comm, hkey]
  ring

#print axioms character_ph_term

/-- ★★★ **THE `w`-SUM IS A GENUINE `qpe_amp`.**  `qpe_amp` is hard-wired to a FULL `2^m`-term sum
over `Fin (2^m)`; this is the `Finset.range` spelling of it.

★ That the sum is FULL is the whole point of the character route: re-indexing the fibre by the
orbit instead would give a PARTIAL sum of representative-dependent length (`2^m / r` only when
`r ∣ 2^m`, false here), which is not `qpe_amp` at any parameters. -/
theorem sum_range_eq_qpe_amp (m y : Nat) (θ : ℝ) :
    ∑ w ∈ Finset.range (2 ^ m),
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ) * ((θ : ℂ) - (y : ℂ) / (2 ^ m : ℂ)))
      = (2 ^ m : ℂ) * qpe_amp m y θ := by
  have h2m : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [qpe_amp, ← Fin.sum_univ_eq_sum_range
    (fun x => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)
      * ((θ : ℂ) - (y : ℂ) / (2 ^ m : ℂ)))) (2 ^ m)]
  field_simp
  exact Finset.sum_congr rfl fun x _ => by ring_nf

#print axioms sum_range_eq_qpe_amp

/-- ★★★★★★★ **THE BRIDGE — THE FILTERED ORBIT SUM IS A `1/r`-COMBINATION OF EXACTLY `r` GENUINE
`qpe_amp`s, AT `θ = s/r`.**

LHS is the scalar coefficient `qftInv_on_the_loop_output` (`RowClose.lean:557`) leaves at data-band
value `aa ^ w₀ % N`: branches filtered by the loop's carried value, weighted by the IQFT kernel.
RHS's `r` coefficients are the Shor character weights at the orbit representative `w₀` — i.e. this
IS the textbook `|u⟩ = (1/√r) ∑ₛ e^{-2πi s w₀/r} |ψₛ⟩` decomposition, recovered ON THE COEFFICIENTS
of the REAL lowered program instead of on `QPE_var_lsb`.

★ Nothing here mentions `QPE_var_lsb`, `uc_eval`, or `Com.control?` — which is exactly why this
route sidesteps (G2-1). -/
theorem shorAmp_eq_qpe_amp_combination
    (m N aa r w₀ y : Nat) (hord : Order aa r N) (hN : 1 < N) (hw₀ : w₀ < r) :
    (1 / (2 ^ m : ℂ)) *
        ∑ x ∈ Finset.range (2 ^ m),
          (if modexpAcc m N aa m x = aa ^ w₀ % N then (1 : ℂ) else 0) * ph (y * revN m x) m
      = (1 / (r : ℂ)) *
          ∑ s : Fin r,
            Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((s.val : ℂ) * (w₀ : ℂ))) / (r : ℂ))
              * qpe_amp m y ((s.val : ℝ) / (r : ℝ)) := by
  have hr : 0 < r := hord.1
  have hrC : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have h2m : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ two_ne_zero
  -- (A) §1 turns each branch's indicator into one about `revN m x`.
  have stepA : ∀ x ∈ Finset.range (2 ^ m),
      (if modexpAcc m N aa m x = aa ^ w₀ % N then (1 : ℂ) else 0) * ph (y * revN m x) m
      = (if aa ^ (revN m x) % N = aa ^ w₀ % N then (1 : ℂ) else 0) * ph (y * revN m x) m := by
    intro x _
    have hc : (modexpAcc m N aa m x = aa ^ w₀ % N)
            ↔ (aa ^ (revN m x) % N = aa ^ w₀ % N) := by
      rw [modexpAcc_eq_pow_revN m N aa hN x]
    rw [if_congr hc rfl rfl]
  -- (B) the summand is now a function of `revN m x` alone — reindex.
  have reindex : ∑ x ∈ Finset.range (2 ^ m),
        (if aa ^ (revN m x) % N = aa ^ w₀ % N then (1 : ℂ) else 0) * ph (y * revN m x) m
      = ∑ w ∈ Finset.range (2 ^ m),
        (if aa ^ w % N = aa ^ w₀ % N then (1 : ℂ) else 0) * ph (y * w) m :=
    sum_range_revN m
      (fun w => (if aa ^ w % N = aa ^ w₀ % N then (1 : ℂ) else 0) * ph (y * w) m)
  -- (C) resolve the indicator into characters and fuse with the kernel, per `w`.
  have stepC : ∀ w ∈ Finset.range (2 ^ m),
      (if aa ^ w % N = aa ^ w₀ % N then (1 : ℂ) else 0) * ph (y * w) m
      = (1 / (r : ℂ)) * ∑ s : Fin r,
          (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((s.val : ℂ) * (w₀ : ℂ))) / (r : ℂ))
            * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)
                * ((s.val : ℂ) / (r : ℂ) - (y : ℂ) / (2 ^ m : ℂ)))) := by
    intro w _
    rw [pow_fibre_indicator_eq_character_sum N aa r w₀ w hord hN hw₀, mul_assoc, Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun s _ => character_ph_term m r y w₀ w hr hw₀ s)
  rw [Finset.sum_congr rfl stepA, reindex, Finset.sum_congr rfl stepC,
      ← Finset.mul_sum, Finset.sum_comm]
  -- (D) the inner `w`-sum is a full `qpe_amp`.
  have stepD : ∀ s : Fin r,
      ∑ w ∈ Finset.range (2 ^ m),
        (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((s.val : ℂ) * (w₀ : ℂ))) / (r : ℂ))
          * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (w : ℂ)
              * ((s.val : ℂ) / (r : ℂ) - (y : ℂ) / (2 ^ m : ℂ))))
      = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((s.val : ℂ) * (w₀ : ℂ))) / (r : ℂ))
          * ((2 ^ m : ℂ) * qpe_amp m y ((s.val : ℝ) / (r : ℝ))) := by
    intro s
    rw [← Finset.mul_sum, ← theta_cast r s, sum_range_eq_qpe_amp m y ((s.val : ℝ) / (r : ℝ))]
  rw [Finset.sum_congr rfl (fun s _ => stepD s)]
  -- ⚠ `← Finset.mul_sum` does NOT apply here: the character factor depends on `s`, so the summand
  --   is not `a * f s` for a constant `a`.  Pull the `2 ^ m` out term-by-term instead.
  have hpull : ∑ s : Fin r,
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((s.val : ℂ) * (w₀ : ℂ))) / (r : ℂ))
          * ((2 ^ m : ℂ) * qpe_amp m y ((s.val : ℝ) / (r : ℝ)))
      = (2 ^ m : ℂ) * ∑ s : Fin r,
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((s.val : ℂ) * (w₀ : ℂ))) / (r : ℂ))
          * qpe_amp m y ((s.val : ℝ) / (r : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hpull]
  field_simp
  exact Finset.sum_congr rfl fun s _ => by ring_nf

#print axioms shorAmp_eq_qpe_amp_combination

/-! ## §6 — Parseval: the `1/r` in `4/(π²r)`

A single `qpe_prob` NEVER appears at a single coefficient — §5 gives a combination of `r` of them,
and the `r²` cross terms cancel only after summing the squared moduli over the `r` DATA values.
That cancellation is what produces the `1/r`. -/

/-- The two existing halves of character orthonormality, assembled into the `δ` form.

⚠ The identical assembly appears INLINE inside `modmult_eigenstate_orthonormal`
(`Eigenstate.lean:698-709`).  Hoisting it there and having both consumers cite this is a
follow-up; it is stated here rather than re-proving either half. -/
theorem character_vector_orthonormal (r : Nat) (hr : 0 < r) (k k' : Fin r) :
    (∑ j : Fin r, starRingEnd ℂ (character_vector r k' j) * character_vector r k j)
      = if k = k' then (1 : ℂ) else 0 := by
  by_cases h : k = k'
  · subst h
    rw [if_pos rfl]
    have h_eq : (∑ j : Fin r, starRingEnd ℂ (character_vector r k j) * character_vector r k j)
        = ∑ j : Fin r, (Complex.normSq (character_vector r k j) : ℂ) :=
      Finset.sum_congr rfl (fun j _ => by rw [mul_comm]; exact Complex.mul_conj _)
    rw [h_eq]
    exact_mod_cast character_vector_diagonal_norm_sum r hr k
  · rw [if_neg h]
    exact character_vector_orthogonality r hr k k' h

/-- ★★★★★ **DISCRETE PARSEVAL FOR THE `ℤ/r` CHARACTER FAMILY.**

⚠ `qft_parseval` (`QFT/TwoRegisterQFT/Parseval.lean:98`) is the same statement at modulus `2^b`
with the unnormalised kernel; it does NOT apply here, because Shor's `r` is not a power of two.
This is the general-modulus companion, proved from the character orthonormality rather than from
a geometric series. -/
theorem character_parseval (r : Nat) (hr : 0 < r) (g : Fin r → ℂ) :
    ∑ w₀ : Fin r, Complex.normSq (∑ s : Fin r, character_vector r s w₀ * g s)
      = ∑ s : Fin r, Complex.normSq (g s) := by
  have expand : ∀ w₀ : Fin r,
      ((Complex.normSq (∑ s : Fin r, character_vector r s w₀ * g s) : ℝ) : ℂ)
      = ∑ s : Fin r, ∑ s' : Fin r,
          (g s * starRingEnd ℂ (g s'))
            * (starRingEnd ℂ (character_vector r s' w₀) * character_vector r s w₀) := by
    intro w₀
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by
      rw [map_mul]; ring
  have key : ((∑ w₀ : Fin r,
        Complex.normSq (∑ s : Fin r, character_vector r s w₀ * g s) : ℝ) : ℂ)
      = ((∑ s : Fin r, Complex.normSq (g s) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.sum_congr rfl fun w₀ _ => expand w₀, Finset.sum_comm,
        Finset.sum_congr rfl fun s _ => Finset.sum_comm]
    have inner : ∀ s s' : Fin r,
        ∑ w₀ : Fin r, (g s * starRingEnd ℂ (g s'))
            * (starRingEnd ℂ (character_vector r s' w₀) * character_vector r s w₀)
          = (g s * starRingEnd ℂ (g s')) * (if s = s' then (1 : ℂ) else 0) := by
      intro s s'
      rw [← Finset.mul_sum, character_vector_orthonormal r hr s s']
    rw [Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => inner s s']
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [mul_ite, Finset.sum_ite_eq, Complex.mul_conj]
  exact_mod_cast key

#print axioms character_vector_orthonormal
#print axioms character_parseval

/-- ★★★★ **§6 IN §5's OUTPUT SHAPE.**  `exp(-2πi·s·w₀/r) = √r · character_vector r s w₀`, and
`(1/r)·√r = 1/√r`, so the `1/r²` from squaring meets the `r` from orthogonality and leaves `1/r`. -/
theorem character_parseval_exp (r : Nat) (hr : 0 < r) (g : Fin r → ℂ) :
    ∑ w₀ : Fin r, Complex.normSq ((1 / (r : ℂ)) * ∑ s : Fin r,
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((s.val : ℂ) * (w₀.val : ℂ))) / (r : ℂ))
          * g s)
      = (1 / (r : ℝ)) * ∑ s : Fin r, Complex.normSq (g s) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hsqC : (Real.sqrt r : ℂ) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr hrR).ne'
  have hsq2 : (Real.sqrt r : ℂ) * (Real.sqrt r : ℂ) = (r : ℂ) := by
    norm_cast; exact Real.mul_self_sqrt hrR.le
  have hinv : (1 / (Real.sqrt r : ℂ)) * (1 / (Real.sqrt r : ℂ)) = 1 / (r : ℂ) := by
    rw [div_mul_div_comm, one_mul, hsq2]
  have hbridge : ∀ w₀ : Fin r,
      (1 / (r : ℂ)) * ∑ s : Fin r,
        Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * ((s.val : ℂ) * (w₀.val : ℂ))) / (r : ℂ))
          * g s
      = (1 / (Real.sqrt r : ℂ)) * ∑ s : Fin r, character_vector r s w₀ * g s := by
    intro w₀
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [character_vector, mul_comm ((w₀.val : ℂ)) ((s.val : ℂ)), ← hinv]
    ring
  have hnormSq : Complex.normSq ((1 : ℂ) / (Real.sqrt r : ℂ)) = 1 / (r : ℝ) := by
    rw [map_div₀, Complex.normSq_one, Complex.normSq_ofReal, Real.mul_self_sqrt hrR.le]
  rw [Finset.sum_congr rfl fun w₀ _ => congrArg Complex.normSq (hbridge w₀)]
  simp only [Complex.normSq_mul, hnormSq]
  rw [← Finset.mul_sum, character_parseval r hr g]

#print axioms character_parseval_exp

/-- ★★★★★★★ **§5 ∘ §6 — THE CONTROL-BAND MARGINAL OF THE REAL LOWERED PROGRAM IS THE AVERAGE OF
`r` IDEAL QPE PROBABILITIES.**

    ∑_{w₀<r} ‖coefficient at data value aa^w₀ % N‖²  =  (1/r) · ∑_{s<r} qpe_prob m y (s/r)

Summing over the `r` DATA values is what makes the `r²` cross terms cancel; a single coefficient
carries a combination of `r` amplitudes and no single `qpe_prob` at all.

★ With this, `qpe_prob_at_s_closest_ge` (`QPEPeakBound.lean:61`, `4/π²` at `y = s_closest m k r`)
and `phi_n_over_n_lowerbound` apply verbatim — both are representation-independent, so the whole
analytic tail of Shor transplants with no restatement. -/
theorem shorMarginal_eq_avg_qpe_prob
    (m N aa r y : Nat) (hord : Order aa r N) (hN : 1 < N) :
    ∑ w₀ : Fin r, Complex.normSq ((1 / (2 ^ m : ℂ)) *
        ∑ x ∈ Finset.range (2 ^ m),
          (if modexpAcc m N aa m x = aa ^ w₀.val % N then (1 : ℂ) else 0)
            * ph (y * revN m x) m)
      = (1 / (r : ℝ)) * ∑ s : Fin r, qpe_prob m y ((s.val : ℝ) / (r : ℝ)) := by
  have hr : 0 < r := hord.1
  rw [Finset.sum_congr rfl fun w₀ _ => congrArg Complex.normSq
        (shorAmp_eq_qpe_amp_combination m N aa r w₀.val y hord hN w₀.isLt),
      character_parseval_exp r hr (fun s => qpe_amp m y ((s.val : ℝ) / (r : ℝ)))]
  rfl

#print axioms shorMarginal_eq_avg_qpe_prob

/-! ## §7 — the record-band Born read of a SUPERPOSITION

`bandProj_mul_f_to_vec` (`Audit/TrivialCircuitFailsTheOutcomesColumn.lean:129`) is a
per-BASIS-STATE keep-or-kill, and the tree has no companion for a coherent sum — `bandReadsProb`
has no `_sum` and no `_smul` lemma anywhere.  §7 supplies the two steps that turn it into one.

⚠ The Shor labels are NOT injective: `(x,y) ↦ mcpState m bits (revN m y) (modexpAcc m N aa m x)`
collides for any two control words in one `modexpAcc` fibre.  **That collision IS the
entanglement**, not a defect — so the read-off must be stated over FIBRES, never assuming an
injective family. -/

open Matrix
open FormalRV.QParamSpec.QParamSpec.Meaning (bandReadsProb bandProj)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.Shor.ProgramAdapters.CircBornRail (trace_pureOf trace_outerOf_of_ne)
open FormalRV.Audit.TrivialFails (bandProj_mul_f_to_vec)
open FormalRV.Framework (funbool_to_nat f_to_vec)

/-- ★★★ **A BAND PROJECTOR ACTS ON AN OUTER PRODUCT BY ITS LEFT LABEL ALONE.** -/
theorem bandProj_mul_outerOf (dim : Nat) (ws : List Nat) (bitAt : Nat → Bool) (f g : Nat → Bool)
    (hw : ∀ w ∈ ws, w < dim) :
    bandProj dim ws bitAt * outerOf dim f g
      = if (∀ p ∈ ws.zipIdx, f p.1 = bitAt p.2) then outerOf dim f g else 0 := by
  simp only [outerOf]
  rw [← Matrix.mul_assoc, bandProj_mul_f_to_vec dim ws bitAt f hw]
  split
  · rfl
  · rw [Matrix.zero_mul]

/-- ★★★ **AND ITS TRACE IS THE DIAGONAL INDICATOR — ON THE BASIS *INDEX*, NOT THE FUNCTION.**

⚠ The indicator is `funbool_to_nat dim f = funbool_to_nat dim g`, NOT `f = g`.  Two basis
functions that agree on `[0, dim)` and differ past it denote the SAME vector, so `f = g` would be
strictly stronger than the truth and the `≠` branch would be unprovable.  `trace_outerOf_of_ne`
already takes the index form; stating it on the function was my error, caught by the compiler. -/
theorem trace_outerOf_indicator (dim : Nat) (f g : Nat → Bool) :
    Matrix.trace (outerOf dim f g)
      = if funbool_to_nat dim f = funbool_to_nat dim g then (1 : ℂ) else 0 := by
  by_cases h : funbool_to_nat dim f = funbool_to_nat dim g
  · rw [if_pos h]
    -- ★ `f_to_vec` is DEFINED through `funbool_to_nat` (see `f_to_vec_congr`'s own proof), so
    --   equal indices give equal vectors by unfolding — no basis-equiv lemma needed, and in
    --   particular not `f_to_vec_eq_basis_funboolEquiv`, which is OUTSIDE this lane's closure.
    have hv : f_to_vec dim g = f_to_vec dim f := by
      unfold FormalRV.Framework.f_to_vec; rw [h]
    show Matrix.trace (f_to_vec dim f * (f_to_vec dim g)ᴴ) = 1
    rw [hv]
    exact trace_pureOf dim f
  · rw [if_neg h]
    exact trace_outerOf_of_ne dim f g h

/-- ★★★★★★ **STEP A — THE RECORD-BAND BORN READ OF A *COHERENT SUPERPOSITION*, OVER A
NON-INJECTIVE LABEL FAMILY.**

`bandProj_mul_f_to_vec` (`Audit/TrivialCircuitFailsTheOutcomesColumn.lean:129`) is a
per-BASIS-STATE keep-or-kill, and the tree has no `bandReadsProb` companion for a coherent sum
anywhere — no `_sum`, no `_smul`.  This is it.

`ρ = |ψ⟩⟨ψ|` with `ψ = ∑_{t ∈ T} coeff t • |bas t⟩` expands into a DOUBLE sum of `outerOf`s; the
band projector kills every term whose LEFT label misses the band (`bandProj_mul_outerOf`), and the
trace kills every term whose two labels carry different basis INDICES
(`trace_outerOf_indicator`).  What survives is

    ∑_t ∑_t'  [ bas t matches the band ] · [ ⌜bas t⌝ = ⌜bas t'⌝ ] · coeff t · conj (coeff t')

⚠⚠ **NOTHING HERE ASSUMES `bas` IS INJECTIVE, AND IT MUST NOT.**  Shor's label family
`(x,y) ↦ mcpState m bits (revN m y) (modexpAcc m N aa m x)` COLLIDES for any two control words `x`,
`x₀` lying in one `modexpAcc` fibre — **that collision IS the entanglement**, not a defect.  The
off-diagonal `t ≠ t'` terms with equal index are exactly the interference the `outcomes` bound
lives on; an injective-family read-off would delete them and compute the wrong number.

⚠ The second indicator is on the basis INDEX `funbool_to_nat dim`, **not** on the function
`bas t`: two label functions agreeing on `[0, dim)` and differing past it denote the SAME vector,
so `t` and `t'` may have `bas t ≠ bas t'` and still contribute.  Stating it on the function would
be strictly stronger than the truth and the `≠` branch would be unprovable — see the ⚠ on
`trace_outerOf_indicator`.

★ **How the Shor state instantiates it.**  `ι := ℕ × ℕ`,
`T := Finset.range (2 ^ m) ×ˢ Finset.range (2 ^ m)`,
`bas (x, y) := mcpState m bits (revN m y) (modexpAcc m N aa m x)` and
`coeff (x, y) := α * ((√2 / 2 : ℂ) ^ m * ph (y * revN m x) m)` — i.e.
`qftInv_on_the_loop_output` (`RowClose.lean:557`) after `Finset.smul_sum` + `smul_smul` fuse the
outer `α` into the inner scalar, and `Finset.sum_product'`
(`Mathlib/Algebra/BigOperators/Group/Finset/Sigma.lean:88`) flattens its NESTED `∑ x, ∑ y` into the
`×ˢ` sum this statement takes.  `mcpState_agree_inj` (:161) then says a pair of labels collides
only when BOTH bands agree, which is what turns the surviving index-equality indicator into the
fibre condition `modexpAcc m N aa m x = modexpAcc m N aa m x₀`. -/
theorem bandReadsProb_of_sum_outer {ι : Type*}
    (dim : Nat) (ws : List Nat) (v : Nat) (T : Finset ι)
    (coeff : ι → ℂ) (bas : ι → Nat → Bool)
    (hw : ∀ w ∈ ws, w < dim) :
    bandReadsProb dim ws v
        ((∑ t ∈ T, coeff t • f_to_vec dim (bas t))
          * (∑ t ∈ T, coeff t • f_to_vec dim (bas t))ᴴ)
      = ∑ t ∈ T, ∑ t' ∈ T,
          (if (∀ p ∈ ws.zipIdx, bas t p.1 = Nat.testBit v p.2)
                ∧ funbool_to_nat dim (bas t) = funbool_to_nat dim (bas t')
            then coeff t * (starRingEnd ℂ) (coeff t') else 0) := by
  -- ⚠ `Matrix.conjTranspose_smul` emits `star c`, the `outcomes` lane (and `Complex.mul_conj`)
  --   speak `starRingEnd ℂ`.  `starRingEnd_apply` is `rfl`, but converting ONCE here beats
  --   relying on `rw`'s closing `rfl` to see through the `DFunLike.coe`.
  --   ⚠ NO `classical`: it would make `if_pos` below synthesise `Classical.propDecidable` and
  --   then `kabstract` could not match the goal's `List.decidableBAll`.
  simp only [starRingEnd_apply]
  -- (A) `|ψ⟩⟨ψ|` IS a double sum of outer products.
  -- ⚠ `Matrix.sum_mul` / `Matrix.mul_sum` are `protected`; the qualified names are mandatory.
  have hexp : (∑ t ∈ T, coeff t • f_to_vec dim (bas t))
        * (∑ t ∈ T, coeff t • f_to_vec dim (bas t))ᴴ
      = ∑ t ∈ T, ∑ t' ∈ T,
          (coeff t * star (coeff t')) • outerOf dim (bas t) (bas t') := by
    simp only [outerOf]
    rw [Matrix.conjTranspose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  -- (B) ONE term: the band projector reads the LEFT label, the trace reads BOTH indices.
  have hterm : ∀ t t' : ι,
      Matrix.trace (bandProj dim ws (fun j => Nat.testBit v j)
          * ((coeff t * star (coeff t')) • outerOf dim (bas t) (bas t')))
        = if (∀ p ∈ ws.zipIdx, bas t p.1 = Nat.testBit v p.2)
              ∧ funbool_to_nat dim (bas t) = funbool_to_nat dim (bas t')
          then coeff t * star (coeff t') else 0 := by
    intro t t'
    -- ⚠ ASCRIBED, not `rw`-ed raw: instantiating `bitAt := fun j => Nat.testBit v j` leaves a
    --   β-redex `(fun j => Nat.testBit v j) p.2` inside the `if`'s condition AND inside its
    --   `Decidable` instance.  The ascription forces the check against the β-reduced form and
    --   pins the instance to the one this file's own statement infers.
    have hproj : bandProj dim ws (fun j => Nat.testBit v j) * outerOf dim (bas t) (bas t')
        = if (∀ p ∈ ws.zipIdx, bas t p.1 = Nat.testBit v p.2)
          then outerOf dim (bas t) (bas t') else 0 :=
      bandProj_mul_outerOf dim ws (fun j => Nat.testBit v j) (bas t) (bas t') hw
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hproj]
    by_cases hA : ∀ p ∈ ws.zipIdx, bas t p.1 = Nat.testBit v p.2
    · rw [if_pos hA, trace_outerOf_indicator]
      by_cases hB : funbool_to_nat dim (bas t) = funbool_to_nat dim (bas t')
      · rw [if_pos hB, if_pos (And.intro hA hB), mul_one]
      · have hnAB : ¬ ((∀ p ∈ ws.zipIdx, bas t p.1 = Nat.testBit v p.2)
              ∧ funbool_to_nat dim (bas t) = funbool_to_nat dim (bas t')) := fun h => hB h.2
        rw [if_neg hB, if_neg hnAB, mul_zero]
    · have hnAB : ¬ ((∀ p ∈ ws.zipIdx, bas t p.1 = Nat.testBit v p.2)
            ∧ funbool_to_nat dim (bas t) = funbool_to_nat dim (bas t')) := fun h => hA h.1
      rw [if_neg hA, Matrix.trace_zero, mul_zero, if_neg hnAB]
  -- (C) assemble: project through the double sum, then take the trace through it.
  unfold bandReadsProb
  rw [hexp, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun t' _ => hterm t t'

#print axioms bandReadsProb_of_sum_outer

#print axioms bandProj_mul_outerOf
#print axioms trace_outerOf_indicator

/-!  ## §8 — STEP A/STEP B: THE RECORD-BAND BORN READ OF THE COHERENT POST-IQFT STATE

INSERTION POINT: append this block to `FormalRV/Audit/Vanilla/OutcomesOrbit.lean` **immediately
before** its closing `end FormalRV.QParamSpec.CorpusShorRow.OutcomesOrbit`.  It continues §7 and
uses only names already opened there plus the four `open` lines below.

§7 gave the two per-pair facts (`bandProj_mul_outerOf`, `trace_outerOf_indicator`).  §8 is the
composition: the Born read of the record band `[rec+m, rec+2m)`, taken AFTER `recLoop` has
transported the control bits there (`GroverRead.lean:255`), on the ENTANGLED post-IQFT state of
`qftInv_on_the_loop_output` (`RowClose.lean:557`).

⚠⚠ **THE LABELS ARE NOT INJECTIVE, AND THAT COLLISION *IS* THE ENTANGLEMENT.**  The family
`(x,y) ↦ mcpState m bits (rev m y) (modexpAcc m N aa m x)` collides for any two control words in
one `modexpAcc` fibre, so no injective read-off applies.  Step A is therefore stated over an
ARBITRARY, possibly non-injective, label family, and its conclusion keeps THREE indicators —
dephasing, band, and the DIAGONAL one on `funbool_to_nat`, which is exactly where the collision
lives.

★ WHAT THE COLLAPSE ACTUALLY NEEDS (both answers are affirmative, with one refinement):
  (i)  the control label must be determined by the band value — `mcpState_below` + `testBit_ext`
       + `revN_revN`.  Used TWICE: once for the dephasing `if` and once for the band `if`.
  (ii) the data label must range over the orbit.  Refinement: what is needed is (a) EVERY value
       taken is `aa^w₀ % N` for some `w₀ < r` (that is periodicity, `a_pow_mod_periodic_in_n`, not
       injectivity) and (b) `w₀ ↦ aa^w₀ % N` is INJECTIVE on `Fin r` (`modmult_orbit_injective`),
       so each fibre is counted once.  It is NOT needed that the orbit be exhausted, i.e. `r ≤ 2^m`
       is NOT a hypothesis: a `w₀` with an empty fibre contributes `0` to both sides.

★ THE TWO SIDE CONDITIONS ARE PARSED `requires` CONJUNCTS, NOT NEW ASSUMPTIONS:
  `hbr : bits ≤ rec` is implied by `m + (4 * bits) + 3 ≤ rec`, and `hdim : rec + m + m ≤ dim` IS
  the fifth conjunct, both verbatim from `50_Shor.prog`'s `spec shor`. -/

open FormalRV.Framework.BaseCom (c_eval c_eval_smul c_eval_finset_sum)
open FormalRV.Examples.Grover.Spec (readsProb recProj)
open FormalRV.Examples.Grover.Spec.Read
  (recLoop mvAll mvAll_apply recLoop_outerOf recProj_on_f_to_vec
    readsProb_sum readsProb_smul readsProb_zero)
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.QParamSpec.CorpusShorRow.Modexp (mcpState_work)

/-! ### §8a  THE PER-PAIR RECORD READ -/

/-- ★★★ **THE PER-PAIR RECORD READ.**  §7's two lemmas fused: the band projector keeps or kills by
its LEFT label alone, and the surviving trace is the diagonal indicator on the basis INDEX.

⚠ The second factor is `funbool_to_nat dim f = funbool_to_nat dim g`, NOT `f = g`
(`trace_outerOf_indicator`) — two labels agreeing on `[0,dim)` denote the SAME vector. -/
theorem readsProb_outerOf (dim rec m v : Nat) (hfit : rec + m ≤ dim) (f g : Nat → Bool) :
    readsProb dim rec m v (outerOf dim f g)
      = (if ∀ i, i < m → f (rec + i) = Nat.testBit v i then (1 : ℂ) else 0)
        * (if funbool_to_nat dim f = funbool_to_nat dim g then (1 : ℂ) else 0) := by
  show Matrix.trace (recProj dim rec m v * (f_to_vec dim f * (f_to_vec dim g)ᴴ)) = _
  rw [← Matrix.mul_assoc, recProj_on_f_to_vec dim rec v m hfit f, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  show _ * Matrix.trace (outerOf dim f g) = _
  rw [trace_outerOf_indicator]

/-! ### §8b  ★★★★★★ STEP A — THE READ OF A COHERENT SUPERPOSITION OVER AN ARBITRARY FAMILY -/

/-- ★★★★★★ **STEP A.**  The record band's Born read of `|ψ⟩⟨ψ|` for
`ψ = ∑_{a∈S} cf a · |F a⟩`, with `F` ARBITRARY — no injectivity, no normalisation.

The three indicators are, in order:
  * **dephasing** — `recLoop` measures `[0,m)`, so the `a ≠ b` off-diagonal survives only when the
    two labels agree there (`recLoop_outerOf`);
  * **band** — the reading `v` must match that same control word (`readsProb_outerOf`);
  * **diagonal** — the two transported labels must denote the SAME basis vector.  This is the only
    place the non-injectivity of `F` can be seen, and it is why the statement cannot be a
    read-off `‖cf a‖²`. -/
theorem readsProb_recLoop_labels {ι : Type} (dim rec m v : Nat)
    (hmr : m ≤ rec) (hfit : rec + m ≤ dim)
    (S : Finset ι) (cf : ι → ℂ) (F : ι → Nat → Bool)
    (hclean : ∀ a ∈ S, ∀ i, i < m → F a (rec + i) = false) :
    readsProb dim rec m v
        (c_eval (recLoop dim rec m)
          ((∑ a ∈ S, cf a • f_to_vec dim (F a)) * (∑ a ∈ S, cf a • f_to_vec dim (F a))ᴴ))
      = ∑ a ∈ S, ∑ b ∈ S, (cf a * star (cf b))
          * ((if ∀ i, i < m → F a i = F b i then (1 : ℂ) else 0)
              * ((if ∀ i, i < m → F a i = Nat.testBit v i then (1 : ℂ) else 0)
                  * (if funbool_to_nat dim (mvAll rec m (F a))
                        = funbool_to_nat dim (mvAll rec m (F b)) then (1 : ℂ) else 0))) := by
  have hmv : ∀ (h : Nat → Bool) (i : Nat), i < m → mvAll rec m h (rec + i) = h i := by
    intro h i hi
    rw [mvAll_apply rec m hmr h (rec + i), if_neg (by omega), if_pos (by omega),
      show rec + i - rec = i from by omega]
  rw [← superOf_eq_ket dim S cf F]
  show readsProb dim rec m v (c_eval (recLoop dim rec m)
      (∑ a ∈ S, ∑ b ∈ S, (cf a * star (cf b)) • outerOf dim (F a) (F b))) = _
  rw [c_eval_finset_sum, readsProb_sum]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [c_eval_finset_sum, readsProb_sum]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [c_eval_smul, readsProb_smul,
    recLoop_outerOf dim rec m hmr hfit (F a) (F b) (hclean a ha) (hclean b hb)]
  by_cases hag : ∀ i, i < m → F a i = F b i
  · rw [if_pos hag, if_pos hag, one_mul,
      readsProb_outerOf dim rec m v hfit (mvAll rec m (F a)) (mvAll rec m (F b))]
    by_cases hbd : ∀ i, i < m → F a i = Nat.testBit v i
    · have hbd' : ∀ i, i < m → mvAll rec m (F a) (rec + i) = Nat.testBit v i :=
        fun i hi => by rw [hmv (F a) i hi]; exact hbd i hi
      rw [if_pos hbd, if_pos hbd']
    · have hbd' : ¬ ∀ i, i < m → mvAll rec m (F a) (rec + i) = Nat.testBit v i := by
        intro hc
        exact hbd (fun i hi => by rw [← hmv (F a) i hi]; exact hc i hi)
      rw [if_neg hbd, if_neg hbd']
  · rw [if_neg hag, if_neg hag, readsProb_zero]
    ring

/-- ★ Step A on a PAIR family — the shape the post-IQFT state actually has (control branch `x`,
IQFT index `y`).  Pure re-indexing: `Finset.sum_product`, no new content. -/
theorem readsProb_recLoop_pairs {ι κ : Type} (dim rec m v : Nat)
    (hmr : m ≤ rec) (hfit : rec + m ≤ dim)
    (S : Finset ι) (T : Finset κ) (cf : ι → κ → ℂ) (F : ι → κ → Nat → Bool)
    (hclean : ∀ a ∈ S, ∀ e ∈ T, ∀ i, i < m → F a e (rec + i) = false) :
    readsProb dim rec m v
        (c_eval (recLoop dim rec m)
          ((∑ q ∈ S ×ˢ T, cf q.1 q.2 • f_to_vec dim (F q.1 q.2))
            * (∑ q ∈ S ×ˢ T, cf q.1 q.2 • f_to_vec dim (F q.1 q.2))ᴴ))
      = ∑ a ∈ S, ∑ e ∈ T, ∑ b ∈ S, ∑ d ∈ T, (cf a e * star (cf b d))
          * ((if ∀ i, i < m → F a e i = F b d i then (1 : ℂ) else 0)
              * ((if ∀ i, i < m → F a e i = Nat.testBit v i then (1 : ℂ) else 0)
                  * (if funbool_to_nat dim (mvAll rec m (F a e))
                        = funbool_to_nat dim (mvAll rec m (F b d)) then (1 : ℂ) else 0))) := by
  rw [readsProb_recLoop_labels dim rec m v hmr hfit (S ×ˢ T)
      (fun q => cf q.1 q.2) (fun q => F q.1 q.2)
      (fun q hq i hi => hclean q.1 (Finset.mem_product.mp hq).1 q.2
        (Finset.mem_product.mp hq).2 i hi)]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun e _ => ?_))
  rw [Finset.sum_product]

/-! ### §8c  THE SHOR LABELS — WHAT EACH INDICATOR SAYS

Three `iff`s, one per indicator of Step A.  ⚠ `abbrev`, not `def`: the label and the coefficient
must unfold in unification, because the indicators are compared against `mcpState`-level lemmas. -/

/-- the post-IQFT label of `50_Shor.prog`: control band `[0,m)` holds `rev m y`, data band holds
the loop's carried value at branch `x`. -/
abbrev shLabel (m bits N aa x y : Nat) : Nat → Bool :=
  mcpState m bits (revN m y) (modexpAcc m N aa m x)

/-- …and its coefficient, `(1/2^m) · ph (y · rev(m,x))` — the `(√2/2)^m` of the Hadamard layer
times the `(√2/2)^m` of the inverse QFT. -/
noncomputable abbrev shCoeff (m x y : Nat) : ℂ :=
  (1 / (2 ^ m : ℂ)) * ph (y * revN m x) m

/-- ★★★ **THE DEPHASING CONDITION IS `y = y'`.**  `recLoop`'s `if` compares the CONTROL band, where
`mcpState` is `Nat.testBit (rev m y)` whatever the data band holds — so the data label drops out
and the two IQFT indices are pinned.  (This is answer (i) to the first question.) -/
theorem shControl_agree_iff (m bits u u' y y' : Nat) (hy : y < 2 ^ m) (hy' : y' < 2 ^ m) :
    (∀ i, i < m → mcpState m bits (revN m y) u i = mcpState m bits (revN m y') u' i)
      ↔ y = y' := by
  constructor
  · intro h
    have hb : ∀ i, i < m → Nat.testBit (revN m y) i = Nat.testBit (revN m y') i := by
      intro i hi
      rw [← mcpState_below m bits (revN m y) u i hi,
        ← mcpState_below m bits (revN m y') u' i hi]
      exact h i hi
    have hrv : revN m y = revN m y' :=
      testBit_ext m (revN m y) (revN m y') (revN_lt m y) (revN_lt m y') hb
    have hyy := congrArg (revN m) hrv
    rwa [revN_revN m y hy, revN_revN m y' hy'] at hyy
  · rintro rfl
    intro i hi
    rw [mcpState_below m bits (revN m y) u i hi, mcpState_below m bits (revN m y) u' i hi]

/-- ★★★ **THE BAND CONDITION IS `rev m y = v`.**  The reading `v` names the IQFT index through the
bit reversal — which is why the capstone's `qpe_prob` is at `rev m v`, and why the artifact's
`rFound` applies `rev` where SQIR's `r_found` does not. -/
theorem shBand_iff (m bits u y v : Nat) (hv : v < 2 ^ m) :
    (∀ i, i < m → mcpState m bits (revN m y) u i = Nat.testBit v i) ↔ revN m y = v := by
  constructor
  · intro h
    exact testBit_ext m (revN m y) v (revN_lt m y) hv
      (fun i hi => by rw [← mcpState_below m bits (revN m y) u i hi]; exact h i hi)
  · intro h i hi
    rw [mcpState_below m bits (revN m y) u i hi, h]

/-- ★★★★ **THE DIAGONAL CONDITION IS `u = u'`.**  Once the dephasing has pinned the control words,
the off-diagonal that survives is killed exactly when the DATA bands differ.

⚠ `hdata : m + bits ≤ rec` is what keeps the data band `[m, m+bits)` CLEAR of the record band
`[rec, rec+m)`; without it `mvAll` would overwrite data wires and the two images could agree for
the wrong reason.  At the program it is `bits ≤ rec`, i.e. the parsed `m + 4*bits + 3 ≤ rec`. -/
theorem shData_index_iff (dim rec m bits z u u' : Nat)
    (hmr : m ≤ rec) (hfit : rec + m ≤ dim) (hdata : m + bits ≤ rec)
    (hu : u < 2 ^ bits) (hu' : u' < 2 ^ bits) :
    funbool_to_nat dim (mvAll rec m (mcpState m bits z u))
        = funbool_to_nat dim (mvAll rec m (mcpState m bits z u'))
      ↔ u = u' := by
  constructor
  · intro h
    have hagree := FormalRV.QParam.Ex1.funbool_to_nat_inj_lt dim _ _ h
    refine encodeDataZeroAnc_ext (anc := sqir_modmult_rev_anc bits) hu hu' (fun j hj => ?_)
    have hj1 : ¬ (m + j < m) := by omega
    have hj2 : ¬ (rec ≤ m + j ∧ m + j < rec + m) := by omega
    have hj3 : m + j < dim := by omega
    have hkey := hagree (m + j) hj3
    rw [mvAll_apply rec m hmr (mcpState m bits z u) (m + j),
      mvAll_apply rec m hmr (mcpState m bits z u') (m + j)] at hkey
    simp only [if_neg hj1, if_neg hj2] at hkey
    rw [← mcpState_above m bits z u j, ← mcpState_above m bits z u' j]
    exact hkey
  · rintro rfl
    rfl

/-- the record band starts clean at EVERY branch — `mcpState` is `|0⟩` above `m + bits`. -/
theorem shLabel_record_clean (m bits N aa rec x y i : Nat) (hbr : bits ≤ rec) :
    shLabel m bits N aa x y (rec + m + i) = false :=
  mcpState_work m bits (revN m y) (modexpAcc m N aa m x) (rec + m + i) (by omega)

/-- the carried value fits the data register — via §1, not via the loop's recursion. -/
theorem modexpAcc_lt_two_pow (m N aa bits x : Nat) (hN : 1 < N) (hNb : N ≤ 2 ^ bits) :
    modexpAcc m N aa m x < 2 ^ bits := by
  rw [modexpAcc_eq_pow_revN m N aa hN x]
  exact lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hNb

/-! ### §8d  ★★★★★★ THE FIBRE-GROUPING GRAM IDENTITY

Pure algebra, no circuit content: a Gram matrix whose entries are the "same value" indicator is
the sum over the value set of the squared moduli of the FIBRE sums. -/

/-- ★★★★★★ **THE FIBRE GRAM IDENTITY.**  `∑ₐ∑_b cf a · conj(cf b) · [val a = val b]` equals
`∑_{w<r} ‖∑_{a : val a = g w} cf a‖²`, provided every value taken is `g w` for some `w < r` and `g`
is injective on `Fin r`.

⚠ **`g` NEED NOT BE SURJECTIVE ONTO THE VALUES TAKEN.**  A `w` whose fibre is empty contributes
`0` to the right-hand side and is invisible on the left, so `r ≤ card S` is NOT needed — which is
what makes the Shor instance work without assuming `r ≤ 2^m`. -/
theorem gram_eq_fibre_normSq {ι : Type} (S : Finset ι) (cf : ι → ℂ) (val : ι → Nat)
    (r : Nat) (g : Nat → Nat)
    (hrep : ∀ a ∈ S, ∃ w : Fin r, g w.val = val a)
    (hinj : ∀ w w' : Fin r, g w.val = g w'.val → w = w') :
    ∑ a ∈ S, ∑ b ∈ S, (cf a * star (cf b)) * (if val a = val b then (1 : ℂ) else 0)
      = ∑ w : Fin r,
          ((Complex.normSq
              (∑ a ∈ S, (if val a = g w.val then (1 : ℂ) else 0) * cf a) : ℝ) : ℂ) := by
  -- (1)  each `w` term, expanded into a double sum
  have expand : ∀ w : Fin r,
      ((Complex.normSq (∑ a ∈ S, (if val a = g w.val then (1 : ℂ) else 0) * cf a) : ℝ) : ℂ)
      = ∑ a ∈ S, ∑ b ∈ S, (cf a * star (cf b))
          * ((if val a = g w.val then (1 : ℂ) else 0)
              * (if val b = g w.val then (1 : ℂ) else 0)) := by
    intro w
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
    have hcj : starRingEnd ℂ ((if val b = g w.val then (1 : ℂ) else 0) * cf b)
        = (if val b = g w.val then (1 : ℂ) else 0) * star (cf b) := by
      rw [map_mul, starRingEnd_apply, starRingEnd_apply]
      by_cases hB : val b = g w.val
      · rw [if_pos hB, star_one]
      · rw [if_neg hB, star_zero]
    rw [hcj]
    ring
  -- (2)  the `w`-sum of the two indicators is the "same value" indicator — EXISTENCE gives the
  --      surviving term, INJECTIVITY kills the rest, and together they give exactly `1`.
  have count : ∀ a ∈ S, ∀ b ∈ S,
      (∑ w : Fin r, (if val a = g w.val then (1 : ℂ) else 0)
          * (if val b = g w.val then (1 : ℂ) else 0))
        = if val a = val b then (1 : ℂ) else 0 := by
    intro a ha b hb
    by_cases hab : val a = val b
    · obtain ⟨w0, hw0⟩ := hrep a ha
      rw [if_pos hab]
      refine (Finset.sum_eq_single_of_mem w0 (Finset.mem_univ w0) ?_).trans ?_
      · intro w _ hw
        have hne : ¬ (val a = g w.val) := fun hc => hw (hinj w w0 (hc.symm.trans hw0.symm))
        rw [if_neg hne, zero_mul]
      · rw [if_pos hw0.symm, if_pos (show val b = g w0.val from by rw [← hab]; exact hw0.symm),
          one_mul]
    · -- ⚠ the RHS is still an `ite`; `sum_eq_zero` cannot match it until `hab` collapses it,
      --   which is why the instance metavariable was stuck.
      rw [if_neg hab]
      refine Finset.sum_eq_zero (fun w _ => ?_)
      by_cases hA : val a = g w.val
      · have hB : ¬ (val b = g w.val) := fun hc => hab (hA.trans hc.symm)
        rw [if_neg hB, mul_zero]
      · rw [if_neg hA, zero_mul]
  -- (3)  assemble: expand, swap the `w` sum inwards, and count.
  symm
  rw [Finset.sum_congr rfl (fun w (_ : w ∈ (Finset.univ : Finset (Fin r))) => expand w),
    Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [← Finset.mul_sum, count a ha b hb]

/-! ### §8e  ★★★★★★★ STEP B — THE SHOR INSTANCE -/

/-- `(√2/2)^m · (√2/2)^m = 1/2^m` — the Hadamard layer's amplitude squared. -/
theorem sqrt2_half_pow_mul (m : Nat) :
    ((Real.sqrt 2 / 2 : ℂ)) ^ m * ((Real.sqrt 2 / 2 : ℂ)) ^ m = 1 / (2 ^ m : ℂ) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = (2 : ℂ) := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  have h1 : ((Real.sqrt 2 / 2 : ℂ)) * ((Real.sqrt 2 / 2 : ℂ)) = 1 / 2 := by
    rw [div_mul_div_comm, hs]
    norm_num
  rw [← mul_pow, h1, div_pow, one_pow]

/-- ★★ **THE STATE OF `qftInv_on_the_loop_output` IS THE PAIR-INDEXED KET.**  Nothing but
re-association: `Finset.sum_product` + `smul_smul` + `sqrt2_half_pow_mul`. -/
theorem shKet_eq (dim m bits N aa : Nat) :
    (∑ q ∈ Finset.range (2 ^ m) ×ˢ Finset.range (2 ^ m),
        shCoeff m q.1 q.2 • f_to_vec dim (shLabel m bits N aa q.1 q.2))
      = ∑ x ∈ Finset.range (2 ^ m), ((Real.sqrt 2 / 2 : ℂ)) ^ m •
          ∑ y ∈ Finset.range (2 ^ m),
            ((Real.sqrt 2 / 2 : ℂ) ^ m * ph (y * revN m x) m)
              • f_to_vec dim (mcpState m bits (revN m y) (modexpAcc m N aa m x)) := by
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [smul_smul]
  show shCoeff m x y • f_to_vec dim (shLabel m bits N aa x y) = _
  show ((1 / (2 ^ m : ℂ)) * ph (y * revN m x) m)
      • f_to_vec dim (mcpState m bits (revN m y) (modexpAcc m N aa m x)) = _
  rw [← sqrt2_half_pow_mul m, mul_assoc]

/-- ★★★★★★★ **STEP B — THE RECORD-BAND BORN READ OF `50_Shor.prog`'s OWN POST-IQFT STATE,
GROUPED BY FIBRE.**

The double sum over `(x,y) × (x',y')` collapses in three moves, each one an indicator of Step A:
  1. **dephasing** kills `y ≠ y'` (`shControl_agree_iff`);
  2. the **band** read pins `y = rev m v` (`shBand_iff`);
  3. what is left is the **Gram matrix of the `modexpAcc` fibres** (`shData_index_iff`), which
     `gram_eq_fibre_normSq` regroups over the orbit.

★ THE RIGHT-HAND SIDE IS LITERALLY THE LEFT-HAND SIDE OF `shorMarginal_eq_avg_qpe_prob`, at
`y := rev m v`. -/
theorem shorRecordRead_eq_fibre_sum (dim rec m bits N aa r v : Nat)
    (hord : Order aa r N) (hN : 1 < N) (hNb : N ≤ 2 ^ bits)
    (hbr : bits ≤ rec) (hdim : rec + m + m ≤ dim) (hv : v < 2 ^ m) :
    readsProb dim (rec + m) m v
        (c_eval (recLoop dim (rec + m) m)
          ((∑ q ∈ Finset.range (2 ^ m) ×ˢ Finset.range (2 ^ m),
              shCoeff m q.1 q.2 • f_to_vec dim (shLabel m bits N aa q.1 q.2))
            * (∑ q ∈ Finset.range (2 ^ m) ×ˢ Finset.range (2 ^ m),
              shCoeff m q.1 q.2 • f_to_vec dim (shLabel m bits N aa q.1 q.2))ᴴ))
      = ∑ w₀ : Fin r,
          ((Complex.normSq ((1 / (2 ^ m : ℂ)) *
              ∑ x ∈ Finset.range (2 ^ m),
                (if modexpAcc m N aa m x = aa ^ w₀.val % N then (1 : ℂ) else 0)
                  * ph (revN m v * revN m x) m) : ℝ) : ℂ) := by
  have hr : 0 < r := hord.1
  have hyv : revN m v ∈ Finset.range (2 ^ m) := Finset.mem_range.mpr (revN_lt m v)
  -- STEP A, at the pair family
  rw [readsProb_recLoop_pairs dim (rec + m) m v (Nat.le_add_left m rec) hdim
      (Finset.range (2 ^ m)) (Finset.range (2 ^ m)) (shCoeff m) (shLabel m bits N aa)
      (fun x _ y _ i _ => shLabel_record_clean m bits N aa rec x y i hbr)]
  -- (1) + (2)  the two inner sums collapse to `y' = y` and then to `y = rev m v`
  have key : ∀ x ∈ Finset.range (2 ^ m), ∀ y ∈ Finset.range (2 ^ m),
      (∑ x' ∈ Finset.range (2 ^ m), ∑ y' ∈ Finset.range (2 ^ m),
        (shCoeff m x y * star (shCoeff m x' y'))
          * ((if ∀ i, i < m → shLabel m bits N aa x y i = shLabel m bits N aa x' y' i
                then (1 : ℂ) else 0)
              * ((if ∀ i, i < m → shLabel m bits N aa x y i = Nat.testBit v i
                    then (1 : ℂ) else 0)
                  * (if funbool_to_nat dim (mvAll (rec + m) m (shLabel m bits N aa x y))
                        = funbool_to_nat dim (mvAll (rec + m) m (shLabel m bits N aa x' y'))
                      then (1 : ℂ) else 0))))
        = if y = revN m v then
            ∑ x' ∈ Finset.range (2 ^ m),
              (shCoeff m x (revN m v) * star (shCoeff m x' (revN m v)))
                * (if modexpAcc m N aa m x = modexpAcc m N aa m x' then (1 : ℂ) else 0)
          else 0 := by
    intro x hx y hy
    have hylt : y < 2 ^ m := Finset.mem_range.mp hy
    by_cases hyeq : y = revN m v
    · -- ⚠ do NOT `subst hyeq`: the rest of this branch is written in `y`, and substituting it
      --   away leaves every later reference dangling.  Rewrite the `ite` instead.
      rw [if_pos hyeq]
      refine Finset.sum_congr rfl (fun x' hx' => ?_)
      refine (Finset.sum_eq_single_of_mem y hy ?_).trans ?_
      · intro y' hy'mem hne
        have hy'lt : y' < 2 ^ m := Finset.mem_range.mp hy'mem
        have hnd : ¬ (∀ i, i < m → shLabel m bits N aa x y i = shLabel m bits N aa x' y' i) :=
          fun hc => hne ((shControl_agree_iff m bits (modexpAcc m N aa m x)
            (modexpAcc m N aa m x') y y' hylt hy'lt).mp hc).symm
        rw [if_neg hnd]
        ring
      · have hdeph : ∀ i, i < m → shLabel m bits N aa x y i = shLabel m bits N aa x' y i :=
          (shControl_agree_iff m bits (modexpAcc m N aa m x) (modexpAcc m N aa m x')
            y y hylt hylt).mpr rfl
        have hband : ∀ i, i < m → shLabel m bits N aa x y i = Nat.testBit v i :=
          (shBand_iff m bits (modexpAcc m N aa m x) y v hv).mpr
            (by rw [hyeq]; exact revN_revN m v hv)
        have hiff := shData_index_iff dim (rec + m) m bits (revN m y)
          (modexpAcc m N aa m x) (modexpAcc m N aa m x')
          (Nat.le_add_left m rec) hdim (by omega)
          (modexpAcc_lt_two_pow m N aa bits x hN hNb)
          (modexpAcc_lt_two_pow m N aa bits x' hN hNb)
        rw [if_pos hdeph, if_pos hband, one_mul, one_mul]
        by_cases hdiag :
            funbool_to_nat dim (mvAll (rec + m) m (shLabel m bits N aa x y))
              = funbool_to_nat dim (mvAll (rec + m) m (shLabel m bits N aa x' y))
        -- ⚠ the RHS still names `revN m v` where this branch works in `y`; `hyeq` closes the gap.
        · rw [if_pos hdiag, if_pos (hiff.mp hdiag), hyeq]
        · rw [if_neg hdiag, if_neg (fun hc => hdiag (hiff.mpr hc)), hyeq]
    · rw [if_neg hyeq]
      refine Finset.sum_eq_zero (fun x' _ => Finset.sum_eq_zero (fun y' _ => ?_))
      have hband : ¬ (∀ i, i < m → shLabel m bits N aa x y i = Nat.testBit v i) := by
        intro hc
        have hrv : revN m y = v := (shBand_iff m bits (modexpAcc m N aa m x) y v hv).mp hc
        have hyy := congrArg (revN m) hrv
        rw [revN_revN m y hylt] at hyy
        exact hyeq hyy
      rw [if_neg hband]
      ring
  rw [Finset.sum_congr rfl (fun x hx => Finset.sum_congr rfl (fun y hy => key x hx y hy))]
  rw [Finset.sum_congr rfl (fun x (_ : x ∈ Finset.range (2 ^ m)) =>
    (Finset.sum_eq_single_of_mem (revN m v) hyv (fun b _ hb => if_neg hb)).trans (if_pos rfl))]
  -- (3)  the fibre Gram identity
  have hrep : ∀ x ∈ Finset.range (2 ^ m),
      ∃ w : Fin r, aa ^ w.val % N = modexpAcc m N aa m x := by
    intro x _
    refine ⟨⟨revN m x % r, Nat.mod_lt _ hr⟩, ?_⟩
    show aa ^ (revN m x % r) % N = modexpAcc m N aa m x
    rw [modexpAcc_eq_pow_revN m N aa hN x]
    exact a_pow_mod_periodic_in_n aa N r (revN m x) hord.2.1
  have hinj : ∀ w w' : Fin r, aa ^ w.val % N = aa ^ w'.val % N → w = w' :=
    fun w w' hw => modmult_orbit_injective aa r N hord.1 hord.2.1 hord.2.2 hN hw
  rw [gram_eq_fibre_normSq (Finset.range (2 ^ m)) (fun x => shCoeff m x (revN m v))
      (fun x => modexpAcc m N aa m x) r (fun w => aa ^ w % N) hrep hinj]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hin : (∑ x ∈ Finset.range (2 ^ m),
        (if modexpAcc m N aa m x = aa ^ w.val % N then (1 : ℂ) else 0) * shCoeff m x (revN m v))
      = (1 / (2 ^ m : ℂ)) * ∑ x ∈ Finset.range (2 ^ m),
          (if modexpAcc m N aa m x = aa ^ w.val % N then (1 : ℂ) else 0)
            * ph (revN m v * revN m x) m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    show _ * ((1 / (2 ^ m : ℂ)) * ph (revN m v * revN m x) m) = _
    ring
  rw [hin]

/-- ★★★★★★★ **THE CAPSTONE OF THE LAST SUBSTANTIVE STEP — THE RECORD BAND OF THE REAL LOWERED
PROGRAM READS THE AVERAGE OF `r` IDEAL QPE PROBABILITIES.**

    Pr[ c[0,m) = v ]  =  (1/r) · ∑_{s<r} qpe_prob m (rev m v) (s/r)

Stated at the state `qftInv_on_the_loop_output` (`RowClose.lean:557`) leaves, composed with
`nparH_then_loop`'s amplitude, and at the record band `mpLoop_is_recLoop` proves the program's own
`measurePhase` call lowers to.

★ With this, `qpe_prob_at_s_closest_ge` (`QPEPeakBound.lean:61`) and `phi_n_over_n_lowerbound`
apply verbatim — both representation-independent — so the analytic tail is unchanged. -/
theorem shorRecordRead_eq_avg_qpe_prob (dim rec m bits N aa r v : Nat)
    (hord : Order aa r N) (hN : 1 < N) (hNb : N ≤ 2 ^ bits)
    (hbr : bits ≤ rec) (hdim : rec + m + m ≤ dim) (hv : v < 2 ^ m) :
    readsProb dim (rec + m) m v
        (c_eval (recLoop dim (rec + m) m)
          ((∑ x ∈ Finset.range (2 ^ m), ((Real.sqrt 2 / 2 : ℂ)) ^ m •
              ∑ y ∈ Finset.range (2 ^ m),
                ((Real.sqrt 2 / 2 : ℂ) ^ m * ph (y * revN m x) m)
                  • f_to_vec dim (mcpState m bits (revN m y) (modexpAcc m N aa m x)))
            * (∑ x ∈ Finset.range (2 ^ m), ((Real.sqrt 2 / 2 : ℂ)) ^ m •
              ∑ y ∈ Finset.range (2 ^ m),
                ((Real.sqrt 2 / 2 : ℂ) ^ m * ph (y * revN m x) m)
                  • f_to_vec dim (mcpState m bits (revN m y) (modexpAcc m N aa m x)))ᴴ))
      = (((1 / (r : ℝ)) * ∑ s : Fin r,
            qpe_prob m (revN m v) ((s.val : ℝ) / (r : ℝ)) : ℝ) : ℂ) := by
  rw [← shKet_eq dim m bits N aa,
    shorRecordRead_eq_fibre_sum dim rec m bits N aa r v hord hN hNb hbr hdim hv,
    ← shorMarginal_eq_avg_qpe_prob m N aa r (revN m v) hord hN,
    Complex.ofReal_sum]

/-- ★★★★★ **THE SAME NUMBER IN THE CORE'S OWN `outcomes` VOCABULARY.**  `bandReadsProb` at the
record wires `[rec+m, rec+2m)` — which is exactly the list `eventProb` builds, because
`shor_blockCtx_recBase` (`RequiresDecode.lean:939`) proves `c.recBase = rec + m` FROM the parse.
So this is the term the parsed `outcomes` column reads, not a re-spelling of it. -/
theorem shorBandRead_eq_avg_qpe_prob (dim rec m bits N aa r v : Nat)
    (hord : Order aa r N) (hN : 1 < N) (hNb : N ≤ 2 ^ bits)
    (hbr : bits ≤ rec) (hdim : rec + m + m ≤ dim) (hv : v < 2 ^ m) :
    bandReadsProb dim (FormalRV.QParamSpec.QParamSpec.Bridge.recWires (rec + m) m) v
        (c_eval (recLoop dim (rec + m) m)
          ((∑ x ∈ Finset.range (2 ^ m), ((Real.sqrt 2 / 2 : ℂ)) ^ m •
              ∑ y ∈ Finset.range (2 ^ m),
                ((Real.sqrt 2 / 2 : ℂ) ^ m * ph (y * revN m x) m)
                  • f_to_vec dim (mcpState m bits (revN m y) (modexpAcc m N aa m x)))
            * (∑ x ∈ Finset.range (2 ^ m), ((Real.sqrt 2 / 2 : ℂ)) ^ m •
              ∑ y ∈ Finset.range (2 ^ m),
                ((Real.sqrt 2 / 2 : ℂ) ^ m * ph (y * revN m x) m)
                  • f_to_vec dim (mcpState m bits (revN m y) (modexpAcc m N aa m x)))ᴴ))
      = (((1 / (r : ℝ)) * ∑ s : Fin r,
            qpe_prob m (revN m v) ((s.val : ℝ) / (r : ℝ)) : ℝ) : ℂ) := by
  rw [← FormalRV.QParamSpec.QParamSpec.Bridge.grover_readsProb_eq]
  exact shorRecordRead_eq_avg_qpe_prob dim rec m bits N aa r v hord hN hNb hbr hdim hv

#print axioms readsProb_outerOf
#print axioms readsProb_recLoop_labels
#print axioms readsProb_recLoop_pairs
#print axioms shControl_agree_iff
#print axioms shBand_iff
#print axioms shData_index_iff
#print axioms gram_eq_fibre_normSq
#print axioms shKet_eq
#print axioms shorRecordRead_eq_fibre_sum
#print axioms shorRecordRead_eq_avg_qpe_prob
#print axioms shorBandRead_eq_avg_qpe_prob

/-! ## §9 — the per-outcome probability the `.prog` row delivers, and its peak

`shorBandRead_eq_avg_qpe_prob` says the record-band read at outcome `v` is `(1/r)·∑ₛ qpe_prob`.
§9 packages that as a function of the outcome and gives it the two properties
`shor_bound_of_peak` asks for — non-negativity and the Dirichlet peak. -/

/-- the per-outcome probability the parsed `outcomes` column reads. -/
noncomputable def qpeAvg (m r x : Nat) : ℝ :=
  (1 / (r : ℝ)) * ∑ s : Fin r, qpe_prob m x ((s.val : ℝ) / (r : ℝ))

theorem qpeAvg_nonneg (m r x : Nat) : 0 ≤ qpeAvg m r x := by
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => ?_)
  exact Complex.normSq_nonneg _

/-- ★★★★★ **THE PEAK.**  Drop every term but `s = i` — they are non-negative — and apply
`qpe_prob_at_s_closest_ge`, the Dirichlet-kernel `4/π²` bound.  The surviving `1/r` is exactly the
`1/r` in `4/(π²·r)`, which is why the AVERAGE (not a single amplitude) is the right object. -/
theorem qpeAvg_peak (m r i : Nat) (hr : 0 < r) (hi : i < r) :
    qpeAvg m r (FormalRV.SQIRPort.s_closest m i r) ≥ 4 / (Real.pi ^ 2 * (r : ℝ)) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hsingle :
      qpe_prob m (FormalRV.SQIRPort.s_closest m i r) (((⟨i, hi⟩ : Fin r).val : ℝ) / (r : ℝ))
        ≤ ∑ s : Fin r, qpe_prob m (FormalRV.SQIRPort.s_closest m i r)
            ((s.val : ℝ) / (r : ℝ)) :=
    Finset.single_le_sum (f := fun s : Fin r =>
      qpe_prob m (FormalRV.SQIRPort.s_closest m i r) ((s.val : ℝ) / (r : ℝ)))
      (fun s _ => Complex.normSq_nonneg _) (Finset.mem_univ (⟨i, hi⟩ : Fin r))
  have hpeak : (4 : ℝ) / Real.pi ^ 2
      ≤ qpe_prob m (FormalRV.SQIRPort.s_closest m i r) ((i : ℝ) / (r : ℝ)) :=
    FormalRV.SQIRPort.qpe_prob_at_s_closest_ge m i r hr
  have hchain : (4 : ℝ) / Real.pi ^ 2
      ≤ ∑ s : Fin r, qpe_prob m (FormalRV.SQIRPort.s_closest m i r)
          ((s.val : ℝ) / (r : ℝ)) := le_trans hpeak hsingle
  rw [ge_iff_le, qpeAvg, show (4 : ℝ) / (Real.pi ^ 2 * (r : ℝ))
      = (1 / (r : ℝ)) * (4 / Real.pi ^ 2) by field_simp]
  exact mul_le_mul_of_nonneg_left hchain (by positivity)

#print axioms qpeAvg_nonneg
#print axioms qpeAvg_peak

end FormalRV.QParamSpec.CorpusShorRow.OutcomesOrbit
