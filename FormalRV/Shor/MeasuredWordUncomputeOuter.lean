/-
  FormalRV.Shor.MeasuredWordUncomputeOuter —
  ★★★★★★ **THE OFF-DIAGONAL (TWO-BRANCH) MEASURED WORD-UNCOMPUTE.**

  ## §0 THE MISSING RUNG, AND WHY IT BLOCKS A CAPSTONE

  `MeasuredLookupUncompute` tops out at `measWordUncompute_perfect`: a statement about a PURE
  density `ψψᴴ` for `ψ = Σ_{i∈s} αᵢ|gᵢ⟩`.  The measured-adder / measured-lookup physical skeletons
  are all phrased on the OFF-DIAGONAL outer product `|f₁⟩⟨f₂|` with two INDEPENDENT branches —
  `unaryQROMPosPhys_outer_on_clean`, `measANDNUncompute_outer`,
  `gidneyAdderMeasuredPhys_outer_on_encoded`, and the residual hypotheses `h_readclear` /
  `h_flagclear` of `GidneyModAddRegPhys.cGidneyModAddRegMeasuredPhysWithResiduals_outer`.

  `MeasuredANDNUncompute`'s own header names this exact asymmetry as a blocker that had a
  consequence rather than an aesthetic cost, and fixes it for the ANDN gate.  This file fixes it
  for the WORD uncompute:

      measBitUncompute_pure_step₂   — the two-branch channel plumbing (mirrors
                                      `measANDNUncompute_pure_step₂`, with the abstract fixup `P`);
      measBitUncompute_outer        — one word bit, off-diagonal;
      measWordUncompute_outer       — ★ the W-fold word clear, off-diagonal.

  ⚠ NO cross-branch agreement is required: `f₁` and `f₂` may hold DIFFERENT word values.  Each
  branch supplies its own `f_k (pos j) = φ j f_k`.  Coherence survives because the
  classically-controlled diagonal fixup `P j` makes both measurement outcomes land on the same
  cleaned state — the same mechanism `measANDNUncompute_outer` documents for the carry sites.

  ## §1 WHY THIS UNBLOCKS THE GIDNEY MEASURED CAPSTONE

  `GidneyModAddRegPhys`'s header classifies the read-word `mzList` as *"class (b): at fire time the
  read word holds the loaded BIASED ADDEND — a DATA WORD, **not an AND of live wires**"*, and
  therefore leaves it as the hypothesis `h_readclear`.

  ★ **THAT CLASSIFICATION IS TOO PESSIMISTIC.**  `ctrlMaskRead ctrl W` writes each read bit by a
  `CCX ctrl (srcA_idx ctrl i) (read_idx i)`, so `read_i = ctrl ∧ src_i`; and
  `GidneySubtractFixup.gidneyAdderMeasured_read` proves the measured adder PRESERVES the read
  register.  So at `mzList` time each read bit IS an AND of two wires that are still live.  Taking

      φ j f := f ctrl && f (srcA_idx ctrl j)          P j := BaseUCom.CZ ctrl (srcA_idx ctrl j)

  makes `hP` exactly `MeasuredANDUncompute.f_to_vec_CZ`, `hφ` immediate (read positions are
  disjoint from `ctrl`/`src`), and `hword` the preservation fact — so `measWordUncompute_outer`
  discharges `h_readclear` with a CONCRETE channel.  §2 of the consumer file does that.

  ⚠ This file states only the GENERIC rung.  The instantiation, its layout side conditions, and the
  flag site (class (d)) are separate — see the consumer.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Shor.MeasuredLookupUncompute
import FormalRV.Shor.MeasuredStageCoherence

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Shor.MeasuredWordUncomputeOuter

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Framework.BaseUCom (proj)
open FormalRV.Shor.MeasuredANDUncompute
open FormalRV.Shor.MeasuredLookupUncompute
open FormalRV.Shor.MeasuredStageCoherence (conj_outer_product₂ smul_outer_product₂)
open Matrix

/-! ## §2 THE TWO-BRANCH CHANNEL PLUMBING

Mirror of `measBitUncompute_pure_step` with `conj_outer_product₂` in place of
`conj_outer_product`, i.e. of `measANDNUncompute_pure_step₂` with the concrete `X;CZ;X` fixup
replaced by the abstract `P`.  Each branch's two measurement outcomes are supplied separately. -/

/-- **The one-qubit off-diagonal step.**  If on EACH side the two measurement outcomes both send
the vector to `(√2/2) • ψ'`, the step channel sends `ψ₁ψ₂ᴴ` exactly to `ψ₁'ψ₂'ᴴ`: the two
branches each contribute `1/2` and add. -/
theorem measBitUncompute_pure_step₂ {dim : Nat} (q : Nat) (P : BaseUCom dim)
    (ψ₁ ψ₂ ψ₁' ψ₂' : Matrix (Fin (2 ^ dim)) (Fin 1) ℂ)
    (h0₁ : proj q dim false * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₁)
            = (Real.sqrt 2 / 2 : ℂ) • ψ₁')
    (h1₁ : uc_eval (BaseUCom.X q : BaseUCom dim)
            * (uc_eval P
              * (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₁)))
            = (Real.sqrt 2 / 2 : ℂ) • ψ₁')
    (h0₂ : proj q dim false * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₂)
            = (Real.sqrt 2 / 2 : ℂ) • ψ₂')
    (h1₂ : uc_eval (BaseUCom.X q : BaseUCom dim)
            * (uc_eval P
              * (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₂)))
            = (Real.sqrt 2 / 2 : ℂ) • ψ₂') :
    c_eval (measBitUncompute dim q P) (ψ₁ * ψ₂ᴴ) = ψ₁' * ψ₂'ᴴ := by
  simp only [measBitUncompute, c_eval_useq, c_eval_meas, c_eval_embedU, c_eval_skip]
  rw [conj_outer_product₂ (uc_eval (BaseUCom.H q : BaseUCom dim)) ψ₁ ψ₂,
      conj_outer_product₂ (proj q dim true)
        (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₁)
        (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₂),
      conj_outer_product₂ (proj q dim false)
        (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₁)
        (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₂),
      conj_outer_product₂ (uc_eval P)
        (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₁))
        (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₂)),
      conj_outer_product₂ (uc_eval (BaseUCom.X q : BaseUCom dim))
        (uc_eval P * (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₁)))
        (uc_eval P * (proj q dim true * (uc_eval (BaseUCom.H q : BaseUCom dim) * ψ₂))),
      h0₁, h0₂, h1₁, h1₂, smul_outer_product₂, sqrt2_half_mul_star, ← add_smul]
  norm_num

/-! ## §3 ONE WORD BIT, OFF-DIAGONAL -/

/-- **One word bit, two independent branches.**  `|f₁⟩⟨f₂| ↦ |f₁ with q cleared⟩⟨f₂ with q cleared|`
provided each branch independently re-derives bit `q` as its phase predicate.  ⚠ `f₁ q` and `f₂ q`
may DIFFER. -/
theorem measBitUncompute_outer {dim : Nat} (q : Nat) (hq : q < dim)
    (P : BaseUCom dim) (φj : (Nat → Bool) → Bool)
    (hP : ∀ f, uc_eval P * f_to_vec dim f
            = (if φj f then (-1 : ℂ) else 1) • f_to_vec dim f)
    (hφ : ∀ f v, φj (update f q v) = φj f)
    (f₁ f₂ : Nat → Bool) (hf₁ : f₁ q = φj f₁) (hf₂ : f₂ q = φj f₂) :
    c_eval (measBitUncompute dim q P) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (update f₁ q false) * (f_to_vec dim (update f₂ q false))ᴴ :=
  measBitUncompute_pure_step₂ q P (f_to_vec dim f₁) (f_to_vec dim f₂)
    (f_to_vec dim (update f₁ q false)) (f_to_vec dim (update f₂ q false))
    (measAND_branch0_basis q hq f₁)
    (measBit_branch1_basis q hq P φj hP hφ f₁ hf₁)
    (measAND_branch0_basis q hq f₂)
    (measBit_branch1_basis q hq P φj hP hφ f₂ hf₂)

/-! ## §4 ★ THE W-FOLD WORD CLEAR, OFF-DIAGONAL -/

/-- ★★★★★★ **THE OFF-DIAGONAL MEASURED WORD-UNCOMPUTE.**  For two INDEPENDENT branches `f₁`, `f₂`
whose word bits each re-derive their own phase predicate,

    `c_eval (measWordUncompute dim pos P W) (|f₁⟩⟨f₂|) = |clearWord f₁⟩⟨clearWord f₂|`

— the whole `W`-bit word is released as `|0…0⟩` on both sides, with the off-diagonal coherence
intact and NO second lookup.

Induction over `W`, exactly as `measWordUncompute_perfect`: after the first `W` bits are cleared,
bit `W` still satisfies the per-qubit hypotheses on BOTH branches — its value is untouched by the
clearing (`clearWord_apply_ne`, positions distinct) and its predicate is word-independent
(`phase_clearWord`). -/
theorem measWordUncompute_outer {dim : Nat} (W : Nat)
    (pos : Nat → Nat) (P : Nat → BaseUCom dim) (φ : Nat → (Nat → Bool) → Bool)
    (hpos : ∀ j, j < W → pos j < dim)
    (hinj : ∀ j, j < W → ∀ k, k < W → j ≠ k → pos j ≠ pos k)
    (hP : ∀ j, j < W → ∀ f, uc_eval (P j) * f_to_vec dim f
            = (if φ j f then (-1 : ℂ) else 1) • f_to_vec dim f)
    (hφ : ∀ j, j < W → ∀ k, k < W → ∀ f v, φ j (update f (pos k) v) = φ j f)
    (f₁ f₂ : Nat → Bool)
    (hw₁ : ∀ j, j < W → f₁ (pos j) = φ j f₁)
    (hw₂ : ∀ j, j < W → f₂ (pos j) = φ j f₂) :
    c_eval (measWordUncompute dim pos P W) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (clearWord pos W f₁) * (f_to_vec dim (clearWord pos W f₂))ᴴ := by
  induction W with
  | zero => simp only [measWordUncompute, clearWord, c_eval_skip]
  | succ W ih =>
      have hIH := ih (fun j hj => hpos j (Nat.lt_succ_of_lt hj))
        (fun j hj k hk => hinj j (Nat.lt_succ_of_lt hj) k (Nat.lt_succ_of_lt hk))
        (fun j hj => hP j (Nat.lt_succ_of_lt hj))
        (fun j hj k hk => hφ j (Nat.lt_succ_of_lt hj) k (Nat.lt_succ_of_lt hk))
        (fun j hj => hw₁ j (Nat.lt_succ_of_lt hj))
        (fun j hj => hw₂ j (Nat.lt_succ_of_lt hj))
      simp only [measWordUncompute, c_eval_useq]
      rw [hIH]
      -- bit `W` on the word-cleared states: value untouched, predicate invariant
      have hval : ∀ f : Nat → Bool, (f (pos W) = φ W f) →
          clearWord pos W f (pos W) = φ W (clearWord pos W f) := by
        intro f hf
        rw [clearWord_apply_ne pos W f (pos W)
              (fun k hk => hinj W (Nat.lt_succ_self W) k (Nat.lt_succ_of_lt hk)
                (fun h => absurd h.symm (Nat.ne_of_lt hk))),
            phase_clearWord pos W (φ W)
              (fun k hk => hφ W (Nat.lt_succ_self W) k (Nat.lt_succ_of_lt hk)),
            hf]
      exact measBitUncompute_outer (pos W) (hpos W (Nat.lt_succ_self W)) (P W) (φ W)
        (hP W (Nat.lt_succ_self W)) (hφ W (Nat.lt_succ_self W) W (Nat.lt_succ_self W))
        (clearWord pos W f₁) (clearWord pos W f₂)
        (hval f₁ (hw₁ W (Nat.lt_succ_self W))) (hval f₂ (hw₂ W (Nat.lt_succ_self W)))

/-! ## §5 CONTROLS -/

/-- **CONTROL (1) — §4 SUBSUMES THE TREE'S DIAGONAL THEOREM.**  Setting `f₂ := f₁` reproduces
`measWordUncompute_basis` exactly.  A wrong branch pairing, a dropped `ᴴ`, or a mismatched
`clearWord` on one side would break this. -/
theorem outer_subsumes_the_basis_theorem {dim : Nat} (W : Nat)
    (pos : Nat → Nat) (P : Nat → BaseUCom dim) (φ : Nat → (Nat → Bool) → Bool)
    (hpos : ∀ j, j < W → pos j < dim)
    (hinj : ∀ j, j < W → ∀ k, k < W → j ≠ k → pos j ≠ pos k)
    (hP : ∀ j, j < W → ∀ f, uc_eval (P j) * f_to_vec dim f
            = (if φ j f then (-1 : ℂ) else 1) • f_to_vec dim f)
    (hφ : ∀ j, j < W → ∀ k, k < W → ∀ f v, φ j (update f (pos k) v) = φ j f)
    (f : Nat → Bool) (hf : ∀ j, j < W → f (pos j) = φ j f) :
    c_eval (measWordUncompute dim pos P W) (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      = f_to_vec dim (clearWord pos W f) * (f_to_vec dim (clearWord pos W f))ᴴ :=
  measWordUncompute_outer W pos P φ hpos hinj hP hφ f f hf hf

/-- **CONTROL (2) — THE TWO BRANCHES ARE GENUINELY INDEPENDENT.**  §4 is applied here at two
branches whose word bits DIFFER (`f₁` has the word bit set, `f₂` clear, because their `ctrl`-like
bit differs), so the theorem is not secretly a diagonal statement.  Layout: `dim = 2`, address
wire `0`, one word bit at wire `1`, `φ 0 f = f 0`, fixup `Z 0`. -/
theorem the_two_branches_may_differ :
    c_eval (measWordUncompute 2 (fun _ => 1) (fun _ => BaseUCom.Z 0) 1)
        (f_to_vec 2 (fun n => decide (n = 0) || decide (n = 1))
          * (f_to_vec 2 (fun _ => false))ᴴ)
      = f_to_vec 2 (clearWord (fun _ => 1) 1 (fun n => decide (n = 0) || decide (n = 1)))
        * (f_to_vec 2 (clearWord (fun _ => 1) 1 (fun _ => false)))ᴴ := by
  refine measWordUncompute_outer 1 (fun _ => 1) (fun _ => BaseUCom.Z 0) (fun _ f => f 0)
    (fun j _ => by norm_num) (fun j hj k hk hjk => absurd (by omega : j = k) hjk)
    (fun j _ f => f_to_vec_Z_uc_eval 2 0 (by norm_num) f)
    (fun j _ k _ f v => by simp)
    _ _ (fun j _ => by simp) (fun j _ => by simp)

end FormalRV.Shor.MeasuredWordUncomputeOuter
