/-
  FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel
  ══════════════════════════════════════════════════════════════════════
  ★★★★★★ **M4b — the four CHANNEL-side gadgets that carried no discharged anti-vacuity clause.**

  `hadamards`, `unaryQROMSegCoh`, `ge2021Unlookup`, `gMultiplyAddRwLoaded`.

  ## Why these four cannot be handled on the value rail

  All four reach `H` / `measure` / `cif`, so `Circ.denote` and `Circ.toGate` are statements about a
  DIFFERENT circuit: `Circ.toGate` sends `.H` to `.I` and `Coset/Bodies` §3c records exactly that for
  `hadamards`.  Their non-triviality therefore has to be stated on
  `Circ.toBaseCom` + `BaseCom.c_eval`.

  ## Why the measure is a COUNT and not a shape

  `SignedLoweringCert.comOps` counts `embedU`/`meas` LEAVES, so `Com.cskip` is 0 **and**
  `useq (useq cskip cskip) cskip` is 0 — which retires both retired shape tests at once
  (`comOps_kills_the_shape_tests`).  §0 adds the one measure `comOps` cannot supply: `comMeasCount`,
  the number of `Com.meas` leaves.  It is the measure that separates a CHANNEL from a UNITARY, and
  `comUnitary_eq_none_of_measCount` proves the separation is real — `SignedBasis.comUnitary` is
  `none` on anything this counter sees.

  ⇒ That is what refutes vacuity mode **V2** *on the object itself*: "a width-0 measured gadget lowers
  to a UNITARY" stops being a warning and becomes a proved, attributable control.

  ## What each section delivers

  | § | gadget | positive count | ATTRIBUTABLE control (the degenerate parameter) |
  |---|---|---|---|
  | 1 | `hadamards` | `comOps = n` H-leaves, ∀ `dim`/`off`/`env` | `n = 0` ⇒ lowering IS `Com.cskip`, `comOps = 0` |
  | 2 | `unaryQROMSegCoh` | release factor: `comOps = 7`, `comMeasCount = 2` ⇒ NOT unitary | `d = 0` ⇒ whole gadget is measurement-free AND `comUnitary` succeeds; and even at `d = 0`, `W > 0`, an all-zero table word gives `comOps = 0` |
  | 3 | `ge2021Unlookup` | measure sweep `comOps = 2W`, `comMeasCount = W`; reset sweep the same | `W = 0` ⇒ both sweeps are `Com.cskip` and `comUnitary` succeeds |
  | 4 | `gMultiplyAddRwLoaded` | count through one `instantiate` step, `comOps = Σ` per window | `numWinMul = 0` ⇒ `comOps = 0`; **and the RAW body admits no non-vacuous statement at all** (§4b) |

  ## ⚠ THE REFUTATION (§4b)

  `gMultiplyAddRwLoaded`'s shipped body is `forRange "k" 0 numWinMul (call "gLaRwAtLoaded" …)`.
  `Circ.toBaseCom` REFUSES `.call`, and the `forRange` arm folds seeded at `some Com.cskip`.  So the
  raw body's lowering is **`some Com.cskip` exactly when `numWinMul = 0` and `none` otherwise** —
  there is no parameter at which a raw `toBaseCom` statement about this gadget is both defined and
  non-empty.  That is vacuity mode V2 realised, not merely risked, and it is why §4c routes through
  `Circ.instantiate`.

  ## ⚠⚠ RESTATED 2026-08-13 — THE `numWinMul` PARAMETER SPLIT

  Every claim in §4 used to name `numWin` as this gadget's loop bound and as its degenerate
  parameter.  After the split (`GE2021Paper.lean:385-412`) `gMultiplyAddRwLoaded` takes EIGHTEEN
  parameters and its loop is bounded by `numWinMul`; `numWin` is read nowhere in the runway chain.
  So the old §4 named a parameter this gadget does not consult — at `fullEnvG` it runs 8 trips, not
  2.  The correction is a restatement with the true name and the true count, plus two new controls:
  `gma_params_length_is_eighteen` (the gate-5 arity fact, in kernel form) and
  `gma_raw_is_blind_to_numWin` (`numWin = 0` does NOT degenerate the loop), so the rename cannot be
  mistaken for cosmetics.

  ## ⚠ WHAT IS OWED, STATED AS A FIELD

  §4c's `hpass` — "the instantiated pass lowers" — is a HYPOTHESIS, not a discharge.  Discharging it
  needs the whole `gLaRwAtLoaded → gLaRunwayAt → {read, add, unlookup}` chain to be instantiated
  call-free at symbolic loop bounds, which `Circ.instantiate` cannot do (it unrolls
  `List.range (hi.eval env aenv - lo.eval env aenv)`, so a symbolic `W` never unrolls).
  §4d shows the rule FIRES — the hypothesis class is inhabited and the conclusion is then positive —
  so `hpass` is an open obligation, not an unsatisfiable one.

  Likewise §2: the shipped reader's body does NOT lower at `d ≥ 1` (`qrom_recursive_body_is_none`),
  because its then-branch contains the two self-recursive `.call`s.  §2's positive count is therefore
  about the RELEASE FACTOR of that branch — a factor of the shipped body, reached at every level of
  the recursion — and that limitation is stated rather than papered over.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.FoldAlgebra
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.MeasuredRelease
import FormalRV.Shor.ProgramAdapters.SignedLoweringCert
import FormalRV.Shor.ProgramAdapters.SignedCircBridge
import FormalRV.Shor.Program.GE2021IdealQFT
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.SignedTopLevel (comOps)
open FormalRV.Shor.ProgramAdapters.SignedBasis (comUnitary)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupFoldAlgebra
  (blockProd toBaseCom_forRange_blockProd)

set_option autoImplicit false

/-! ## §0. THE TWO COUNTS

`comOps` is reused verbatim from `SignedLoweringCert`.  `comMeasCount` is new and is the one this
milestone needs: `comOps` alone cannot tell a measured release from a unitary sweep. -/

/-- **Measurement leaves of a lowered program.**  `Com.meas` nodes only.

⚠ This is the measure that separates a CHANNEL from a UNITARY.  `comOps` cannot: a gadget whose
`measure`s have all been specialised away still has plenty of `embedU` leaves. -/
def comMeasCount {dim : Nat} : BaseCom dim → Nat
  | .cskip => 0
  | .useq a b => comMeasCount a + comMeasCount b
  | .embedU _ => 0
  | .meas _ a b => 1 + comMeasCount a + comMeasCount b

/-- Measurements are operations, so a positive measurement count is a positive op count. -/
theorem comMeasCount_le_comOps {dim : Nat} (C : BaseCom dim) : comMeasCount C ≤ comOps C := by
  induction C with
  | cskip => exact Nat.le_refl 0
  | useq a b iha ihb => exact Nat.add_le_add iha ihb
  | embedU _ => exact Nat.zero_le 1
  | meas _ a b iha ihb => exact Nat.add_le_add (Nat.add_le_add (Nat.le_refl 1) iha) ihb

/-- **★★★★★ THE SEPARATION IS REAL.**  A lowered program with a measurement leaf has NO composite
unitary — `SignedBasis.comUnitary` refuses it.

⇒ This is what turns "`0 < comMeasCount`" into the statement "this gadget is genuinely a channel",
and its contrapositive is the attributable control used in §2 and §3: at the degenerate parameter the
count is 0 and `comUnitary` SUCCEEDS, i.e. the measured gadget really has lowered to a unitary. -/
theorem comUnitary_eq_none_of_measCount {dim : Nat} :
    ∀ C : BaseCom dim, 0 < comMeasCount C → comUnitary C = none := by
  intro C
  induction C with
  | cskip => intro h; exact absurd h (Nat.lt_irrefl 0)
  | embedU _ => intro h; exact absurd h (Nat.lt_irrefl 0)
  | useq a b iha ihb =>
      intro h
      have h' : 0 < comMeasCount a + comMeasCount b := h
      show (match comUnitary a, comUnitary b with
            | some ua, some ub => some (UCom.seq ua ub)
            | _, _ => none) = none
      rcases Nat.eq_zero_or_pos (comMeasCount a) with ha | ha
      · have hb : 0 < comMeasCount b := by omega
        rw [ihb hb]
        cases comUnitary a <;> rfl
      · rw [iha ha]
  | meas _ a b _ _ => intro _; rfl

/-- **★ THE CONVERSE DIRECTION** — a measurement-free lowering DOES have a composite unitary, so the
control used in §2 and §3 ("at the degenerate parameter the gadget is a unitary") is exhibitable and
not merely an absence. -/
theorem comUnitary_isSome_of_measCount_zero {dim : Nat} :
    ∀ C : BaseCom dim, comMeasCount C = 0 → (comUnitary C).isSome = true := by
  intro C
  induction C with
  | cskip => intro _; rfl
  | embedU _ => intro _; rfl
  | useq a b iha ihb =>
      intro h
      have h' : comMeasCount a + comMeasCount b = 0 := h
      obtain ⟨ua, hua⟩ := Option.isSome_iff_exists.mp (iha (by omega))
      obtain ⟨ub, hub⟩ := Option.isSome_iff_exists.mp (ihb (by omega))
      show (match comUnitary a, comUnitary b with
            | some ua, some ub => some (UCom.seq ua ub)
            | _, _ => none).isSome = true
      rw [hua, hub]
      rfl
  | meas _ a b _ _ =>
      intro h
      have h' : 1 + comMeasCount a + comMeasCount b = 0 := h
      omega

/-- **★ AND THE COUNTER IS NOT A WALL** — a genuine measurement leaf scores 1. -/
theorem comMeasCount_positive_on_a_measurement {dim : Nat} (n : Nat) (a b : BaseCom dim) :
    0 < comMeasCount (Com.meas n a b) := by
  show 0 < 1 + comMeasCount a + comMeasCount b
  omega

/-- ⚠★★★ **THE COUNTER RETIRES THE SHAPE TESTS TOO.**  A nested `useq` of `cskip`s has a `useq` head
and is `≠ Com.cskip`, and scores 0 on BOTH counters. -/
theorem counts_kill_the_shape_tests {dim : Nat} :
    comOps (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom dim) = 0
      ∧ comMeasCount (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom dim) = 0
      ∧ (Com.useq (Com.useq Com.cskip Com.cskip) Com.cskip : BaseCom dim) ≠ Com.cskip := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  simp at h

/-! ### §0b. THE COUNTS OF A `blockProd` — every `forRange` lowering in this file is one -/

theorem comOps_foldl_useq {dim : Nat} (f : Nat → BaseCom dim) (l : List Nat) :
    ∀ acc : BaseCom dim,
      comOps (l.foldl (fun a k => Com.useq a (f k)) acc)
        = comOps acc + (l.map (fun k => comOps (f k))).sum := by
  induction l with
  | nil => intro acc; simp
  | cons k l ih =>
      intro acc
      have hh : comOps (Com.useq acc (f k)) = comOps acc + comOps (f k) := rfl
      show comOps (l.foldl (fun a k => Com.useq a (f k)) (Com.useq acc (f k))) = _
      rw [ih (Com.useq acc (f k)), hh, List.map_cons, List.sum_cons]
      omega

theorem comMeasCount_foldl_useq {dim : Nat} (f : Nat → BaseCom dim) (l : List Nat) :
    ∀ acc : BaseCom dim,
      comMeasCount (l.foldl (fun a k => Com.useq a (f k)) acc)
        = comMeasCount acc + (l.map (fun k => comMeasCount (f k))).sum := by
  induction l with
  | nil => intro acc; simp
  | cons k l ih =>
      intro acc
      have hh : comMeasCount (Com.useq acc (f k))
          = comMeasCount acc + comMeasCount (f k) := rfl
      show comMeasCount (l.foldl (fun a k => Com.useq a (f k)) (Com.useq acc (f k))) = _
      rw [ih (Com.useq acc (f k)), hh, List.map_cons, List.sum_cons]
      omega

/-- **★★★ THE OP COUNT OF A SWEEP IS THE SUM OF ITS CELLS' COUNTS.** -/
theorem comOps_blockProd {dim : Nat} (f : Nat → BaseCom dim) (l : List Nat) :
    comOps (blockProd f l) = (l.map (fun k => comOps (f k))).sum := by
  show comOps (l.foldl (fun a k => Com.useq a (f k)) Com.cskip) = _
  rw [comOps_foldl_useq f l Com.cskip]
  show 0 + _ = _
  omega

/-- **★★★ …and so is the measurement count.** -/
theorem comMeasCount_blockProd {dim : Nat} (f : Nat → BaseCom dim) (l : List Nat) :
    comMeasCount (blockProd f l) = (l.map (fun k => comMeasCount (f k))).sum := by
  show comMeasCount (l.foldl (fun a k => Com.useq a (f k)) Com.cskip) = _
  rw [comMeasCount_foldl_useq f l Com.cskip]
  show 0 + _ = _
  omega

theorem sum_map_const (l : List Nat) (c : Nat) : (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; ring

/-- Summing an indicator counts the survivors of the corresponding filter. -/
theorem sum_map_ite (p : Nat → Bool) (l : List Nat) :
    (l.map (fun k => if p k then 1 else 0)).sum = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
      cases h : p a
      · simp
      · simp; omega

/-- A sweep whose cells are all measurement-free has a composite unitary. -/
theorem comUnitary_blockProd_isSome {dim : Nat} (f : Nat → BaseCom dim) (l : List Nat)
    (hf : ∀ k, comMeasCount (f k) = 0) : (comUnitary (blockProd f l)).isSome = true :=
  comUnitary_isSome_of_measCount_zero _ (by
    rw [comMeasCount_blockProd]
    simp only [hf]
    rw [sum_map_const]
    omega)

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.comMeasCount_le_comOps
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.comUnitary_eq_none_of_measCount
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.comUnitary_isSome_of_measCount_zero
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.comMeasCount_positive_on_a_measurement
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.counts_kill_the_shape_tests
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.comOps_blockProd
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.comMeasCount_blockProd
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.comUnitary_blockProd_isSome
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.sum_map_ite
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.comOps_foldl_useq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.comMeasCount_foldl_useq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.sum_map_const

/-! ## §1. ★★★★★ `hadamards` — the count, and the width-0 control

⚠ `Coset/Bodies.hadamardsBody` is the same term; it is transcribed here rather than imported because
`Coset/Bodies.lean` is under concurrent edit in this session and this module must not depend on it.
The transcription is anchored to the SHIPPED entry of `idealEnv` by `rfl` in
`hadamards_is_the_ideal_program_s`, which is the control that makes the duplication harmless: edit the
gadget and this file fails. -/

/-- The shipped `npar_H` sweep, transcribed.  ⚠ Anchored below. -/
def hadamardsSweep (baseE nE : GExpr) : Circ :=
  Circ.forRange "i" (.lit 0) nE (Circ.H (.add baseE (.var "i")))

/-- ⚠★★★ **THE ANCHOR** — `hadamardsSweep` IS the ideal-QFT program's own `hadamards`.

`idealEnv` PREPENDS four gadgets to `GE2021Paper.env` and `GadgetEnv.find` is `List.find?`, so a name
defined twice resolves to the new one.  This `rfl` reads `idealEnv`, not the sibling library. -/
theorem hadamards_is_the_ideal_program_s :
    ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "hadamards").map (·.body))
      = some (hadamardsSweep (.var "base") (.var "n")) := rfl

/-- **The lowering**: the sweep is a `blockProd` of genuine `embedU (H …)` cells.

`hbase` says the base expression does not depend on the loop variable — true at every call site,
where it is a plain `.var`.  Without it the "base" could differ per bit and the count below would not
be counting one register. -/
theorem hadamardsSweep_toBaseCom (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (baseE nE : GExpr) (base : Nat)
    (hbase : ∀ k, baseE.eval (("i", k) :: env) aenv = base) :
    (hadamardsSweep baseE nE).toBaseCom aenv dim env off
      = some (blockProd (fun k => Com.embedU (BaseUCom.H (off + (base + k))))
          (List.range (nE.eval env aenv - (GExpr.lit 0).eval env aenv))) := by
  refine toBaseCom_forRange_blockProd aenv env off "i" (.lit 0) nE _ _ (fun k => ?_)
  show some (Com.embedU (BaseUCom.H (off
      + (GExpr.add baseE (GExpr.var "i")).eval (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv)))
    = _
  have hi : (GExpr.var "i").eval (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv = k := by
    show (((("i", (GExpr.lit 0).eval env aenv + k) :: env).find?
      (fun p => p.1 == "i")).map (·.2)).getD 0 = k
    simp
    rfl
  show some (Com.embedU (BaseUCom.H (off
      + (baseE.eval (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv
        + (GExpr.var "i").eval (("i", (GExpr.lit 0).eval env aenv + k) :: env) aenv)))) = _
  rw [hi, hbase]

/-- **★★★★★★ THE COUNT.**  At EVERY `dim`, `aenv`, `env`, `off` and every loop bound, the shipped
Hadamard sweep lowers to a `BaseCom` with **exactly `n` operation leaves and no measurement**.

⇒ `comOps = n` is a COUNT, not a shape: it is 0 on `Com.cskip` and on every `useq` chain of `cskip`s,
so it cannot be satisfied by the two retired shape tests (`counts_kill_the_shape_tests`).

⇒ `comMeasCount = 0` is the honest classification: `hadamards` is a CHANNEL gadget because of `H`,
not because of measurement, and its lowering is a genuine unitary — which is precisely why the value
rails (`Circ.denote`, `Circ.toGate`) delete it instead of refusing it. -/
theorem hadamards_lowers_with_op_count (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (baseE nE : GExpr) (base : Nat)
    (hbase : ∀ k, baseE.eval (("i", k) :: env) aenv = base) :
    ∃ C : BaseCom dim, (hadamardsSweep baseE nE).toBaseCom aenv dim env off = some C
      ∧ comOps C = nE.eval env aenv
      ∧ comMeasCount C = 0 := by
  refine ⟨_, hadamardsSweep_toBaseCom dim aenv env off baseE nE base hbase, ?_, ?_⟩
  · rw [comOps_blockProd]
    have h1 : ∀ k, comOps (Com.embedU (BaseUCom.H (off + (base + k))) : BaseCom dim) = 1 :=
      fun _ => rfl
    simp only [h1]
    rw [sum_map_const, List.length_range]
    show (nE.eval env aenv - 0) * 1 = _
    omega
  · rw [comMeasCount_blockProd]
    have h0 : ∀ k, comMeasCount (Com.embedU (BaseUCom.H (off + (base + k))) : BaseCom dim) = 0 :=
      fun _ => rfl
    simp only [h0]
    rw [sum_map_const]
    omega

/-- ⚠★★★★★ **THE ATTRIBUTABLE CONTROL — V2, at width 0.**

At `n = 0` the shipped sweep lowers to `Com.cskip` ITSELF: not merely a term with count 0, but the
empty program.  `toBaseCom`'s `forRange` arm folds seeded at `some Com.cskip`, so an empty range never
visits the body and every H disappears.

⇒ The control FAILS for the stated reason and only for it: the degenerate parameter is the loop bound,
and `hadamards_count_is_zero_exactly_at_width_zero` shows no other parameter can produce it. -/
theorem hadamards_at_width_zero_is_cskip (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (baseE : GExpr) :
    (hadamardsSweep baseE (.lit 0)).toBaseCom aenv dim env off = some (Com.cskip : BaseCom dim)
      ∧ comOps (Com.cskip : BaseCom dim) = 0 := ⟨rfl, rfl⟩

/-- ★★★★★ **…AND WIDTH 0 IS THE ONLY DEGENERACY.**  The op count is zero *iff* the register is empty.

⇒ This is what makes §1 non-vacuous rather than merely true: for every positive width the lowered
program has strictly positive `comOps`, and the base wire, the offset, the dimension and the
environment are all irrelevant to that. -/
theorem hadamards_count_is_zero_exactly_at_width_zero (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (baseE : GExpr) (base : Nat)
    (hbase : ∀ k, baseE.eval (("i", k) :: env) aenv = base) (n : Nat) :
    ∃ C : BaseCom dim, (hadamardsSweep baseE (.lit n)).toBaseCom aenv dim env off = some C
      ∧ comOps C = n ∧ (comOps C = 0 ↔ n = 0) := by
  obtain ⟨C, hC, hops, _⟩ :=
    hadamards_lowers_with_op_count dim aenv env off baseE (.lit n) base hbase
  have hn : (GExpr.lit n).eval env aenv = n := rfl
  rw [hn] at hops
  exact ⟨C, hC, hops, by rw [hops]⟩

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.hadamards_is_the_ideal_program_s
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.hadamardsSweep_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.hadamards_lowers_with_op_count
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.hadamards_at_width_zero_is_cskip
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.hadamards_count_is_zero_exactly_at_width_zero

/-! ## §1b. TWO STRUCTURAL FACTS ABOUT `.seq` AND `.call`

Used by §3 and §4 to state — rather than to hide — the fact that a body containing an un-inlined
`Circ.call` has NO lowering at all. -/

theorem call_toBaseCom_none {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (n : String) (args : List GExpr) :
    (Circ.call n args MapExpr.idM).toBaseCom aenv dim env off = none := rfl

theorem seq_toBaseCom_left_none {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (a b : Circ) (ha : a.toBaseCom aenv dim env off = none) :
    (Circ.seq a b).toBaseCom aenv dim env off = none := by
  show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = none
  rw [ha]

theorem seq_toBaseCom_right_none {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (a b : Circ) (hb : b.toBaseCom aenv dim env off = none) :
    (Circ.seq a b).toBaseCom aenv dim env off = none := by
  show (match a.toBaseCom aenv dim env off, b.toBaseCom aenv dim env off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = none
  rw [hb]
  cases a.toBaseCom aenv dim env off <;> rfl

/-! ## §3. ★★★★★★ `ge2021Unlookup` — the measured √-unlookup

⚠ This gadget is one of GE2021's four MEASURED gadgets (`GadgetLedger` header), so its anti-vacuity
must show a MEASUREMENT survives the lowering — a `comOps` count alone would be satisfied by a sweep
of unitaries.  §3 uses `comMeasCount`, and the control at `W = 0` shows the failure mode named in the
milestone actually occurs: **the measured gadget lowers to a unitary.** -/

/-- The shipped body, read out of `idealEnv` — never transcribed. -/
def unlkShippedBody : Circ :=
  ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "ge2021Unlookup").map (·.body)).getD Circ.skip

/-- Factor 1 of the shipped seven — the X-basis measurement sweep. -/
def unlkFactor1 : Circ := match unlkShippedBody with | .seq a _ => a | c => c

/-- Everything after factor 1. -/
def unlkRest : Circ := match unlkShippedBody with | .seq _ b => b | c => c

/-- Factor 2 of the shipped seven — the low power-product CALL. -/
def unlkFactor2 : Circ := match unlkRest with | .seq a _ => a | c => c

/-- Factor 7 of the shipped seven — the outcome-conditioned reset sweep. -/
def unlkFactor7 : Circ :=
  match unlkShippedBody with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ r))))) => r
  | c => c

/-- ⚠★★★ **THE ANCHORS.**  Factor 1 IS `unlkMeasureAll`, factor 7 IS `unlkResetAll`, and factor 2 is a
`Circ.call`.  All three `rfl` against `idealEnv` — the ideal-QFT program's own environment, not the
sibling library `MeasuredRelease.ge2021Unlookup_shape` reads. -/
theorem unlk_factors_are_the_ideal_program_s :
    unlkShippedBody = Circ.seq unlkFactor1 unlkRest
    ∧ unlkFactor1 = FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.unlkMeasureAll
        (.var "W") (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride")
    ∧ unlkFactor7 = FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.unlkResetAll
        (.var "W") (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride")
    ∧ (∃ args, unlkRest = Circ.seq (Circ.call "powerProduct" args MapExpr.idM) (match unlkRest with
        | .seq _ b => b | c => c)) :=
  ⟨rfl, rfl, rfl, _, rfl⟩

/-- The gadget's parameter list, so `unlkEnv` below is the environment a `.call` really produces
(`beta_call_instantiate_toBaseCom` binds `params.zip args`). -/
theorem unlk_params_are_the_shipped_ones :
    ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "ge2021Unlookup").map (·.params))
      = some ["W", "posBase", "posStride", "segLen", "segStride", "w", "addrBase", "ppLow",
              "ppHigh", "tOff"] := rfl

/-- The call environment, in the shipped parameter order, over an ARBITRARY outer scope.

⚠ `rest` is what makes this the environment a real `.call` produces:
`beta_call_instantiate_toBaseCom` binds `d.params.zip (args.map eval) ++ env`, and every theorem
below is ∀-`rest`.  A version pinned at `rest = []` would be a theorem about a call made from an
empty scope, which no call site in the program is.

⚠★★★ `tOff` IS THE TENTH ENTRY (2026-08-12).  The gadget gained a table-slice parameter, and this
environment claims to be "the environment a `.call` really produces" — so it has to bind all ten.
Leaving it out would not have broken a single theorem below (they are all ∀-`rest`, and the slice
would simply have come from `rest` or defaulted to `0`), which is exactly why it has to be checked
against `unlk_params_are_the_shipped_ones` rather than by whether the file compiles. -/
def unlkEnv (W posBase posStride segLen segStride w addrBase ppLow ppHigh tOff : Nat)
    (rest : VarEnv) : VarEnv :=
  [("W", W), ("posBase", posBase), ("posStride", posStride), ("segLen", segLen),
   ("segStride", segStride), ("w", w), ("addrBase", addrBase), ("ppLow", ppLow),
   ("ppHigh", ppHigh), ("tOff", tOff)] ++ rest

/-- The output wire of bit `k`, segment-major, as the shipped gadget spells it. -/
def unlkWirePos (posBase posStride segLen segStride k : Nat) : Nat :=
  posBase + segStride * (k / segLen) + posStride * (k % segLen)

/-- The measurement sweep's per-bit cell, as `toBaseCom` emits it: an `H` and a genuine `Com.meas`. -/
noncomputable def unlkMeasCell (dim off posBase posStride segLen segStride : Nat) (k : Nat) :
    BaseCom dim :=
  Com.useq (Com.embedU (BaseUCom.H (off + unlkWirePos posBase posStride segLen segStride (0 + k))))
    (Com.meas (off + unlkWirePos posBase posStride segLen segStride (0 + k)) Com.cskip Com.cskip)

/-- The reset sweep's per-bit cell: a `Com.meas` whose 1-branch is the `X` fixup. -/
noncomputable def unlkResetCell (dim off posBase posStride segLen segStride : Nat) (k : Nat) :
    BaseCom dim :=
  Com.meas (off + unlkWirePos posBase posStride segLen segStride (0 + k))
    (Com.embedU (BaseUCom.X (off + unlkWirePos posBase posStride segLen segStride (0 + k))))
    Com.cskip

theorem unlkFactor1_toBaseCom (dim : Nat) (aenv : ArrEnv) (off : Nat)
    (W posBase posStride segLen segStride w addrBase ppLow ppHigh tOff : Nat) (rest : VarEnv) :
    unlkFactor1.toBaseCom aenv dim
        (unlkEnv W posBase posStride segLen segStride w addrBase ppLow ppHigh tOff rest) off
      = some (blockProd (unlkMeasCell dim off posBase posStride segLen segStride)
          (List.range W)) :=
  toBaseCom_forRange_blockProd aenv _ off "i" (.lit 0) (.var "W") _ _ (fun _ => rfl)

theorem unlkFactor7_toBaseCom (dim : Nat) (aenv : ArrEnv) (off : Nat)
    (W posBase posStride segLen segStride w addrBase ppLow ppHigh tOff : Nat) (rest : VarEnv) :
    unlkFactor7.toBaseCom aenv dim
        (unlkEnv W posBase posStride segLen segStride w addrBase ppLow ppHigh tOff rest) off
      = some (blockProd (unlkResetCell dim off posBase posStride segLen segStride)
          (List.range W)) :=
  toBaseCom_forRange_blockProd aenv _ off "i" (.lit 0) (.var "W") _ _ (fun _ => rfl)

/-- **★★★★★★ THE MEASUREMENT SURVIVES — `W` OF THEM.**

The shipped unlookup's X-basis measurement sweep lowers, at EVERY `dim`, `aenv`, `off` and every
layout, to a `BaseCom` with `2W` operation leaves of which `W` are genuine `Com.meas` nodes.  The
reset sweep does the same.

⇒ `0 < W` therefore forces `comUnitary = none`: the lowering is NOT conjugation by any unitary.  This
is the clause the density rail exists to carry and that no `applyNat` / `toGate` statement about this
gadget could ever express. -/
theorem unlookup_sweeps_are_genuinely_measured (dim : Nat) (aenv : ArrEnv) (off : Nat)
    (W posBase posStride segLen segStride w addrBase ppLow ppHigh tOff : Nat) (rest : VarEnv) :
    (∃ C : BaseCom dim,
      unlkFactor1.toBaseCom aenv dim
          (unlkEnv W posBase posStride segLen segStride w addrBase ppLow ppHigh tOff rest) off = some C
      ∧ comOps C = 2 * W ∧ comMeasCount C = W ∧ (0 < W → comUnitary C = none))
    ∧ (∃ C : BaseCom dim,
      unlkFactor7.toBaseCom aenv dim
          (unlkEnv W posBase posStride segLen segStride w addrBase ppLow ppHigh tOff rest) off = some C
      ∧ comOps C = 2 * W ∧ comMeasCount C = W ∧ (0 < W → comUnitary C = none)) := by
  have hops2 : ∀ (f : Nat → BaseCom dim), (∀ k, comOps (f k) = 2) →
      comOps (blockProd f (List.range W)) = 2 * W := by
    intro f hf
    rw [comOps_blockProd]
    simp only [hf]
    rw [sum_map_const, List.length_range]
    omega
  have hms1 : ∀ (f : Nat → BaseCom dim), (∀ k, comMeasCount (f k) = 1) →
      comMeasCount (blockProd f (List.range W)) = W := by
    intro f hf
    rw [comMeasCount_blockProd]
    simp only [hf]
    rw [sum_map_const, List.length_range]
    omega
  constructor
  · refine ⟨_, unlkFactor1_toBaseCom dim aenv off W posBase posStride segLen segStride w
      addrBase ppLow ppHigh tOff rest, hops2 _ (fun _ => rfl), ?_, ?_⟩
    · exact hms1 _ (fun _ => rfl)
    · intro hW
      exact comUnitary_eq_none_of_measCount _ (by rw [hms1 _ (fun _ => rfl)]; exact hW)
  · refine ⟨_, unlkFactor7_toBaseCom dim aenv off W posBase posStride segLen segStride w
      addrBase ppLow ppHigh tOff rest, hops2 _ (fun _ => rfl), ?_, ?_⟩
    · exact hms1 _ (fun _ => rfl)
    · intro hW
      exact comUnitary_eq_none_of_measCount _ (by rw [hms1 _ (fun _ => rfl)]; exact hW)

/-- ⚠★★★★★★ **THE ATTRIBUTABLE CONTROL — V2 EXACTLY AS NAMED: at `W = 0` THE MEASURED GADGET LOWERS
TO A UNITARY.**

Both sweeps become `Com.cskip`, whose `comMeasCount` is 0 and whose `comUnitary` SUCCEEDS with
`BaseUCom.SKIP`.  So a statement of the form "the unlookup's lowering is a channel" is content-free at
zero output width, and the parameter responsible is the output width alone — nothing else in the
ten-parameter layout can produce it (`unlookup_sweeps_are_genuinely_measured` gives `comMeasCount = W`
for every layout).

⇒ The control FAILS for the stated reason, which is what makes it attributable. -/
theorem unlookup_at_zero_width_lowers_to_a_unitary (dim : Nat) (aenv : ArrEnv) (off : Nat)
    (posBase posStride segLen segStride w addrBase ppLow ppHigh tOff : Nat) (rest : VarEnv) :
    unlkFactor1.toBaseCom aenv dim
        (unlkEnv 0 posBase posStride segLen segStride w addrBase ppLow ppHigh tOff rest) off
      = some (Com.cskip : BaseCom dim)
    ∧ unlkFactor7.toBaseCom aenv dim
        (unlkEnv 0 posBase posStride segLen segStride w addrBase ppLow ppHigh tOff rest) off
      = some (Com.cskip : BaseCom dim)
    ∧ comMeasCount (Com.cskip : BaseCom dim) = 0
    ∧ comUnitary (Com.cskip : BaseCom dim) = some BaseUCom.SKIP := ⟨rfl, rfl, rfl, rfl⟩

/-- ⚠★★★★★ **THE HONEST LIMITATION, AS A THEOREM: THE WHOLE SHIPPED BODY HAS NO LOWERING.**

Five of the shipped seven factors are `Circ.call`, and `Circ.toBaseCom`'s `.call` arm is `none`
(`GateLangLower.lean:148`).  So at EVERY `dim`, `aenv`, `env` and `off` the raw body lowers to `none`,
and §3's counts are necessarily statements about the two call-free FACTORS, not about the composite.

⇒ Any whole-gadget channel claim has to go through `Circ.instantiate` first
(`CallFactorsLower.frozen_call_lowers`).  Recorded as a theorem so the scope of §3 cannot be
overstated by a reader. -/
theorem unlookup_whole_body_does_not_lower (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    unlkShippedBody.toBaseCom aenv dim env off = (none : Option (BaseCom dim)) := by
  show (Circ.seq unlkFactor1 unlkRest).toBaseCom aenv dim env off = none
  refine seq_toBaseCom_right_none aenv env off _ _ ?_
  show (Circ.seq (Circ.call "powerProduct"
      [.div (.var "w") (.lit 2), .var "addrBase", .var "ppLow"] MapExpr.idM)
    (match unlkRest with | .seq _ b => b | c => c)).toBaseCom aenv dim env off = none
  exact seq_toBaseCom_left_none aenv env off _ _ rfl

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.call_toBaseCom_none
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.seq_toBaseCom_left_none
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.seq_toBaseCom_right_none
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.unlk_factors_are_the_ideal_program_s
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.unlk_params_are_the_shipped_ones
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.unlkFactor1_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.unlkFactor7_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.unlookup_sweeps_are_genuinely_measured
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.unlookup_at_zero_width_lowers_to_a_unitary
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.unlookup_whole_body_does_not_lower

/-! ## §2. ★★★★★★ `unaryQROMSegCoh` — the self-recursive coherent QROM read

The gadget is `ite (d ≠ 0) ⟨recursive node⟩ ⟨leaf read⟩`, so its degenerate parameter is the recursion
DEPTH and the control belongs at `d = 0`, exactly as the milestone specifies.

⚠ Two independent degeneracies live here, and §2 proves both:
* **`d = 0`** — the gadget lowers to a MEASUREMENT-FREE `BaseCom` whose `comUnitary` succeeds.  The
  measured reader really does become a unitary at depth 0.
* **`d = 0` with an ALL-ZERO table word** — the count drops to 0 at EVERY output width `W`, because
  the leaf's cell is `ite (bit of T) (CX …) skip` and an unset bit emits `Circ.skip`.  So width alone
  does not certify non-emptiness for this gadget; the TABLE does.  That second control was not
  anticipated by the vacuity list and is the one a `W > 0` side condition would have missed. -/

/-- The shipped body of the corrected reader, read out of `idealEnv`. -/
def qromShippedBody : Circ :=
  ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "unaryQROMSegCoh").map (·.body)).getD
    Circ.skip

/-- The recursive branch, taken when `d ≠ 0`. -/
def qromThen : Circ := match qromShippedBody with | .ite _ t _ => t | c => c

/-- The leaf branch, taken when `d = 0`. -/
def qromElse : Circ := match qromShippedBody with | .ite _ _ e => e | c => c

def qromThenHead : Circ := match qromThen with | .seq a _ => a | c => c
def qromThenRest : Circ := match qromThen with | .seq _ b => b | c => c
def qromThenCall : Circ := match qromThenRest with | .seq a _ => a | c => c
def qromThenTail : Circ := match qromThenRest with | .seq _ b => b | c => c

/-- The node's RELEASE — Gidney's X-basis AND-uncompute, the last of the six factors. -/
def qromRelease : Circ :=
  match qromThen with
  | .seq _ (.seq _ (.seq _ (.seq _ (.seq _ r)))) => r
  | c => c

/-- ⚠★★★★ **THE ANCHORS.**  The shipped body IS the `d ≠ 0` guard over these two branches, its
recursive branch's second factor IS a self-recursive `Circ.call`, and its release IS
`measStep ∘ czBody` — the object `MeasuredRelease.andRelease_c_equiv_measANDUncompute` is about.

All `rfl` against `idealEnv`. -/
theorem qrom_is_the_ideal_program_s :
    qromShippedBody = Circ.ite (GPred.nonzero (.var "d")) qromThen qromElse
    ∧ qromThen = Circ.seq qromThenHead qromThenRest
    ∧ qromThenRest = Circ.seq qromThenCall qromThenTail
    ∧ (∃ args, qromThenCall = Circ.call "unaryQROMSegCoh" args MapExpr.idM)
    ∧ qromRelease = FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.measStep
        (.add (.var "ancBase") (.sub (.var "d") (.lit 1)))
        (FormalRV.Shor.ProgramAdapters.GE2021UnlookupMeasuredRelease.czBody (.var "ctrl")
          (.add (.var "addrBase") (.sub (.var "d") (.lit 1)))) :=
  ⟨rfl, rfl, rfl, ⟨_, rfl⟩, rfl⟩

/-- The gadget's parameter list, so `qromEnv` below is the environment a `.call` really produces. -/
theorem qrom_params_are_the_shipped_ones :
    ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "unaryQROMSegCoh").map (·.params))
      = some ["d", "W", "addrBase", "ancBase", "posBase", "posStride", "segLen", "segStride",
              "ctrl", "base", "tOff", "cb"] := rfl

/-- The table, as an array environment. -/
def qromArrs (T : Nat → Nat) : ArrEnv := [("T", T)]

/-- The call environment, in the shipped parameter order, over an ARBITRARY outer scope `rest`
(see `unlkEnv`). -/
def qromEnv (d W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb : Nat)
    (rest : VarEnv) : VarEnv :=
  [("d", d), ("W", W), ("addrBase", addrBase), ("ancBase", ancBase), ("posBase", posBase),
   ("posStride", posStride), ("segLen", segLen), ("segStride", segStride), ("ctrl", ctrl),
   ("base", base), ("tOff", tOff), ("cb", cb)] ++ rest

/-- The word position of table bit `x` under the segmented layout. -/
def qromPos (posBase posStride segLen segStride x : Nat) : Nat :=
  posBase + segStride * (x / segLen) + posStride * (x % segLen)

/-! ### §2a. THE RELEASE FACTOR — where the measurements are -/

/-- **★★★★★★ EVERY LEVEL OF THE RECURSION CARRIES TWO GENUINE MEASUREMENTS.**

The shipped node's release lowers, at EVERY `dim`, table, offset, depth and layout, to a `BaseCom`
with `comOps = 7` and `comMeasCount = 2` — hence `comUnitary = none`: it is NOT conjugation by any
unitary, and no `applyNat`/`toGate` statement can be about it (`Circ.toGate` sends `.H` and
`.measure` to `Gate.I`).

⇒ This is the anti-vacuity clause the corrected reader was missing.  It is a COUNT of `embedU`/`meas`
LEAVES, so `Com.cskip` and every gateless `useq` chain fail it. -/
theorem qrom_release_is_genuinely_measured (dim : Nat) (T : Nat → Nat) (off : Nat)
    (d W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb : Nat)
    (rest : VarEnv) :
    ∃ C : BaseCom dim,
      qromRelease.toBaseCom (qromArrs T) dim
          (qromEnv d W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb rest) off
        = some C
      ∧ comOps C = 7 ∧ comMeasCount C = 2 ∧ comUnitary C = none := by
  refine ⟨_, rfl, rfl, rfl, ?_⟩
  refine comUnitary_eq_none_of_measCount _ ?_
  show 0 < 2
  omega

/-! ### §2b. THE LEAF — and the two degeneracies it hides -/

/-- The leaf loop's per-bit cell: one CNOT when the table bit is set, and NOTHING when it is not. -/
noncomputable def qromLeafCell (dim : Nat) (T : Nat → Nat)
    (off W posBase posStride segLen segStride ctrl base tOff : Nat) (k : Nat) : BaseCom dim :=
  if (T (tOff + base)).testBit (W - 1 - (0 + k))
  then Com.embedU (BaseUCom.CNOT (off + ctrl)
        (off + qromPos posBase posStride segLen segStride (W - 1 - (0 + k))))
  else Com.cskip

theorem qromElse_toBaseCom (dim : Nat) (T : Nat → Nat) (off : Nat)
    (d W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb : Nat)
    (rest : VarEnv) :
    qromElse.toBaseCom (qromArrs T) dim
        (qromEnv d W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb rest) off
      = some (blockProd (qromLeafCell dim T off W posBase posStride segLen segStride ctrl base tOff)
          (List.range W)) := by
  refine toBaseCom_forRange_blockProd (qromArrs T) _ off "j" (.lit 0) (.var "W") _ _ (fun k => ?_)
  show (if (T (tOff + base)).testBit (W - 1 - (0 + k))
        then some (Com.embedU (BaseUCom.CNOT (off + ctrl)
              (off + qromPos posBase posStride segLen segStride (W - 1 - (0 + k)))) : BaseCom dim)
        else some (Com.cskip : BaseCom dim))
      = some (qromLeafCell dim T off W posBase posStride segLen segStride ctrl base tOff k)
  show _ = some (if (T (tOff + base)).testBit (W - 1 - (0 + k)) then _ else _)
  exact (apply_ite Option.some _ _ _).symm

/-- ⚠★★★★★★ **CONTROL 1 — V2 EXACTLY AS NAMED: AT `d = 0` THE MEASURED READER LOWERS TO A UNITARY.**

The `ite (d ≠ 0)` guard sends depth 0 to the leaf read, which is a sweep of CNOTs: `comMeasCount = 0`
and `comUnitary` SUCCEEDS.  So the release of §2a — the entire measurement content of the gadget —
is absent from the lowering at `d = 0`, and any "this gadget is a channel" claim evaluated there is a
claim about a permutation.

The count is `#{bits set in the table word}`, ∀ `dim`, `off` and layout. -/
theorem qrom_at_depth_zero_is_a_measurement_free_cnot_sweep (dim : Nat) (T : Nat → Nat) (off : Nat)
    (W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb : Nat)
    (rest : VarEnv) :
    ∃ C : BaseCom dim,
      qromShippedBody.toBaseCom (qromArrs T) dim
          (qromEnv 0 W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb rest) off
        = some C
      ∧ comOps C
          = ((List.range W).filter (fun k => (T (tOff + base)).testBit (W - 1 - k))).length
      ∧ comMeasCount C = 0
      ∧ (∃ u, comUnitary C = some u) := by
  have hbranch :
      qromShippedBody.toBaseCom (qromArrs T) dim
          (qromEnv 0 W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb rest) off
        = qromElse.toBaseCom (qromArrs T) dim
          (qromEnv 0 W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb rest) off :=
    rfl
  have hmeas0 : ∀ k,
      comMeasCount (qromLeafCell dim T off W posBase posStride segLen segStride ctrl base tOff k)
        = 0 := by
    intro k
    simp only [qromLeafCell, Nat.zero_add]
    by_cases h : (T (tOff + base)).testBit (W - 1 - k) = true
    · simp [h, comMeasCount]
    · simp only [Bool.not_eq_true] at h
      simp [h, comMeasCount]
  refine ⟨_, hbranch.trans (qromElse_toBaseCom dim T off 0 W addrBase ancBase posBase posStride
    segLen segStride ctrl base tOff cb rest), ?_, ?_, ?_⟩
  · rw [comOps_blockProd]
    have hcell : ∀ k,
        comOps (qromLeafCell dim T off W posBase posStride segLen segStride ctrl base tOff k)
          = if (T (tOff + base)).testBit (W - 1 - k) then 1 else 0 := by
      intro k
      simp only [qromLeafCell, Nat.zero_add]
      by_cases h : (T (tOff + base)).testBit (W - 1 - k) = true
      · simp [h, comOps]
      · simp only [Bool.not_eq_true] at h
        simp [h, comOps]
    simp only [hcell]
    exact sum_map_ite _ _
  · rw [comMeasCount_blockProd]
    simp only [hmeas0]
    rw [sum_map_const]
    omega
  · exact Option.isSome_iff_exists.mp (comUnitary_blockProd_isSome _ _ hmeas0)

/-- ⚠★★★★★ **CONTROL 2 — THE SECOND, UNANTICIPATED DEGENERACY: AN ALL-ZERO TABLE WORD.**

At `d = 0` the count is 0 for EVERY output width `W`, whenever the addressed table word is 0: the
leaf's cell is `ite (bit of T) (CX …) skip`, so an unset bit lowers to `Com.cskip`.

⇒ A `0 < W` side condition would NOT rescue this gadget's non-emptiness.  The right condition is on
the table, and that is a fact about the shipped body, not about the framework. -/
theorem qrom_leaf_is_empty_at_an_all_zero_table_word (dim : Nat) (off : Nat)
    (W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb : Nat)
    (rest : VarEnv) :
    ∃ C : BaseCom dim,
      qromShippedBody.toBaseCom (qromArrs (fun _ => 0)) dim
          (qromEnv 0 W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb rest) off
        = some C
      ∧ comOps C = 0 := by
  obtain ⟨C, hC, hops, _, _⟩ := qrom_at_depth_zero_is_a_measurement_free_cnot_sweep dim
    (fun _ => 0) off W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb rest
  refine ⟨C, hC, ?_⟩
  rw [hops]
  have : ∀ k, ((0 : Nat).testBit (W - 1 - k)) = false := fun k => Nat.zero_testBit _
  simp [this]

/-- ★★★ **…AND CONTROL 2 IS NOT A WALL.**  With one set bit the leaf really does emit one CNOT, so
the control discriminates rather than rejecting everything. -/
theorem qrom_leaf_is_not_always_empty (dim : Nat) (off : Nat)
    (addrBase ancBase posBase posStride segLen segStride ctrl cb : Nat) (rest : VarEnv) :
    ∃ C : BaseCom dim,
      qromShippedBody.toBaseCom (qromArrs (fun _ => 1)) dim
          (qromEnv 0 1 addrBase ancBase posBase posStride segLen segStride ctrl 0 0 cb rest) off
        = some C
      ∧ comOps C = 1 := by
  obtain ⟨C, hC, hops, _, _⟩ := qrom_at_depth_zero_is_a_measurement_free_cnot_sweep dim
    (fun _ => 1) off 1 addrBase ancBase posBase posStride segLen segStride ctrl 0 0 cb rest
  exact ⟨C, hC, hops⟩

/-! ### §2c. ⚠ THE HONEST LIMITATION AT POSITIVE DEPTH -/

theorem qromThen_does_not_lower {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    qromThen.toBaseCom aenv dim env off = (none : Option (BaseCom dim)) := by
  show (Circ.seq qromThenHead qromThenRest).toBaseCom aenv dim env off = none
  refine seq_toBaseCom_right_none aenv env off _ _ ?_
  show (Circ.seq qromThenCall qromThenTail).toBaseCom aenv dim env off = none
  refine seq_toBaseCom_left_none aenv env off _ _ ?_
  obtain ⟨_, _, _, ⟨args, hargs⟩, _⟩ := qrom_is_the_ideal_program_s
  rw [hargs]
  rfl

/-- ⚠★★★★★ **AT `d ≥ 1` THE SHIPPED BODY HAS NO LOWERING AT ALL.**

The recursive branch's second and fourth factors are self-recursive `Circ.call`s, and
`Circ.toBaseCom`'s `.call` arm is `none`.  So §2a's count is a statement about the RELEASE FACTOR of
the shipped node — a factor visited at every level of the recursion — and NOT about the composite
gadget, which has to be `Circ.instantiate`d first.

⇒ Stated as a theorem so §2a cannot be quoted as "the reader's lowering is a channel". -/
theorem qrom_at_positive_depth_does_not_lower (dim : Nat) (T : Nat → Nat) (off : Nat)
    (d W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb : Nat)
    (rest : VarEnv) :
    qromShippedBody.toBaseCom (qromArrs T) dim
        (qromEnv (d + 1) W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb
            rest)
        off = (none : Option (BaseCom dim)) := by
  have hbranch :
      qromShippedBody.toBaseCom (qromArrs T) dim
          (qromEnv (d + 1) W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb
            rest)
          off
        = qromThen.toBaseCom (qromArrs T) dim
          (qromEnv (d + 1) W addrBase ancBase posBase posStride segLen segStride ctrl base tOff cb
            rest)
          off := rfl
  rw [hbranch]
  exact qromThen_does_not_lower _ _ _

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.qrom_is_the_ideal_program_s
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.qrom_params_are_the_shipped_ones
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.qrom_release_is_genuinely_measured
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.qromElse_toBaseCom
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.qrom_at_depth_zero_is_a_measurement_free_cnot_sweep
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.qrom_leaf_is_empty_at_an_all_zero_table_word
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.qrom_leaf_is_not_always_empty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.qromThen_does_not_lower
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.qrom_at_positive_depth_does_not_lower

/-! ## §4. ⚠★★★★★★ `gMultiplyAddRwLoaded` — a REFUTATION, then the conditional count

`gMultiplyAddRwLoaded` is `forRange "k" 0 numWin (call "gLaRwAtLoaded" …)`: a loop whose entire body
is a gadget CALL.  §4b proves that the raw body therefore admits NO non-vacuous `toBaseCom`
statement — the two vacuity modes V1 and V2 are not risks here, they are the only two outcomes. -/

/-! ### §4a. THE FOLD LEMMAS -/

theorem foldl_toBaseCom_from_none {dim : Nat} (g : Nat → Option (BaseCom dim)) (l : List Nat) :
    l.foldl (fun a k => match a, g k with
      | some x, some y => some (Com.useq x y)
      | _, _ => none) none = none := by
  induction l with
  | nil => rfl
  | cons k l ih =>
      show l.foldl _ (match (none : Option (BaseCom dim)), g k with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = none
      rw [show (match (none : Option (BaseCom dim)), g k with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) = none from by cases g k <;> rfl]
      exact ih

theorem foldl_toBaseCom_of_all_none {dim : Nat} (g : Nat → Option (BaseCom dim)) (l : List Nat)
    (hg : ∀ k, g k = none) (hne : l ≠ []) :
    ∀ acc : Option (BaseCom dim),
      l.foldl (fun a k => match a, g k with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) acc = none := by
  obtain ⟨k, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  intro acc
  show l'.foldl _ (match acc, g k with
    | some x, some y => some (Com.useq x y)
    | _, _ => none) = none
  rw [hg k, show (match acc, (none : Option (BaseCom dim)) with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) = none from by cases acc <;> rfl]
  exact foldl_toBaseCom_from_none g l'

/-- **⚠★★★★ A LOOP WHOSE BODY DOES NOT LOWER GIVES `none` — UNLESS THE RANGE IS EMPTY, WHERE IT
GIVES `some Com.cskip`.**

This is `toBaseCom`'s `forRange` arm read honestly: the fold is seeded at `some Com.cskip`, so an
empty range never visits the body and the refusal never happens. -/
theorem forRange_toBaseCom_of_body_none {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (v : String) (lo hi : GExpr) (b : Circ)
    (hb : ∀ e : VarEnv, b.toBaseCom aenv dim e off = none) :
    (Circ.forRange v lo hi b).toBaseCom aenv dim env off
      = if hi.eval env aenv - lo.eval env aenv = 0 then some Com.cskip else none := by
  show (List.range (hi.eval env aenv - lo.eval env aenv)).foldl
      (fun acc k => match acc, b.toBaseCom aenv dim ((v, lo.eval env aenv + k) :: env) off with
        | some x, some y => some (Com.useq x y)
        | _, _ => none) (some Com.cskip) = _
  by_cases h : hi.eval env aenv - lo.eval env aenv = 0
  · rw [h, if_pos rfl]
    rfl
  · rw [if_neg h]
    refine foldl_toBaseCom_of_all_none _ _ (fun k => hb _) ?_ _
    intro hnil
    exact h (by simpa using congrArg List.length hnil)

/-! ### §4b. THE SHIPPED BODY, AND THE REFUTATION -/

/-- The shipped body, read out of `idealEnv`. -/
def gmaShippedBody : Circ :=
  ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gMultiplyAddRwLoaded").map (·.body)).getD
    Circ.skip

/-- Its loop body — one scaled-addition pass. -/
def gmaPassCall : Circ := match gmaShippedBody with | .forRange _ _ _ b => b | c => c

/-- ⚠★★★ **THE ANCHOR** — the shipped gadget IS a `numWinMul`-loop whose entire body is a gadget
CALL.

⚠ **RESTATED 2026-08-13 FOR THE `numWinMul` PARAMETER SPLIT.**  The loop bound was `numWin` before
the split and is `numWinMul` after it (`GE2021Paper.lean:412`).  `numWin` is now READ NOWHERE inside
the runway chain, so every claim in §4 that named it as the degenerate parameter named the WRONG
one: at `fullEnvG` this loop runs `numWinMul = 8` trips, not `numWin = 2`.  The old transcription
did NOT mis-bind — there is no `.call` here whose `params.zip args` could truncate; it ERRORED, and
MEASURED it errored three ways at once (`Application type mismatch` at `:911`,
`Not a definitional equality` at `:913`, `Type mismatch` at `:918`). -/
theorem gma_is_the_ideal_program_s :
    gmaShippedBody = Circ.forRange "k" (.lit 0) (.var "numWinMul") gmaPassCall
    ∧ (∃ args, gmaPassCall = Circ.call "gLaRwAtLoaded" args MapExpr.idM) := ⟨rfl, _, rfl⟩

/-- ⚠★★ **`numWinMul` IS A GADGET PARAMETER**, so the loop bound in §4b/§4c is bound by the caller
and is not a prover-chosen free variable (vacuity mode V3).

⚠ **AND THE PARAMETER LIST IS EIGHTEEN LONG, NOT SEVENTEEN.**  This `rfl` is the gate-5 probe in
kernel form: `GadgetDef.params.zip args` TRUNCATES rather than errors, so a caller that still hands
this gadget seventeen arguments binds `numWinMul := tSize`, `tSize := ctrl`, `ctrl := cb`, and drops
`cb` — a plausible-looking but wrong circuit with no complaint.  Pinning the list here makes the
17-vs-18 question a kernel fact of this module rather than an `#eval`. -/
theorem gma_params_are_the_shipped_ones :
    ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gMultiplyAddRwLoaded").map (·.params))
      = some ["wExp", "wMul", "W", "bits", "gSep", "pieceLen", "pBase", "wBase", "addrZone",
              "eBase", "eWin", "m", "pass", "numWin", "numWinMul", "tSize", "ctrl", "cb"] := rfl

/-- ⚠★★★★★ **AND THE PARAMETER LIST'S LENGTH IS `18`, WITH `numWinMul` AT INDEX `14`** — the two
facts a truncating `params.zip` destroys, stated separately so a future re-split cannot satisfy one
while breaking the other. -/
theorem gma_params_length_is_eighteen :
    ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gMultiplyAddRwLoaded").map
        (·.params.length)) = some 18
    ∧ ((FormalRV.Shor.Program.GE2021IdealQFT.idealEnv.find "gMultiplyAddRwLoaded").map
        (·.params[14]?)) = some (some "numWinMul") :=
  ⟨rfl, rfl⟩

/-- ⚠★★★★★★ **THE REFUTATION.**  For EVERY `dim`, `aenv`, `env` and `off`, the raw shipped body's
lowering is

* `some Com.cskip` — the EMPTY program, `comOps = 0` — exactly when `numWinMul = 0`, and
* `none` otherwise.

⚠ **THE DEGENERATE PARAMETER IS `numWinMul`, NOT `numWin` (2026-08-13).**  Before the parameter
split this theorem named `numWin`.  That is now the FLAT chain's window count and this loop does not
read it; a caller could set `numWin := 0` and the runway loop would still run its `numWinMul` trips.
Naming the wrong parameter would have made the attributable control below unattributable.

⇒ **There is no parameter at which a raw `Circ.toBaseCom` statement about `gMultiplyAddRwLoaded` is
both defined and non-empty.**  Vacuity modes V1 (a spec that `Circ.skip` satisfies) and V2 (the
fold seeded at `some Com.cskip`) are not hazards for this gadget; between them they are the only two
outcomes.

⇒ So the missing anti-vacuity clause for this gadget could not have been supplied on the raw body at
all, and §4c's route through `Circ.instantiate` is forced rather than chosen. -/
theorem gma_raw_lowering_is_cskip_or_none (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    gmaShippedBody.toBaseCom aenv dim env off
      = if (GExpr.var "numWinMul").eval env aenv = 0 then some (Com.cskip : BaseCom dim)
        else none := by
  obtain ⟨hbody, args, hargs⟩ := gma_is_the_ideal_program_s
  rw [hbody]
  have h := forRange_toBaseCom_of_body_none (dim := dim) aenv env off "k" (.lit 0)
    (.var "numWinMul") gmaPassCall (fun e => by rw [hargs]; rfl)
  rw [h]
  show (if (GExpr.var "numWinMul").eval env aenv - 0 = 0 then _ else _) = _
  rw [Nat.sub_zero]

/-- ⚠★★★★★ **THE ATTRIBUTABLE CONTROL, AS A COROLLARY.**  The `numWinMul = 0` branch is a real
branch: the lowering EXISTS there and is the empty program, so an existence-shaped claim
(`∃ C, … = some C`) about the raw gadget is satisfiable and worthless.  Which is exactly the shape
`comOps` was introduced to defeat. -/
theorem gma_raw_at_zero_windows_is_the_empty_program (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (h0 : (GExpr.var "numWinMul").eval env aenv = 0) :
    gmaShippedBody.toBaseCom aenv dim env off = some (Com.cskip : BaseCom dim)
      ∧ comOps (Com.cskip : BaseCom dim) = 0 := by
  refine ⟨?_, rfl⟩
  rw [gma_raw_lowering_is_cskip_or_none dim aenv env off, h0, if_pos rfl]

/-- ⚠★★★★★ **AND THE CONTROL IS ATTRIBUTABLE TO `numWinMul` ALONE — `numWin = 0` DOES NOT
DEGENERATE IT.**  Setting the FLAT chain's window count to zero while the runway count stays
positive leaves the lowering at the `none` branch, i.e. the loop is still there.  Without this the
restatement above would be a rename rather than a correction: it is what shows the two names are
genuinely two parameters at this gadget.

⚠ `_hflat` is DELIBERATELY UNUSED — that is the content.  The proof never consults the flat window
count because the shipped loop never mentions it. -/
theorem gma_raw_is_blind_to_numWin (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (_hflat : (GExpr.var "numWin").eval env aenv = 0)
    (hrun : (GExpr.var "numWinMul").eval env aenv ≠ 0) :
    gmaShippedBody.toBaseCom aenv dim env off = none := by
  rw [gma_raw_lowering_is_cskip_or_none dim aenv env off, if_neg hrun]

/-! ### §4c. THE ROUTE THAT WORKS — one `instantiate` step, then a count -/

theorem toBaseCom_seq_chain {dim : Nat} (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (g : Nat → Circ) (cell : Nat → BaseCom dim)
    (hg : ∀ k, (g k).toBaseCom aenv dim env off = some (cell k)) (l : List Nat) :
    ∀ (a : Circ) (A : BaseCom dim), a.toBaseCom aenv dim env off = some A →
      (l.foldl (fun acc k => Circ.seq acc (g k)) a).toBaseCom aenv dim env off
        = some (l.foldl (fun x k => Com.useq x (cell k)) A) := by
  induction l with
  | nil => intro a A ha; exact ha
  | cons k l ih =>
      intro a A ha
      refine ih (Circ.seq a (g k)) (Com.useq A (cell k)) ?_
      show (match a.toBaseCom aenv dim env off, (g k).toBaseCom aenv dim env off with
            | some x, some y => some (Com.useq x y)
            | _, _ => none) = _
      rw [ha, hg k]

/-- **★★★★★ THE GENERAL RULE.**  After one `Circ.instantiate` step a `forRange` becomes a
left-nested `Circ.seq` chain, and if every unrolled body lowers then the loop lowers to the
`blockProd` of those lowerings — with `comOps` the SUM of the per-iteration counts.

⚠ `hcell` is a FIELD-shaped hypothesis in the sense of `LoweringCert`: it forces the caller to
produce the per-iteration `BaseCom`, so no existential can hide what it is. -/
theorem forRange_instantiated_count {dim : Nat} (genv : GadgetEnv) (aenv : ArrEnv) (env : VarEnv)
    (off fuel : Nat) (v : String) (lo hi : GExpr) (b : Circ) (cell : Nat → BaseCom dim)
    (hcell : ∀ k, (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b).toBaseCom
      aenv dim env off = some (cell k)) :
    ∃ C : BaseCom dim,
      (Circ.instantiate genv aenv (fuel + 1) env (Circ.forRange v lo hi b)).toBaseCom
          aenv dim env off = some C
      ∧ comOps C
          = ((List.range (hi.eval env aenv - lo.eval env aenv)).map
              (fun k => comOps (cell k))).sum := by
  refine ⟨blockProd cell (List.range (hi.eval env aenv - lo.eval env aenv)), ?_,
    comOps_blockProd cell _⟩
  show ((List.range (hi.eval env aenv - lo.eval env aenv)).foldl
      (fun acc k => Circ.seq acc
        (Circ.instantiate genv aenv fuel ((v, lo.eval env aenv + k) :: env) b))
      Circ.skip).toBaseCom aenv dim env off = _
  exact toBaseCom_seq_chain aenv env off _ cell hcell _ Circ.skip Com.cskip rfl

/-- **★★★★★ THE SHIPPED GADGET, THROUGH THE RULE.**  One `instantiate` step turns the shipped loop
into `numWinMul` copies of the scaled-addition pass, and the lowering's op count is the SUM of the
per-window counts.

⚠ **`numWinMul`, NOT `numWin` (2026-08-13 split).**  At `fullEnvG` that is `8` copies where the
pre-split statement said `2` — a 4× count, which is exactly the program-size ratio the split
produced.

⚠ `hpass` — "the instantiated pass lowers" — is an OPEN OBLIGATION, stated as a hypothesis rather
than assumed silently.  Discharging it needs `gLaRwAtLoaded → gLaRunwayAt → {read, add, unlookup}`
to instantiate call-free, and `Circ.instantiate` unrolls `List.range (hi.eval env aenv - …)`, so a
symbolic window width `W` never unrolls.  §4d shows the hypothesis class IS inhabited — at a real
shipped gadget of this same program and with a POSITIVE count — so `hpass` is open, not
unsatisfiable. -/
theorem gma_instantiated_count (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off fuel : Nat)
    (cell : Nat → BaseCom dim)
    (hpass : ∀ k, (Circ.instantiate FormalRV.Shor.Program.GE2021IdealQFT.idealEnv aenv fuel
        (("k", 0 + k) :: env) gmaPassCall).toBaseCom aenv dim env off = some (cell k)) :
    ∃ C : BaseCom dim,
      (Circ.instantiate FormalRV.Shor.Program.GE2021IdealQFT.idealEnv aenv (fuel + 1) env
          gmaShippedBody).toBaseCom aenv dim env off = some C
      ∧ comOps C = ((List.range ((GExpr.var "numWinMul").eval env aenv)).map
          (fun k => comOps (cell k))).sum := by
  obtain ⟨hbody, -⟩ := gma_is_the_ideal_program_s
  rw [hbody]
  obtain ⟨C, hC, hops⟩ := forRange_instantiated_count
    (dim := dim) FormalRV.Shor.Program.GE2021IdealQFT.idealEnv aenv env off fuel "k"
    (.lit 0) (.var "numWinMul") gmaPassCall cell hpass
  refine ⟨C, hC, ?_⟩
  rw [hops]
  show ((List.range ((GExpr.var "numWinMul").eval env aenv - 0)).map _).sum = _
  rw [Nat.sub_zero]

/-- ⚠★★★★★ **THE ATTRIBUTABLE CONTROL FOR §4c — V2 AGAIN, at `numWinMul = 0`.**

Even with `hpass` fully discharged, the count collapses to 0 when the RUNWAY window count is 0,
because the instantiated loop is `List.range 0`'s fold — i.e. `Circ.skip`.  So the degenerate
parameter for the INSTANTIATED gadget is the same one as for the raw gadget, and after the
2026-08-13 split that parameter is `numWinMul` — the flat `numWin` degenerates neither
(`gma_raw_is_blind_to_numWin`). -/
theorem gma_instantiated_at_zero_windows_is_empty (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off fuel : Nat) (cell : Nat → BaseCom dim)
    (hpass : ∀ k, (Circ.instantiate FormalRV.Shor.Program.GE2021IdealQFT.idealEnv aenv fuel
        (("k", 0 + k) :: env) gmaPassCall).toBaseCom aenv dim env off = some (cell k))
    (h0 : (GExpr.var "numWinMul").eval env aenv = 0) :
    ∃ C : BaseCom dim,
      (Circ.instantiate FormalRV.Shor.Program.GE2021IdealQFT.idealEnv aenv (fuel + 1) env
          gmaShippedBody).toBaseCom aenv dim env off = some C
      ∧ comOps C = 0 := by
  obtain ⟨C, hC, hops⟩ := gma_instantiated_count dim aenv env off fuel cell hpass
  exact ⟨C, hC, by rw [hops, h0]; rfl⟩

/-! ### §4d. ⚠ THE RULE FIRES — the hypothesis class is inhabited, with a POSITIVE count

⚠ **This does NOT discharge `hpass` for `gLaRwAtLoaded`.**  It discharges the same-shaped hypothesis
at `hadamards` — a gadget of this very program, reached through a `Circ.call` in `idealEnv`, exactly
as `gmaPassCall` is.  Its purpose is to prove `forRange_instantiated_count` is not a wall: the
hypothesis is satisfiable and the conclusion is then strictly positive, so §4c's residue is an OPEN
obligation and not an unsatisfiable one (vacuity mode V4). -/

theorem instantiated_hadamards_pass_lowers (dim : Nat) (aenv : ArrEnv) (env : VarEnv) (off : Nat)
    (k : Nat) :
    (Circ.instantiate FormalRV.Shor.Program.GE2021IdealQFT.idealEnv aenv 3
        (("k", 0 + k) :: env) (Circ.call "hadamards" [.lit 5, .lit 3] MapExpr.idM)).toBaseCom aenv dim env off
      = some (Com.useq (Com.useq (Com.useq Com.cskip
          (Com.embedU (BaseUCom.H (off + 5))))
          (Com.embedU (BaseUCom.H (off + 6))))
          (Com.embedU (BaseUCom.H (off + 7)))) := rfl

/-- ★★★★ **THE RULE FIRES, AND THE COUNT IS `3 · numWin`.**  Every hypothesis is discharged; nothing
is assumed. -/
theorem forRange_instantiated_count_is_inhabited (dim : Nat) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) (numWin : Nat) :
    ∃ C : BaseCom dim,
      (Circ.instantiate FormalRV.Shor.Program.GE2021IdealQFT.idealEnv aenv 4 env
          (Circ.forRange "k" (.lit 0) (.lit numWin)
            (Circ.call "hadamards" [.lit 5, .lit 3] MapExpr.idM))).toBaseCom aenv dim env off = some C
      ∧ comOps C = numWin * 3 := by
  obtain ⟨C, hC, hops⟩ := forRange_instantiated_count (dim := dim)
    FormalRV.Shor.Program.GE2021IdealQFT.idealEnv aenv env off 3 "k" (.lit 0) (.lit numWin)
    (Circ.call "hadamards" [.lit 5, .lit 3] MapExpr.idM)
    (fun _ => Com.useq (Com.useq (Com.useq Com.cskip (Com.embedU (BaseUCom.H (off + 5))))
      (Com.embedU (BaseUCom.H (off + 6)))) (Com.embedU (BaseUCom.H (off + 7))))
    (fun k => instantiated_hadamards_pass_lowers dim aenv env off k)
  refine ⟨C, hC, ?_⟩
  rw [hops]
  show ((List.range (numWin - 0)).map (fun _ => 3)).sum = _
  rw [Nat.sub_zero, sum_map_const, List.length_range]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.foldl_toBaseCom_from_none
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.foldl_toBaseCom_of_all_none
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.forRange_toBaseCom_of_body_none
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.gma_is_the_ideal_program_s
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.gma_params_are_the_shipped_ones
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.gma_params_length_is_eighteen
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.gma_raw_lowering_is_cskip_or_none
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.gma_raw_at_zero_windows_is_the_empty_program
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.gma_raw_is_blind_to_numWin
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.toBaseCom_seq_chain
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.forRange_instantiated_count
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.gma_instantiated_count
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.gma_instantiated_at_zero_windows_is_empty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.instantiated_hadamards_pass_lowers
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel.forRange_instantiated_count_is_inhabited

/-! ## §5. ⚠ WHAT IS AND IS NOT CLAIMED

**Claimed, and proved here.**  For each of the four channel-side gadgets, a `Circ.toBaseCom`-level
statement whose non-triviality is a COUNT of `embedU`/`meas` leaves, together with an attributable
control naming the parameter that makes the count vanish:

* `hadamards` — `comOps = n`, and `comOps = 0 ↔ n = 0`;
* `unaryQROMSegCoh` — the node's release has `comMeasCount = 2`, so `comUnitary` refuses it; at
  `d = 0` the gadget is a measurement-free CNOT sweep whose `comUnitary` succeeds, and that sweep is
  EMPTY whenever the addressed table word is 0, at every output width;
* `ge2021Unlookup` — the measure and reset sweeps each have `comMeasCount = W`, so `comUnitary`
  refuses them for `0 < W`; at `W = 0` both are `Com.cskip` and `comUnitary` succeeds;
* `gMultiplyAddRwLoaded` — the raw body's lowering is `some Com.cskip` at `numWinMul = 0` and `none`
  otherwise; through one `instantiate` step the count is the sum over the RUNWAY windows, zero at
  `numWinMul = 0`.  ⚠ The degenerate parameter is `numWinMul`, not the flat `numWin`, and
  `gma_raw_is_blind_to_numWin` proves the distinction is real.

**NOT claimed.**

1. Nothing here says what any of these gadgets COMPUTES.  A count is a non-degeneracy certificate,
   not a contract; `qromCoh_meets_coherenceTransparency` and its erratum are where behaviour lives.
2. §2's count is about the shipped node's RELEASE FACTOR.  The composite gadget has NO lowering at
   `d ≥ 1` (`qrom_at_positive_depth_does_not_lower`), and likewise `ge2021Unlookup`'s composite
   (`unlookup_whole_body_does_not_lower`).  Both limitations are theorems, not omissions.
3. §4c's `hpass` is OPEN.  §4d proves the hypothesis class is inhabited at a real gadget of this
   program with a positive count, so it is not vacuously satisfiable — but `gLaRwAtLoaded` itself is
   not discharged, and no theorem in this file pretends otherwise.
4. `comMeasCount` counts measurement LEAVES of the lowering.  It does not distinguish an X-basis
   release from a Z-basis one — that is the live `qrom`/`measured adder` release defect, and it is
   invisible to any counter. -/

end FormalRV.Shor.ProgramAdapters.GE2021.IdealQFT.GadgetAntiVacuityChannel
