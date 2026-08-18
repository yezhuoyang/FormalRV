/-
  ⚠⚠⚠ **UNVERIFIED DRAFT — NOT ELABORATED, NOT IMPORTED, DO NOT CITE.**

  Written 2026-08-13.  The build was never obtained: the concurrent session was rewriting
  `FormalRV/Arithmetic/*.olean` (60 oleans touched in 40 minutes, 8 `lake` processes), so both
  `lake build` and a bare `lake env lean` failed on a missing/half-written dependency olean.  The
  failures were attributable to that contention, NOT to this file — but that is a diagnosis, not a
  verification, and in this project an unelaborated file is worth nothing.

  DELIBERATELY NOT ADDED TO `FormalRV.lean`: importing an unverified module into the build root
  would redden the root for every other session.  Wire it in only after it elaborates.

  FIRST THINGS A RE-VERIFIER SHOULD EXPECT TO BREAK (the author's own list, unchecked):
    (a) `recFree c = true := rfl` on expanded circuits at SYMBOLIC arguments;
    (b) the six `isReleaseS (Circ.seq a b) = none := rfl` sites;
    (c) the `cast heq.symm` construction in `dSafeR_mxAt` / `dSafeR_mxRzAt` — needed because
        `isMxAtS` decides a `Circ` equality and so is not `rfl` at symbolic `q, s`.

  WHAT IT CLAIMS (all ∀-layout, all unverified): `dSafeR` for the four NON-`recFree` limbs
  (`lookupPP`, `mxSweep`, `modAddSub`, `modAddBackRec`), a `dSafeR` introduction calculus, and a
  `dSafe_seq_split` splitter that routes the `recFree` parts through the existing `dSafe` column via
  `dSafe_le_dSafeR`.  Steps 2-5 of the plan (step gadget, loop arms, `gOnePrimeOn`, ∀-layout channel
  corollaries) were NOT reached.
-/
/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Program.RecordedLimbSafety
  ═══════════════════════════════════════════════════════════════════
  ★★★★★★ **THE FOUR RECORDING LIMBS GET A ∀-LAYOUT `dSafeR` COLUMN.**

  `RecordedStepFragment` §5.1 and `PerPrimeRecordChannel` §5.1 both record the same open rung:
  `RecordFragment.dSafe_le_dSafeR` carries the record-FREE limbs of `gLoop3Step` for nothing, but
  `lookupPP`, `modAddSub`, `mxSweep` and `modAddBackRec` each carry a record and each falls outside
  it, so the wire half of every channel above them was proved AT A LAYOUT by reflection.

  This file closes that rung for all four limbs, ∀ LAYOUT.

  ## ⚠ THE HYPOTHESIS QUESTION, ANSWERED EXPLICITLY

  `dSafeR` asks for exactly three things `dSafe` cannot state:

    (i)   `.measure q c` also needs `recBase + c.eval < dim`;
    (ii)  `.cif c b` bounds `recBase + c.eval`, NOT `off + c.eval`;
    (iii) a RECOGNISED release needs `off + q ≠ recBase + s`, and a phase-fixup release additionally
          needs `pSafe dim off P env aenv`.

  (i)/(ii) are a RANGE obligation and are answered here by a record-band hypothesis that MIRRORS the
  limb's existing data-band hypothesis, wire for wire — `hrec` beside `hband`.

  (iii) is the DISJOINTNESS obligation, and the collision refutations
  (`gOnePrimeAt0_dSafeR_refuted_at_recBase_0`, `…_at_recBase_100`) prove that no ∀-layout statement
  without one can be true.  **The hypothesis chosen here is the per-slot inequality `dSafeR` itself
  demands, and nothing more**:

    * for the three limbs whose releases have SLOT = WIRE (`lookupPP`, `mxSweep`, and every bare
      `Circ.mz` in the adder) the obligation `off + w ≠ recBase + w` is EQUIVALENT to the single
      scalar `off ≠ recBase`, by `Nat.add_right_cancel`.  So `hne : off ≠ recBase` is not merely
      sufficient — it is the weakest hypothesis that can appear, since it is implied by the
      conclusion;
    * for `modAddBackRec`, whose release is the only one with SLOT ≠ WIRE, the obligation is the
      single scalar `off + (3 * (B + 1) + 2) ≠ recBase + RS`, again stated verbatim.

  ⚠ WHY NOT "`recBase` AT OR ABOVE THE DATA TOP".  That is the hypothesis the shipped layouts
  satisfy, and it is what a caller will discharge — but it is STRICTLY STRONGER than what `dSafeR`
  needs (it also rules out record bands interleaved below the data), and a limb lemma stated with it
  would be weaker for no gain.  §4 shows the band form implies the form used here at `cfg3`.

  ⚠ WHAT IS NOT CLAIMED: `Circ.mz`'s two arms are NOT a recognised release (`isReleaseS` demands an
  `.H` head), so the bare `mz` cells inside the measured adder carry NO disjointness obligation at
  all — only the range one.  That is a fact about `dSafeR`'s definition, stated so the absence of a
  hypothesis there is not read as an oversight.

  Kernel-clean: no `sorry` / `decide` / `native_decide` / new axiom.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Program.RecordedStepFragment
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircMzFragment
open FormalRV.Shor.ProgramAdapters.RecordFragment
open FormalRV.Shor.ProgramAdapters.Gidney2025.DensityParametric
open FormalRV.Shor.ProgramAdapters.RecordedRelease (mxAtCell)
-- ⚠ REQUIRED: `lookupOn_dSafeR`'s STATEMENT names `envD`, which is declared only in
-- `FormalRV.Shor.Program.Gidney2025Direct` (`:1438`).  `open` is FILE-SCOPED — `DensityParametric`
-- opening it does NOT re-export the short name here — so without this line the theorem's SIGNATURE
-- fails to elaborate with `unknown identifier envD`.  ★ This, not build contention, was the file's
-- first real error; the header's contention diagnosis was wrong about that.
open FormalRV.Shor.Program.Gidney2025Direct (envD)

set_option autoImplicit false

/-! ## §1. THE `dSafeR` INTRODUCTION CALCULUS

Arm for arm with `CircMzFragment` §7e's `dSafe` calculus, plus a SPLITTER on the `dSafe` side that
lets the four limbs reuse the adapter's existing ∀-layout `_dSafe` proofs for their record-free
parts instead of re-deriving them. -/

theorem dSafeR_seq_of {dim recBase off : Nat} {env : VarEnv} {aenv : ArrEnv} {a b : Circ}
    (h : isReleaseS (Circ.seq a b) = none)
    (ha : dSafeR dim recBase off a env aenv) (hb : dSafeR dim recBase off b env aenv) :
    dSafeR dim recBase off (Circ.seq a b) env aenv := by
  rw [dSafeR_seq_none dim recBase env aenv off h]
  exact ⟨ha, hb⟩

theorem dSafeR_forRange_of {dim recBase off : Nat} {env : VarEnv} {aenv : ArrEnv}
    {v : String} {lo hi : GExpr} {b : Circ} (hd : 0 < dim)
    (hb : ∀ k, k < hi.eval env aenv - lo.eval env aenv →
      dSafeR dim recBase off b ((v, lo.eval env aenv + k) :: env) aenv) :
    dSafeR dim recBase off (Circ.forRange v lo hi b) env aenv := ⟨hd, hb⟩

theorem dSafeR_forRangeDown_of {dim recBase off : Nat} {env : VarEnv} {aenv : ArrEnv}
    {v : String} {hi : GExpr} {b : Circ} (hd : 0 < dim)
    (hb : ∀ k, k < hi.eval env aenv → dSafeR dim recBase off b ((v, k) :: env) aenv) :
    dSafeR dim recBase off (Circ.forRangeDown v hi b) env aenv := ⟨hd, hb⟩

/-- ★ THE SPLITTER.  `dSafe` on a `.seq` whose head constructor is neither `.H` nor `.measure`
    reduces definitionally to the conjunction; this packages that so the recFree limbs of a shipped
    gadget can be pulled out of the gadget's OWN existing `_dSafe` theorem. -/
theorem dSafe_seq_split {dim off : Nat} {env : VarEnv} {aenv : ArrEnv} {a b : Circ}
    (h0 : isMz (Circ.seq a b) = none) (h1 : isMx (Circ.seq a b) = none)
    (h2 : isMxRz (Circ.seq a b) = none)
    (h : dSafe dim off (Circ.seq a b) env aenv) :
    dSafe dim off a env aenv ∧ dSafe dim off b env aenv := by
  have h' : (match isMz (Circ.seq a b) with
             | some q => off + q.eval env aenv < dim
             | none =>
               match isMx (Circ.seq a b) with
               | some q => off + q.eval env aenv < dim
               | none =>
                 match isMxRz (Circ.seq a b) with
                 | some (q, P) => off + q.eval env aenv < dim ∧ pSafe dim off P env aenv
                 | none => dSafe dim off a env aenv ∧ dSafe dim off b env aenv) := h
  rw [h0, h1, h2] at h'
  exact h'

/-! ### §1b. THE THREE RELEASE CELLS -/

/-- The bare `Circ.mz q` cell.  ⚠ `isReleaseS` does NOT fire (no `.H` head), so `dSafeR` falls
    through to the `.measure`/`.cif` arms and asks for the RECORD wire's range — and for NO
    disjointness. -/
theorem dSafeR_mzCell {dim recBase off : Nat} {env : VarEnv} {aenv : ArrEnv} (q : GExpr)
    (hq : off + q.eval env aenv < dim) (hr : recBase + q.eval env aenv < dim) :
    dSafeR dim recBase off (Circ.mz q) env aenv :=
  dSafeR_seq_of rfl ⟨hq, hr⟩ ⟨hr, hq⟩

/-- ★★★★★ THE RECORDED RELEASE at an ARBITRARY slot — the cell `dSafe` cannot see. -/
theorem dSafeR_mxAt {dim recBase off : Nat} {env : VarEnv} {aenv : ArrEnv} (q s : GExpr)
    (hq : off + q.eval env aenv < dim) (hs : recBase + s.eval env aenv < dim)
    (hsep : off + q.eval env aenv ≠ recBase + s.eval env aenv) (hd : 0 < dim) :
    dSafeR dim recBase off (mxAtCell q s) env aenv := by
  have heq := dSafeR_seq_release (a := Circ.H q)
    (b := Circ.seq (Circ.measure q s) (Circ.cif s (Circ.X q))) dim recBase env aenv off
    (isReleaseS_mxAtCell q s)
  refine cast heq.symm ⟨hq, hs, hsep, ?_⟩
  show pSafe dim off (releaseBody (mxAtCell q s)) env aenv
  rw [releaseBody_of_mxAtS (isMxAtS_mxAtCell q s)]
  exact hd

/-- ★ The SLOT = WIRE specialisation, where the disjointness obligation collapses to `off ≠ recBase`
    — and does so by `Nat.add_right_cancel`, i.e. the two are EQUIVALENT, so nothing is lost. -/
theorem dSafeR_mx_same {dim recBase off : Nat} {env : VarEnv} {aenv : ArrEnv} (q : GExpr)
    (hq : off + q.eval env aenv < dim) (hr : recBase + q.eval env aenv < dim)
    (hne : off ≠ recBase) (hd : 0 < dim) :
    dSafeR dim recBase off (Circ.seq (Circ.H q) (Circ.mz q)) env aenv :=
  dSafeR_mxAt q q hq hr (fun h => hne (Nat.add_right_cancel h)) hd

/-- ★★★★★ THE PHASE-FIXUP RELEASE at an arbitrary slot. -/
theorem dSafeR_mxRzAt {dim recBase off : Nat} {env : VarEnv} {aenv : ArrEnv} (q s : GExpr)
    (P : Circ) (hP : dPhase P = true)
    (hq : off + q.eval env aenv < dim) (hs : recBase + s.eval env aenv < dim)
    (hsep : off + q.eval env aenv ≠ recBase + s.eval env aenv)
    (hPs : pSafe dim off P env aenv) :
    dSafeR dim recBase off (mxRzAtCell q s P) env aenv := by
  have heq := dSafeR_seq_release (a := Circ.H q)
    (b := Circ.seq (Circ.measure q s) (Circ.cif s (Circ.seq P (Circ.X q)))) dim recBase env aenv off
    (isReleaseS_mxRzAtCell q s P hP)
  refine cast heq.symm ⟨hq, hs, hsep, ?_⟩
  show pSafe dim off (releaseBody (mxRzAtCell q s P)) env aenv
  rw [releaseBody_of_mxRzAtS (isMxRzAtS_mxRzAtCell q s P hP)]
  exact hPs

/-- ★ …and its SLOT = WIRE specialisation, which is `CircMzFragment.mxRzCell`. -/
theorem dSafeR_mxRz_same {dim recBase off : Nat} {env : VarEnv} {aenv : ArrEnv} (q : GExpr)
    (P : Circ) (hP : dPhase P = true)
    (hq : off + q.eval env aenv < dim) (hr : recBase + q.eval env aenv < dim)
    (hne : off ≠ recBase) (hPs : pSafe dim off P env aenv) :
    dSafeR dim recBase off (mxRzCell q P) env aenv :=
  dSafeR_mxRzAt q q P hP hq hr (fun h => hne (Nat.add_right_cancel h)) hPs

/-! ## §2. LIMB 5 — `mxDescending`, ∀ LAYOUT

The sweep is `forRange k < W. (H w ⨾ Circ.mz w)` with `w = B + S·((W−1)−k)`, and `H q ⨾ Circ.mz q`
IS `mxAtCell q q`.  So this limb needs the record band's RANGE at every swept wire and the single
scalar `off ≠ recBase`. -/

theorem mxSweepOn_dSafeR (dim recBase off W B S : Nat) (WE bE sE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hWv : WE.eval env aenv = W) (hbv : bE.eval env aenv = B) (hsv : sE.eval env aenv = S)
    (hWk : AvoidsVar WE "k") (hbk : AvoidsVar bE "k") (hsk : AvoidsVar sE "k")
    (hd : 0 < dim)
    (hband : ∀ m, m < W → off + (B + S * m) < dim)
    (hrec : ∀ m, m < W → recBase + (B + S * m) < dim)
    (hne : off ≠ recBase) :
    dSafeR dim recBase off (mxSweepOn WE bE sE) env aenv := by
  rw [mxSweepOn_shape]
  have hW1 : ∀ v : Nat, WE.eval (("k", v) :: env) aenv = W := by
    intro v; rw [eval_cons_of_avoids WE hWk env aenv v, hWv]
  have hB1 : ∀ v : Nat, bE.eval (("k", v) :: env) aenv = B := by
    intro v; rw [eval_cons_of_avoids bE hbk env aenv v, hbv]
  have hS1 : ∀ v : Nat, sE.eval (("k", v) :: env) aenv = S := by
    intro v; rw [eval_cons_of_avoids sE hsk env aenv v, hsv]
  refine dSafeR_forRange_of hd (fun k hk => ?_)
  have hkW : k < W := by
    have h0 : k < GExpr.eval env aenv WE - GExpr.eval env aenv (GExpr.lit 0) := hk
    simp only [GExpr.eval, hWv] at h0
    omega
  refine dSafeR_mx_same _ ?_ ?_ hne hd
  · simp only [GExpr.eval, hW1, hB1, hS1]
    exact hband _ (by omega)
  · simp only [GExpr.eval, hW1, hB1, hS1]
    exact hrec _ (by omega)

/-! ## §3. LIMB 4 — the measured adder chain, ∀ LAYOUT

`gidneyMeasInteriorRev` and `gidneyMeasFirstRev` are the only parts of `gidneyAddNoCarry` that
record; the forward sweep and the final cascade are `recFree` and come through
`RecordFragment.dSafe_le_dSafeR` from the adapter's own `addNoCarryOn_dSafe`.  ⚠ Both recorders end
in a BARE `Circ.mz`, so §1b's no-disjointness note is what makes this section short. -/

theorem gidneyMeasFirstRevOn_dSafeR (dim recBase off : Nat) (cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hb : off + 4 < dim) (hr : recBase + 2 < dim) :
    dSafeR dim recBase off (gidneyMeasFirstRevOn cbE) env aenv := by
  rw [gidneyMeasFirstRevOn_shape]
  refine dSafeR_seq_of rfl ?_ (dSafeR_seq_of rfl ?_ ?_)
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval]) <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval]) <;> omega
  · refine dSafeR_mzCell _ ?_ ?_ <;> (try simp [GExpr.eval]) <;> omega

theorem gidneyMeasInteriorRevOn_dSafeR (dim recBase off I : Nat) (iE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hiv : iE.eval env aenv = I) (hi0 : 0 < I)
    (hb : off + (3 * (I + 1) + 1) < dim) (hr : recBase + (3 * I + 2) < dim) :
    dSafeR dim recBase off (gidneyMeasInteriorRevOn iE cbE) env aenv := by
  rw [gidneyMeasInteriorRevOn_shape]
  refine dSafeR_seq_of rfl ?_ (dSafeR_seq_of rfl ?_ (dSafeR_seq_of rfl ?_ ?_))
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hiv]) <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hiv]) <;> omega
  · refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hiv]) <;> omega
  · refine dSafeR_mzCell _ ?_ ?_ <;> (try simp [GExpr.eval, hiv]) <;> omega

/-- ★★★★★ **THE MEASURED ADDER'S RECORD-AWARE WIRE CONDITIONS, ∀ LAYOUT.**  `hrec` mirrors `hband`
    wire for wire — the adder's every measured wire is `3·i + 2` with `i ≤ N`. -/
theorem addNoCarryOn_dSafeR (dim recBase off N : Nat) (nE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hnv : nE.eval env aenv = N) (hnk : AvoidsVar nE "k")
    (hd : 0 < dim) (hN : 1 ≤ N)
    (hband : ∀ i, i ≤ N → off + (3 * i + 2) < dim)
    (hrec : ∀ i, i ≤ N → recBase + (3 * i + 2) < dim) :
    dSafeR dim recBase off (addNoCarryOn nE cbE) env aenv := by
  have hall := addNoCarryOn_dSafe dim off N nE cbE env aenv hnv hnk hd hN hband
  rw [addNoCarryOn_shape] at hall ⊢
  obtain ⟨h1, hr1⟩ := dSafe_seq_split rfl rfl rfl hall
  obtain ⟨h2, _hr2⟩ := dSafe_seq_split rfl rfl rfl hr1
  have hNk : ∀ v : Nat, nE.eval (("k", v) :: env) aenv = N := by
    intro v; rw [eval_cons_of_avoids nE hnk env aenv v, hnv]
  refine dSafeR_seq_of rfl (dSafe_le_dSafeR dim recBase _ rfl off env aenv h1)
    (dSafeR_seq_of rfl (dSafe_le_dSafeR dim recBase _ rfl off env aenv h2)
      (dSafeR_seq_of rfl ?_ ?_))
  · refine dSafeR_forRange_of hd (fun k hk => ?_)
    have hkb : k < N - 2 := by
      have h0 : k < GExpr.eval env aenv (GExpr.sub nE (GExpr.lit 2))
          - GExpr.eval env aenv (GExpr.lit 0) := hk
      simp only [GExpr.eval, hnv] at h0
      omega
    have hidx : GExpr.eval (("k", GExpr.eval env aenv (GExpr.lit 0) + k) :: env) aenv
        (GExpr.sub (GExpr.sub nE (GExpr.lit 2)) (GExpr.var "k")) = N - 2 - k := by
      simp [GExpr.eval, hNk]
    refine gidneyMeasInteriorRevOn_dSafeR dim recBase off (N - 2 - k) _ cbE _ aenv hidx
      (by omega) ?_ ?_
    · have := hband (N - 2 - k + 1) (by omega); omega
    · have := hrec (N - 2 - k) (by omega); omega
  · refine gidneyMeasFirstRevOn_dSafeR dim recBase off cbE env aenv ?_ ?_
    · have := hband 1 hN; omega
    · have := hrec 0 (by omega); omega

/-- ★★★★★ **`gLoop3Step` LIMB 4 (`gidneyModAddSub`), ∀ LAYOUT, RECORD-AWARE.** -/
theorem modAddSubOn_dSafeR (dim recBase off B : Nat) (bitsE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hbv : bitsE.eval env aenv = B) (hbk : AvoidsVar bitsE "k")
    (hd : 0 < dim)
    (hband : ∀ i, i ≤ B + 1 → off + (3 * i + 2) < dim)
    (hrec : ∀ i, i ≤ B + 1 → recBase + (3 * i + 2) < dim) :
    dSafeR dim recBase off (modAddSubOn bitsE cbE) env aenv := by
  rw [modAddSubOn_shape]
  refine addNoCarryOn_dSafeR dim recBase off (B + 1) _ cbE env aenv
    (by simp [GExpr.eval, hbv]) ?_ hd (by omega) hband hrec
  simpa [AvoidsVar, GExpr.freeVars] using hbk

/-! ## §4. LIMB 6 — the RECORDING add-back, ∀ LAYOUT

This is the only limb whose release has SLOT ≠ WIRE, so it is the only one whose disjointness
hypothesis is not `off ≠ recBase`.  It is stated verbatim as `dSafeR` demands it. -/

theorem condAddPNCOn_dSafeR (dim recBase off W FLAG : Nat) (WE flagE pE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hWv : WE.eval env aenv = W) (hfv : flagE.eval env aenv = FLAG)
    (hfb : AvoidsVar flagE "b") (hWk : AvoidsVar WE "k")
    (hd : 0 < dim) (hW : 1 ≤ W)
    (hflag : off + FLAG < dim)
    (hmask : ∀ b, b < W → off + 3 * b < dim ∧ FLAG ≠ 3 * b)
    (hband : ∀ i, i ≤ W → off + (3 * i + 2) < dim)
    (hrec : ∀ i, i ≤ W → recBase + (3 * i + 2) < dim) :
    dSafeR dim recBase off (condAddPNCOn WE flagE pE cbE) env aenv := by
  rw [condAddPNCOn_shape]
  have hprep : dSafeR dim recBase off (prepMaskedPOn WE pE flagE) env aenv :=
    dSafe_le_dSafeR dim recBase _ rfl off env aenv
      (prepMaskedPOn_dSafe dim off W FLAG WE pE flagE env aenv hWv hfv hfb hd hflag hmask)
  exact dSafeR_seq_of rfl hprep
    (dSafeR_seq_of rfl
      (addNoCarryOn_dSafeR dim recBase off W WE cbE env aenv hWv hWk hd hW hband hrec) hprep)

/-- ★★★★★★ **`gLoop3Step` LIMB 6 (`gidneyModAddBackRec`), ∀ LAYOUT, RECORD-AWARE.**

⚠ `hsep` is the whole content of the record-band placement for this gadget, and it is the WEAKEST
form: it is literally the conjunct `dSafeR` asks for at the one release whose slot is a record slot
rather than the released wire. -/
theorem modAddBackRecOn_dSafeR (dim recBase off B RS : Nat) (bitsE pE rslotE cbE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hbv : bitsE.eval env aenv = B) (hbb : AvoidsVar bitsE "b") (hbk : AvoidsVar bitsE "k")
    (hrv : rslotE.eval env aenv = RS)
    (hd : 0 < dim)
    (hband : ∀ i, i ≤ B + 1 → off + (3 * i + 2) < dim)
    (hrec : ∀ i, i ≤ B + 1 → recBase + (3 * i + 2) < dim)
    (hrs : recBase + RS < dim)
    (hsep : off + (3 * (B + 1) + 2) ≠ recBase + RS) :
    dSafeR dim recBase off (modAddBackRecOn bitsE pE rslotE cbE) env aenv := by
  rw [modAddBackRecOn_shape]
  have hflag : off + (3 * (B + 1) + 2) < dim := hband (B + 1) (by omega)
  refine dSafeR_seq_of rfl ?_ (dSafeR_seq_of rfl ?_ ?_)
  · have := hband B (by omega)
    refine ⟨?_, ?_, ?_⟩ <;> (try simp [GExpr.eval, hbv]) <;> omega
  · refine condAddPNCOn_dSafeR dim recBase off (B + 1) (3 * (B + 1) + 2) _ _ pE cbE env aenv
      (by simp [GExpr.eval, hbv]) (by simp [GExpr.eval, hbv]) ?_ ?_ hd (by omega) hflag
      (fun b hb => ?_) hband hrec
    · simpa [AvoidsVar, GExpr.freeVars] using hbb
    · simpa [AvoidsVar, GExpr.freeVars] using hbk
    · have := hband b (by omega)
      exact ⟨by omega, by omega⟩
  · refine dSafeR_mxAt _ rslotE ?_ ?_ ?_ hd
    · simp only [GExpr.eval, hbv]; omega
    · simp only [hrv]; exact hrs
    · simp only [GExpr.eval, hbv, hrv]
      have : 3 * (B + 1) + 2 = 3 * B + 3 + 2 := by omega
      omega

/-! ## §5. LIMB 3 — the windowed lookup, ∀ LAYOUT

`ppBuild` and the table-conditioned copy layer are `recFree`; their `dSafe` proofs come out of the
adapter's OWN `lookupOn_dSafe` by §1's splitter, so nothing is re-derived.  `ppRelease` is the
phase-fixup release sweep and is where the record obligations land. -/

theorem ppReleaseOn_dSafeR (dim recBase off K A P : Nat) (kE aE pE : GExpr)
    (env : VarEnv) (aenv : ArrEnv)
    (hkv : kE.eval env aenv = K) (hav : aE.eval env aenv = A) (hpv : pE.eval env aenv = P)
    (hai : AvoidsVar aE "i") (has : AvoidsVar aE "S")
    (hpi : AvoidsVar pE "i") (hps : AvoidsVar pE "S")
    (hd : 0 < dim)
    (hpp : off + P + 2 ^ K ≤ dim)
    (haddr : off + A + K ≤ dim)
    (hdisj : P + 2 ^ K ≤ A ∨ A + K ≤ P)
    (hrecpp : recBase + P + 2 ^ K ≤ dim)
    (hne : off ≠ recBase) :
    dSafeR dim recBase off (ppReleaseOn kE aE pE) env aenv := by
  have hall := ppReleaseOn_dSafe dim off K A P kE aE pE env aenv hkv hav hpv hai has hpi hps
    hd hpp haddr hdisj
  rw [ppReleaseOn_shape] at hall ⊢
  obtain ⟨_h1, hr1⟩ := dSafe_seq_split rfl rfl rfl hall
  have hpow : ∀ i, i < K → 2 ^ i * 2 ≤ 2 ^ K := by
    intro i hi
    calc 2 ^ i * 2 = 2 ^ (i + 1) := by rw [pow_succ]
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (by omega)
  have hA2 : ∀ u v : Nat, aE.eval (("S", u) :: ("i", v) :: env) aenv = A := by
    intro u v; rw [eval_cons2_of_avoids aE hai has env aenv u v, hav]
  have hP2 : ∀ u v : Nat, pE.eval (("S", u) :: ("i", v) :: env) aenv = P := by
    intro u v; rw [eval_cons2_of_avoids pE hpi hps env aenv u v, hpv]
  refine dSafeR_seq_of rfl ?_ (dSafe_le_dSafeR dim recBase _ rfl off env aenv hr1)
  refine dSafeR_forRangeDown_of hd (fun i hi => ?_)
  have hiK : i < K := by rw [hkv] at hi; exact hi
  have h2 := hpow i hiK
  refine dSafeR_forRange_of hd (fun s hs => ?_)
  have hs' : 1 + s < 2 ^ i := by
    have hlt : s < 2 ^ i - 1 := by simpa [GExpr.eval] using hs
    have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
    omega
  refine dSafeR_mxRz_same _ _ rfl ?_ ?_ hne ?_
  · simp [GExpr.eval, hP2, hA2]
    omega
  · simp [GExpr.eval, hP2, hA2]
    omega
  · refine ⟨?_, ?_, ?_⟩
    · simp [GExpr.eval, hP2, hA2]; omega
    · simp [GExpr.eval, hP2, hA2]; omega
    · simp [GExpr.eval, hP2, hA2]; omega

/-- ★★★★★★ **THE PAPER'S WINDOWED LOOKUP, ∀ LAYOUT, RECORD-AWARE.** -/
theorem lookupOn_dSafeR (dim recBase off K W A P Q sigma : Nat)
    (aE WE addrE ppE posE strideE tOffE : GExpr) (env : VarEnv) (aenv : ArrEnv)
    (hav : aE.eval env aenv = K) (hWv : WE.eval env aenv = W)
    (haddrv : addrE.eval env aenv = A) (hppv : ppE.eval env aenv = P)
    (hposv : posE.eval env aenv = Q) (hstv : strideE.eval env aenv = sigma)
    (hai : AvoidsVar addrE "i") (has : AvoidsVar addrE "S")
    (hpi : AvoidsVar ppE "i") (hps : AvoidsVar ppE "S") (hpj : AvoidsVar ppE "jOut")
    (hWs : AvoidsVar WE "S")
    (hqs : AvoidsVar posE "S") (hqj : AvoidsVar posE "jOut")
    (hss : AvoidsVar strideE "S") (hsj : AvoidsVar strideE "jOut")
    (hd : 0 < dim) (hK : 0 < K)
    (hpp : off + P + 2 ^ K ≤ dim)
    (haddr : off + A + K ≤ dim)
    (hdisj : P + 2 ^ K ≤ A ∨ A + K ≤ P)
    (hout : ∀ j, j < W → off + (Q + sigma * j) < dim)
    (hsep : ∀ S j, S < 2 ^ K → j < W → P + S ≠ Q + sigma * j)
    (hrecpp : recBase + P + 2 ^ K ≤ dim)
    (hne : off ≠ recBase) :
    dSafeR dim recBase off
      (Circ.expand envD 2 (Circ.call "lookupPP" [aE, WE, addrE, ppE, posE, strideE, tOffE] MapExpr.idM))
      env aenv := by
  have hall := lookupOn_dSafe dim off K W A P Q sigma aE WE addrE ppE posE strideE tOffE env aenv
    hav hWv haddrv hppv hposv hstv hai has hpi hps hpj hWs hqs hqj hss hsj hd hK hpp haddr hdisj
    hout hsep
  rw [lookup_factors] at hall ⊢
  obtain ⟨h1, hr1⟩ := dSafe_seq_split rfl rfl rfl hall
  obtain ⟨h2, _hr2⟩ := dSafe_seq_split rfl rfl rfl hr1
  refine dSafeR_seq_of rfl (dSafe_le_dSafeR dim recBase _ rfl off env aenv h1)
    (dSafeR_seq_of rfl (dSafe_le_dSafeR dim recBase _ rfl off env aenv h2) ?_)
  exact ppReleaseOn_dSafeR dim recBase off K A P aE addrE ppE env aenv hav haddrv hppv
    hai has hpi hps hd hpp haddr hdisj hrecpp hne

/-! ## §6. ⚠★★★★★★ ANTI-VACUITY — THE HYPOTHESIS BUNDLES ARE SATISFIABLE AT THE SHIPPED LAYOUT

Every ∀-layout lemma above is instantiated back at `cfg3`'s OWN argument tuple, at
`RecordedStepFragment`'s `dim = 324`, `recBase = 200`, `off = 0`.  Nothing here is a reflection: the
`dSafeR` facts below come out of the ∀-layout lemmas by `omega` on the layout numbers.

⚠ These are the numbers `RecordedStepFragment` §3a obtained by `dSafeRB` reflection at the WHOLE
gadget; re-deriving the limbs parametrically is the evidence that the hypothesis bundles are not
merely non-empty but hold exactly where the shipped column already lives. -/

/-- ★★★★★ `mxSweep` at `cfg3` — `W = ell+1 = 5`, `B = help = 111`, `S = 3`.  ⚠ The record images
    reach `200 + 111 + 3·4 = 323`, which is why `RecordedStepFragment`'s `dim = 324` is EXACT: the
    ∀-layout `hrec` is satisfiable at 324 and NOT at 323. -/
theorem mxSweepOn_dSafeR_at_cfg3 :
    dSafeR 324 200 0 (mxSweepOn (GExpr.lit 5) (GExpr.lit 111) (GExpr.lit 3)) [] [] :=
  mxSweepOn_dSafeR 324 200 0 5 111 3 _ _ _ [] []
    rfl rfl rfl (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars])
    (by simp [AvoidsVar, GExpr.freeVars]) (by norm_num)
    (fun m hm => by omega) (fun m hm => by omega) (by norm_num)

/-- ⚠★★★★★ …and the SAME instantiation FAILS at `dim = 323`: `hrec` is unsatisfiable there.  This is
    the record-band range obligation being load-bearing, stated as an arithmetic theorem about the
    hypothesis rather than as a failed proof. -/
theorem mxSweepOn_hrec_is_exactly_324 :
    (∀ m, m < 5 → 200 + (111 + 3 * m) < 324) ∧ ¬ (∀ m, m < 5 → 200 + (111 + 3 * m) < 323) :=
  ⟨fun m hm => by omega, fun h => absurd (h 4 (by norm_num)) (by norm_num)⟩

/-- ★★★★★ `gidneyModAddBackRec` at `cfg3` — `bits = ell = 4`, `p = mod = 13`, `rslot = 120`,
    `off = helpBase = 111` (the limb runs under `Circ.embed helpE`).  The release wire is
    `111 + 3·5+2 = 128`; the record wire is `200 + 120 = 320`; `hsep` is `128 ≠ 320`. -/
theorem modAddBackRecOn_dSafeR_at_cfg3 :
    dSafeR 324 200 111
      (modAddBackRecOn (GExpr.lit 4) (GExpr.lit 13) (GExpr.lit 120) (GExpr.lit 0)) [] [] :=
  modAddBackRecOn_dSafeR 324 200 111 4 120 _ _ _ _ [] []
    rfl (by simp [AvoidsVar, GExpr.freeVars]) (by simp [AvoidsVar, GExpr.freeVars]) rfl
    (by norm_num) (fun i hi => by omega) (fun i hi => by omega) (by norm_num) (by norm_num)

/-- ★★★★ `gidneyModAddSub` at `cfg3`, same embed offset. -/
theorem modAddSubOn_dSafeR_at_cfg3 :
    dSafeR 324 200 111 (modAddSubOn (GExpr.lit 4) (GExpr.lit 0)) [] [] :=
  modAddSubOn_dSafeR 324 200 111 4 _ _ [] [] rfl (by simp [AvoidsVar, GExpr.freeVars])
    (by norm_num) (fun i hi => by omega) (fun i hi => by omega)

/-- ⚠★★★★★★ **THE DISJOINTNESS HYPOTHESIS CANNOT BE DROPPED** — and the counterexample is the one
    the column already carries.  At `recBase = 0` (record band ON the data band) `dSafeR` is FALSE
    for the shipped step gadget at a device where every wire exists, so a ∀-layout lemma proved
    without `hne` / `hsep` would be a proof of a false statement.  Read as a hypothesis check: at
    `off = 0, recBase = 0` the scalar `off ≠ recBase` is FALSE, exactly as it must be. -/
theorem disjointness_hypothesis_is_refutable :
    ¬ ((0 : Nat) ≠ 0)
    ∧ ¬ dSafeR 1000 0 0 RecordedStepFragment.gLoop3StepAtCfg3 []
          RecordedStepFragment.tbarOnes :=
  ⟨fun h => h rfl, RecordedStepFragment.gLoop3StepAtCfg3_dSafeR_refuted_at_colliding_recBase⟩

/-- ⚠★★★★ **AND THE BAND FORM IMPLIES THE FORM USED HERE.**  A caller who prefers to say "the record
    band sits at or above the data top" gets `hne` and `hsep` from it — so nothing was lost by
    choosing the weaker per-slot form.  Stated at `cfg3`'s data top `129`. -/
theorem band_form_implies_per_slot :
    ∀ off recBase q s : Nat, off + q < 129 → 129 ≤ recBase → off ≠ recBase ∧ off + q ≠ recBase + s :=
  fun off recBase q s h1 h2 => ⟨by omega, by omega⟩

#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.dSafeR_seq_of
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.dSafe_seq_split
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.dSafeR_mzCell
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.dSafeR_mxAt
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.dSafeR_mxRzAt
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.mxSweepOn_dSafeR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.gidneyMeasFirstRevOn_dSafeR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.gidneyMeasInteriorRevOn_dSafeR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.addNoCarryOn_dSafeR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.modAddSubOn_dSafeR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.condAddPNCOn_dSafeR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.modAddBackRecOn_dSafeR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.ppReleaseOn_dSafeR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.lookupOn_dSafeR
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.mxSweepOn_dSafeR_at_cfg3
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.mxSweepOn_hrec_is_exactly_324
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.modAddBackRecOn_dSafeR_at_cfg3
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.modAddSubOn_dSafeR_at_cfg3
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.disjointness_hypothesis_is_refutable
#verify_clean
  FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety.band_form_implies_per_slot

end FormalRV.Shor.ProgramAdapters.Gidney2025.RecordedLimbSafety
