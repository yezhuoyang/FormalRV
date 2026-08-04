/-
  FormalRV.Descent.CtrlAncReuse
  ─────────────────────────────
  **ANCILLA REUSE FOR ANCILLA-MEDIATED CONTROL: ONE SHARED WIRE INSTEAD OF ONE PER TOFFOLI.**

  ## The defect this closes

  `PPMCompile.ctrlAnc` (`PPMCompile.lean:502`) makes quantum control TOTAL — necessary because
  `Gate.ctrlBy .CCX = none` — by allocating a FRESH ancilla per Toffoli and threading a counter:

      ctrlAnc c anc (CCX a b t) = (CCX c a anc ; CCX anc b t ; CCX c a anc,  anc + 1)

  and `CtrlAncSideConditions.ctrlAnc_snd_eq` proves the counter advances by exactly the Toffoli
  count.  But the emitted block RESTORES its ancilla: the outer `CCX c a anc` pair cancels, so the
  wire is `0` before and after.  Fresh allocation is therefore pure waste — the ancilla ledger is a
  SUM where it should be a MAX.  `CtrlAncSideConditions`' own header calls this out as a resource
  warning; by the repo's hard rule (resource numbers on the paper-faithful object only) a scheme
  that carries one dead wire per Toffoli where one wire total suffices is a DEFECT, not a caveat.
  (The brief's N=15 estimate — ≈400 Toffoli per modular multiplier, ≈3200 across eight controlled
  powers — is quoted nowhere below as a theorem; what IS proved is the FACTOR, `toffCount g`.)

  ## What is here

  `ctrlAnc1 c anc g` — same emission, ONE shared ancilla wire `anc`, NO counter — plus:

    §2  numeric validation FIRST (the repo standing rule), with THREE NEGATIVE CONTROLS:
        dropping the uncompute leaves the wire dirty (`sweep … 5 … = false`) and then CORRUPTS a
        second block sharing it (`sweep … 3 … = false`), and a dirty INCOMING wire breaks even the
        correct version.  Every guard's oracle is the independent reference
        `refCtrl c g f = if f c then Gate.applyNat g f else f`, not a restatement of the emission.
    §3  `applyNat_ctrlAnc1` — the semantics, same statement as `PPMCompile.applyNat_ctrlAnc`.
        THE KEY INVARIANT is `ctrlAnc1_restores`: after one block the shared wire is STILL `0`
        (because `width g ≤ anc`, via `PPMCompile.applyNat_above`), which is exactly what the
        NEXT block in a `.seq` needs.  With no counter, the `.seq` case gets EASIER, not harder.
    §4  `opsOK_ctrlAnc1`, `width_ctrlAnc1_le`, `avoids_ctrlAnc1` — the three structural side
        conditions, from `CtrlAncSideConditions.wiresIn` exactly as `ctrlAnc`'s versions are.
    §1/§5  THE LEDGER: `ancCount1` (a MAX, not a sum), `ancCount1_le_one`, and
        `ancilla_improvement_factor` — the old budget is `toffCount g` times the new one.  §5 also
        proves the comparison is not bound-vs-bound: `width_ctrlAnc_ge` is a genuine LOWER bound on
        the fresh-ancilla emission, so `width_ctrlAnc1_saving` compares the two OBJECTS.  And the
        saving is FREE — `tcount_ctrlAnc1_eq_ctrlAnc` (identical T-count) and
        `applyNat_ctrlAnc1_eq_ctrlAnc` (identical action on the clean subspace).
    §6  `applyMat_ctrlAnc1` — matrix level.  Short because `applyMat` is *defined* pointwise from
        `Gate.applyNat` (`BasisAction.lean:232`): a push through the definition, not new work.
    §7  the same facts AT THE REAL SHOR ORACLE (`modmult_MCP_gate` under `gateShift`), reusing
        `OracleSideConditions` verbatim — including `ctrlPower1_width_tight`, the register size
        with no free parameter: body + phase register + ONE wire.

  ## Honest scope — what this does NOT claim

  * It does not touch `ctrlAnc`; nothing pre-existing is modified.  `ctrlAnc1` is a NEW variant and
    is NOT yet wired into `Circ.rots?`/`toPPM?` — wiring is the lead's, and the drop-in fact that
    makes it safe (`applyNat_ctrlAnc1_eq_ctrlAnc`, `applyMat_ctrlAnc1_eq_ctrlAnc`) is proved here.
  * `ancCount1 g ≤ 1` is the ancilla count of ONE controlled gate.  Assembling `k+1` controlled
    POWERS is out of scope here (as it is in `CtrlAncSideConditions`); whether those powers may
    also share the single wire follows from `ctrlAnc1_restores` but the assembly object does not
    exist yet, so no total is claimed for it.
  * Nothing here says the resulting register width is optimal, or that it is the paper's number.
    It says: `anc + ancCount1 g` in place of `anc + toffCount g`, both as theorems.
  * No `sorry`, no `axiom`, no `native_decide`; no `by decide` in any parameter-binding theorem
    (the `#guard`s in §2 are closed numeric witnesses).
-/
import FormalRV.Descent.CtrlAncSideConditions

namespace FormalRV.Descent.CtrlAncReuse

open FormalRV.Framework FormalRV.PauliRotation FormalRV.Resource FormalRV.BQAlgo FormalRV.Descent
open FormalRV.Descent.CtrlAncSideConditions (wiresIn toffCount wiresIn_gateShift)
open FormalRV.Shor.Program.GateLang (gateShift)

/-! ## §1. The single-ancilla variant, and its ancilla ledger. -/

/-- **TOTAL quantum control with ONE SHARED ancilla wire.**  Identical emission to
`PPMCompile.ctrlAnc` — `CCX c a anc ; CCX anc b t ; CCX c a anc` — but `anc` is a fixed parameter,
not a counter: every Toffoli of `g` borrows the SAME wire, which is legitimate precisely because
each block restores it (§3, `ctrlAnc1_restores`). -/
def ctrlAnc1 (c anc : Nat) : Gate → Gate
  | .I         => .I
  | .X q       => .CX c q
  | .CX a b    => .CCX c a b
  | .CCX a b t => .seq (.seq (.CCX c a anc) (.CCX anc b t)) (.CCX c a anc)
  | .seq g h   => .seq (ctrlAnc1 c anc g) (ctrlAnc1 c anc h)

/-- **The ancilla ledger, as a MAX.**  This is the whole content of the change: `toffCount`
(`CtrlAncSideConditions.lean:69`) SUMS over `.seq`, `ancCount1` takes the MAXIMUM — peak
concurrent usage, which is what a restored wire costs.  It is a function of the SOURCE gate; what
ties it to the emitted object is `width_ctrlAnc1_le` (§4), and only that theorem entitles the
name. -/
def ancCount1 : Gate → Nat
  | .I | .X _ | .CX _ _ => 0
  | .CCX _ _ _          => 1
  | .seq g h            => max (ancCount1 g) (ancCount1 h)

/-- The ancilla count is `0` or `1` — never more, whatever the body. -/
theorem ancCount1_le_one : ∀ g : Gate, ancCount1 g ≤ 1 := by
  intro g
  induction g with
  | I => exact Nat.zero_le _
  | X q => exact Nat.zero_le _
  | CX a b => exact Nat.zero_le _
  | CCX a b t => exact Nat.le_refl _
  | seq x y ihx ihy => simp only [ancCount1]; omega

/-- **★★★ THE COUNT, EXACTLY.**  One wire if the body contains a Toffoli, none if it does not —
so a Toffoli-free body pays NOTHING (its control is a plain `CX`/`CCX`). -/
theorem ancCount1_eq_ite : ∀ g : Gate, ancCount1 g = if toffCount g = 0 then 0 else 1 := by
  intro g
  induction g with
  | I => simp [ancCount1, toffCount]
  | X q => simp [ancCount1, toffCount]
  | CX a b => simp [ancCount1, toffCount]
  | CCX a b t => simp [ancCount1, toffCount]
  | seq x y ihx ihy =>
      simp only [ancCount1, toffCount, ihx, ihy]
      split_ifs <;> omega

theorem ancCount1_eq_one (g : Gate) (h : 0 < toffCount g) : ancCount1 g = 1 := by
  rw [ancCount1_eq_ite, if_neg (by omega : ¬ toffCount g = 0)]

theorem ancCount1_eq_zero (g : Gate) (h : toffCount g = 0) : ancCount1 g = 0 := by
  rw [ancCount1_eq_ite, if_pos h]

/-- The new ledger never exceeds the old one. -/
theorem ancCount1_le_toffCount (g : Gate) : ancCount1 g ≤ toffCount g := by
  rw [ancCount1_eq_ite]; split_ifs <;> omega

/-! ## §2. NUMERIC VALIDATION FIRST, WITH NEGATIVE CONTROLS (the repo standing rule).

The oracle is the INDEPENDENT reference `refCtrl` — the mathematical meaning of "controlled" —
so a guard cannot certify the emission by restating it.  Wires `0,1,2` are data, `3` is the
control, `4` is the shared ancilla; the sweep at `w = 5` therefore also checks RESTORATION. -/

/-- The reference: control set ⇒ act, control clear ⇒ identity; ancilla never mentioned. -/
def refCtrl (c : Nat) (g : Gate) (f : Nat → Bool) : Nat → Bool :=
  if f c then Gate.applyNat g f else f

private def bitsOfN (n : Nat) : Nat → Bool := fun i => n.testBit i

/-- All `2^4` inputs on wires `0..3` (so the ancilla wire `4` starts CLEAN), checking wires `< w`
against `refCtrl`. -/
private def sweep (c anc w : Nat) (mk : Nat → Nat → Gate → Gate) (g : Gate) : Bool :=
  (List.range 16).all fun n =>
    let f := bitsOfN n
    (List.range w).all fun i => Gate.applyNat (mk c anc g) f i == refCtrl c g f i

/-- NEGATIVE CONTROL: the same compiler with the UNCOMPUTE DROPPED. -/
private def ctrlAnc1NoUncompute (c anc : Nat) : Gate → Gate
  | .I         => .I
  | .X q       => .CX c q
  | .CX a b    => .CCX c a b
  | .CCX a b t => .seq (.CCX c a anc) (.CCX anc b t)
  | .seq g h   => .seq (ctrlAnc1NoUncompute c anc g) (ctrlAnc1NoUncompute c anc h)

private def gT  : Gate := .CCX 0 1 2
private def gTT : Gate := .seq (.CCX 0 1 2) (.CCX 0 2 1)

-- The test gate is genuinely NON-COMMUTING, else every claim below would be vacuous.
#guard Gate.applyNat gTT (bitsOfN 3) 1
         != Gate.applyNat (.seq (Gate.CCX 0 2 1) (Gate.CCX 0 1 2)) (bitsOfN 3) 1

-- POSITIVE: one shared wire is correct on the data AND restores the wire (w = 5), at 1, 2, 3 blocks.
#guard sweep 3 4 5 ctrlAnc1 gT = true
#guard sweep 3 4 5 ctrlAnc1 gTT = true
#guard sweep 3 4 5 ctrlAnc1 (.seq gTT (.CCX 1 2 0)) = true

-- NEGATIVE 1: drop the uncompute ⇒ data still right (w = 3) but the wire is left DIRTY (w = 5).
#guard sweep 3 4 3 ctrlAnc1NoUncompute gT = true
#guard sweep 3 4 5 ctrlAnc1NoUncompute gT = false
-- NEGATIVE 2: TWO BLOCKS SHARING A WIRE THAT IS NOT RESTORED ⇒ the DATA is corrupted (w = 3).
#guard sweep 3 4 3 ctrlAnc1NoUncompute gTT = false
-- NEGATIVE 3: a DIRTY INCOMING wire breaks even the correct version — the hypothesis
-- `∀ i, anc ≤ i → f i = false` in §3 is load-bearing, not decoration.
#guard ((List.range 32).all fun n =>
          (List.range 3).all fun i =>
            Gate.applyNat (ctrlAnc1 3 4 gT) (bitsOfN n) i == refCtrl 3 gT (bitsOfN n) i) = false

-- The two schemes AGREE on the clean subspace (§5 proves this at every parameter) …
#guard (List.range 16).all fun n =>
  (List.range 8).all fun i =>
    Gate.applyNat (ctrlAnc1 3 4 gTT) (bitsOfN n) i == Gate.applyNat (ctrlAnc 3 4 gTT).1 (bitsOfN n) i
-- … at the SAME T-count (42 = 42), so the saved wires are free …
#guard Gate.tcount (ctrlAnc1 3 4 gTT) == Gate.tcount (ctrlAnc 3 4 gTT).1
-- … and the wire budget: 2 fresh ancillas vs 1 shared.
#guard (ctrlAnc 3 4 gTT).2 - 4 == 2
#guard ancCount1 gTT == 1

/-! ## §3. THE SEMANTICS, and the invariant that makes sharing legal. -/

/-- **★★★ ONE SHARED ANCILLA IS ENOUGH.**  Same statement as `PPMCompile.applyNat_ctrlAnc`
(`PPMCompile.lean:595`): the controlled gate acts as `g` when the control bit is set and as the
identity when it is not — and the shared wire is restored, which is what the equation says (the
right-hand side never mentions `anc`).  Holds at every `c`, `anc`, `g`, `f`. -/
theorem applyNat_ctrlAnc1 (c anc : Nat) (hc : c < anc) : ∀ (g : Gate) (f : Nat → Bool),
    width g ≤ anc → avoids c g = true → opsOK g = true →
    (∀ i, anc ≤ i → f i = false) →
      Gate.applyNat (ctrlAnc1 c anc g) f = if f c then Gate.applyNat g f else f := by
  intro g
  induction g with
  | I => intro f _ _ _ _; simp [ctrlAnc1, Gate.applyNat]
  | X q =>
      intro f _ _ _ _
      funext i
      by_cases hfc : f c
      · simp [ctrlAnc1, Gate.applyNat, hfc]
      · simp [ctrlAnc1, hfc, update_apply]
        rintro rfl; rfl
  | CX x t =>
      intro f _ _ _ _
      funext i
      by_cases hfc : f c
      · simp [ctrlAnc1, Gate.applyNat, hfc]
      · simp [ctrlAnc1, hfc, update_apply]
        rintro rfl; rfl
  | CCX x y t =>
      -- identical emission to `ctrlAnc`, hence identical local argument
      intro f hw hav hops hf
      simp only [width, Nat.max_le] at hw
      have hanc : f anc = false := hf anc (Nat.le_refl _)
      have h1 : t ≠ anc := by omega
      have h2 : x ≠ anc := by omega
      have h3 : y ≠ anc := by omega
      have h4 : c ≠ anc := by omega
      have hct : t ≠ c := by simpa [avoids] using hav
      have hct' : c ≠ t := fun h => hct h.symm
      have hxt : x ≠ t := by simp [opsOK] at hops; tauto
      funext i
      show Gate.applyNat (Gate.CCX c x anc)
             (Gate.applyNat (Gate.CCX anc y t) (Gate.applyNat (Gate.CCX c x anc) f)) i = _
      simp only [Gate.applyNat, update_apply, hanc]
      by_cases hfc : f c <;> by_cases hi1 : i = anc <;> by_cases hi2 : i = t <;>
        simp_all
  | seq g h ihg ihh =>
      -- ★ THE REUSE STEP.  No counter to thread; instead the shared wire must still be clean.
      intro f hw hav hops hf
      simp only [width, Nat.max_le] at hw
      simp only [avoids, Bool.and_eq_true] at hav
      simp only [opsOK, Bool.and_eq_true] at hops
      show Gate.applyNat (ctrlAnc1 c anc h) (Gate.applyNat (ctrlAnc1 c anc g) f) = _
      rw [ihg f hw.1 hav.1 hops.1 hf]
      have hfc' : (if f c then Gate.applyNat g f else f) c = f c := by
        by_cases hfc : f c <;> simp [hfc, applyNat_avoids c g hav.1 f]
      -- the invariant: `g` cannot have touched anything at or above `anc`, so the wire is 0 again
      have hf' : ∀ i, anc ≤ i → (if f c then Gate.applyNat g f else f) i = false := by
        intro i hi
        by_cases hfc : f c
        · simp only [hfc, if_true]
          rw [applyNat_above g f i (Nat.le_trans hw.1 hi)]
          exact hf i hi
        · simp only [hfc]; exact hf i hi
      rw [ihh _ hw.2 hav.2 hops.2 hf', hfc']
      by_cases hfc : f c
      · simp [hfc]
      · simp [hfc]

/-- **★★★ THE KEY INVARIANT, NAMED.**  After a controlled block the shared wire — and every wire
above it — is back to `0`.  This is why the SAME wire may serve every Toffoli of `g`, and it is
exactly the hypothesis the next block of a `.seq` consumes.  Negative control 2 in §2 exhibits the
data corruption that occurs when this fails. -/
theorem ctrlAnc1_restores (c anc : Nat) (hc : c < anc) (g : Gate) (f : Nat → Bool)
    (hw : width g ≤ anc) (hav : avoids c g = true) (hops : opsOK g = true)
    (hf : ∀ i, anc ≤ i → f i = false) :
    ∀ i, anc ≤ i → Gate.applyNat (ctrlAnc1 c anc g) f i = false := by
  intro i hi
  rw [applyNat_ctrlAnc1 c anc hc g f hw hav hops hf]
  by_cases hfc : f c
  · simp only [hfc, if_true]
    rw [applyNat_above g f i (Nat.le_trans hw hi)]
    exact hf i hi
  · simp only [hfc]; exact hf i hi

/-! ## §4. The three structural side conditions, from `CtrlAncSideConditions.wiresIn`. -/

/-- **★★★ `ctrlAnc1` PRESERVES `opsOK`.**  Control strictly below the body's wires, the shared
ancilla at or above them.  Structural induction, no `decide` on the gate — and unlike
`opsOK_ctrlAnc` there is no counter to re-establish in the `.seq` case. -/
theorem opsOK_ctrlAnc1 (c lo hi anc : Nat) (hc : c < lo) (hanc : hi ≤ anc) :
    ∀ g : Gate, wiresIn lo hi g = true → opsOK g = true → opsOK (ctrlAnc1 c anc g) = true := by
  intro g
  induction g with
  | I => intro _ _; rfl
  | X q =>
      intro hw _
      simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp [ctrlAnc1, opsOK]; omega
  | CX a b =>
      intro hw ho
      simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [opsOK, decide_eq_true_eq] at ho
      simp [ctrlAnc1, opsOK, ho]
      omega
  | CCX a b t =>
      intro hw ho
      simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [opsOK, Bool.and_eq_true, decide_eq_true_eq] at ho
      simp [ctrlAnc1, opsOK]
      omega
  | seq x y ihx ihy =>
      intro hw ho
      simp only [wiresIn, Bool.and_eq_true] at hw
      simp only [opsOK, Bool.and_eq_true] at ho
      simp only [ctrlAnc1, opsOK, Bool.and_eq_true]
      exact ⟨ihx hw.1 ho.1, ihy hw.2 ho.2⟩

/-- **★★★ THE WIDTH BOUND — the resource payoff.**  The controlled body fits in
`anc + ancCount1 g`, where `ancCount1 g ≤ 1`.  Compare `CtrlAncSideConditions.width_ctrlAnc_le`,
whose bound is `(ctrlAnc c anc g).2 = anc + toffCount g`. -/
theorem width_ctrlAnc1_le (c lo hi anc : Nat) (hc : c < lo) (hanc : hi ≤ anc) :
    ∀ g : Gate, wiresIn lo hi g = true → width (ctrlAnc1 c anc g) ≤ anc + ancCount1 g := by
  intro g
  induction g with
  | I => intro _; simp [ctrlAnc1, width]
  | X q =>
      intro hw
      simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [ctrlAnc1, width, ancCount1, Nat.max_le]; omega
  | CX a b =>
      intro hw
      simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [ctrlAnc1, width, ancCount1, Nat.max_le]; omega
  | CCX a b t =>
      intro hw
      simp only [wiresIn, Bool.and_eq_true, decide_eq_true_eq] at hw
      simp only [ctrlAnc1, width, ancCount1, Nat.max_le]; omega
  | seq x y ihx ihy =>
      intro hw
      simp only [wiresIn, Bool.and_eq_true] at hw
      have h1 := ihx hw.1
      have h2 := ihy hw.2
      simp only [ctrlAnc1, width, ancCount1]
      omega

/-- **THE HEADLINE FORM.**  One shared wire: the controlled body never exceeds `anc + 1`, at every
parameter and for every body — no dependence on the Toffoli count at all. -/
theorem width_ctrlAnc1_le_succ (c lo hi anc : Nat) (hc : c < lo) (hanc : hi ≤ anc)
    (g : Gate) (hw : wiresIn lo hi g = true) : width (ctrlAnc1 c anc g) ≤ anc + 1 :=
  le_trans (width_ctrlAnc1_le c lo hi anc hc hanc g hw)
    (Nat.add_le_add_left (ancCount1_le_one g) anc)

/-- **★★ THE CONTROL WIRE SURVIVES.**  `ctrlAnc1` writes only what `g` writes, plus the shared
ancilla; so any wire `g` avoids and that is not the ancilla is still avoided.  This is what lets
successive controlled gates be composed (each one's control is another's read-only wire). -/
theorem avoids_ctrlAnc1 (c anc w : Nat) (hwa : w ≠ anc) :
    ∀ g : Gate, avoids w g = true → avoids w (ctrlAnc1 c anc g) = true := by
  intro g
  induction g with
  | I => intro _; rfl
  | X q => intro h; simpa [ctrlAnc1, avoids] using h
  | CX a b => intro h; simpa [ctrlAnc1, avoids] using h
  | CCX a b t =>
      intro h
      simp only [avoids, bne_iff_ne, ne_eq] at h
      simp only [ctrlAnc1, avoids, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨⟨fun hh => hwa hh.symm, h⟩, fun hh => hwa hh.symm⟩
  | seq x y ihx ihy =>
      intro h
      simp only [avoids, Bool.and_eq_true] at h
      simp only [ctrlAnc1, avoids, Bool.and_eq_true]
      exact ⟨ihx h.1, ihy h.2⟩

/-- The specialisation actually used: the CONTROL wire itself is never written. -/
theorem avoids_ctrlAnc1_self (c anc : Nat) (hca : c ≠ anc) (g : Gate) (h : avoids c g = true) :
    avoids c (ctrlAnc1 c anc g) = true :=
  avoids_ctrlAnc1 c anc c hca g h

/-! ## §5. THE IMPROVEMENT AGAINST `ctrlAnc`, as theorems (the ledger itself is in §1). -/

/-- **★★★ THE IMPROVEMENT, ON THE RECORD.**  `CtrlAncSideConditions.ctrlAnc_snd_eq` says the
fresh-ancilla scheme consumes exactly `toffCount g` wires; this says the shared-wire scheme
consumes exactly one.  So the OLD budget is the NEW budget times the Toffoli count: the improvement
factor IS `toffCount g`.  (The brief's N=15 figures — ≈400 Toffoli per multiplier, ≈3200 wires
across eight powers — are the instance of this factor, not part of the statement.) -/
theorem ancilla_improvement_factor (c anc : Nat) (g : Gate) (h : 0 < toffCount g) :
    ancCount1 g = 1 ∧ (ctrlAnc c anc g).2 - anc = toffCount g * ancCount1 g := by
  have h1 := CtrlAncSideConditions.ctrlAnc_snd_eq c g anc
  have h2 := ancCount1_eq_one g h
  refine ⟨h2, ?_⟩
  rw [h2, Nat.mul_one, h1]
  omega

/-- **THE OLD SCHEME REALLY IS THAT WIDE.**  `CtrlAncSideConditions.width_ctrlAnc_le` is only an
UPPER bound, so on its own it cannot witness an improvement.  This is the matching LOWER bound: the
fresh-ancilla emission genuinely reaches wire `anc + toffCount g - 1`, because the last Toffoli of
`g` is controlled through it. -/
theorem width_ctrlAnc_ge (c : Nat) : ∀ (g : Gate) (anc : Nat), 0 < toffCount g →
    anc + toffCount g ≤ width (ctrlAnc c anc g).1 := by
  intro g
  induction g with
  | I => intro anc h; simp [toffCount] at h
  | X q => intro anc h; simp [toffCount] at h
  | CX a b => intro anc h; simp [toffCount] at h
  | CCX a b t => intro anc _; simp only [ctrlAnc, toffCount, width]; omega
  | seq x y ihx ihy =>
      intro anc h
      simp only [toffCount] at h
      -- normalise the threaded counter to `anc + toffCount x` (`ctrlAnc_snd_eq`) so the two
      -- occurrences of the inner emission are the SAME term
      simp only [ctrlAnc, toffCount, width, CtrlAncSideConditions.ctrlAnc_snd_eq]
      rcases Nat.eq_zero_or_pos (toffCount y) with hy | hy
      · have hx := ihx anc (by omega)
        omega
      · have hyy := ihy (anc + toffCount x) hy
        omega

/-- **★★★ THE SAVING, AS AN INEQUALITY BETWEEN THE TWO OBJECTS' WIDTHS.**  Not bound-vs-bound: the
shared-wire emission is narrower than the fresh-ancilla emission by at least `toffCount g - 1`
wires, at every parameter and for every body satisfying the same side conditions `ctrlAnc` needs. -/
theorem width_ctrlAnc1_saving (c lo hi anc : Nat) (hc : c < lo) (hanc : hi ≤ anc)
    (g : Gate) (hw : wiresIn lo hi g = true) (h : 0 < toffCount g) :
    width (ctrlAnc1 c anc g) + (toffCount g - 1) ≤ width (ctrlAnc c anc g).1 := by
  have h1 := width_ctrlAnc1_le_succ c lo hi anc hc hanc g hw
  have h2 := width_ctrlAnc_ge c g anc h
  omega

/-! ### The saving is FREE: identical T-count (proved here), identical action on the clean
subspace (proved here), and the same `opsOK`/`avoids` side conditions re-established in §4. -/

/-- The ancilla ledger duplicated in `CtrlAncSideConditions.toffCount` IS the shared
`Resource.countToffoli` — stated so §5 speaks the repo's own count API (hard rule: no
paper-local private count frameworks). -/
theorem toffCount_eq_countToffoli : ∀ g : Gate, toffCount g = countToffoli g := by
  intro g
  induction g with
  | I => rfl
  | X q => rfl
  | CX a b => rfl
  | CCX a b t => rfl
  | seq x y ihx ihy => simp only [toffCount, countToffoli, ihx, ihy]

/-- The T-count in closed form, over the shared `Resource` counters: a controlled `X` is a `CX`
(free), a controlled `CX` is one Toffoli (7 T), and a controlled Toffoli is the three-Toffoli block
(21 T). -/
theorem tcount_ctrlAnc1 (c anc : Nat) : ∀ g : Gate,
    Gate.tcount (ctrlAnc1 c anc g) = 7 * countCNOT g + 21 * countToffoli g := by
  intro g
  induction g with
  | I => rfl
  | X q => rfl
  | CX a b => rfl
  | CCX a b t => rfl
  | seq x y ihx ihy =>
      simp only [ctrlAnc1, Gate.tcount, countCNOT, countToffoli, ihx, ihy]
      ring

/-- The same closed form for the fresh-ancilla scheme — in particular its T-count does not depend
on the ancilla counter at all. -/
theorem tcount_ctrlAnc (c : Nat) : ∀ (g : Gate) (anc : Nat),
    Gate.tcount (ctrlAnc c anc g).1 = 7 * countCNOT g + 21 * countToffoli g := by
  intro g
  induction g with
  | I => intro _; rfl
  | X q => intro _; rfl
  | CX a b => intro _; rfl
  | CCX a b t => intro _; rfl
  | seq x y ihx ihy =>
      intro anc
      simp only [ctrlAnc, Gate.tcount, countCNOT, countToffoli, ihx, ihy]
      ring

/-- **THE T-COUNT IS UNCHANGED.**  Wire reuse costs no time: `ctrlAnc1` and `ctrlAnc` emit the same
gates in the same order, only on different wires.  So the §5 saving is pure — there is no
space/time trade being hidden here. -/
theorem tcount_ctrlAnc1_eq_ctrlAnc (c anc : Nat) (g : Gate) :
    Gate.tcount (ctrlAnc1 c anc g) = Gate.tcount (ctrlAnc c anc g).1 := by
  rw [tcount_ctrlAnc1 c anc g, tcount_ctrlAnc c g anc]

/-- **★★ DROP-IN REPLACEMENT (Boolean level).**  On the clean-ancilla subspace the two schemes are
the SAME function, so any consumer of `PPMCompile.applyNat_ctrlAnc` may switch to `ctrlAnc1`
without reproving anything about its semantics. -/
theorem applyNat_ctrlAnc1_eq_ctrlAnc (c anc : Nat) (g : Gate) (f : Nat → Bool)
    (hc : c < anc) (hw : width g ≤ anc) (hav : avoids c g = true) (hops : opsOK g = true)
    (hf : ∀ i, anc ≤ i → f i = false) :
    Gate.applyNat (ctrlAnc1 c anc g) f = Gate.applyNat (ctrlAnc c anc g).1 f := by
  rw [applyNat_ctrlAnc1 c anc hc g f hw hav hops hf,
      applyNat_ctrlAnc c g anc f hc hw hav hops hf]

/-! ## §6. THE SEMANTIC STEP AT MATRIX LEVEL.

`applyMat` is *defined* pointwise from `Gate.applyNat` (`BasisAction.lean:232`)

    applyMat n g i j = if ∀ k < n, i.testBit k = Gate.applyNat g (j.testBit ·) k then 1 else 0

so §3 transports through it directly.  The clean-ancilla condition becomes a hypothesis on the
COLUMN index `j`: bits in `[anc, n)` are zero (bits `≥ n` are zero automatically as `j < 2^n`). -/

/-- **★★★ THE SHARED-ANCILLA CONTROL IS THE CONTROLLED MATRIX.**  Mirrors
`CtrlAncSideConditions.applyMat_ctrlAnc` at every `n`, `c`, `anc`, `g`. -/
theorem applyMat_ctrlAnc1 (n c anc : Nat) (g : Gate)
    (hc : c < anc) (hw : width g ≤ anc) (hav : avoids c g = true) (hops : opsOK g = true)
    (i j : Fin (2 ^ n))
    (hj : ∀ k, anc ≤ k → k < n → (j : Nat).testBit k = false) :
    applyMat n (ctrlAnc1 c anc g) i j
      = if (j : Nat).testBit c then applyMat n g i j else applyMat n Gate.I i j := by
  have hclean : ∀ b, anc ≤ b → (fun b => (j : Nat).testBit b) b = false := by
    intro b hb
    by_cases hbn : b < n
    · exact hj b hb hbn
    · exact Nat.testBit_lt_two_pow
        (lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have key := applyNat_ctrlAnc1 c anc hc g (fun b => (j : Nat).testBit b) hw hav hops hclean
  by_cases hb : (j : Nat).testBit c
  · simp only [applyMat, key, hb, if_true]
  · simp only [applyMat, key, hb, CtrlAncSideConditions.applyNat_I]
    simp

/-- **★★ DROP-IN REPLACEMENT (matrix level).**  The two schemes have the SAME matrix entries on
every clean-ancilla column — the form the controlled-powers stage consumes. -/
theorem applyMat_ctrlAnc1_eq_ctrlAnc (n c anc : Nat) (g : Gate)
    (hc : c < anc) (hw : width g ≤ anc) (hav : avoids c g = true) (hops : opsOK g = true)
    (i j : Fin (2 ^ n))
    (hj : ∀ k, anc ≤ k → k < n → (j : Nat).testBit k = false) :
    applyMat n (ctrlAnc1 c anc g) i j = applyMat n (ctrlAnc c anc g).1 i j := by
  rw [applyMat_ctrlAnc1 n c anc g hc hw hav hops i j hj,
      CtrlAncSideConditions.applyMat_ctrlAnc n c anc g hc hw hav hops i j hj]

/-! ## §7. AT THE REAL SHOR ORACLE — the same facts, reusing `OracleSideConditions`.

Control wire `i < k` (a phase wire), body `gateShift k (modmult_MCP_gate …)` (the real modular
multiplier), the single shared ancilla at or above both.  These are the exact analogues of
`CtrlAncSideConditions.ctrlPower_opsOK` / `ctrlPower_width_le` / `applyMat_ctrlPower`, with the
per-Toffoli ancilla count replaced by one. -/

theorem ctrlPower1_opsOK (i k bits N a ainv anc : Nat) (hik : i < k)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (hanc : k + width (modmult_MCP_gate bits N a ainv) ≤ anc) :
    opsOK (ctrlAnc1 i anc (gateShift k (modmult_MCP_gate bits N a ainv))) = true := by
  refine opsOK_ctrlAnc1 i k (k + width (modmult_MCP_gate bits N a ainv)) anc hik hanc _
    (wiresIn_gateShift k _) ?_
  rw [OracleSideConditions.opsOK_gateShift]
  exact OracleSideConditions.modmult_opsOK bits N a ainv hbits hN_pos hN hN2

/-- **★★★ THE RESOURCE STATEMENT ON THE REAL ORACLE.**  One controlled power of the real modular
multiplier needs at most ONE wire above the body — where
`CtrlAncSideConditions.ctrlPower_width_le` needs `toffCount (gateShift k (modmult_MCP_gate …))`,
i.e. one per Toffoli of the multiplier. -/
theorem ctrlPower1_width_le (i k bits N a ainv anc : Nat) (hik : i < k)
    (hanc : k + width (modmult_MCP_gate bits N a ainv) ≤ anc) :
    width (ctrlAnc1 i anc (gateShift k (modmult_MCP_gate bits N a ainv))) ≤ anc + 1 :=
  width_ctrlAnc1_le_succ i k (k + width (modmult_MCP_gate bits N a ainv)) anc hik hanc _
    (wiresIn_gateShift k _)

/-- The real oracle's controlled power, semantically, with the single shared wire. -/
theorem applyMat_ctrlPower1 (n i k bits N a ainv anc : Nat) (hik : i < k)
    (hbits : 1 ≤ bits) (hN_pos : 0 < N) (hN : N ≤ 2 ^ bits) (hN2 : 2 * N ≤ 2 ^ bits)
    (hanc : k + width (modmult_MCP_gate bits N a ainv) ≤ anc)
    (x y : Fin (2 ^ n))
    (hy : ∀ q, anc ≤ q → q < n → (y : Nat).testBit q = false) :
    applyMat n (ctrlAnc1 i anc (gateShift k (modmult_MCP_gate bits N a ainv))) x y
      = if (y : Nat).testBit i
        then applyMat n (gateShift k (modmult_MCP_gate bits N a ainv)) x y
        else applyMat n Gate.I x y :=
  applyMat_ctrlAnc1 n i anc _ (by omega)
    (le_trans (OracleSideConditions.width_gateShift_le k _) (by omega))
    (OracleSideConditions.avoids_gateShift i k hik _)
    (by rw [OracleSideConditions.opsOK_gateShift]
        exact OracleSideConditions.modmult_opsOK bits N a ainv hbits hN_pos hN hN2)
    x y hy

/-- **★★★ THE REGISTER SIZE, WITH NO FREE PARAMETER.**  Put the shared wire immediately above the
body: one controlled power of the real modular multiplier then occupies
`k + width (modmult_MCP_gate …) + 1` wires — the phase register, the body, and ONE more.  The
fresh-ancilla scheme at the same placement occupies at least
`k + width (modmult_MCP_gate …) + toffCount (gateShift k (modmult_MCP_gate …))`
(`width_ctrlAnc_ge`), i.e. one extra wire per Toffoli of the multiplier. -/
theorem ctrlPower1_width_tight (i k bits N a ainv : Nat) (hik : i < k) :
    width (ctrlAnc1 i (k + width (modmult_MCP_gate bits N a ainv))
             (gateShift k (modmult_MCP_gate bits N a ainv)))
      ≤ k + width (modmult_MCP_gate bits N a ainv) + 1 :=
  ctrlPower1_width_le i k bits N a ainv _ hik (Nat.le_refl _)

/-- The control wire of a controlled power survives it — the composition fact for the powers
stage (each phase wire is read-only for every other power's block). -/
theorem avoids_ctrlPower1 (i k bits N a ainv anc : Nat) (hik : i < k)
    (hanc : k + width (modmult_MCP_gate bits N a ainv) ≤ anc) :
    avoids i (ctrlAnc1 i anc (gateShift k (modmult_MCP_gate bits N a ainv))) = true :=
  avoids_ctrlAnc1_self i anc (by omega) _ (OracleSideConditions.avoids_gateShift i k hik _)

/-! ## §8. Axiom-cleanliness gates (build-FAILING, not informational). -/

#verify_clean FormalRV.Descent.CtrlAncReuse.applyNat_ctrlAnc1
#verify_clean FormalRV.Descent.CtrlAncReuse.ctrlAnc1_restores
#verify_clean FormalRV.Descent.CtrlAncReuse.opsOK_ctrlAnc1
#verify_clean FormalRV.Descent.CtrlAncReuse.width_ctrlAnc1_le
#verify_clean FormalRV.Descent.CtrlAncReuse.width_ctrlAnc1_le_succ
#verify_clean FormalRV.Descent.CtrlAncReuse.avoids_ctrlAnc1
#verify_clean FormalRV.Descent.CtrlAncReuse.avoids_ctrlAnc1_self
#verify_clean FormalRV.Descent.CtrlAncReuse.ancCount1_le_one
#verify_clean FormalRV.Descent.CtrlAncReuse.ancCount1_eq_ite
#verify_clean FormalRV.Descent.CtrlAncReuse.ancCount1_eq_one
#verify_clean FormalRV.Descent.CtrlAncReuse.ancCount1_eq_zero
#verify_clean FormalRV.Descent.CtrlAncReuse.ancCount1_le_toffCount
#verify_clean FormalRV.Descent.CtrlAncReuse.ancilla_improvement_factor
#verify_clean FormalRV.Descent.CtrlAncReuse.width_ctrlAnc_ge
#verify_clean FormalRV.Descent.CtrlAncReuse.width_ctrlAnc1_saving
#verify_clean FormalRV.Descent.CtrlAncReuse.toffCount_eq_countToffoli
#verify_clean FormalRV.Descent.CtrlAncReuse.tcount_ctrlAnc1_eq_ctrlAnc
#verify_clean FormalRV.Descent.CtrlAncReuse.tcount_ctrlAnc1
#verify_clean FormalRV.Descent.CtrlAncReuse.tcount_ctrlAnc
#verify_clean FormalRV.Descent.CtrlAncReuse.applyNat_ctrlAnc1_eq_ctrlAnc
#verify_clean FormalRV.Descent.CtrlAncReuse.applyMat_ctrlAnc1
#verify_clean FormalRV.Descent.CtrlAncReuse.applyMat_ctrlAnc1_eq_ctrlAnc
#verify_clean FormalRV.Descent.CtrlAncReuse.ctrlPower1_opsOK
#verify_clean FormalRV.Descent.CtrlAncReuse.ctrlPower1_width_le
#verify_clean FormalRV.Descent.CtrlAncReuse.ctrlPower1_width_tight
#verify_clean FormalRV.Descent.CtrlAncReuse.applyMat_ctrlPower1
#verify_clean FormalRV.Descent.CtrlAncReuse.avoids_ctrlPower1

end FormalRV.Descent.CtrlAncReuse
