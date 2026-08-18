/-
  FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Workspace
  ══════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★ **The measured unlookup's FRAME and RESET on `Circ.denote`** — Step 6 of the
  composite-value plan.

  ## Scope, stated before anything else

  FRAME and RESET only.  **No semantics.**  `LookupAdd/Lowering.lean` §5 proves `ge2021Unlookup` is
  outside the measured fragment for three independent reasons, so `toEGate`, `applyNat` and every
  reader proof are closed to it; `Circ.denote` is the only rail left, and on that rail the gadget's
  actual content — a PHASE correction — is invisible.  Nothing here claims otherwise, and §2 makes
  that precise rather than leaving it as a caveat: the phase-fixup stage is literally the identity
  on `denote`.

  The deliverable is the qubit-component fact the window fold needs: the unlookup returns every word
  wire to `false`, which is exactly `SegPre.word_clean` for window `k+1`.

  ## The argument, and why the peephole lemma cannot be reused

  `CircEGateBridge.denote_mzPeepOf` proves precisely this shape — record a wire, then conditionally
  `X` it, and the wire ends at `false` — but only for the ADJACENT pair `measure q c ⨾ cif c (X q)`.
  In `ge2021Unlookup` the `measure` is stage (1) and its matching `cif` is stage (5), with the two
  power products and the phase fixup in between.  So the peephole cannot bind them (that is
  `unlkAt_not_mzOnly`), and the intervening stages have to be shown harmless explicitly.

  Three facts do it, and `Circ.denote`'s own arms make each one sharp:

  * **`measure` does not collapse the qubit on this rail.**
    `.measure q c, s => (s.1, fun j => if j = ic then s.1 iq else s.2 j)` — the qubit register is
    returned UNCHANGED and only the classical slot is written.  So stage (1) is a pure record.
  * **Stage (3) is the identity.**  `Circ.Z q = .Rz q 0` and `Circ.CZ a b = .ctrl a (.Rz b 0)`
    (`GateLang.lean:200,202`), and `denote` sends `.Rz _ _` to `s`.  Every leaf of
    `maskedPhaseFlips` is a `Z` or a `skip`, so the whole phase fixup moves nothing at all (§2).
  * **Stages (2) and (4) are off the word.**  They write only inside the two power-product blocks,
    which the 2026-07-28 stride repair placed strictly ABOVE the address zone — and
    `RunwayChain/Layout.pos_lt_addrBase` puts every word position strictly BELOW it.

  The third is a FRAME claim, and the repo had no way to state one: `confinedTo`/`confinedIn`
  (`Contract/Instances/CircSyntax.lean`) are containment facts about the emitted TERM, carrying by
  charter "no `Interp`, no state space, no `applyNat`/`denote`".  Containment says which wires a
  circuit touches, never that the others are left alone.  That gap is closed generically by
  `Contract.CircIR.denote_frame` (added 2026-07-28), proved once by structural induction over all
  eighteen constructors, together with `denote_frame_of_confinedIn`, which turns any existing
  footprint certificate into a semantic frame.

  ⚠ `denote_frame` carries an `embedFree` hypothesis and that is not defensive noise: `Circ.embed`
  shifts qubit indices but passes the classical register through UNSHIFTED, while `Circ.wires`
  shifts both — so the classical half is FALSE without it, and
  `denote_frame_classical_needs_embedFree` exhibits the failure.  §1 discharges `embedFree` for this
  gadget by `rfl`.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.Bodies
import FormalRV.Contract.Instances.CircIR
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace

open FormalRV.Shor.Program.GateLang
open FormalRV.Contract.CircIR
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. The gadget is in `denote_frame`'s domain -/

/-- **The unlookup contains no `Circ.embed`**, at every argument tuple — so the classical half of
the generic frame applies to it.  `embedFree` never evaluates a `GExpr`, hence `rfl`. -/
theorem unlkAt_embedFree (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE
    ppLowE ppHighE tOffE : GExpr) :
    embedFree (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE)
      = true := rfl

/-- Each stage separately, for the per-stage frame applications below. -/
theorem stages_embedFree (WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE
    kE addrBaseE ppBaseE : GExpr) :
    embedFree (measStage WE posBaseE posStrideE segLenE segStrideE) = true
    ∧ embedFree (flipStage WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE) = true
    ∧ embedFree (resetStage WE posBaseE posStrideE segLenE segStrideE) = true
    ∧ embedFree (ppBody kE addrBaseE ppBaseE) = true
    ∧ embedFree (relBody kE addrBaseE ppBaseE) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## §2. ★★ THE PHASE FIXUP IS THE IDENTITY ON THIS RAIL

Not a caveat — a theorem.  `maskedPhaseFlips`' only non-`skip` leaf is
`Circ.ctrl (ppLow+mL) (Circ.Z (ppHigh+mH))`, and `Circ.Z q` is by definition `.Rz q 0`, which
`Circ.denote` sends to the identity.  So stage (3) of the unlookup contributes NOTHING to either
component, at every parameter tuple and every state.

This is the precise sense in which the unlookup's real content is invisible here, and it is why no
correctness claim about the phase may be made on the `denote` rail. -/

/-- One masked phase flip moves nothing. -/
theorem mpfInner_denote (env : VarEnv) (aenv : ArrEnv) (ppLowE ppHighE tOffE : GExpr)
    (s : DState) : Circ.denote env aenv (mpfInner ppLowE ppHighE tOffE) s = s := by
  show (if (GPred.testBit (.idx "Tbar" (.add tOffE (.var "mL"))) (.var "mH")).eval env aenv
        then Circ.denote env aenv (Circ.ctrl (.add ppLowE (.var "mL"))
              (Circ.Z (.add ppHighE (.var "mH")))) s
        else Circ.denote env aenv Circ.skip s) = s
  split
  · show (if s.1 ((GExpr.add ppLowE (.var "mL")).eval env aenv)
          then Circ.denote env aenv (Circ.Rz (.add ppHighE (.var "mH")) (.lit 0)) s else s) = s
    split <;> rfl
  · rfl

/-- The whole masked-phase-flip table moves nothing. -/
theorem mpfBody_denote (env : VarEnv) (aenv : ArrEnv) (kLE kHE ppLowE ppHighE tOffE : GExpr)
    (s : DState) : Circ.denote env aenv (mpfBody kLE kHE ppLowE ppHighE tOffE) s = s := by
  refine denote_forRange_invariant env aenv "mL" (.lit 0) (.pow (.lit 2) kLE) _
    (fun t => t = s) ?_ s rfl
  intro t k ht
  refine denote_forRange_invariant _ aenv "mH" (.lit 0) (.pow (.lit 2) kHE) _
    (fun u => u = s) ?_ t ht
  intro u m hu
  rw [mpfInner_denote]
  exact hu

/-- **★★ Stage (3) of the unlookup is the IDENTITY on `Circ.denote`** — both components, every
parameter tuple, every state. -/
theorem flipStage_denote (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE : GExpr) (s : DState) :
    Circ.denote env aenv (flipStage WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE) s
      = s := by
  refine denote_forRange_invariant env aenv "i" (.lit 0) WE _ (fun t => t = s) ?_ s rfl
  intro t k ht
  show (if t.2 ((wireE posBaseE posStrideE segLenE segStrideE).eval _ aenv)
        then Circ.denote _ aenv (mpfBody _ _ _ _ _) t else t) = s
  rw [mpfBody_denote]
  split <;> exact ht

/-- **★ …and it is not the identity because it is EMPTY.**  Fed a real width the stage emits real
wires, so §2 is a fact about the phase layer's invisibility on this rail, not about a loop that
never runs. -/
theorem flipStage_is_not_empty :
    (flipStage (.lit 2) (.lit 0) (.lit 1) (.lit 1) (.lit 1) (.lit 2) (.lit 40) (.lit 50)
        (.lit 0)).wires [] [] ≠ [] := by decide

/-! ## §3. ★ THE RECORD — stage (1) leaves the qubits alone

`H` and `measure` both return the qubit register unchanged on this rail, so the whole X-basis
measurement stage is a pure record: it writes classical slots and moves no bits. -/

/-- **★ Stage (1) does not touch the qubit register at all.** -/
theorem measStage_qubit_id (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE : GExpr) (s : DState) (p : Nat) :
    (Circ.denote env aenv (measStage WE posBaseE posStrideE segLenE segStrideE) s).1 p = s.1 p := by
  refine denote_forRange_invariant env aenv "i" (.lit 0) WE _ (fun t => t.1 p = s.1 p) ?_ s rfl
  intro t k ht
  show (Circ.denote _ aenv (Circ.seq (Circ.H _) (Circ.measure _ _)) t).1 p = s.1 p
  show ((Circ.denote _ aenv (Circ.measure _ _) (Circ.denote _ aenv (Circ.H _) t)).1 p = s.1 p)
  exact ht

/-- Where the loop body acts at trip index `k`.  ⚠ `Circ.denote`'s `forRange` arm binds
`("i", lo.eval + k)`, and `0 + k` is NOT defeq to `k` — so the binder is normalised here once and
every statement below is phrased through this abbreviation. -/
def wAt (env : VarEnv) (aenv : ArrEnv) (posBaseE posStrideE segLenE segStrideE : GExpr)
    (k : Nat) : Nat :=
  (wireE posBaseE posStrideE segLenE segStrideE).eval (("i", k) :: env) aenv

/-- **★★ Stage (1) RECORDS the entry value into the slot named by the wire.**

No injectivity is needed, and that is not an oversight: if two trip indices happened to name the
same wire, the second write would store `t.1` at that same wire — and `t.1` is still the ENTRY
qubit register, because `measStage` never moves a bit (§3).  So a repeated write stores the same
value, and the recorded content is correct either way. -/
theorem measStage_records (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE : GExpr) (s : DState) (j : Nat)
    (hj : j < WE.eval env aenv) :
    (Circ.denote env aenv (measStage WE posBaseE posStrideE segLenE segStrideE) s).2
        (wAt env aenv posBaseE posStrideE segLenE segStrideE j)
      = s.1 (wAt env aenv posBaseE posStrideE segLenE segStrideE j) := by
  set P := wAt env aenv posBaseE posStrideE segLenE segStrideE j with hP
  -- the single-iteration action, with the `0 + k` binder normalisation folded in
  have hstep : ∀ (t : DState) (k : Nat),
      Circ.denote (("i", 0 + k) :: env) aenv
          (Circ.seq (Circ.H (wireE posBaseE posStrideE segLenE segStrideE))
            (Circ.measure (wireE posBaseE posStrideE segLenE segStrideE)
              (wireE posBaseE posStrideE segLenE segStrideE))) t
        = (t.1, fun x => if x = wAt env aenv posBaseE posStrideE segLenE segStrideE k
            then t.1 (wAt env aenv posBaseE posStrideE segLenE segStrideE k) else t.2 x) := by
    intro t k
    rw [Nat.zero_add]
    rfl
  -- once the slot is correct it stays correct: later writes store `t.1`, which never changes.
  have hkeep : ∀ (ks : List Nat) (t : DState), (t.1 = s.1 ∧ t.2 P = s.1 P) →
      ((ks.foldl (fun acc k => Circ.denote (("i", 0 + k) :: env) aenv
        (Circ.seq (Circ.H (wireE posBaseE posStrideE segLenE segStrideE))
          (Circ.measure (wireE posBaseE posStrideE segLenE segStrideE)
            (wireE posBaseE posStrideE segLenE segStrideE))) acc) t).1 = s.1
      ∧ (ks.foldl (fun acc k => Circ.denote (("i", 0 + k) :: env) aenv
        (Circ.seq (Circ.H (wireE posBaseE posStrideE segLenE segStrideE))
          (Circ.measure (wireE posBaseE posStrideE segLenE segStrideE)
            (wireE posBaseE posStrideE segLenE segStrideE))) acc) t).2 P = s.1 P) := by
    intro ks
    refine foldl_invariant_mem (fun t : DState => t.1 = s.1 ∧ t.2 P = s.1 P) _ ks ?_
    intro t k _ ht
    rw [hstep t k]
    refine ⟨ht.1, ?_⟩
    show (if P = wAt env aenv posBaseE posStrideE segLenE segStrideE k
        then t.1 (wAt env aenv posBaseE posStrideE segLenE segStrideE k) else t.2 P) = s.1 P
    split
    · next hEq => rw [ht.1, ← hEq]
    · exact ht.2
  -- establish it at the trip index `j`, then keep it
  have hgo : ∀ (ks : List Nat) (t : DState), t.1 = s.1 → j ∈ ks →
      (ks.foldl (fun acc k => Circ.denote (("i", 0 + k) :: env) aenv
        (Circ.seq (Circ.H (wireE posBaseE posStrideE segLenE segStrideE))
          (Circ.measure (wireE posBaseE posStrideE segLenE segStrideE)
            (wireE posBaseE posStrideE segLenE segStrideE))) acc) t).2 P = s.1 P := by
    intro ks
    induction ks with
    | nil => intro t _ hmem; exact absurd hmem (by simp)
    | cons k ks ih =>
        intro t ht hmem
        show ((ks.foldl _ (Circ.denote (("i", 0 + k) :: env) aenv _ t)).2 P = s.1 P)
        by_cases hEq : P = wAt env aenv posBaseE posStrideE segLenE segStrideE k
        · refine (hkeep ks _ ⟨?_, ?_⟩).2
          · rw [hstep t k]; exact ht
          · rw [hstep t k]
            show (if P = wAt env aenv posBaseE posStrideE segLenE segStrideE k
                then t.1 (wAt env aenv posBaseE posStrideE segLenE segStrideE k)
                else t.2 P) = s.1 P
            rw [if_pos hEq, ht, ← hEq]
        · refine ih _ ?_ ?_
          · rw [hstep t k]; exact ht
          · rcases List.mem_cons.mp hmem with h | h
            · exact absurd (by rw [hP, h]) hEq
            · exact h
  show ((List.range (WE.eval env aenv - (GExpr.lit 0).eval env aenv)).foldl _ s).2 P = s.1 P
  refine hgo _ s rfl ?_
  simp only [eval_lit, Nat.sub_zero, List.mem_range]
  exact hj

/-! ## §5. ★★★ THE RESET — stage (5) drives every word wire to `false`

Here injectivity IS required, and for a real reason rather than a bookkeeping one: the slot still
holds the ENTRY value, so a second `cif` on the same wire would flip it back. `SegPre.pos_inj`
supplies exactly this, and `RunwayChain/Layout.laRw_segLayoutOK` proves it ∀-parameter at the
lookup-add's layout. -/

/-- **★★★ Stage (5) clears the word wire**, given that its slot records the wire's own current
value — which is what §4 establishes and what the frame carries across stages (2)–(4). -/
theorem resetStage_clears (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE : GExpr) (s : DState) (j : Nat)
    (hj : j < WE.eval env aenv)
    (hinj : ∀ a b, a < WE.eval env aenv → b < WE.eval env aenv →
      wAt env aenv posBaseE posStrideE segLenE segStrideE a
        = wAt env aenv posBaseE posStrideE segLenE segStrideE b → a = b)
    (hslot : s.2 (wAt env aenv posBaseE posStrideE segLenE segStrideE j)
      = s.1 (wAt env aenv posBaseE posStrideE segLenE segStrideE j)) :
    (Circ.denote env aenv (resetStage WE posBaseE posStrideE segLenE segStrideE) s).1
        (wAt env aenv posBaseE posStrideE segLenE segStrideE j) = false := by
  set P := wAt env aenv posBaseE posStrideE segLenE segStrideE j with hP
  have hstep : ∀ (t : DState) (k : Nat),
      Circ.denote (("i", 0 + k) :: env) aenv
          (Circ.cif (wireE posBaseE posStrideE segLenE segStrideE)
            (Circ.X (wireE posBaseE posStrideE segLenE segStrideE))) t
        = if t.2 (wAt env aenv posBaseE posStrideE segLenE segStrideE k)
          then (fun x => if x = wAt env aenv posBaseE posStrideE segLenE segStrideE k
                then !(t.1 (wAt env aenv posBaseE posStrideE segLenE segStrideE k)) else t.1 x, t.2)
          else t := by
    intro t k
    rw [Nat.zero_add]
    rfl
  -- once cleared, stays cleared: every other trip index names a different wire
  have hkeep : ∀ (ks : List Nat), (∀ m ∈ ks, m < WE.eval env aenv ∧ m ≠ j) →
      ∀ (t : DState), t.1 P = false →
      ((ks.foldl (fun acc k => Circ.denote (("i", 0 + k) :: env) aenv
        (Circ.cif (wireE posBaseE posStrideE segLenE segStrideE)
          (Circ.X (wireE posBaseE posStrideE segLenE segStrideE))) acc) t).1 P = false) := by
    intro ks hks
    refine foldl_invariant_mem (fun t : DState => t.1 P = false) _ ks ?_
    intro t k hk ht
    obtain ⟨hkW, hkj⟩ := hks k hk
    have hne : P ≠ wAt env aenv posBaseE posStrideE segLenE segStrideE k := by
      intro hEq
      exact hkj ((hinj k j hkW hj hEq.symm))
    rw [hstep t k]
    split
    · show (if P = wAt env aenv posBaseE posStrideE segLenE segStrideE k then _ else t.1 P) = false
      rw [if_neg hne]; exact ht
    · exact ht
  have hgo : ∀ (ks : List Nat), (∀ m ∈ ks, m < WE.eval env aenv) → List.Nodup ks → j ∈ ks →
      ∀ (t : DState), t.1 P = s.1 P → t.2 P = s.1 P →
      ((ks.foldl (fun acc k => Circ.denote (("i", 0 + k) :: env) aenv
        (Circ.cif (wireE posBaseE posStrideE segLenE segStrideE)
          (Circ.X (wireE posBaseE posStrideE segLenE segStrideE))) acc) t).1 P = false) := by
    intro ks
    induction ks with
    | nil => intro _ _ hmem; exact absurd hmem (by simp)
    | cons k ks ih =>
        intro hks hnd hmem t ht1 ht2
        have hnd' := List.nodup_cons.mp hnd
        show ((ks.foldl _ (Circ.denote (("i", 0 + k) :: env) aenv _ t)).1 P = false)
        by_cases hEq : P = wAt env aenv posBaseE posStrideE segLenE segStrideE k
        · -- this is the trip index that owns `P`; it clears it, and `j` cannot recur
          have hkj : k = j := hinj k j (hks k (by simp)) hj hEq.symm
          refine hkeep ks (fun m hm => ⟨hks m (by simp [hm]), ?_⟩) _ ?_
          · intro hmj
            apply hnd'.1
            rw [hkj, ← hmj]
            exact hm
          · rw [hstep t k, ← hEq]
            by_cases hb : t.2 P = true
            · rw [if_pos hb]
              show (if P = P then !(t.1 P) else t.1 P) = false
              rw [if_pos rfl, ht1, ← ht2, hb]
              rfl
            · rw [if_neg hb]
              have : t.2 P = false := by
                cases h : t.2 P with
                | false => rfl
                | true => exact absurd h hb
              rw [ht1, ← ht2, this]
        · refine ih (fun m hm => hks m (by simp [hm])) hnd'.2 ?_ _ ?_ ?_
          · rcases List.mem_cons.mp hmem with h | h
            · exact absurd (by rw [hP, h]) hEq
            · exact h
          · rw [hstep t k]
            split
            · show (if P = wAt env aenv posBaseE posStrideE segLenE segStrideE k
                  then _ else t.1 P) = s.1 P
              rw [if_neg hEq]; exact ht1
            · exact ht1
          · rw [hstep t k]; split <;> exact ht2
  show ((List.range (WE.eval env aenv - (GExpr.lit 0).eval env aenv)).foldl _ s).1 P = false
  refine hgo _ ?_ (by simpa using List.nodup_range) ?_ s rfl hslot
  · intro m hm
    simp only [eval_lit, Nat.sub_zero, List.mem_range] at hm
    exact hm
  · simp only [eval_lit, Nat.sub_zero, List.mem_range]
    exact hj

/-! ## §6. ★★★ THE COMPOSITE — the unlookup returns every word wire to `|0⟩`

The five stages compose exactly as the sketch in the header says.  Writing `s₀ … s₇` for the
intermediate states, the qubit at the word position `P` and the slot at `P` are tracked separately:

    qubit at P : s₀ →(1) unchanged →(2) frame →(3) identity →(4) frame → equals s₀.1 P
    slot  at P : s₀ →(1) becomes s₀.1 P →(2) frame →(3) identity →(4) frame → still s₀.1 P

so on entry to stage (5) the slot records the wire's own current value — which is precisely
`resetStage_clears`'s hypothesis, and it drives the wire to `false` whichever value that was.

The four power-product stages enter as explicit `∉ wires` hypotheses rather than being discharged
here.  That is deliberate and is the module's honest boundary: see §7. -/

/-- **★★★ `ge2021Unlookup` re-establishes `word_clean`.**

Every word wire ends at `false`, so window `k+1`'s `SegPre.word_clean` holds — the deliverable the
window fold consumes.  Stated on `Circ.denote`, the only rail open to this gadget, and claiming
NOTHING about the phase. -/
theorem unlkAt_clears_word (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (s : DState) (j : Nat)
    (hj : j < WE.eval env aenv)
    (hinj : ∀ a b, a < WE.eval env aenv → b < WE.eval env aenv →
      wAt env aenv posBaseE posStrideE segLenE segStrideE a
        = wAt env aenv posBaseE posStrideE segLenE segStrideE b → a = b)
    (hppL : wAt env aenv posBaseE posStrideE segLenE segStrideE j
      ∉ (ppBody (kLE wE) addrBaseE ppLowE).wires env aenv)
    (hppH : wAt env aenv posBaseE posStrideE segLenE segStrideE j
      ∉ (ppBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv)
    (hrelL : wAt env aenv posBaseE posStrideE segLenE segStrideE j
      ∉ (relBody (kLE wE) addrBaseE ppLowE).wires env aenv)
    (hrelH : wAt env aenv posBaseE posStrideE segLenE segStrideE j
      ∉ (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv) :
    (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1
      (wAt env aenv posBaseE posStrideE segLenE segStrideE j) = false := by
  set P := wAt env aenv posBaseE posStrideE segLenE segStrideE j with hP
  set s1 := Circ.denote env aenv (measStage WE posBaseE posStrideE segLenE segStrideE) s with hs1
  set s2 := Circ.denote env aenv (ppBody (kLE wE) addrBaseE ppLowE) s1 with hs2
  set s3 := Circ.denote env aenv (ppBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE) s2 with hs3
  set s5 := Circ.denote env aenv (relBody (kLE wE) addrBaseE ppLowE) s3 with hs5
  set s6 := Circ.denote env aenv (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE) s5 with hs6
  -- the qubit at `P` is untouched by stages (1)–(4)
  have hq1 : s1.1 P = s.1 P := measStage_qubit_id env aenv WE posBaseE posStrideE segLenE
    segStrideE s P
  have hq2 : s2.1 P = s1.1 P := denote_frame_qubit env aenv _ rfl s1 P hppL
  have hq3 : s3.1 P = s2.1 P := denote_frame_qubit env aenv _ rfl s2 P hppH
  have hq5 : s5.1 P = s3.1 P := denote_frame_qubit env aenv _ rfl s3 P hrelL
  have hq6 : s6.1 P = s5.1 P := denote_frame_qubit env aenv _ rfl s5 P hrelH
  -- the slot at `P` records the entry value and survives stages (2)–(4)
  have hc1 : s1.2 P = s.1 P := measStage_records env aenv WE posBaseE posStrideE segLenE
    segStrideE s j hj
  have hc2 : s2.2 P = s1.2 P := denote_frame_classical env aenv _ rfl s1 P hppL
  have hc3 : s3.2 P = s2.2 P := denote_frame_classical env aenv _ rfl s2 P hppH
  have hc5 : s5.2 P = s3.2 P := denote_frame_classical env aenv _ rfl s3 P hrelL
  have hc6 : s6.2 P = s5.2 P := denote_frame_classical env aenv _ rfl s5 P hrelH
  -- stage (3) is the identity, so it drops out of both chains
  have hflip : Circ.denote env aenv
      (flipStage WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE) s3 = s3 :=
    flipStage_denote env aenv WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE s3
  show (Circ.denote env aenv (resetStage WE posBaseE posStrideE segLenE segStrideE)
      (Circ.denote env aenv (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE)
        (Circ.denote env aenv (relBody (kLE wE) addrBaseE ppLowE)
          (Circ.denote env aenv
            (flipStage WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE) s3)))).1 P
    = false
  rw [hflip, ← hs5, ← hs6]
  exact resetStage_clears env aenv WE posBaseE posStrideE segLenE segStrideE s6 j hj hinj
    (by rw [hc6, hc5, hc3, hc2, hc1, hq6, hq5, hq3, hq2, hq1])

/-- **★★ THE FRAME THROUGH THE WHOLE UNLOOKUP.**  A qubit outside the two power-product blocks and
off the word register is returned untouched by the entire gadget.

This is what a caller needs in order to know the unlookup disturbs nothing else — in particular that
the ACCUMULATOR's augend wires, which carry the running sum, survive the release. Stage (1) needs no
hypothesis (`measStage_qubit_id`: it moves no bits at all) and neither does stage (3)
(`flipStage_denote`: it is the identity), so only the four power-product stages and the reset
contribute one each.

⚠ Note stage (3) is discharged by its IDENTITY, never by its footprint. `Circ.wires`'s `.ite` arm
evaluates the predicate, and `flipStage`'s leaf tests `idx "Tbar" …`, so at an unbound `"Tbar"` its
footprint collapses to `[]` and a frame routed through it would be trivially satisfiable. -/
theorem unlkAt_frame (env : VarEnv) (aenv : ArrEnv)
    (WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE : GExpr)
    (s : DState) (p : Nat)
    (hppL : p ∉ (ppBody (kLE wE) addrBaseE ppLowE).wires env aenv)
    (hppH : p ∉ (ppBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv)
    (hrelL : p ∉ (relBody (kLE wE) addrBaseE ppLowE).wires env aenv)
    (hrelH : p ∉ (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE).wires env aenv)
    (hres : p ∉ (resetStage WE posBaseE posStrideE segLenE segStrideE).wires env aenv) :
    (Circ.denote env aenv
        (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseE ppLowE ppHighE tOffE) s).1 p
      = s.1 p := by
  set s1 := Circ.denote env aenv (measStage WE posBaseE posStrideE segLenE segStrideE) s with hs1
  set s2 := Circ.denote env aenv (ppBody (kLE wE) addrBaseE ppLowE) s1 with hs2
  set s3 := Circ.denote env aenv (ppBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE) s2 with hs3
  set s5 := Circ.denote env aenv (relBody (kLE wE) addrBaseE ppLowE) s3 with hs5
  set s6 := Circ.denote env aenv (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE) s5 with hs6
  have h1 : s1.1 p = s.1 p := measStage_qubit_id env aenv WE posBaseE posStrideE segLenE
    segStrideE s p
  have h2 : s2.1 p = s1.1 p := denote_frame_qubit env aenv _ rfl s1 p hppL
  have h3 : s3.1 p = s2.1 p := denote_frame_qubit env aenv _ rfl s2 p hppH
  have h5 : s5.1 p = s3.1 p := denote_frame_qubit env aenv _ rfl s3 p hrelL
  have h6 : s6.1 p = s5.1 p := denote_frame_qubit env aenv _ rfl s5 p hrelH
  have hflip : Circ.denote env aenv
      (flipStage WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE) s3 = s3 :=
    flipStage_denote env aenv WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE s3
  show (Circ.denote env aenv (resetStage WE posBaseE posStrideE segLenE segStrideE)
      (Circ.denote env aenv (relBody (kHE wE) (hiAddrE wE addrBaseE) ppHighE)
        (Circ.denote env aenv (relBody (kLE wE) addrBaseE ppLowE)
          (Circ.denote env aenv
            (flipStage WE posBaseE posStrideE segLenE segStrideE wE ppLowE ppHighE tOffE) s3)))).1 p
    = s.1 p
  rw [hflip, ← hs5, ← hs6, denote_frame_qubit env aenv _ rfl s6 p hres, h6, h5, h3, h2, h1]

/-! ## §7. THE HONEST BOUNDARY, and the shipped instance

§6's four `∉ wires` hypotheses are the power-product stages' FOOTPRINT, and they are left as
hypotheses for a specific, checkable reason rather than out of caution.

`Unlookup/Layout.lean` already proves exactly the right containment — `ppBody_confinedIn` and
`relBody_confinedIn`, at every width — but both are stated at the BARE parameter names
`ppBody (.var "k") (.var "addrBase") (.var "ppBase")`, while `unlkAt` applies the same bodies at
COMPOUND arguments (`kLE wE = .div wE (.lit 2)`,
`hiAddrE wE addrBaseE = .add addrBaseE (.div wE (.lit 2))`).  Those are different Lean terms and
`confinedIn_seq` unifies syntactically, so the existing certificates do not apply as stated.
Generalising them to `GExpr` arguments needs the evaluation-stability side conditions that
`eval_var_skip` currently supplies only for `.var` — a mechanical but real piece of work, and the
one named residual of Step 6.

Meanwhile the hypotheses are DISCHARGED below at the shipped window-0 configuration, so §6 is not an
implication waiting on a fact nobody has: it fires, on the frozen program's own numbers.

`fullEnvG` gives `w = 3, W = 5`, and `gLaRunwayAt` supplies `posBase = q+2 = 2`, `posStride = 2`,
`segLen = gSep = 3`, `segStride = 2·pieceLen+1 = 9`; `RunwayChain/Bodies` puts window 0 at
`addrBase = 19`, `ppLow = addrBase + 2w = 25`, `ppHigh = ppLow + 2^⌊w/2⌋ = 27`.  The word occupies
`{2, 4, 6, 11, 13}` and both power-product blocks live in `[25, 31)`. -/

/-- The shipped window-0 parameter environment for `ge2021Unlookup`. -/
def envShipped : VarEnv :=
  [("W", 5), ("posBase", 2), ("posStride", 2), ("segLen", 3), ("segStride", 9),
   ("w", 3), ("addrBase", 19), ("ppLow", 25), ("ppHigh", 27)]

/-- The word positions, at the shipped layout — strictly below the power-product blocks. -/
theorem shipped_word_positions :
    (List.range 5).map (fun j => wAt envShipped [] (.var "posBase") (.var "posStride")
      (.var "segLen") (.var "segStride") j) = [2, 4, 6, 11, 13] := by decide

/-- **★★ The four footprint hypotheses of §6, DISCHARGED at the shipped configuration.**
Every word position is outside all four power-product stages' wires. -/
theorem shipped_word_off_powerProducts (j : Nat) (hj : j < 5) :
    wAt envShipped [] (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride") j
      ∉ (ppBody (kLE (.var "w")) (.var "addrBase") (.var "ppLow")).wires envShipped []
    ∧ wAt envShipped [] (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride") j
      ∉ (ppBody (kHE (.var "w")) (hiAddrE (.var "w") (.var "addrBase")) (.var "ppHigh")).wires
          envShipped []
    ∧ wAt envShipped [] (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride") j
      ∉ (relBody (kLE (.var "w")) (.var "addrBase") (.var "ppLow")).wires envShipped []
    ∧ wAt envShipped [] (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride") j
      ∉ (relBody (kHE (.var "w")) (hiAddrE (.var "w") (.var "addrBase")) (.var "ppHigh")).wires
          envShipped [] := by
  interval_cases j <;> refine ⟨by decide, by decide, by decide, by decide⟩

/-- The word map is injective below `W = 5` at the shipped layout. -/
theorem shipped_wAt_inj (a b : Nat) (ha : a < 5) (hb : b < 5)
    (h : wAt envShipped [] (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride") a
       = wAt envShipped [] (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride") b) :
    a = b := by
  interval_cases a <;> interval_cases b <;> simp_all <;> revert h <;> decide

/-- **★★★ THE SHIPPED INSTANCE.**  On the frozen program's own window-0 numbers, the measured
unlookup returns every one of the five word wires to `false`, from ANY entry state.

So §6 fires, and `word_clean` is re-established for window 1. -/
theorem shipped_unlkAt_clears_word (s : DState) (j : Nat) (hj : j < 5) :
    (Circ.denote envShipped []
        (unlkAt (.var "W") (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride")
          (.var "w") (.var "addrBase") (.var "ppLow") (.var "ppHigh") (.var "tOff")) s).1
      (wAt envShipped [] (.var "posBase") (.var "posStride") (.var "segLen") (.var "segStride") j)
      = false := by
  obtain ⟨h1, h2, h3, h4⟩ := shipped_word_off_powerProducts j hj
  refine unlkAt_clears_word envShipped [] _ _ _ _ _ _ _ _ _ _ s j (by simpa using hj)
    (fun a b ha hb => shipped_wAt_inj a b (by simpa using ha) (by simpa using hb)) h1 h2 h3 h4

/-- **★ …and the claim is not vacuous through an empty word register.**  At the shipped width the
loop really runs: five distinct wires are driven to `false`, not zero. -/
theorem shipped_word_is_nonempty :
    ((List.range 5).map (fun j => wAt envShipped [] (.var "posBase") (.var "posStride")
      (.var "segLen") (.var "segStride") j)).length = 5 := by decide

end FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.unlkAt_embedFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.stages_embedFree
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.mpfInner_denote
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.mpfBody_denote
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.flipStage_denote
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.flipStage_is_not_empty
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.measStage_qubit_id
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.measStage_records
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.resetStage_clears
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.unlkAt_frame
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.unlkAt_clears_word
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.shipped_word_positions
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.shipped_word_off_powerProducts
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.shipped_wAt_inj
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.shipped_unlkAt_clears_word
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace.shipped_word_is_nonempty
