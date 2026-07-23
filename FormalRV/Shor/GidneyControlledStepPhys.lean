/-
  FormalRV.Shor.GidneyControlledStepPhys — the PHYSICAL (phase-perfect) Babbush lookup instantiated at
  the concrete controlled-Gidney windowed-step layout, and an abstract-adder physical step wrapper.
  ════════════════════════════════════════════════════════════════════════════════════════════

  `cGcStepLookupPhys` is `MeasuredBabbushPhys.unaryQROMPosPhys` at the exact maps `cGcStepLookup` uses;
  `cGcStepLookupPhys_outer_on_clean` transports `unaryQROMPosPhys_outer_on_clean` to those maps (all
  layout/disjointness premises discharged by `simp`/`omega`): the physical lookup preserves off-diagonal
  outer products `|f₁⟩⟨f₂| ↦ |applyNat(cGcStepLookup)·⟩⟨·|` on clean `gcCAnc` inputs, with NO
  `gcAIdxAt` (address) branch-agreement hypothesis.  `cGcStepPhysWithAdder` = `lookupPhys ; adderPhys ;
  lookupPhys` for an ABSTRACT physical adder channel `adderPhys`; `cGcStepPhysWithAdder_outer_of_adder`
  reduces the whole step's off-diagonal coherence to ONE coherence hypothesis about `adderPhys` on the
  post-first-lookup branches — both lookups discharged, no `MeasCompatible`, no claim that `EGate.toCom`
  of the adder is phase-perfect.  A Gidney-based semantic fill-in (conservative two-lookup accounting).

  No `sorry`, no `native_decide`, no axioms beyond the prelude (enforced by `#verify_clean`).
-/
import FormalRV.Shor.GidneyControlledStepCoherence
import FormalRV.Shor.MeasuredBabbushPhys
import FormalRV.Verifier

namespace FormalRV.Shor.GidneyControlledStepPhys

open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.BQAlgo
open FormalRV.Shor.MeasUncompute
open FormalRV.Arithmetic.MeasuredAdder
open FormalRV.Shor.GidneyCheapModMul
open FormalRV.Shor.GidneyControlledStep
open FormalRV.Shor.GidneyControlledStepCoherence
open FormalRV.Shor.GidneyCheapControlledModMul (cGidneyModAddRegMeasured cGidneyModAddRegMeasured_frame_ge)
open FormalRV.Shor.MeasuredBabbushRead
open FormalRV.Shor.MeasuredBabbushPhys
open Matrix

/-- **Deliverable 1** — the physical Babbush lookup at the concrete `cGcStep` maps. -/
noncomputable def cGcStepLookupPhys (dim w bits a N numWin j : Nat) : BaseCom dim :=
  unaryQROMPosPhys dim (gcAIdxAt w bits j) (gcCAnc w bits numWin)
    (srcA_idx (cGcLocalCtrl w bits numWin)) (bits + 1) (biasedTableValue a N bits w j) w
    (gcCtrl w bits numWin) 0

/-- **Deliverable 2** — the physical lookup preserves off-diagonal outer products on clean `gcCAnc`
    inputs, mapping `|f₁⟩⟨f₂|` to `|applyNat(cGcStepLookup)·⟩⟨·|`, with NO `gcAIdxAt` (address)
    branch-agreement hypothesis.  All layout bounds/disjointness discharged by `simp`/`omega`. -/
theorem cGcStepLookupPhys_outer_on_clean (dim w n a N numWin j : Nat)
    (hw : 0 < w) (hj : j < numWin) (hdim0 : 0 < dim)
    (hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ dim)
    (f₁ f₂ : Nat → Bool)
    (hclean₁ : ∀ i, i < w → f₁ (gcCAnc w (n + 1) numWin i) = false)
    (hclean₂ : ∀ i, i < w → f₂ (gcCAnc w (n + 1) numWin i) = false) :
    c_eval (cGcStepLookupPhys dim w (n + 1) a N numWin j) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁)
        * (f_to_vec dim (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂))ᴴ := by
  unfold cGcStepLookupPhys cGcStepLookup
  have hjw : j * w + w ≤ numWin * w := by
    calc j * w + w = (j + 1) * w := by ring
      _ ≤ numWin * w := Nat.mul_le_mul_right w hj
  have hc_inj : ∀ i i', gcCAnc w (n + 1) numWin i = gcCAnc w (n + 1) numWin i' → i = i' := by
    intro i i' h; simp only [gcCAnc] at h; omega
  exact unaryQROMPosPhys_outer_on_clean dim (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
    (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1) (biasedTableValue a N (n + 1) w j)
    hdim0 hc_inj
    w (gcCtrl w (n + 1) numWin) 0 f₁ f₂
    (by simp only [gcCtrl, gcYBase] at hdim ⊢; omega)                                  -- ctrl < dim
    (by intro i hi; simp only [gcAIdxAt, gcCtrl, gcYBase] at hdim ⊢; omega)            -- aIdx i < dim
    (by intro i hi; simp only [gcCAnc, gcCtrl, gcYBase] at hdim ⊢; omega)              -- cIdx i < dim
    (by intro jj hjj; simp only [srcA_idx, cGcLocalCtrl, gcCtrl, gcYBase] at hdim ⊢; omega)  -- pos jj < dim
    (by intro i hi; simp only [gcCtrl, gcAIdxAt]; omega)                                -- ctrl ≠ aIdx i
    (by intro i hi; simp only [gcCtrl, gcCAnc]; omega)                                  -- ctrl ≠ cIdx i
    (by intro i i' hi; simp only [gcAIdxAt, gcCAnc]; omega)                             -- aIdx i ≠ cIdx i'
    (by intro i jj hi hjj; simp only [gcCAnc, srcA_idx, cGcLocalCtrl, gcCtrl]; omega)   -- cIdx i ≠ pos jj
    (by intro i jj hi hjj; simp only [gcAIdxAt, srcA_idx, cGcLocalCtrl, gcCtrl]; omega) -- aIdx i ≠ pos jj
    (by intro jj hjj; simp only [gcCtrl, srcA_idx, cGcLocalCtrl]; omega)                -- ctrl ≠ pos jj
    hclean₁ hclean₂

/-- **Deliverable 3** — the physical controlled step with an ABSTRACT physical adder channel:
    `lookupPhys ; adderPhys ; lookupPhys`. -/
noncomputable def cGcStepPhysWithAdder (dim w bits a N numWin j : Nat) (adderPhys : BaseCom dim) :
    BaseCom dim :=
  Com.useq (Com.useq (cGcStepLookupPhys dim w bits a N numWin j) adderPhys)
    (cGcStepLookupPhys dim w bits a N numWin j)

/-- **Deliverable 3 (reduction)** — the whole physical step's off-diagonal coherence reduces to ONE
    coherence hypothesis about the abstract physical adder `adderPhys` on the POST-FIRST-LOOKUP branches
    (`h_adder`).  BOTH Babbush lookups are discharged by `cGcStepLookupPhys_outer_on_clean`; the only
    remaining coherence obligation is `h_adder`.  `hmclean₁`/`hmclean₂` are STRUCTURAL (the physical
    adder leaves the AND-ancillas `gcCAnc` clean — the real controlled adder does, being framed above its
    block), NOT coherence obligations.  Uses NO `MeasCompatible` for the lookup and does NOT assume
    `EGate.toCom` of the adder is phase-perfect. -/
theorem cGcStepPhysWithAdder_outer_of_adder (dim w n a N numWin j : Nat) (adderPhys : BaseCom dim)
    (hw : 0 < w) (hj : j < numWin) (hdim0 : 0 < dim)
    (hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ dim)
    (f₁ f₂ m₁ m₂ : Nat → Bool)
    (hclean₁ : ∀ i, i < w → f₁ (gcCAnc w (n + 1) numWin i) = false)
    (hclean₂ : ∀ i, i < w → f₂ (gcCAnc w (n + 1) numWin i) = false)
    (h_adder : c_eval adderPhys
        (f_to_vec dim (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁)
          * (f_to_vec dim (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂))ᴴ)
      = f_to_vec dim m₁ * (f_to_vec dim m₂)ᴴ)
    (hmclean₁ : ∀ i, i < w → m₁ (gcCAnc w (n + 1) numWin i) = false)
    (hmclean₂ : ∀ i, i < w → m₂ (gcCAnc w (n + 1) numWin i) = false) :
    c_eval (cGcStepPhysWithAdder dim w (n + 1) a N numWin j adderPhys)
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) m₁)
        * (f_to_vec dim (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) m₂))ᴴ := by
  show c_eval (Com.useq (Com.useq (cGcStepLookupPhys dim w (n + 1) a N numWin j) adderPhys)
      (cGcStepLookupPhys dim w (n + 1) a N numWin j)) (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ) = _
  rw [c_eval_useq, c_eval_useq,
      cGcStepLookupPhys_outer_on_clean dim w n a N numWin j hw hj hdim0 hdim f₁ f₂ hclean₁ hclean₂,
      h_adder,
      cGcStepLookupPhys_outer_on_clean dim w n a N numWin j hw hj hdim0 hdim m₁ m₂ hmclean₁ hmclean₂]

/-- **★ Deliverable (strengthened): the physical step tied to the ACTUAL `cGcStepAdder`, RHS = the
    syntactic `cGcStep`.** — the whole physical controlled step `cGcStepPhysWithAdder … adderPhys` maps
    the off-diagonal outer product `|f₁⟩⟨f₂|` to `|applyNat(cGcStep) f₁⟩⟨applyNat(cGcStep) f₂|` (the exact
    Boolean post-state of the real syntactic `cGcStep = lookup ; controlled-adder ; lookup`, via
    `cGcStep_eq_lookup_adder_lookup`), from ONE coherence hypothesis `h_adder`: the physical adder channel
    `adderPhys` realizes the VALUE-LEVEL `cGcStepAdder`'s action on the two post-first-lookup branches,
    coherently (`c_eval adderPhys |L f₁⟩⟨L f₂| = |applyNat(cGcStepAdder)(L f₁)⟩⟨applyNat(cGcStepAdder)(L f₂)|`).
    BOTH Babbush lookups are discharged by `cGcStepLookupPhys_outer_on_clean` (NO `gcAIdxAt`/address
    agreement), and the post-adder `gcCAnc` cleanliness is DERIVED here (not assumed) from the adder's
    `cGidneyModAddRegMeasured_frame_ge` (the AND-ancillas sit above the adder block, so the adder leaves
    them) composed with the first lookup's `unaryQROMPos_anc_cleared` (the lookup clears them).  The only
    coherence obligation is `h_adder` — about `adderPhys`, NOT `MeasCompatible`, and NOT an assumption
    that `EGate.toCom` of the measured adder is phase-perfect (instantiating `adderPhys` for the concrete
    `cGidneyModAddRegMeasured` remains future work — the residual). -/
theorem cGcStepPhysWithAdder_outer_of_cGcStepAdder (dim w n a N numWin j : Nat) (adderPhys : BaseCom dim)
    (hw : 0 < w) (hj : j < numWin) (hdim0 : 0 < dim)
    (hdim : gcCtrl w (n + 1) numWin + n + 4 ≤ dim)
    (f₁ f₂ : Nat → Bool)
    (hclean₁ : ∀ i, i < w → f₁ (gcCAnc w (n + 1) numWin i) = false)
    (hclean₂ : ∀ i, i < w → f₂ (gcCAnc w (n + 1) numWin i) = false)
    (h_adder : c_eval adderPhys
        (f_to_vec dim (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁)
          * (f_to_vec dim (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂))ᴴ)
      = f_to_vec dim (EGate.applyNat (cGcStepAdder w (n + 1) N numWin)
            (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁))
        * (f_to_vec dim (EGate.applyNat (cGcStepAdder w (n + 1) N numWin)
            (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂)))ᴴ) :
    c_eval (cGcStepPhysWithAdder dim w (n + 1) a N numWin j adderPhys)
        (f_to_vec dim f₁ * (f_to_vec dim f₂)ᴴ)
      = f_to_vec dim (EGate.applyNat (cGcStep w (n + 1) a N numWin j) f₁)
        * (f_to_vec dim (EGate.applyNat (cGcStep w (n + 1) a N numWin j) f₂))ᴴ := by
  have hc_inj : ∀ i i', gcCAnc w (n + 1) numWin i = gcCAnc w (n + 1) numWin i' → i = i' := by
    intro i i' h; simp only [gcCAnc] at h; omega
  -- post-adder gcCAnc are clean: the adder frames them (frame_ge), and the first lookup cleared them
  have hmclean : ∀ (g : Nat → Bool) (i : Nat), i < w →
      EGate.applyNat (cGcStepAdder w (n + 1) N numWin)
        (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) g) (gcCAnc w (n + 1) numWin i) = false := by
    intro g i hi
    have hthr : adder_n_qubits (n + 2) + 1 ≤ gcCAnc w (n + 1) numWin i := by
      simp only [gcCAnc, gcYBase, adder_n_qubits]; omega
    simp only [cGcStepAdder]
    rw [cGidneyModAddRegMeasured_frame_ge n N (cGcLocalCtrl w (n + 1) numWin)
          (gcCAnc w (n + 1) numWin i) hthr]
    simp only [cGcStepLookup]
    exact unaryQROMPos_anc_cleared (gcAIdxAt w (n + 1) j) (gcCAnc w (n + 1) numWin)
      (srcA_idx (cGcLocalCtrl w (n + 1) numWin)) (n + 1 + 1) (biasedTableValue a N (n + 1) w j)
      hc_inj w (gcCtrl w (n + 1) numWin) 0 g i hi
  have hmain := cGcStepPhysWithAdder_outer_of_adder dim w n a N numWin j adderPhys hw hj hdim0 hdim
    f₁ f₂
    (EGate.applyNat (cGcStepAdder w (n + 1) N numWin)
      (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₁))
    (EGate.applyNat (cGcStepAdder w (n + 1) N numWin)
      (EGate.applyNat (cGcStepLookup w (n + 1) a N numWin j) f₂))
    hclean₁ hclean₂ h_adder (hmclean f₁) (hmclean f₂)
  rw [cGcStep_eq_lookup_adder_lookup]
  exact hmain

/-! ## §Audit — can existing physical machinery instantiate `adderPhys` for `cGcStepAdder`?  (VERDICT: NO)

    A read-only audit of `ControlledMeasuredStep` (`cPhysMeasModNLookupAddStep` / `cPhysMeasStep_channel`,
    line 127) and `MeasuredCoherentCircuit`/`MeasuredCoherentStep`/`MeasuredCoherentUncompute` was done
    BEFORE leaving `adderPhys` abstract.  Verdict: those coherent-channel theorems CANNOT be used as
    `adderPhys` for `cGcStepAdder` as-is.

    Precise mismatch (flat lookup-add / `measWordUncompute` model  vs.  source-register
    `ctrlMaskRead ; gidneyModAddRegMeasured`):
      • The existing coherent step (`cPhysMeasStep_channel`, and the brick keystones
        `MeasuredCoherentUncompute.measUncompute_eq_reread_on_loaded` etc.) targets a FLAT
        lookup–adder–lookup pipeline whose measured uncompute is `measWordUncompute` — an X-basis
        measurement of the ADDEND WORD register with a `phaseLookup` (CZ) phase fixup; the (Cuccaro)
        carries there are unitary-internal and never measured.  Its conclusion is a unitary conjugation of
        `lookupReadAt`.
      • `cGcStepAdder = ctrlMaskRead ctrl (bits+1) ; gidneyModAddRegMeasured bits N` is a REGISTER-to-
        register measured Gidney adder: `gidneyAdderMeasured` ripple-computes carries via measured Toffoli
        ANDs, then MEASURES the read-register (CARRY) bits with `mzList`, a second measured-AND
        (`conditionalAddP`) computes the mod-N fixup, and the fixup FLAG is measured by `EGate.mz`.  Its
        measured wires are the carries + flag — NOT an addend word, and there is no `phaseLookup`.
      • There is currently NO density / `c_eval` coherence theorem for `gidneyModAddRegMeasured` /
        `cGidneyModAddRegMeasured` (only value-level `gidneyModAddRegMeasured_correct` + frame/bound
        lemmas).  So the `measWordUncompute` off-diagonal keystone does not extend to this architecture.

    Consequence: instantiating `adderPhys` for the concrete `cGcStepAdder` requires a NEW physical adder
    channel mirroring `cGidneyModAddRegMeasured` AND its off-diagonal density theorem.  Status of its
    measurement sites (corrected — see `MeasuredAdderCarryPhys`): the CARRY sites fire with
    `read ∧ ¬target` (post-final-CX), so their phase-perfect channel is the NEGATED-input
    `MeasuredANDNUncompute.measANDNUncompute` (NOT plain `measANDUncompute`) — and the whole carry-uncompute
    sweep of `gidneyAdderMeasured` is now CLOSED physically
    (`MeasuredAdderCarryPhys.gidneyAdderMeasuredPhys_outer_on_encoded`, cleanliness derived).  The two
    genuinely SEPARATE residual sites are the read-word `mzList ((List.range …).map read_idx)` (a data
    word — measWordUncompute-style, not an AND) and the final flag `EGate.mz` (the underflow bit — a
    single-wire data-dependent measurement); neither may be folded into the ANDN model.  That pair is the
    remaining content of `cGcStepPhysWithAdder_outer_of_cGcStepAdder`'s `h_adder`. -/

end FormalRV.Shor.GidneyControlledStepPhys

#verify_clean FormalRV.Shor.GidneyControlledStepPhys.cGcStepLookupPhys_outer_on_clean
#verify_clean FormalRV.Shor.GidneyControlledStepPhys.cGcStepPhysWithAdder_outer_of_adder
-- ✅ ★ the physical step tied to the ACTUAL cGcStepAdder, RHS = the syntactic cGcStep: the whole step's
--    off-diagonal coherence reduces to ONE hypothesis (adderPhys realizes cGcStepAdder coherently on the
--    post-first-lookup branches); both lookups discharged; post-adder gcCAnc-clean DERIVED (frame_ge +
--    anc_cleared), not assumed:
#verify_clean FormalRV.Shor.GidneyControlledStepPhys.cGcStepPhysWithAdder_outer_of_cGcStepAdder
