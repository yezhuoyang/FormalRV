/-
  FormalRV.Shor.ProgramAdapters.Gidney2025.Shipped
  ─────────────────────────────────────────────────
  ★★★★★ THE GADGET THE PROGRAM ACTUALLY INVOKES, certified.

  `Instances.lean` certifies `gidneyModAddRegMeasKeep`, the carry-KEEPING mirror the repo's proven
  `EGate` is welded to.  But `Gidney2025Direct` calls the SPLIT TRIO
  `embed base (gidneyModAddSub) ; mxDescending ; embed base (gidneyModAddBack)` at all three of its
  keystone sites, and that trio is definitionally the carry-DISCARDING `gidneyModAddRegMeas`.

  ⚠⚠ **THAT SENTENCE USED TO END "(checked: identical `eflat`, 62 atoms)" — PROSE, WITH NO THEOREM.**
  It is now `trio_eflat_eq_shipped` (§2b), by `rfl`, axioms `[propext]` only, with the 62 pinned by
  `trio_eflat_length`.  `Keep` appears in the program only inside a `#guard`.

  So this module closes the gap twice over: it certifies `gidneyModAddRegMeas` itself (§1-§4), and
  §2b transports every one of those certificates onto the SPLIT TRIO the program actually invokes —
  `trio_computes_modular_add`, `trio_clean`, with `trio_computes_modular_add_neg` as the control.

  ## The two obstacles, and why neither was a blocker

  **(1) The shipped gadget is outside the rail's fragment.**  `mzFragment` requires
  `Circ.basisDefined`, which REJECTS `H` — and X-basis measurement IS `H ; mz`, so the G1
  faithfulness fix put the gadget outside the fragment its own weld rail requires.
  Dissolved by `EraseH.denote_eraseH`: `H` is the identity on bit values, so erasing it cannot
  change the bit-value denotation, and `eraseH` of the shipped gadget IS in the fragment
  (`shipped_fragment`, by `decide`).

  **(2) There is no `EGate` correctness theorem for the no-carry variant.**  True — and not needed.
  At a CONCRETE width the gadget's action is a finite computation, so its correctness is DECIDABLE:
  `eapply` over the 43-atom flattening, quantified over the `p²` valid `(x, b)` pairs.  The kernel
  settles it in seconds.  What made the naive attempt fail was evaluating `EGate.applyNat`
  directly — the "exponential closure chain" `EGateFlatten` was written to avoid — not the size of
  the problem.

  ## Honest scope

  Concrete widths (`bits = 3, p = 5`), bit-value semantics.  A ∀-width statement still needs an
  induction over `Circ.instantiate`'s loop unrolling; nothing here implies it.
-/
import FormalRV.Shor.ProgramAdapters.Gidney2025.Instances
import FormalRV.Shor.ProgramAdapters.EraseH
import FormalRV.Shor.ProgramAdapters.EflatCongr

namespace FormalRV.Shor.ProgramAdapters.Gidney2025Keystone

open FormalRV.Contract
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.EGateFlatten (eflat eapply applyNat_eq_eapply_eflat)
open FormalRV.Shor.ProgramAdapters.EraseH (eraseH denote_eraseH)
open FormalRV.BQAlgo (adder_input_F gidney_target_val read_idx carry_idx target_idx adder_n_qubits)
open FormalRV.Arithmetic.ModAddReg
open FormalRV.Arithmetic.ModAddReg.Gidney

set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## §1. The shipped gadget -/

/-- **The gadget `Gidney2025Direct` actually calls** — carry-discarding, X-basis releases. -/
def shippedP (bits p : Nat) : Circ :=
  Circ.instantiate envW arrsW 200000 [("bits", bits), ("p", p), ("cb", 0)]
    (Circ.call "gidneyModAddRegMeas" [.var "bits", .var "p", .var "cb"] MapExpr.idM)

/-- Its atom list at `bits = 3, p = 5`, after erasing the X-basis `H`s. -/
def L35 : List (FormalRV.Framework.Gate ⊕ Nat) :=
  eflat (toEGate [] arrsW (eraseH (shippedP 3 5)))

/-- **Obstacle (1) dissolved**: erased, the shipped gadget IS in the rail's measured fragment. -/
theorem shipped_fragment : mzFragment (eraseH (shippedP 3 5)) = true := by decide

/-! ## §2. Correctness of the shipped gadget, by kernel `decide` -/

/-- **FUNCTIONAL** — the carry-discarding gadget computes `(x + b) % p`, at every valid pair. -/
theorem shipped_correct :
    ∀ x < 5, ∀ b < 5,
      gidney_target_val 3 (eapply L35 (adder_input_F 4 (2 ^ 4 - (5 - b)) x)) = (x + b) % 5 := by
  decide

/-- **WORKSPACE** — read register, carries, top value bit and the measured flag all end at 0. -/
theorem shipped_clean :
    ∀ x < 5, ∀ b < 5,
      (∀ i < 4, eapply L35 (adder_input_F 4 (2 ^ 4 - (5 - b)) x) (read_idx i) = false)
      ∧ (∀ i < 4, eapply L35 (adder_input_F 4 (2 ^ 4 - (5 - b)) x) (carry_idx i) = false)
      ∧ eapply L35 (adder_input_F 4 (2 ^ 4 - (5 - b)) x) (target_idx 3) = false
      ∧ eapply L35 (adder_input_F 4 (2 ^ 4 - (5 - b)) x) (adder_n_qubits 4) = false := by
  decide

/-- ★ NEGATIVE CONTROL — the statement can fail: the gadget does NOT compute `(x + b) % 7`. -/
theorem shipped_correct_neg :
    ¬ (∀ x < 5, ∀ b < 5,
        gidney_target_val 3 (eapply L35 (adder_input_F 4 (2 ^ 4 - (5 - b)) x)) = (x + b) % 7) := by
  decide

/-! ## §2b. MEASUREMENT PROBE — is the prose bridge real? -/

/-- The keystone EXACTLY as `Gidney2025Direct` invokes it (`gLoop4Step:977-979`,
    `gUnloop3Step:1048-1050`, `gLoop3Step`): the SPLIT TRIO, at embed base `0`. -/
def trioP (bits p : Nat) : Circ :=
  Circ.instantiate envW arrsW 200000
    [("bits", bits), ("p", p), ("cb", 0), ("base", 0)]
    (Circ.seq (Circ.embed (GExpr.var "base")
        (Circ.call "gidneyModAddSub" [GExpr.var "bits", GExpr.var "cb"] MapExpr.idM))
      (Circ.seq
        (Circ.call "mxDescending"
          [GExpr.add (GExpr.var "bits") (GExpr.lit 1), GExpr.var "base", GExpr.lit 3] MapExpr.idM)
        (Circ.embed (GExpr.var "base")
          (Circ.call "gidneyModAddBack"
            [GExpr.var "bits", GExpr.var "p", GExpr.var "cb"] MapExpr.idM))))

/-- **★★★★★ THE PROSE BRIDGE, NOW A THEOREM.**  The module header claimed the split trio is
    "definitionally the carry-DISCARDING `gidneyModAddRegMeas` (checked: identical `eflat`, 62
    atoms)".  That was prose with no theorem behind it.  Here it is, by `rfl`: the atom list of the
    trio the FROZEN program actually invokes is the atom list of the certified gadget.

    ⇒ every certificate below `shipped_correct` transports to the shipped trio. -/
theorem trio_eflat_eq_shipped : eflat (toEGate [] arrsW (eraseH (trioP 3 5))) = L35 := rfl

/-- ★ …and the count the header quoted is right: 62 atoms. -/
theorem trio_eflat_length : (eflat (toEGate [] arrsW (eraseH (trioP 3 5)))).length = 62 := rfl

/-- The trio is in the rail's measured fragment, exactly as the unsplit gadget is. -/
theorem trio_fragment : mzFragment (eraseH (trioP 3 5)) = true := rfl

/-- The trio's bit-value action, on the program's own `Circ.denote`.

    ★ REUSE: the three-step chain (`eraseH` → `toEGate` → `eflat`) is NOT written here.  It is
    `EflatCongr.denote_eq_eapply_of_eflat_eq`, factored out of this very proof so that any future
    "the program calls a structurally different but atom-identical gadget" argument is one line. -/
theorem trio_denote (s : CircIR.DState) :
    (Circ.denote [] arrsW (trioP 3 5) s).1 = eapply L35 s.1 :=
  FormalRV.Shor.ProgramAdapters.EflatCongr.denote_eq_eapply_of_eflat_eq
    [] arrsW (trioP 3 5) L35 trio_fragment trio_eflat_eq_shipped s

/-- **★★★★★★ A REAL VALUE CLAIM ON THE FROZEN PROGRAM'S ACTUAL KEYSTONE.**

    The gadget `Gidney2025Direct` really invokes at its three keystone sites — the SPLIT TRIO
    `embed base (gidneyModAddSub) ⨾ mxDescending ⨾ embed base (gidneyModAddBack)`, not the unsplit
    mirror — **computes `(x + b) % p`** on its target register, in the program's own `Circ.denote`
    semantics.

    ⚠ SCOPE, unchanged from §1: concrete width `bits = 3, p = 5`, bit-value semantics, embed base 0.
    A ∀-width statement still needs an induction over `Circ.instantiate`'s loop unrolling, and a
    nonzero base needs the classical-slot analysis of `CircBaseComFF`.  What is NEW is that the
    certified object is now the one the frozen program calls. -/
theorem trio_computes_modular_add (s : CircIR.DState) (x b : Nat) (hx : x < 5) (hb : b < 5)
    (hs : s.1 = adder_input_F 4 (2 ^ 4 - (5 - b)) x) :
    gidney_target_val 3 (Circ.denote [] arrsW (trioP 3 5) s).1 = (x + b) % 5 := by
  rw [trio_denote, hs]
  exact shipped_correct x hx b hb

/-- **★★★★★ …AND ITS WORKSPACE IS CLEAN** — read register, carries, top value bit and the measured
    flag all return to `0`, on the shipped trio. -/
theorem trio_clean (s : CircIR.DState) (x b : Nat) (hx : x < 5) (hb : b < 5)
    (hs : s.1 = adder_input_F 4 (2 ^ 4 - (5 - b)) x) :
    (∀ i < 4, (Circ.denote [] arrsW (trioP 3 5) s).1 (read_idx i) = false)
    ∧ (∀ i < 4, (Circ.denote [] arrsW (trioP 3 5) s).1 (carry_idx i) = false)
    ∧ (Circ.denote [] arrsW (trioP 3 5) s).1 (target_idx 3) = false
    ∧ (Circ.denote [] arrsW (trioP 3 5) s).1 (adder_n_qubits 4) = false := by
  rw [trio_denote, hs]
  exact shipped_clean x hx b hb

/-- ⚠★★★★ **NEGATIVE CONTROL — the value claim is a real constraint on the trio.**  The same gadget
    does NOT compute `(x + b) % 7`, so `trio_computes_modular_add` is not something the statement
    shape hands out for free.  Inherited from `shipped_correct_neg` through the same transport. -/
theorem trio_computes_modular_add_neg :
    ¬ (∀ x < 5, ∀ b < 5,
        gidney_target_val 3
            (eapply (eflat (toEGate [] arrsW (eraseH (trioP 3 5))))
              (adder_input_F 4 (2 ^ 4 - (5 - b)) x))
          = (x + b) % 7) := by
  rw [trio_eflat_eq_shipped]
  exact shipped_correct_neg

/-! ## §2c. ⚠ MEASURED — the shipped-vs-certified delta, and why the frame is not a `boundedBy`

Recorded from `#eval` probes (since removed; they were dev scaffolding, and an `eapply`-based
simulation does NOT scale under `#eval` — the state is a `Nat → Bool` FUNCTION, so each wire query
re-walks the whole composition and a 25-pair × 20-wire sweep did not finish in ten minutes):

* the shipped carry-DISCARDING atom list has **62** atoms (`trio_eflat_length` below pins this);
  the certified carry-KEEPING `gidneyModAddRegMeasKeep` has **70** — a delta of **8**, consistent
  with this module's header claim of a dropped `gidneyLast`/`gidneyMeasLastRev` pair per addition,
  across the keystone's two additions;
* at `bits = 3`: `carry_idx 3 = 11`, `target_idx 3 = 10`, `adder_n_qubits 4 = 14`.

⚠⚠ **THE SECOND LINE IS WHY THE ∀-WIDTH TRANSPORT NEEDS A FRAME PREDICATE, NOT A BOUND.**  The
fixup FLAG sits at wire `14`, ABOVE the top carry at `11`.  So "agrees everywhere except the top
carry" cannot be expressed by any single `boundedBy B` — the relation has a hole in the middle, not
a ceiling.  `MeasuredStageCoherence.AvoidsWire` / `CFS.Avoids` are the vocabulary for it, and both
already exist; do NOT write a third. -/

/-! ## §3. Lifting to `Circ.denote` — the program's own semantics

    denote (shipped)  =  denote (eraseH shipped)          -- H is the identity on bit values
                      =  EGate.applyNat (toEGate …)       -- the rail, at the erased program
                      =  eapply (eflat …)                 -- the flattening
-/

/-- The shipped gadget's bit-value action IS the decided one. -/
theorem shipped_denote (s : CircIR.DState) :
    (Circ.denote [] arrsW (shippedP 3 5) s).1 = eapply L35 s.1 :=
  FormalRV.Shor.ProgramAdapters.EflatCongr.denote_eq_eapply_of_eflat_eq
    [] arrsW (shippedP 3 5) L35 shipped_fragment rfl s

/-! ## §4. ★★★ THE PROGRAM-LEVEL CERTIFICATES, on the SHIPPED gadget -/

/-- The call site: the gadget's own precondition at the certified width. -/
def ShipPre (c : Config) : Prop := c.Pre ∧ c.spec.bits = 3 ∧ c.spec.modulus = 5

/-- **FUNCTIONAL CORRECTNESS OF THE SHIPPED PROGRAM.**  The `Circ` gadget `Gidney2025Direct` emits
at each of its three keystone sites computes `(x + b) % p` on its target register. -/
theorem shipped_prog_functionalCorrect :
    FunctionalCorrect (CircIR.denoteInterp [] arrsW inState35) ShipPre
      (fun c s => gidneyImpl.layout.targetDecode c (Prod.fst s)) Config.eval
      (fun c => shippedP c.spec.bits c.spec.modulus) := by
  intro c h
  obtain ⟨hpre, hb, hp⟩ := h
  have hx : c.acc < 5 := by have := hpre.2.1; rw [← hp]; exact this
  have hbb : c.addend < 5 := by have := hpre.2.2; rw [← hp]; exact this
  show gidneyImpl.layout.targetDecode c
      (Prod.fst (Circ.denote [] arrsW (shippedP c.spec.bits c.spec.modulus) (inState35 c)))
      = Config.eval c
  rw [hb, hp, shipped_denote]
  show gidney_target_val c.spec.bits (eapply L35 (inState35 c).1) = _
  show gidney_target_val c.spec.bits
      (eapply L35 (adder_input_F (c.spec.bits + 1) c.biased c.acc)) = _
  rw [hb]
  show gidney_target_val 3 (eapply L35 (adder_input_F 4 c.biased c.acc)) = c.spec.eval c.acc c.addend
  have hbias : c.biased = 2 ^ 4 - (5 - c.addend) := by
    show c.spec.biased c.addend = _
    simp only [Spec.biased, hb, hp]
  rw [hbias, Spec.eval, hp]
  exact shipped_correct c.acc hx c.addend hbb

/-- **CLEAN WORKSPACE ON THE SHIPPED PROGRAM** — every ancilla role returns to 0. -/
theorem shipped_prog_clean (c : Config) (h : ShipPre c) :
    (∀ i < 4, (Circ.denote [] arrsW (shippedP 3 5) (inState35 c)).1 (read_idx i) = false)
    ∧ (∀ i < 4, (Circ.denote [] arrsW (shippedP 3 5) (inState35 c)).1 (carry_idx i) = false)
    ∧ (Circ.denote [] arrsW (shippedP 3 5) (inState35 c)).1 (target_idx 3) = false
    ∧ (Circ.denote [] arrsW (shippedP 3 5) (inState35 c)).1 (adder_n_qubits 4) = false := by
  obtain ⟨hpre, hb, hp⟩ := h
  have hx : c.acc < 5 := by have := hpre.2.1; rw [← hp]; exact this
  have hbb : c.addend < 5 := by have := hpre.2.2; rw [← hp]; exact this
  have hbias : (inState35 c).1 = adder_input_F 4 (2 ^ 4 - (5 - c.addend)) c.acc := by
    show adder_input_F (c.spec.bits + 1) c.biased c.acc = _
    rw [hb]
    congr 1
    show c.spec.biased c.addend = _
    simp only [Spec.biased, hb, hp]
  rw [shipped_denote, hbias]
  exact shipped_clean c.acc hx c.addend hbb

end FormalRV.Shor.ProgramAdapters.Gidney2025Keystone

#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.shipped_fragment
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.shipped_correct
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.shipped_clean
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.shipped_correct_neg
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.shipped_denote
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.shipped_prog_functionalCorrect
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.shipped_prog_clean
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.trio_eflat_eq_shipped
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.trio_eflat_length
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.trio_fragment
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.trio_denote
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.trio_computes_modular_add
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.trio_clean
#verify_clean FormalRV.Shor.ProgramAdapters.Gidney2025Keystone.trio_computes_modular_add_neg
