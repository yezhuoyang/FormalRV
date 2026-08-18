import FormalRV.Shor.ProgramAdapters.SignedDischargeLedger
import FormalRV.Arithmetic.MeasuredAdder.MeasuredAdderDef

/-!
# ★★★★★★ THE DISCHARGE LEDGER, ROUND 2 — nine more gadgets, each against its FIXED spec

## Same rules as round 1

Every entry is a theorem whose proof is the EXISTING discharge, applied.  No specification is
restated or adjusted.  The rail is recorded per entry, because a specification is only as strong as
the semantics it is stated on.

## What round 2 adds, and on which rails

    gadget                rail              spec (fixed, elsewhere)
    --------------------  ----------------  --------------------------------------------
    loadConst             Gate.applyNat     loadConstSpec            (circuit-linked cert)
    prepMaskedP           Gate.applyNat     prepMaskedPSpec          (circuit-linked cert)
    finalCxCascade        Gate.applyNat     cxCascade's action       (circuit-linked cert)
    accYSwapG             Gate.applyNat     swapCascade's action     (circuit-linked cert)
    powerProduct          Circ.applyNat     ppSpec                   (⚠ band-only, needs hclean)
    gidneyForwardProp     Circ.denote       gidney_adder_forward_with_propagation
    gidneyForward         Circ.denote       gidney_adder_forward_faithful_full  (⚠ needs 2 ≤ n)
    gidneyMeasFirstRev    EGate.applyNat    gidney_first_bit_reverse_post_state + carry clear
    gidneyMeasInteriorRev EGate.applyNat    gidney_interior_bit_reverse_post_state + carry clear

⚠ `Circ.applyNat` is sound for `powerProduct` ONLY because it is SIGN-FREE — it contains no
measurement, so the identity-collapse that makes that rail vacuous for measured gadgets does not
apply.  `applyNat_is_blind_to_measurement` (round 1 §4) is the reason this has to be said.

⚠ THE `EGate` RAIL IS BOOLEAN.  `EGate.applyNat` treats `mz` as an unconditional reset; the
density-level justification of that is CONDITIONAL (`handn₁`/`handn₂`,
`Shor/MeasuredAdderCarryPhys.lean:190`).  So the last two entries are VALUE statements, not channel
statements, and must not be quoted as the latter.

## ⚠ NOT claimed: `gLoop2Step`

`Inline.lean:4408` `gLoop2Step_implements_spec_final` exists, but it carries a long list of layout
side conditions (`hW1a`, `hW1`, `hd1`, `hW1k`, `hAND1`, `hmz1`, `hW2a`, `hW2`, `hp2`, …) whose supply
by the frozen call sites I have not checked.  §3 records it as BRIDGEABLE rather than discharged —
the distinction round 1 drew between "a counterpart exists" and "the obligation is closed".
-/

namespace FormalRV.Shor.ProgramAdapters.SignedBasis

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.Gidney2025Direct
open FormalRV.Shor.ProgramAdapters.Gidney2025.Inline
open FormalRV.Arithmetic
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupValue
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Arithmetic.MeasuredAdder

set_option autoImplicit false

/-! ## §1. THE SIGN-FREE CLASS — four circuit-linked certificates -/

/-- **`loadConst`** — its certificate's guarantee IS `loadConstSpec`. -/
theorem discharge_loadConst (W d : Nat) (f g : Nat → Bool) :
    (loadConstCert W d).Rel f g ↔ g = loadConstSpec W d f :=
  loadConstCert_rel W d f g

/-- **`prepMaskedP`** — its certificate's guarantee IS `prepMaskedPSpec`. -/
theorem discharge_prepMaskedP (W pc flag : Nat) (f g : Nat → Bool) :
    (prepMaskedPCert W pc flag).Rel f g ↔ g = prepMaskedPSpec W pc flag f :=
  prepMaskedPCert_rel W pc flag f g

/-- **`finalCxCascade`** — guarantee is the verified `cxCascade` gate's action. -/
theorem discharge_finalCxCascade (n : Nat) (f g : Nat → Bool) :
    (finalCxCascadeCert n).Rel f g
      ↔ g = Gate.applyNat (FormalRV.Shor.WindowedCircuit.cxCascade
          (fun i => 3 * i) (fun i => 3 * i + 1) n) f :=
  finalCxCascadeCert_rel n f g

/-- **`accYSwapG`** — guarantee is the verified `swapCascade`'s action. -/
theorem discharge_accYSwapG (bits aBase aStride yBase yStride : Nat) (f g : Nat → Bool) :
    (accYSwapGCert bits aBase aStride yBase yStride).Rel f g
      ↔ g = Gate.applyNat (WindowedModNShor.swapCascade
          (fun i => aBase + aStride * i) (fun i => yBase + yStride * i) bits) f :=
  accYSwapGCert_rel bits aBase aStride yBase yStride f g

/-- **`powerProduct`** — the pp band holds `ppSpec` of the address bits.

⚠ BAND-ONLY, and it needs `hclean`: `ppBody_frame_below` is ONE-SIDED, so off-band behaviour below the
band is pinned nowhere.  The hypotheses are the spec's own, unchanged. -/
theorem discharge_powerProduct (env : VarEnv) (k addrBase ppBase : Nat)
    (hk : 1 ≤ k) (hdisj : addrBase + k ≤ ppBase) (f : Nat → Bool)
    (hclean : ∀ S, S < 2 ^ k → f (ppBase + S) = false) :
    ∀ S, S < 2 ^ k →
      Circ.applyNat env (ppBody (.lit k) (.lit addrBase) (.lit ppBase)) f (ppBase + S)
        = ppSpec k (fun j => f (addrBase + j)) S :=
  ppBody_value env k addrBase ppBase hk hdisj f hclean

/-! ## §2. THE FORWARD PASS — `Circ.denote`, already welded in `Inline.lean` -/

/-- **`gidneyForwardProp`** — the frozen CALL SITE's value action is the verified propagation pass.
Discharged in `Inline.lean:2623`; restated here so the ledger cites it. -/
theorem discharge_gidneyForwardProp (m : Nat) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote [("m", m)] aenv
        (Circ.expand envD 2 (Circ.call "gidneyForwardProp" [GExpr.var "m"] MapExpr.idM)) s).1
      = Gate.applyNat (FormalRV.BQAlgo.gidney_adder_forward_with_propagation m) s.1 :=
  gidneyForwardProp_call_action m aenv s

/-- **`gidneyForward`** — likewise, at `Inline.lean:2656`.

⚠ ITS HYPOTHESIS `2 ≤ n` IS THE BOUNDARY round 1 §4 records: at `n ≤ 1` the unguarded `gidneyLast 0`
destroys the carry.  The existing theorem already carries it. -/
theorem discharge_gidneyForward (n : Nat) (hn : 2 ≤ n) (aenv : ArrEnv)
    (s : (Nat → Bool) × (Nat → Bool)) :
    (Circ.denote [("n", n)] aenv
        (Circ.expand envD 3 (Circ.call "gidneyForward" [GExpr.var "n"] MapExpr.idM)) s).1
      = Gate.applyNat (FormalRV.BQAlgo.gidney_adder_forward_faithful_full n) s.1 :=
  gidneyForward_call_action n hn aenv s

/-! ## §3. THE MEASURED REVERSE CELLS — `EGate.applyNat`, a BOOLEAN rail -/

/-- **`gidneyMeasFirstRev`** — the measured first-reverse step is the unitary reverse step followed by
clearing carry 0.  The frozen body is anchored by `mfRevBody_is_library` (`Forall.lean:580`, `rfl`),
and `eflat_mfRevBody`/`revCells_eq` fold it into the library cascade.

⚠ VALUE rail: `EGate.applyNat` makes `mz` an unconditional reset, whose density justification is
conditional.  Not a channel statement. -/
theorem discharge_gidneyMeasFirstRev (f : Nat → Bool) :
    ((FormalRV.Shor.Program.GidneyPrograms.gidneyGadgets.find "gidneyMeasFirstRev").map (·.body))
        = some FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mfRevBody
      ∧ EGate.applyNat gidneyMeasFirstReverse f
        = update (gidney_first_bit_reverse_post_state f) (carry_idx 0) false :=
  ⟨FormalRV.Shor.ProgramAdapters.Gidney2025Forall.mfRevBody_is_library,
   gidneyMeasFirstReverse_eq f⟩

/-- **`gidneyMeasInteriorRev`** — same shape at index `i`. -/
theorem discharge_gidneyMeasInteriorRev (i : Nat) (f : Nat → Bool) :
    EGate.applyNat (gidneyMeasInteriorReverse i) f
      = update (gidney_interior_bit_reverse_post_state i f) (carry_idx i) false :=
  gidneyMeasInteriorReverse_eq i f

/-! ## §4. THE UPDATED BOUNDARY -/

/-- Round 1's seven, plus round 2's nine. -/
def ledgerCovered2 : List String :=
  ledgerCovered ++
  ["loadConst", "prepMaskedP", "finalCxCascade", "accYSwapG", "powerProduct",
   "gidneyForwardProp", "gidneyForward", "gidneyMeasFirstRev", "gidneyMeasInteriorRev"]

-- ★ every covered name is a frozen gadget, and none is claimed twice.
#guard ledgerCovered2.all (fun n => g25Reach.contains n)
#guard ledgerCovered2.eraseDups.length == ledgerCovered2.length
#guard ledgerCovered2.length == 16
-- ⚠ 41 → 42: `gidneyModAddBackRec` entered the reachable set.  The `ledgerCovered*` lists are
--   UNCHANGED (no new discharge was written), so every residual below moves by exactly +1.
#guard g25Reach.length == 42

/-- **⚠ `gLoop2Step` IS BRIDGEABLE, NOT DISCHARGED.**

`gLoop2Step_implements_spec_final` (`Inline.lean:4408`) exists but carries a long list of layout side
conditions whose supply by the frozen call sites is unchecked.  Recording it here keeps the
counterpart-vs-discharge distinction that round 1 drew, rather than inflating the count. -/
theorem gLoop2Step_is_not_claimed : ¬ ledgerCovered2.contains "gLoop2Step" := by
  intro h
  cases h

#verify_clean discharge_loadConst
#verify_clean discharge_prepMaskedP
#verify_clean discharge_finalCxCascade
#verify_clean discharge_accYSwapG
#verify_clean discharge_powerProduct
#verify_clean discharge_gidneyForwardProp
#verify_clean discharge_gidneyForward
#verify_clean discharge_gidneyMeasFirstRev
#verify_clean discharge_gidneyMeasInteriorRev
#verify_clean gLoop2Step_is_not_claimed

end FormalRV.Shor.ProgramAdapters.SignedBasis
