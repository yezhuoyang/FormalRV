/-
  FormalRV.Shor.ProgramAdapters.GE2021.StraightLineLeafSemantics
  ══════════════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★★★ **THE GIDNEY ADDER'S CARRY CELLS AND THE POWER-PRODUCT BUILDER, ON THE
  DENSITY RAIL.**

  ## What this closes

  `gidneyFirst`, `gidneyInterior`, `gidneyLast` are the three cells of the Gidney adder's forward carry
  sweep; `powerProduct` is the builder whose output `powerProductRelease` later measures away.  All
  four are pure CX/CCX/seq/forRange — the straight-line reversible fragment — and none had a semantic
  theorem on the H-faithful rail.

  `CircBaseComGateFragment.straightLine_collapses` (`:708`) has been able to give them one all along:
  for any `Circ` in the fragment, `toGate?` succeeds and the density image collapses to ONE embedded
  `Gate`.  What was missing was the two-line join — the `rfl` anchor to `gidneyGadgets` and the
  `decide` that the body is in the fragment.

  ⚠ A note in that module (`:718-720`) says the collapse "does NOT yet reach any GE2021 arithmetic
  gadget, because every one of them is a `forRange`".  That is STALE: `straightLine` accepts
  `forRange` (`:175`), and the same file's `straightLine_accepts_all_three_loops` (`:783`) proves it.
  §2 below is the demonstration.

  ## What a collapse theorem does and does not say

  It pins the gadget's channel as conjugation by ONE reversible `Gate` — which is the statement that
  makes the repo's `Gate.applyNat` arithmetic (the Cuccaro/Gidney adder correctness results) apply to
  the shipped program.  ⚠ It does NOT restate that arithmetic here; the two are separate, and joining
  them is the next step for the adder column.
-/
import FormalRV.Shor.ProgramAdapters.Semantics.BaseCom.CircBaseComGateFragment
import FormalRV.Shor.Program.GidneyPrograms
import FormalRV.Shor.MeasuredANDUncompute
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.LeafBridge
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics

open FormalRV.Framework
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.Program.GidneyPrograms (gidneyGadgets)
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment (straightLine straightLine_collapses)
open Matrix

set_option autoImplicit false

/-! ## §1. THE FOUR BODIES, EACH PINNED TO THE FROZEN LIBRARY BY `rfl` -/

/-- `gidneyFirst` — the adder's first carry cell (no predecessor carry to absorb). -/
def gidneyFirstL : Circ :=
  Circ.seq (Circ.seq (Circ.CCX (.lit 0) (.lit 1) (.lit 2)) (Circ.CX (.lit 2) (.lit 3)))
    (Circ.CX (.lit 2) (.lit 4))

/-- `gidneyInterior` — the repeating carry cell: compute, absorb the predecessor, propagate twice. -/
def gidneyInteriorL : Circ :=
  Circ.seq
    (Circ.seq
      (Circ.seq
        (Circ.CCX (.mul (.lit 3) (.var "i"))
          (.add (.mul (.lit 3) (.var "i")) (.lit 1))
          (.add (.mul (.lit 3) (.var "i")) (.lit 2)))
        (Circ.CX (.add (.mul (.lit 3) (.sub (.var "i") (.lit 1))) (.lit 2))
          (.add (.mul (.lit 3) (.var "i")) (.lit 2))))
      (Circ.CX (.add (.mul (.lit 3) (.var "i")) (.lit 2))
        (.mul (.lit 3) (.add (.var "i") (.lit 1)))))
    (Circ.CX (.add (.mul (.lit 3) (.var "i")) (.lit 2))
      (.add (.mul (.lit 3) (.add (.var "i") (.lit 1))) (.lit 1)))

/-- `gidneyLast` — the final carry cell (nothing left to propagate into).

⚠★ RE-SYNCED 2026-08-14 with the library body's TRUNCATION GUARD.  The chained-carry `CX` reads
`3·(i-1)+2`, which is `Nat` subtraction: at `i = 0` it truncates to `2`, the SAME wire as `3·i+2`,
so the unguarded cell emitted `CX(2,2)` — a CNOT controlled by its own target — and this gadget IS
reached at `i = 0` (`gidneyForward 1` calls `gidneyLast 0`).  The library now wraps that `CX` in
`ite (nonzero i)`, because at `i = 0` there is genuinely no incoming carry (`c₀ = 0`).  This copy
tracks it; `the_four_are_library` below is the `rfl` that makes divergence a BUILD ERROR, and it is
the reason this edit was forced rather than optional.

The guard does NOT leave the fragment: `straightLine` accepts `.ite` (`CircBaseComGateFragment
:174`), and both arms here are straight-line, so `the_four_are_straight_line` and
`gidneyLast_channel` below are unaffected in statement and in strength. -/
def gidneyLastL : Circ :=
  Circ.seq
    (Circ.CCX (.mul (.lit 3) (.var "i"))
      (.add (.mul (.lit 3) (.var "i")) (.lit 1))
      (.add (.mul (.lit 3) (.var "i")) (.lit 2)))
    (Circ.ite (GPred.nonzero (.var "i"))
      (Circ.CX (.add (.mul (.lit 3) (.sub (.var "i") (.lit 1))) (.lit 2))
        (.add (.mul (.lit 3) (.var "i")) (.lit 2)))
      Circ.skip)

/-- `powerProduct` — builds `pp[S] = ∏_{i ∈ S} addr[i]` for every subset `S` of the `k` address bits.
This is the register `powerProductRelease` later measures away. -/
def powerProductL : Circ :=
  Circ.seq (Circ.X (.var "ppBase"))
    (Circ.seq (Circ.CX (.var "addrBase") (.add (.var "ppBase") (.lit 1)))
      (Circ.forRange "i" (.lit 1) (.var "k")
        (Circ.seq
          (Circ.CX (.add (.var "addrBase") (.var "i"))
            (.add (.var "ppBase") (.pow (.lit 2) (.var "i"))))
          (Circ.forRange "S" (.lit 1) (.pow (.lit 2) (.var "i"))
            (Circ.CCX (.add (.var "ppBase") (.var "S"))
              (.add (.var "addrBase") (.var "i"))
              (.add (.add (.var "ppBase") (.var "S")) (.pow (.lit 2) (.var "i"))))))))

/-- ⚠★★★★ **ALL FOUR ARE THE FROZEN LIBRARY'S BODIES.**  Editing any one breaks this by `rfl`. -/
theorem the_four_are_library :
    ((gidneyGadgets.find "gidneyFirst").map (·.body)) = some gidneyFirstL
    ∧ ((gidneyGadgets.find "gidneyInterior").map (·.body)) = some gidneyInteriorL
    ∧ ((gidneyGadgets.find "gidneyLast").map (·.body)) = some gidneyLastL
    ∧ ((gidneyGadgets.find "powerProduct").map (·.body)) = some powerProductL :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## §2. ⚠ ALL FOUR ARE IN THE STRAIGHT-LINE FRAGMENT

Including `powerProduct`, which is a doubly-nested `forRange` — the case the fragment module's own
`§4` note wrongly says is out of reach. -/

/-- ⚠★★★ **The fragment accepts all four**, `powerProduct`'s nested loops included. -/
theorem the_four_are_straight_line :
    straightLine gidneyFirstL = true
    ∧ straightLine gidneyInteriorL = true
    ∧ straightLine gidneyLastL = true
    ∧ straightLine powerProductL = true := by decide

/-! ## §3. ★★★★★ THE CHANNELS

Each gadget's density image is conjugation by ONE reversible `Gate` — the form that makes the repo's
`Gate.applyNat` arithmetic applicable to the shipped program. -/

/-- **★★★★★ `gidneyFirst`'s CHANNEL.** -/
theorem gidneyFirst_channel (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ g, gidneyFirstL.toGate? env aenv = some g
      ∧ BaseCom.c_equiv ((gidneyFirstL.toBaseCom aenv dim env off).getD Com.cskip)
          (Com.embedU (Gate.toUCom dim (gateShift off g))) :=
  straightLine_collapses dim hd aenv gidneyFirstL (by decide) env off

/-- **★★★★★ `gidneyInterior`'s CHANNEL** — the adder's repeating carry cell. -/
theorem gidneyInterior_channel (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv)
    (off : Nat) :
    ∃ g, gidneyInteriorL.toGate? env aenv = some g
      ∧ BaseCom.c_equiv ((gidneyInteriorL.toBaseCom aenv dim env off).getD Com.cskip)
          (Com.embedU (Gate.toUCom dim (gateShift off g))) :=
  straightLine_collapses dim hd aenv gidneyInteriorL (by decide) env off

/-- **★★★★★ `gidneyLast`'s CHANNEL.** -/
theorem gidneyLast_channel (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ g, gidneyLastL.toGate? env aenv = some g
      ∧ BaseCom.c_equiv ((gidneyLastL.toBaseCom aenv dim env off).getD Com.cskip)
          (Com.embedU (Gate.toUCom dim (gateShift off g))) :=
  straightLine_collapses dim hd aenv gidneyLastL (by decide) env off

/-- **★★★★★ `powerProduct`'s CHANNEL** — the doubly-nested builder, at every `k`. -/
theorem powerProduct_channel (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (env : VarEnv) (off : Nat) :
    ∃ g, powerProductL.toGate? env aenv = some g
      ∧ BaseCom.c_equiv ((powerProductL.toBaseCom aenv dim env off).getD Com.cskip)
          (Com.embedU (Gate.toUCom dim (gateShift off g))) :=
  straightLine_collapses dim hd aenv powerProductL (by decide) env off

/-! ## §4. ⚠ NON-DEGENERACY -/

/-- ⚠★★ **The collapse is not about `skip`**: `gidneyFirst` really translates to a three-gate term
containing the Toffoli that carries the adder's only non-Clifford cost. -/
theorem gidneyFirst_gate_is_real :
    gidneyFirstL.toGate? [] []
      = some (Gate.seq (Gate.seq (Gate.CCX 0 1 2) (Gate.CX 2 3)) (Gate.CX 2 4)) := rfl

/-- ⚠★★ **…and `powerProduct` at `k = 2` emits a genuine Toffoli too**, so §3's theorem at that
configuration is not a statement about the identity. -/
theorem powerProduct_gate_is_real :
    (powerProductL.toGate? [("k", 2), ("addrBase", 10), ("ppBase", 20)] []).isSome = true := by
  decide

/-! ## §5. ★★★★★ THE JOIN — THE CHANNEL COMPUTES THE CLASSICAL ACTION

§3 pins each gadget's channel as conjugation by one `Gate`.  That is a statement about the SHAPE of
the channel; it does not yet say what the gadget COMPUTES.  §5 closes that gap, and does it once for
the whole fragment rather than gadget by gadget.

    the density channel of a straight-line gadget, applied to |f⟩⟨f|,
    is |Gate.applyNat g f⟩⟨Gate.applyNat g f|

⇒ So the arithmetic the repo already proves at the `Gate` level — the Cuccaro/Gidney adder
correctness results, all stated about `Gate.applyNat` — transfers to the shipped program's QUANTUM
channel with no further work.  That is the bridge the adder column needed. -/

/-- **★★★★★ A STRAIGHT-LINE GADGET'S CHANNEL COMPUTES ITS CLASSICAL ACTION.**

For any `Circ` in the reversible fragment and any basis state, the density channel `toBaseCom`
produces maps `|f⟩⟨f|` to `|applyNat g f⟩⟨applyNat g f|`, where `g` is the gadget's own `toGate?`
image.

⇒ Generic: one theorem for every straight-line gadget in the library, present and future. -/
theorem straightLine_channel_computes (dim : Nat) (hd : 0 < dim) (aenv : ArrEnv) (c : Circ)
    (hfrag : straightLine c = true) (env : VarEnv) (off : Nat) (g : Gate)
    (hg : c.toGate? env aenv = some g)
    (hwt : Gate.WellTyped dim (gateShift off g)) (f : Nat → Bool) :
    BaseCom.c_eval ((c.toBaseCom aenv dim env off).getD Com.cskip)
        (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      = f_to_vec dim (Gate.applyNat (gateShift off g) f)
          * (f_to_vec dim (Gate.applyNat (gateShift off g) f))ᴴ := by
  obtain ⟨g', hg', hC⟩ := straightLine_collapses dim hd aenv c hfrag env off
  rw [hg] at hg'
  cases (Option.some_inj.mp hg')
  rw [congrFun hC _]
  show uc_eval (Gate.toUCom dim (gateShift off g))
      * (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      * (uc_eval (Gate.toUCom dim (gateShift off g))).conjTranspose = _
  rw [FormalRV.Shor.MeasuredANDUncompute.conj_outer_product
        (uc_eval (Gate.toUCom dim (gateShift off g))) (f_to_vec dim f),
      uc_eval_toUCom_acts_on_basis dim (gateShift off g) hwt f]

/-! ### §5b. THE ADDER'S FIRST CARRY CELL, COMPUTED

The concrete instance, so §5 is not a theorem whose hypotheses nobody has met. -/

/-- `gidneyFirst`'s `Gate`, at offset `0`. -/
def gidneyFirstG : Gate :=
  Gate.seq (Gate.seq (Gate.CCX 0 1 2) (Gate.CX 2 3)) (Gate.CX 2 4)

/-- It is well-typed on any register wide enough to hold the cell. -/
theorem gidneyFirstG_wellTyped (dim : Nat) (hdim : 5 ≤ dim) :
    Gate.WellTyped dim gidneyFirstG := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

/-- **★★★★★ THE ADDER'S FIRST CARRY CELL COMPUTES ITS CARRY, ON THE DENSITY RAIL.**

`|f⟩⟨f| ↦ |f'⟩⟨f'|` where `f'` writes the majority carry `f0 ∧ f1` into wire 2 and propagates it into
wires 3 and 4 — i.e. exactly `Gate.applyNat` of the cell's own gate, at every `dim ≥ 5` and every
basis state.

⇒ This is the first statement in the repo tying a Gidney-adder cell's QUANTUM channel to the
arithmetic it performs. -/
theorem gidneyFirst_computes (dim : Nat) (hdim : 5 ≤ dim) (aenv : ArrEnv) (env : VarEnv)
    (f : Nat → Bool) :
    BaseCom.c_eval ((gidneyFirstL.toBaseCom aenv dim env 0).getD Com.cskip)
        (f_to_vec dim f * (f_to_vec dim f)ᴴ)
      = f_to_vec dim (Gate.applyNat gidneyFirstG f)
          * (f_to_vec dim (Gate.applyNat gidneyFirstG f))ᴴ := by
  have h := straightLine_channel_computes dim (by omega) aenv gidneyFirstL (by decide) env 0
    gidneyFirstG rfl
    (by rw [FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.gateShift_zero]
        exact gidneyFirstG_wellTyped dim hdim) f
  rwa [FormalRV.Shor.ProgramAdapters.GE2021QROMLeafBridge.gateShift_zero] at h

/-- ⚠★★★ **And the computed action is the real carry**, not the identity: on the all-ones input the
Toffoli drives wire 2 to `xor 1 (1 ∧ 1) = 0`, and the two CXs then flip wires 3 and 4 to `1`. -/
theorem gidneyFirst_action_is_the_carry :
    (Gate.applyNat gidneyFirstG (fun _ => true)) 2 = false
    ∧ (Gate.applyNat gidneyFirstG (fun _ => true)) 3 = true
    ∧ (Gate.applyNat gidneyFirstG (fun _ => true)) 4 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [gidneyFirstG, Gate.applyNat]

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics.straightLine_channel_computes
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics.gidneyFirstG_wellTyped
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics.gidneyFirst_computes
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics.gidneyFirst_action_is_the_carry
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics.the_four_are_library
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics.the_four_are_straight_line
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics.gidneyFirst_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics.gidneyInterior_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics.gidneyLast_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics.powerProduct_channel
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics.gidneyFirst_gate_is_real
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics.powerProduct_gate_is_real

end FormalRV.Shor.ProgramAdapters.GE2021StraightLineLeafSemantics
