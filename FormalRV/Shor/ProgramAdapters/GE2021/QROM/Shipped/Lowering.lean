/-
  FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Lowering
  ─────────────────────────────────────────────────────────
  SHARED SUPPORT: the ACTION identification of the SHIPPED `unaryQROMSeg` program with the
  ∀-parameter reader — and `LowersToReader`, the one named residual a future ∀-`d` induction has to
  supply.

  ## Which obligation this discharges

  NONE.  This is a transport, not an obligation: `QROM/Shipped/Functional.lean` and
  `QROM/Shipped/Workspace.lean` each consume it INDEPENDENTLY, which is why it is its own module.
  The two `EGate` terms are not equal (they differ by `.seq` association and `Gate.I` padding); the
  atom flattener in `ProgramAdapters/EGateFlatten.lean` quotients both differences away.

  ## What this module DELIBERATELY does not import

  * `GE2021/QROM/Functional.lean` and `GE2021/QROM/Workspace.lean` — the lowering is prior to both
    columns and must not depend on either.

  Moved verbatim from `GE2021QROMForall` §5–§6 (the flattener itself moved to
  `ProgramAdapters/EGateFlatten.lean`, which has no GE2021 content).
-/
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Shipped.Config
import FormalRV.Shor.ProgramAdapters.EGateFlatten
import FormalRV.Shor.ProgramAdapters.Semantics.Gate.CircEGateWeld
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021QROMForall

open FormalRV.Contract
open FormalRV.Shor.MeasUncompute (EGate)
open FormalRV.Shor.MeasUncomputeAt
open FormalRV.Framework (Gate)
open FormalRV.BQAlgo
open FormalRV.Shor.Program.GateLang
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.CircEGateRail
open FormalRV.Shor.ProgramAdapters.EGateFlatten
open FormalRV.Shor.ProgramAdapters.CircEGateWeld (Weld)

set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## The shipped program, identified with the reader

`CircEGateBridge.segProg` is the frozen library's own `"unaryQROMSeg"`, reached through
`gidneyGadgets` and instantiated at fuel `6·d + 5 = 23`; `CircEGateBridge.segProg_hasCall = false`
is the paired fuel obligation, without which a residual `.call` would read as the IDENTITY under
BOTH `Circ.denote` and `EGate.applyNat` and every statement here would be about a no-op. -/

/-- **★ THE IDENTIFICATION, by a linear kernel computation.**  The shipped program's `EGate` image
and the repo's segment-major `unaryQROMAt` have the SAME 43-atom flattening.  The terms themselves
do not agree (association + `I` padding); the atoms do. -/
theorem eSeg_eflat_eq : eflat eSeg = eflat reader3 := by decide

/-- **★★★ THE ACTION TRANSPORT.**  The shipped `unaryQROMSeg`'s `EGate` image acts exactly as
`unaryQROMAt` at the segment-major position map — at EVERY state.  This is the arrow
`CircEGateBridge` deliberately left open ("that transport is the next step and is not claimed
here"). -/
theorem eSeg_action (f : Nat → Bool) : EGate.applyNat eSeg f = EGate.applyNat reader3 f :=
  applyNat_eq_of_eflat_eq eSeg_eflat_eq f

/-- **★ The shipped `Circ` program's qubit action IS the reader's** — the bridge composed with the
transport. -/
theorem segProg_denote (s : CircIR.DState) :
    (Circ.denote segEnv FormalRV.Shor.Program.GidneyPrograms.arrs segProg s).1
      = EGate.applyNat reader3 s.1 := by
  rw [segProg_bridged segEnv FormalRV.Shor.Program.GidneyPrograms.arrs s]
  exact eSeg_action s.1

/-! ### The one named residual

The ∀-`d` version needs exactly one more thing: that the program's `EGate` image FLATTENS to the
reader's.  `LowersToReader` names it, it is DECIDABLE at every concrete configuration — that is
precisely how the shipped configuration discharges it (`eSeg_eflat_eq`, `by decide`) — and the
obligation modules consume it generically.

So a future `Circ.instantiate` induction on `d` supplies this predicate and NOTHING else: no
re-derivation of the read, the frame, the reset, or the rail.  What that induction has to do is
recorded honestly: the two `Circ`/`EGate` terms differ by `.seq` association and `Gate.I` padding,
so it must be an induction on `d` proving a LIST equality — `eflat (.seq a b) = eflat a ++ eflat b`
makes the node arm `List.append` associativity, and the leaf arm is the `forRange` fold versus
`cx_gates_from_indices ∘ wordCnotsAt`. -/

/-- **The one residual.**  A `Circ` program lowers to the segment-major reader at configuration `c`
when their atom flattenings agree.  Decidable at every concrete instantiation.

★ THIS IS `CircEGateWeld.Weld`, spelled pointwise.  `Weld` is the `Cfg`-indexed, `Pre`-guarded form
of the same equation, and `weld_of_lowersToReader` below is the identification — by `id`, because
the two are definitionally equal.  Keeping BOTH spellings is deliberate and not duplication: the
pointwise form is what a `decide` discharges at a concrete configuration (`eSeg_eflat_eq`), and the
indexed form is what the generic transports consume. -/
def LowersToReader (env : VarEnv) (aenv : ArrEnv) (prog : Circ) (c : SegCfg) : Prop :=
  eflat (toEGate env aenv prog) = eflat c.impl

/-- **★ `LowersToReader` IS `Weld`.**  Pointwise lowering at every admissible configuration is
exactly the paper-agnostic weld obligation — `Iff.rfl` would do; the proof term is the identity.

This is the arrow that retires GE2021's private transport development: everything the four
`*_of_lowersToReader` theorems used to prove by hand is now `CircEGateWeld`'s, and this lemma is the
only GE2021-side glue required. -/
theorem weld_of_lowersToReader {Cfg : Type} {env : VarEnv} {aenv : ArrEnv} {Pre : Cfg → Prop}
    {cf : Cfg → SegCfg} {prog : Cfg → Circ}
    (h : ∀ c, Pre c → LowersToReader env aenv (prog c) (cf c)) :
    Weld env aenv Pre prog (fun c => (cf c).impl) :=
  h

/-- **The action, from the residual** — the program's qubit semantics IS the reader's.

Now one application of `Weld.denote` at the singleton configuration; the bridge-plus-flattening
argument it used to spell out lives once in `CircEGateWeld`. -/
theorem denote_eq_reader_of_lowersToReader (env : VarEnv) (aenv : ArrEnv) (prog : Circ)
    (c : SegCfg) (hfrag : mzFragment prog = true) (hlow : LowersToReader env aenv prog c)
    (s : CircIR.DState) :
    (Circ.denote env aenv prog s).1 = EGate.applyNat c.impl s.1 :=
  Weld.denote (Cfg := Unit) (weld_of_lowersToReader (cf := fun _ => c) (prog := fun _ => prog)
    (Pre := fun _ => True) (fun _ _ => hlow)) () trivial hfrag s

/-- **The residual IS discharged at the shipped configuration** — so the shipped-configuration
theorems are an instance of the generic ones, not a parallel development. -/
theorem segProg_lowersToReader (f : Nat → Bool) :
    LowersToReader segEnv FormalRV.Shor.Program.GidneyPrograms.arrs segProg (cfg3 f) :=
  eSeg_eflat_eq

end FormalRV.Shor.ProgramAdapters.GE2021QROMForall

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.eSeg_eflat_eq
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.eSeg_action
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.segProg_denote
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.weld_of_lowersToReader
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.denote_eq_reader_of_lowersToReader
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021QROMForall.segProg_lowersToReader
