/-
  FormalRV.Shor.ProgramAdapters.GE2021.Fold.FunctionalAt
  ══════════════════════════════════════════════════════
  CERTIFICATE tier.  ★★★ **Step 8's VALUE column, INSTANTIATED** — the window fold accumulating over
  a body whose READ moves with the window index.

  ## What this closes

  `Fold/WorkspaceAt.lean` §4 recorded the blocker: a fold body is ONE `Circ` term, and
  `QROM/Forall/Lowering.qromX` takes `Nat` layout parameters, so a `qromX` inside a fold reads the
  same address zone at every window.  `word_clean` sidestepped that by abstracting the prefix; the
  VALUE could not, because the read's output IS the accumulated content.

  `QROM/Forall/LoweringE.qromXE` removed the blocker, and this module spends it.  Two further
  refactors made the assembly mechanical rather than a re-proof:

  * `LookupAdd/Functional.windowGen_value` — the window's value with its PREFIX ABSTRACT.  The
    original `laWindow_value`'s proof never used `qromX` beyond naming it, so generalising cost
    nothing and `laWindow_value` is now its one-line instance.
  * `qromXE_lowersToReader` / `qromXE_mzFragment` — the two hypotheses `windowGen_value` asks of a
    prefix, available at `GExpr` arguments.

  ## The shape of the result

  Every hypothesis is ∀-`k`, and none mentions `Circ.wires`: the footprint obligations were traded
  for layout inequalities by the substitution thread (`Unlookup/WorkspaceAt.pp_stages_off`,
  `resetStage_notMem_wires`).  What the caller supplies is the per-window CONFIGURATION story —
  which table slice window `k` reads and that its accumulator is iteration-ready — which is the
  genuine content of a windowed multiplier and not bookkeeping.
-/
import FormalRV.Shor.ProgramAdapters.GE2021.Fold.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.LookupAdd.Functional
import FormalRV.Shor.ProgramAdapters.GE2021.Unlookup.WorkspaceAt
import FormalRV.Shor.ProgramAdapters.GE2021.QROM.Forall.LoweringE
import FormalRV.Verifier.ProofGate

namespace FormalRV.Shor.ProgramAdapters.GE2021FoldFunctionalAt

open FormalRV.Shor.Program.GateLang
open FormalRV.BQAlgo
open FormalRV.Contract.CircIR
open FormalRV.Shor.MeasUncompute
open FormalRV.Shor.ProgramAdapters.CircEGateBridge
open FormalRV.Shor.ProgramAdapters.GE2021QROMForall (SegCfg)
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLoweringE
open FormalRV.Shor.ProgramAdapters.GE2021QROMForallLowering (cfgOf)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupBodies
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspaceAt
  (PPArgsOK pp_stages_off resetStage_notMem_wires)
open FormalRV.Shor.ProgramAdapters.GE2021UnlookupWorkspace (wAt)
open FormalRV.Shor.ProgramAdapters.GE2021LookupAddFunctional (LaPre windowGen_value)
open FormalRV.Shor.ProgramAdapters.GE2021RunwayCertificate
  (rwAdder rwEnvOf pieceCount relocIterReadyAt rwAccBase relocSegRegAt relocSegAddendAt
   relocContigDecode)
open FormalRV.Shor.ProgramAdapters.GE2021FoldBodies (mulAddFold)
open FormalRV.Shor.ProgramAdapters.GE2021FoldFunctional (mulAddFold_accumulates)


set_option autoImplicit false
set_option maxRecDepth 100000

/-! ## §1. THE `k`-DEPENDENT WINDOW BODY

The read, the add and the release, with every region a `GExpr` — so the whole body follows the
window index.  Contrast `Fold/WorkspaceAt.windowBody`, which had to leave the read abstract. -/

/-- One window, read included, at `GExpr` regions.

★★★★★ **THE SLICE PAIRING IS STRUCTURAL HERE** (2026-08-12): `tOffK` is the table slice `qromXE`
reads, and it is now also the slice `unlkAt` inverts — ONE parameter feeding both halves, so this
schema cannot express the defect that was repaired.  Every other spelling of the window in this
column takes the two slices as separate arguments and has to be checked. -/
def windowE (W posBase posStride segLen segStride : Nat)
    (addrBaseK ancBaseK tOffK ctrlE : GExpr) (d base : Nat)
    (WE posBaseE posStrideE segLenE segStrideE wE ppLowK ppHighK : GExpr) : Circ :=
  Circ.seq (qromXE W posBase posStride segLen segStride addrBaseK ancBaseK tOffK d ctrlE base)
    (Circ.seq rwAdder
      (unlkAt WE posBaseE posStrideE segLenE segStrideE wE addrBaseK ppLowK ppHighK tOffK))

/-! ## §2. ★★ THE PER-WINDOW VALUE, AT `GExpr` REGIONS

`windowGen_value` at `prog := qromXE`.  Every hypothesis of the read half is now available at
symbolic regions (`qromXE_mzFragment`, `qromXE_lowersToReader`), and the four power-product
footprints plus the reset come from the substitution thread — so this is an application, not a
proof. -/

/-- **★★ One `k`-dependent window adds its table entry.**

The configuration `c` is whatever `qromXE` realises at this window's regions; `hcfg` says so.  This
is the per-window fact a value fold consumes — see §4 for what still stands between it and the
fold. -/
theorem windowE_value_at
    (env : VarEnv) (aenv : ArrEnv)
    (W posBase posStride segLen segStride d base : Nat)
    (addrBaseK ancBaseK tOffK ctrlE : GExpr)
    (WE posBaseE posStrideE segLenE segStrideE wE ppLowK ppHighK : GExpr)
    (bits gSep q : Nat) (c : SegCfg)
    (hjt : "j" ∉ tOffK.freeVars []) (hja : "j" ∉ ancBaseK.freeVars [])
    (hjc : "j" ∉ ctrlE.freeVars [])
    (hcfg : c = cfgOf W (addrBaseK.eval env aenv) (ancBaseK.eval env aenv) posBase posStride
        segLen segStride (tOffK.eval env aenv) aenv d (ctrlE.eval env aenv) base c.st)
    (HL : LaPre c bits gSep (gSep + 1) q) (HP : PPArgsOK env wE addrBaseK ppLowK ppHighK)
    -- ★★★ WEAKENED 2026-07-29: was `env = rwEnvOf bits gSep (gSep + 1) q`, a LIST equality.  That
    -- made this theorem uninstantiable at the window fold, which runs its body at
    -- `("k", 0 + k) :: env` — and `("k", j) :: L = L` is impossible for any `j` (length).  The value
    -- column and the preservation column were individually correct and jointly unusable.
    -- `henv` is consumed at exactly ONE position (the `rw` below), namely
    -- `Circ.applyNat env rwAdder`, so the ACTION agreement is all that was ever needed.
    -- Discharged at the fold by `Fold/Preservation.rwAdder_applyNat_cons_k`, which is `rfl`.
    (henv : ∀ f, Circ.applyNat env rwAdder f
      = Circ.applyNat (rwEnvOf bits gSep (gSep + 1) q) rwAdder f)
    (s : DState) (hs : s.1 = c.st)
    (hready : relocIterReadyAt (gSep + 1) q (q + pieceCount bits gSep * (gSep + 1))
                (pieceCount bits gSep) c.st)
    (hno : ∀ m, m < pieceCount bits gSep →
      relocSegRegAt (gSep + 1) q m (EGate.applyNat c.impl c.st)
        + relocSegAddendAt (gSep + 1) (q + pieceCount bits gSep * (gSep + 1)) m
            (EGate.applyNat c.impl c.st)
        < 2 ^ (gSep + 1))
    (haug_lt : ∀ m i', m < pieceCount bits gSep → i' < gSep + 1 →
      rwAccBase (gSep + 1) q m + i' < addrBaseK.eval env [])
    (haug_ne : ∀ m i' k, m < pieceCount bits gSep → i' < gSep + 1 → k < WE.eval env aenv →
      rwAccBase (gSep + 1) q m + i'
        ≠ wAt env aenv posBaseE posStrideE segLenE segStrideE k) :
    relocContigDecode (gSep + 1) q (pieceCount bits gSep)
        (Circ.denote env aenv
          (windowE W posBase posStride segLen segStride addrBaseK ancBaseK tOffK ctrlE d base
            WE posBaseE posStrideE segLenE segStrideE wE ppLowK ppHighK) s).1
      = relocContigDecode (gSep + 1) q (pieceCount bits gSep) c.st
        + c.word % 2 ^ c.W :=
  windowGen_value env aenv c bits gSep q
    (qromXE W posBase posStride segLen segStride addrBaseK ancBaseK tOffK d ctrlE base)
    WE posBaseE posStrideE segLenE segStrideE wE addrBaseK ppLowK ppHighK tOffK HL
    (qromXE_mzFragment W posBase posStride segLen segStride addrBaseK ancBaseK tOffK d ctrlE base)
    (by rw [hcfg]
        exact qromXE_lowersToReader W posBase posStride segLen segStride addrBaseK ancBaseK tOffK
          env aenv hjt hja d ctrlE hjc base _)
    henv s hs hready hno
    (fun m i' hm hi => (pp_stages_off env aenv wE addrBaseK ppLowK ppHighK HP _
      (haug_lt m i' hm hi)).1)
    (fun m i' hm hi => (pp_stages_off env aenv wE addrBaseK ppLowK ppHighK HP _
      (haug_lt m i' hm hi)).2.1)
    (fun m i' hm hi => (pp_stages_off env aenv wE addrBaseK ppLowK ppHighK HP _
      (haug_lt m i' hm hi)).2.2.1)
    (fun m i' hm hi => (pp_stages_off env aenv wE addrBaseK ppLowK ppHighK HP _
      (haug_lt m i' hm hi)).2.2.2)
    (fun m i' hm hi => resetStage_notMem_wires env aenv WE posBaseE posStrideE segLenE segStrideE _
      (fun k' hk' => haug_ne m i' k' hm hi hk'))

/-! ## §4. ⚠ WHAT STILL STANDS BETWEEN §2 AND THE FOLD — the ADDRESS-STABILITY gap

`Fold/Functional.mulAddFold_accumulates` demands its per-window increment be a function
`word : Nat → Nat` of the window index ALONE — the accumulated sum has to be a fixed number.  §2's
increment is `c.word % 2^c.W`, and `c.word` is `T[tOff + base + addr]` where
`addr = decodeReg (fun i => c.addrBase + i) c.d c.st` — it depends on the STATE, through the address
register.

That is not an artefact of this formulation; it is the windowed multiplier's actual structure.  The
sum is well defined only because the address registers are PRE-LOADED and no window writes them —
`GE2021Paper.lean:260-266` records exactly that for the `gLaRwAt` family (the address wires appear in
`Circ.wires` but not in `Circ.writeWires`).

So the missing step is a FRAME, not a value theorem: *every window leaves every other window's
address register untouched*, hence `addr` — and therefore `word n` — is the same at every state the
fold visits.  `Fold/Workspace.mulAddFold_frame` is the rule for it and
`Unlookup/WorkspaceAt.unlkAt_frame_at` covers the release half; what is missing is the read-and-add
half, i.e. that `qromXE ⨾ rwAdder` writes no address wire.

⚠ An earlier draft of this module stated the fold with `hstate : ∀ t n, t.1 = (cf n).st`, which
FORCES every state to agree and is therefore unsatisfiable — a vacuous hypothesis of exactly the
kind `#verify_clean` cannot see.  It was removed rather than shipped; this note records why the
honest route is the frame above. -/

/-! ## §3. THE READ MOVES — what `Fold/WorkspaceAt` could not have

`Fold/WorkspaceAt.qromX_is_window_independent` shows the `Nat` gadget reads one address zone
whatever `"k"` is bound to.  Here the whole window, read included, follows it. -/

/-- **★ The window body's footprint depends on the window index.**  So §2 is a statement about
`numWin` DIFFERENT windows, not the same one repeated. -/
theorem windowE_is_window_dependent :
    (windowE 2 2 2 3 9 (.var "k") (.add (.var "k") (.lit 5)) (.lit 0) (.lit 900) 1 0
      (.lit 2) (.lit 2) (.lit 2) (.lit 3) (.lit 9) (.lit 3) (.lit 40) (.lit 50)).wires
        (("k", 0) :: []) []
      ≠ (windowE 2 2 2 3 9 (.var "k") (.add (.var "k") (.lit 5)) (.lit 0) (.lit 900) 1 0
      (.lit 2) (.lit 2) (.lit 2) (.lit 3) (.lit 9) (.lit 3) (.lit 40) (.lit 50)).wires
        (("k", 40) :: []) [] := by decide

end FormalRV.Shor.ProgramAdapters.GE2021FoldFunctionalAt

#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldFunctionalAt.windowE_value_at
#verify_clean FormalRV.Shor.ProgramAdapters.GE2021FoldFunctionalAt.windowE_is_window_dependent
