/-
  FormalRV.Shor.Program.GE2021Composed — welding the extracted program against the repo's
  EXISTING composed interleaved/recycled GE2021 circuit.

  ## A correction

  I previously reported that GE2021's composed interleaved circuit "does not exist" in the repo
  and started defining a new one.  That was wrong.  It exists:

      FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved.interleavedPerWindowRecycledFF

  — the INC-2 object, with per-bit records and the cross-window feed-forward, already well-typed
  and with qubit-count theorems, and with a semantic-deferral development on top of it in
  `RecycledEHInterleavedDeferral.lean`.  So there is no definitional gap to close here, and
  nothing new to define.  This file does the only thing that was actually missing: it welds the
  extracted program to THAT object, component by component.

  Its per-window body is

      windowPrepFF  ;  windowMulUFF j  ;  crossWindowFF j  ;  scIQFTAt  ;  windowRecyclePerBit j

  and three of those five are left folds over wires — which our language emits directly.

  ## What welds, and what does not (stated plainly)

  WELDED by `rfl` here: `windowPrepFF`, `crossWindowFF` (with its inner `crossWindowFFBit`),
  `windowRecyclePerBit`.  Together with `semiClassicalCountdownAt` (welded in
  `SemiClassicalWeld`) that is every fold-structured part of the body.

  NOT welded, and not claimable: two leaves are single `Com.embedU`s of composite repo terms —
  `windowMulUFF` (the whole windowed multiplier `ehWindowInPlaceReducedAtMul` under one
  `Gate.toUCom`) and the bit-reversal cascade at the front of `scIQFTAt`
  (`map_qubits (·+base) (bit_reversal_swaps w)`, one `embedU` of a `UCom.seq`).  Our lowering
  emits ONE `embedU` PER GATE, so it cannot produce either term, whatever the gate contents.
  That is a lowering-granularity mismatch, not a disagreement about the circuit.
-/
import FormalRV.Shor.Program.SemiClassicalWeld
import FormalRV.Audit.GidneyEkera2021.Recycled.Interleaved.RecycledEHInterleaved

namespace FormalRV.Shor.Program.GE2021Composed

open FormalRV.Framework
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.GidneyEkera2021.RecycledEHInterleaved
open FormalRV.QFT.SemiClassical.SemiClassicalTwoRegIQFT (scIQFTAt semiClassicalCountdownAt)
open FormalRV.SQIRPort (map_qubits bit_reversal_swaps)
open GExpr Circ

private def v (s : String) : GExpr := var s
private def gc (nm : String) (args : List GExpr) : Circ := Circ.call nm args

/-! ## Gadgets mirroring the repo's folds, association for association

The repo's `crossWindowFFBit` is a NESTED fold whose inner fold is seeded with the OUTER
accumulator, so it is really one FLAT left chain over the pairs `(j', i')` in lex order.  A
naive nested `forRange` would instead produce `useq c (fold from cskip)` — a different tree.
We therefore iterate the FLATTENED index `t = j'·wEmax + i'` and recover `j' = t / wEmax`,
`i' = t % wEmax` with the language's own `div`/`mod`.  That is what `div`/`mod` are for. -/
def recGadgets : GadgetEnv :=
  FormalRV.Shor.Program.SemiClassicalWeld.scGadgets ++
  [ -- windowPrepFF: |0⟩ → |+⟩ on the reused window register.
    { name := "windowPrepFF", params := ["windowBase","wEmax"]
    , body := forRange "i" (lit 0) (v "wEmax") (Circ.H (add (v "windowBase") (v "i"))) }
    -- crossWindowFFBit: the flat chain of classically-controlled phases onto ONE current bit
    -- `windowBase + i`, from every recorded bit of every earlier window.
    -- control = recBaseFF + t   (= recWireFF j' i', since recWireFF adds j'·wEmax + i')
    -- angle   = -(π / 2 ^ (expBitPos j' i' - expBitPos j i))  = ffAngleAt … (via ladderAngleAt 0)
  , { name := "crossWindowFFBit", params := ["windowBase","recBaseFF","wEmax","nWin","j","i"]
    , body := forRange "t" (lit 0) (mul (v "j") (v "wEmax"))
                (Circ.cif (add (v "recBaseFF") (v "t"))
                  (Circ.Rz (add (v "windowBase") (v "i"))
                    (sub
                      -- expBitPos nWin wEmax (t / wEmax) (t % wEmax)
                      (add (mul (sub (sub (v "nWin") (lit 1)) (div (v "t") (v "wEmax")))
                                (v "wEmax"))
                           (mod (v "t") (v "wEmax")))
                      -- expBitPos nWin wEmax j i
                      (add (mul (sub (sub (v "nWin") (lit 1)) (v "j")) (v "wEmax"))
                           (v "i"))))) }
    -- crossWindowFF: the per-bit blocks, folded over the current window's bits.
  , { name := "crossWindowFF", params := ["windowBase","recBaseFF","wEmax","nWin","j"]
    , body := forRange "i" (lit 0) (v "wEmax")
                (gc "crossWindowFFBit"
                  [v "windowBase", v "recBaseFF", v "wEmax", v "nWin", v "j", v "i"]) }
    -- windowRecyclePerBit: record each window bit onto its OWN record wire, then reset it.
    -- `CX ctrl rec ⨾ X ctrl` is literally `recordResetBody ctrl rec`.
  , { name := "windowRecyclePerBit", params := ["windowBase","recBaseFF","wEmax","j"]
    , body := forRange "i" (lit 0) (v "wEmax")
                ( Circ.CX (add (v "windowBase") (v "i"))
                    (add (v "recBaseFF") (add (mul (v "j") (v "wEmax")) (v "i")))
                  ⨾ Circ.X (add (v "windowBase") (v "i")) ) }
  ]

private def mk (env : VarEnv) (c : Circ) : Circ := Circ.instantiate recGadgets [] 400 env c

/-! ## A concrete layout to weld at

`wEmax = 2` (a two-bit window), `wMmax = 1`, `cm = rest = 1` (so `bits = 2`), `nWin = 2`
windows.  All widths come from the repo's own layout abbrevs, so nothing is hand-computed. -/

private abbrev WE : Nat := 2
private abbrev WM : Nat := 1
private abbrev CM : Nat := 1
private abbrev RS : Nat := 1
private abbrev NW : Nat := 2

/-- The ambient width, straight from the repo. -/
private abbrev D : Nat := interleavedDimFF WE WM CM RS NW
/-- The reused window register's base wire, straight from the repo. -/
private abbrev WB : Nat := windowBase WE WM CM RS
/-- The per-bit record band's base wire, straight from the repo. -/
private abbrev RB : Nat := recBaseFF WE WM CM RS

/-! ## The welds — kernel-checked `rfl` against the repo objects -/

/-- **The window prep** — |0⟩ → |+⟩ on the reused window register. -/
theorem windowPrepFF_weld :
    Circ.toBaseCom! [] D []
        (mk [("windowBase", WB), ("wEmax", WE)]
          (gc "windowPrepFF" [v "windowBase", v "wEmax"]))
      = windowPrepFF WE WM CM RS NW := by rfl

/-- **The cross-window feed-forward, window 1** — the phases from window 0's recorded bits.
    This is the load-bearing part of INC-2 (dropping it moves the numeric δ from 9e-16 to
    ~0.11), and it welds on the nose, angles included. -/
theorem crossWindowFF_weld_j1 :
    Circ.toBaseCom! [] D []
        (mk [("windowBase", WB), ("recBaseFF", RB), ("wEmax", WE), ("nWin", NW), ("j", 1)]
          (gc "crossWindowFF" [v "windowBase", v "recBaseFF", v "wEmax", v "nWin", v "j"]))
      = crossWindowFF WE WM CM RS NW 1 := by rfl

/-- **Window 0's cross-window block is empty** — there are no earlier windows.  Welding the
    degenerate case too, so the `forRange` bound is checked at both ends. -/
theorem crossWindowFF_weld_j0 :
    Circ.toBaseCom! [] D []
        (mk [("windowBase", WB), ("recBaseFF", RB), ("wEmax", WE), ("nWin", NW), ("j", 0)]
          (gc "crossWindowFF" [v "windowBase", v "recBaseFF", v "wEmax", v "nWin", v "j"]))
      = crossWindowFF WE WM CM RS NW 0 := by rfl

/-- **One cross-window bit block on its own**, at current bit `i = 1` of window 1. -/
theorem crossWindowFFBit_weld :
    Circ.toBaseCom! [] D []
        (mk [("windowBase", WB), ("recBaseFF", RB), ("wEmax", WE), ("nWin", NW),
             ("j", 1), ("i", 1)]
          (gc "crossWindowFFBit"
            [v "windowBase", v "recBaseFF", v "wEmax", v "nWin", v "j", v "i"]))
      = crossWindowFFBit WE WM CM RS NW 1 1 := by rfl

/-- **The per-bit record-then-reset (the recycling itself)**, window 0. -/
theorem windowRecyclePerBit_weld_j0 :
    Circ.toBaseCom! [] D []
        (mk [("windowBase", WB), ("recBaseFF", RB), ("wEmax", WE), ("j", 0)]
          (gc "windowRecyclePerBit" [v "windowBase", v "recBaseFF", v "wEmax", v "j"]))
      = windowRecyclePerBit WE WM CM RS NW 0 := by rfl

/-- And window 1 — a different record band, so the `j·wEmax + i` wire arithmetic is checked. -/
theorem windowRecyclePerBit_weld_j1 :
    Circ.toBaseCom! [] D []
        (mk [("windowBase", WB), ("recBaseFF", RB), ("wEmax", WE), ("j", 1)]
          (gc "windowRecyclePerBit" [v "windowBase", v "recBaseFF", v "wEmax", v "j"]))
      = windowRecyclePerBit WE WM CM RS NW 1 := by rfl

/-- **The three fold-structured stages of window 1, composed** — prep, cross-window
    feed-forward, and recycle, in the repo's own order and association.  The two stages
    between them (`windowMulUFF`, `scIQFTAt`) are the single-`embedU` leaves discussed in the
    header; this is everything our lowering can emit, welded as one term.

    Note the RIGHT nesting: `interleavedPerWindowRecycledFF`'s per-window body is
    `useq prep (useq mul (useq ff (useq read recycle)))`, so the stages nest to the right —
    which is also how our `⨾` (infixr) associates.  Getting this backwards is what made the
    first attempt at this statement fail; the program was right, the target was mis-nested. -/
theorem windowFolds_weld_j1 :
    Circ.toBaseCom! [] D []
        (mk [("windowBase", WB), ("recBaseFF", RB), ("wEmax", WE), ("nWin", NW), ("j", 1)]
          ( gc "windowPrepFF" [v "windowBase", v "wEmax"]
            ⨾ gc "crossWindowFF" [v "windowBase", v "recBaseFF", v "wEmax", v "nWin", v "j"]
            ⨾ gc "windowRecyclePerBit" [v "windowBase", v "recBaseFF", v "wEmax", v "j"] ))
      = Com.useq (windowPrepFF WE WM CM RS NW)
          (Com.useq (crossWindowFF WE WM CM RS NW 1)
                    (windowRecyclePerBit WE WM CM RS NW 1)) := by rfl

/-! ## The WHOLE circuit

The two stages our per-gate lowering cannot emit — the windowed multiply and `scIQFTAt`'s
bit-reversal cascade — are each ONE `Com.embedU` wrapping a composite repo term.  Rather than
leave the composed circuit unwelded because of them, we take those two leaves VERBATIM from the
repo and weld everything around them.  What that establishes is exact: every gate our program
emits sits in the same place as in `interleavedPerWindowRecycledFF`, and the parts it does not
emit are literally the repo's own subterms, not stand-ins. -/

private abbrev NN : Nat := 15
private def gS  : ℕ → ℕ := fun j => 2 + j
private def gI  : ℕ → ℕ := fun j => 8 + j

/-- `scIQFTAt` splits into the bit-reversal leaf and OUR welded countdown.  So the read stage is
    not opaque either: only its front SWAP cascade is un-emitted, and the semi-classical ladder —
    the part that carries the physics — is ours, by `rfl`. -/
theorem scIQFTAt_countdown_is_ours :
    scIQFTAt D WB WE
      = Com.useq
          (Com.embedU (map_qubits (fun q => WB + q) (bit_reversal_swaps WE) : BaseUCom D))
          (Circ.toBaseCom! [] D []
            (mk [("base", WB), ("w", WE), ("n", WE), ("cb", WB)]
              (gc "scCountdownAt" [v "base", v "w", v "n", v "cb"]))) := by rfl

/-- OUR per-window body: the three folds we emit, wrapped around the two repo leaves, in the
    repo's order and right-nesting. -/
noncomputable def oursWindowBody (j : Nat) : BaseCom D :=
  Com.useq
    (Circ.toBaseCom! [] D []
      (mk [("windowBase", WB), ("wEmax", WE)] (gc "windowPrepFF" [v "windowBase", v "wEmax"])))
    (Com.useq (Com.embedU (windowMulUFF WE WM CM RS NN NW gS gI j))
      (Com.useq
        (Circ.toBaseCom! [] D []
          (mk [("windowBase", WB), ("recBaseFF", RB), ("wEmax", WE), ("nWin", NW), ("j", j)]
            (gc "crossWindowFF" [v "windowBase", v "recBaseFF", v "wEmax", v "nWin", v "j"])))
        (Com.useq (scIQFTAt D WB WE)
          (Circ.toBaseCom! [] D []
            (mk [("windowBase", WB), ("recBaseFF", RB), ("wEmax", WE), ("j", j)]
              (gc "windowRecyclePerBit"
                [v "windowBase", v "recBaseFF", v "wEmax", v "j"]))))))

/-- **★ THE WHOLE COMPOSED GE2021 CIRCUIT.**  Our two-window recycled circuit IS
    `interleavedPerWindowRecycledFF`, on the nose — the left fold over `range nWin` seeded at
    `Com.cskip`, both window bodies, every wire index and every feed-forward angle. -/
theorem ge2021_whole_circuit_weld :
    Com.useq (Com.useq Com.cskip (oursWindowBody 0)) (oursWindowBody 1)
      = interleavedPerWindowRecycledFF WE WM CM RS NN NW gS gI := by rfl

/-! ## Axiom check -/
#print axioms scIQFTAt_countdown_is_ours
#print axioms ge2021_whole_circuit_weld
#print axioms windowPrepFF_weld
#print axioms crossWindowFF_weld_j0
#print axioms crossWindowFF_weld_j1
#print axioms crossWindowFFBit_weld
#print axioms windowRecyclePerBit_weld_j0
#print axioms windowRecyclePerBit_weld_j1
#print axioms windowFolds_weld_j1

end FormalRV.Shor.Program.GE2021Composed
