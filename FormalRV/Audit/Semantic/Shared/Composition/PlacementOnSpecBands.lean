/-
  FormalRV.Audit.PlacementOnSpecBands —
  ★★★★★★★★ **`@ shift(off)` ON THE SPEC SIDE: MOVE THE QUANTUM BANDS, FIX THE RECORD BANDS.**

  This is the spec-side twin of the circuit-side fix in `Audit/PlacementFixesRecords.lean`.  There,
  `Circ.place` was made to leave a record slot alone.  Here the same rule is given to the columns a
  block declares, so a caller can relabel a callee's `assumes`/`ensures` instead of re-deriving
  them — which is the only way a placed call can CITE its callee rather than inline it.

  ── WHAT ALREADY EXISTED, AND IS REUSED RATHER THAN REBUILT ───────────────────
  * `QParam/GateLang.gateShift off : Gate → Gate` — the wire shift on a lowered gate.
    ⚠ THE TREE ALREADY CARRIES THREE OF THESE: `gateShift` (`GateLang`, `off + q`) and TWO copies
    of `shiftGate` (`Arithmetic/GateShift`, `Arithmetic/…/ParallelDepth/Shift`, both `q + off`,
    opposite operand order).  **No fourth is added here.**
  * `Audit/Vanilla/EmbedOuterRelabel.lean` — the CHANNEL-level transport
    (`embed_c_eval_outerRelabel`, `embed_channel_outerRelabel`, `embed_seq_outerRelabel`), with its
    own non-vacuity and its documented fragment limit.  **Not restated here.**

  What was missing is the BAND level: nothing in the tree shifts a `Band`.  That is what this file
  adds, and nothing else.

  ── THE RULE ──────────────────────────────────────────────────────────────────
  `Band.shiftQ off` adds `off` to a `Space.q` band's endpoints and is the IDENTITY on a `Space.c`
  band.  §2 proves that on wires; §3 is the enforcement pair, matching the circuit side theorem for
  theorem.

  ⚠ THIS IS NOT THE WHOLE `@ map` TRANSPORT.  Carrying a callee's ROW across a placement also needs
  the channel-level conjugation for the callee's body, and `EmbedOuterRelabel`'s route is gated on
  `straightLine`, which is FALSE for `.measure`/`.cif` — so a MEASURING callee still has no channel
  transport.  That gap is real and is named here rather than papered over.
-/
import FormalRV.QParamSpec.QParam.QParamAst
import FormalRV.QParamSpec.Basis.Rail
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.PlacementOnSpecBands

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.BasisRail (valN_add valN_toN)

/-! ## §1  THE BAND SHIFT. -/

/-- ★★★★★★ **A PLACEMENT MOVES QUBIT BANDS AND FIXES RECORD BANDS.**

The `Space.c` arms are deliberately the identity, not `off + …`: the record namespace is global and
a gadget's record base arrives as a parameter, already in the caller's frame.  Same rule as
`Circ.place`'s `measure`/`cif` arms after 2026-08-31. -/
def Band.shiftQ (off : SExpr) : Band → Band
  | .range Space.q lo hi     => .range Space.q (off.add lo) (off.add hi)
  | .strided Space.q lo hi s => .strided Space.q (off.add lo) (off.add hi) s
  | .one Space.q e           => .one Space.q (off.add e)
  | b                        => b

/-- ★ …and a writer is shifted band by band.  ⚠ the VALUE (`e` in `ketE e b`) is untouched: a
placement moves where a number is written, never which number it is. -/
def Writer.shiftQ (off : SExpr) : Writer → Writer
  | .ketE e b     => .ketE e (Band.shiftQ off b)
  | .ketConst v b => .ketConst v (Band.shiftQ off b)
  | .ketPlus b    => .ketPlus (Band.shiftQ off b)
  | .ketMinus b   => .ketMinus (Band.shiftQ off b)
  | .tensor l r   => .tensor (Writer.shiftQ off l) (Writer.shiftQ off r)

/-! ## §2  WHAT IT DOES TO WIRES. -/

/-- ★★★★★★ **A SHIFTED QUBIT BAND IS THE OLD ONE, TRANSLATED.** -/
theorem wires_shiftQ_range (de : DefEnv) (F : Nat) (c : Ctx) (off lo hi : SExpr) (d a b : Nat)
    (hoff : SExpr.evalF de F c off = ((d : Nat) : ℂ))
    (hlo : SExpr.evalF de F c lo = ((a : Nat) : ℂ))
    (hhi : SExpr.evalF de F c hi = ((b : Nat) : ℂ)) :
    (Band.shiftQ off (.range Space.q lo hi)).wires de F c
      = ((Band.range Space.q lo hi).wires de F c).map (fun w => d + w) := by
  -- ⚠ `SExpr.evalF` is compiled by well-founded recursion and does NOT reduce under `show`;
  --   `valN_add` is the corpus's existing arm-lemma and is what works.
  have hl : SExpr.evalF de F c (off.add lo) = ((d + a : Nat) : ℂ) :=
    valN_add de F c off lo d a hoff hlo
  have hh : SExpr.evalF de F c (off.add hi) = ((d + b : Nat) : ℂ) :=
    valN_add de F c off hi d b hoff hhi
  show (List.range (toN (SExpr.evalF de F c (off.add hi))
        - toN (SExpr.evalF de F c (off.add lo)))).map
        (fun j => 0 + toN (SExpr.evalF de F c (off.add lo)) + j)
      = _
  show _ = ((List.range (toN (SExpr.evalF de F c hi) - toN (SExpr.evalF de F c lo))).map
        (fun j => 0 + toN (SExpr.evalF de F c lo) + j)).map (fun w => d + w)
  rw [valN_toN hl, valN_toN hh,
    valN_toN hlo, valN_toN hhi,
    List.map_map]
  have hcnt : d + b - (d + a) = b - a := by omega
  rw [hcnt]
  refine List.map_congr_left (fun j _ => ?_)
  show 0 + (d + a) + j = d + (0 + a + j)
  omega

/-- ★★★★★★ **A RECORD BAND IS UNTOUCHED — the whole point.** -/
theorem shiftQ_fixes_c_range (off lo hi : SExpr) :
    Band.shiftQ off (.range Space.c lo hi) = .range Space.c lo hi := rfl

theorem shiftQ_fixes_c_strided (off lo hi s : SExpr) :
    Band.shiftQ off (.strided Space.c lo hi s) = .strided Space.c lo hi s := rfl

theorem shiftQ_fixes_c_one (off e : SExpr) :
    Band.shiftQ off (.one Space.c e) = .one Space.c e := rfl

/-- ★ …hence a record band's WIRES are literally unchanged, at every context. -/
theorem wires_shiftQ_c (de : DefEnv) (F : Nat) (c : Ctx) (off lo hi : SExpr) :
    (Band.shiftQ off (.range Space.c lo hi)).wires de F c
      = (Band.range Space.c lo hi).wires de F c := by
  rw [shiftQ_fixes_c_range]

/-! ## §3  ⚠⚠ THE ENFORCEMENT PAIR — the spec side matches the circuit side, theorem for theorem.

`Audit/PlacementFixesRecords.place_cif_fixes_slot` says the CIRCUIT's record slot survives a
placement.  `shiftQ_fixes_every_classical_band` says the SPEC's does.  If the two ever disagree
again, a row proved at the shifted bands would be about a different circuit than the one placed. -/

/-- ★★★★★★★ **NO CLASSICAL BAND MOVES, IN ANY SHAPE.** -/
theorem shiftQ_fixes_every_classical_band (off : SExpr) :
    ∀ b : Band, (∃ lo hi, b = .range Space.c lo hi)
              ∨ (∃ lo hi s, b = .strided Space.c lo hi s)
              ∨ (∃ e, b = .one Space.c e) → Band.shiftQ off b = b := by
  rintro b (⟨lo, hi, rfl⟩ | ⟨lo, hi, s, rfl⟩ | ⟨e, rfl⟩) <;> rfl

/-- ★★★ …and the writer-level rule inherits it: a `creg` clause's band is a `Space.c` band, so
`Writer.shiftQ` never moves one either. -/
theorem writer_shiftQ_fixes_a_classical_ketE (off e lo hi : SExpr) :
    Writer.shiftQ off (.ketE e (.range Space.c lo hi))
      = .ketE e (.range Space.c lo hi) := rfl

/-! ## §V  ⚠⚠ ANTI-VACUITY — the shift is not the identity on QUBIT bands. -/

/-- ★★★ **A QUBIT BAND REALLY MOVES.**  Without this the rule above would be satisfied by the
identity function and would enforce nothing. -/
theorem shiftQ_moves_a_qubit_band :
    Band.shiftQ (SExpr.lit 5) (.range Space.q (SExpr.lit 1) (SExpr.lit 3))
      ≠ Band.range Space.q (SExpr.lit 1) (SExpr.lit 3) := by
  intro h
  have h1 : Band.range Space.q ((SExpr.lit 5).add (SExpr.lit 1))
              ((SExpr.lit 5).add (SExpr.lit 3))
          = Band.range Space.q (SExpr.lit 1) (SExpr.lit 3) := h
  injection h1 with _ hlo _
  exact SExpr.noConfusion hlo

/-- ★★★ …and the two shapes are genuinely different at the SAME offset: qubit moves, record does
not.  This is the pair the circuit side must keep matching. -/
theorem the_two_spaces_are_treated_differently :
    Band.shiftQ (SExpr.lit 5) (.range Space.q (SExpr.lit 1) (SExpr.lit 3))
        ≠ Band.range Space.q (SExpr.lit 1) (SExpr.lit 3)
    ∧ Band.shiftQ (SExpr.lit 5) (.range Space.c (SExpr.lit 1) (SExpr.lit 3))
        = Band.range Space.c (SExpr.lit 1) (SExpr.lit 3) :=
  ⟨shiftQ_moves_a_qubit_band, rfl⟩

#verify_clean FormalRV.Audit.PlacementOnSpecBands.wires_shiftQ_range
#verify_clean FormalRV.Audit.PlacementOnSpecBands.shiftQ_fixes_c_range
#verify_clean FormalRV.Audit.PlacementOnSpecBands.shiftQ_fixes_c_strided
#verify_clean FormalRV.Audit.PlacementOnSpecBands.shiftQ_fixes_c_one
#verify_clean FormalRV.Audit.PlacementOnSpecBands.wires_shiftQ_c
#verify_clean FormalRV.Audit.PlacementOnSpecBands.shiftQ_fixes_every_classical_band
#verify_clean FormalRV.Audit.PlacementOnSpecBands.writer_shiftQ_fixes_a_classical_ketE
#verify_clean FormalRV.Audit.PlacementOnSpecBands.shiftQ_moves_a_qubit_band
#verify_clean FormalRV.Audit.PlacementOnSpecBands.the_two_spaces_are_treated_differently

end FormalRV.Audit.PlacementOnSpecBands
