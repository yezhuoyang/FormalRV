import FormalRV.Descent.CtrlGadget

/-!
# Scratch wires for the controlled multiplications of `Shor.prog`

Removing the control of `ctrl j: modMulMCP(…)` needs, for each gadget of the call chain, a wire for
the copied control. `shSlots` names it for each gadget and `shAnc` names the outer one. The textbook
audit's `CtrlDescend` and the compiled example read them.
-/

set_option autoImplicit false

namespace FormalRV.Audit.Vanilla.CtrlDescend

open FormalRV.Shor.Program.GateLang
open FormalRV.Descent.CtrlGadget

/-! ## §1. The slot table.

**A slot is not `declared width + 1`.**  The `.prog`'s `[q: …]` bounds are conservative and do
not nest: `modMulInPlace[q: 4*bits + 3]` (`Shor.prog:124`) is placed at `@ shift(bits)` inside
`modMulMCP[q: 4*bits + 3]` (`:105, :107`), and `bits + (4*bits+3) > 4*bits+3`.  So each slot is
chosen against the band that gadget's own `assumes`/`ensures` actually names.

And the outer slot is `4*bits+5`, not `4*bits+3`.  At `4*bits+3` the inner copy address would be
`bits + (3*bits+3) = 4*bits+3` — the same wire — and the emitted instruction would be `CX q q`.
`Circ.applyNat`'s CX writes `f t := f t ⊕ f a`, so a self-CX clears its wire: the control would be
silently zeroed and the multiplier would simply never fire.  `CtrlGadget`'s guard `N3c` is that
trap, pinned. -/

private def bitsE : GExpr := .var "bits"

def shSlots : SlotTable
  | "modMulInPlace" =>
      ⟨.add (.mul (.lit 3) bitsE) (.lit 3), .add (.mul (.lit 3) bitsE) (.lit 4)⟩
  | _ =>
      ⟨.add (.mul (.lit 4) bitsE) (.lit 5), .add (.mul (.lit 4) bitsE) (.lit 6)⟩

/-- The outer scratch wire.  One wire, not a supply indexed by control-nesting depth: nested
control is refused outright (`CtrlGadget` §7), so there is only ever one layer to serve.  `Shor`
never nested a control in the first place — no `.prog` in the tree does. -/
def shAnc : GExpr := .add (.add (.var "m") (.mul (.lit 4) bitsE)) (.lit 7)

end FormalRV.Audit.Vanilla.CtrlDescend
