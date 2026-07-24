/-
  FormalRV.Shor.Program.Arith — the modular-arithmetic gadgets, DEFINED parametrically in `Circ`.

  These are the definitions (the frozen spec), transcribed structurally from the repo's proven
  objects so the two agree by construction:

    cuccaro_MAJ / _UMA / _MAJ_inv                (CuccaroAdderDef, CuccaroSQIRStyle)
    cuccaro_maj_chain / _inv / _uma_chain_reverse
    cuccaro_n_bit_adder_full                     = maj chain ; reverse uma chain
    cuccaro_prepareConstRead bits q c            = for b: if c.testBit b then X(q+2b+2)
    cuccaro_addConstGate                         = prepare ; adder ; prepare
    sqir_prepareMaskedConstRead .. flag          = for b: if c.testBit b then CX(flag, q+2b+2)
    sqir_conditionalAddConstGate                 = maskedPrepare ; adder ; maskedPrepare
    sqir_conditionalSubConstGate bits q N flag   = conditionalAdd bits q (2^bits - N) flag
    sqir_style_compareConst_candidate            = prepare(2^bits-N) ; majChain ; CX(q+2bits,flag)
                                                   ; majChainInv ; prepare(2^bits-N)
    sqir_controlledCompareConst                  = maskedPrepare(2^bits-c) ; majChain
                                                   ; CX(q+2bits,flag) ; majChainInv ; maskedPrepare
    sqir_style_controlledModAddConst_gate        = if c = 0 then skip else
                                                   condAdd(c) ; compare(N) ; condSub(N)
                                                   ; ctrlCompare(c) ; CX(ctrl,flag)
    mult_control_idx bits j = 2+(2·bits+1)+j     modmult_target_idx i = 2+2·i+1
    modmult_step / _prefix / _const_gate         = shift-and-add over j
    modmult_swap_acc_mult                        = pairwise qubit swaps target↔multiplier
    modmult_inplace_candidate                    = const(a) ; swap ; const((N-ainv) mod N)
    qubit_swap a b                               = CX a b ; CX b a ; CX a b
    reverse_register_swap n oA oB                = for r: swap (oA+r) (oB+(n-1-r))
    encode_to_mult_adapter bits                  = reverse_register_swap bits 0 (bits+ctrlIdx bits 0)
    modmult_MCP_gate                             = encode ; shift bits (inplace) ; encode

  Meaning = the `Circ.applyNat` semantics; correctness about that semantics is the proof layer.
-/
import FormalRV.Shor.Program.CuccaroParam

namespace FormalRV.Shor.Program.Arith

open FormalRV.Shor.Program.GateLang FormalRV.Shor.Program.CuccaroParam
open GExpr Circ

/-! ## Inverse MAJ chain (`cuccaro_MAJ_inv`, `cuccaro_maj_chain_inv`) -/

/-- `MAJ⁻¹ a b c = CCX a b c ; CX c a ; CX c b`. -/
def gMAJinv (a b c : GExpr) : Circ := CCX a b c ⨾ CX c a ⨾ CX c b

/-- Inverse MAJ chain: `MAJ⁻¹` on the triple at `q + 2·(n-1-k)` (descending). -/
def gMajChainInv (n qs : GExpr) : Circ :=
  forRange "k" (lit 0) n
    (let s := add qs (mul (lit 2) (sub (sub n (lit 1)) (var "k")))
     gMAJinv s (add s (lit 1)) (add s (lit 2)))

/-! ## Constant reads (`cuccaro_prepareConstRead`, `sqir_prepareMaskedConstRead`) -/

/-- `for b in 0..<bits: if c.testBit b then X(q + 2b + 2)`. -/
def gPrepareConstRead (bits qs c : GExpr) : Circ :=
  forRange "b" (lit 0) bits
    (ite (GPred.testBit c (var "b"))
      (X (add (add qs (mul (lit 2) (var "b"))) (lit 2))) skip)

/-- `for b in 0..<bits: if c.testBit b then CX(flag, q + 2b + 2)` (control-masked read). -/
def gPrepareMaskedConstRead (bits qs c flagPos : GExpr) : Circ :=
  forRange "b" (lit 0) bits
    (ite (GPred.testBit c (var "b"))
      (CX flagPos (add (add qs (mul (lit 2) (var "b"))) (lit 2))) skip)

/-! ## Add-constant gadgets -/

/-- `addConst = prepare(c) ; adder ; prepare(c)` — `target ← (target + c) mod 2^bits`. -/
def gAddConst (bits qs c : GExpr) : Circ :=
  gPrepareConstRead bits qs c ⨾ gAdder bits qs ⨾ gPrepareConstRead bits qs c

/-- `condAddConst = maskedPrepare(c) ; adder ; maskedPrepare(c)` — adds `c` iff `flag`. -/
def gCondAddConst (bits qs c flagPos : GExpr) : Circ :=
  gPrepareMaskedConstRead bits qs c flagPos ⨾ gAdder bits qs
    ⨾ gPrepareMaskedConstRead bits qs c flagPos

/-- `condSubConst bits q N flag = condAddConst bits q (2^bits - N) flag` (two's complement). -/
def gCondSubConst (bits qs Nv flagPos : GExpr) : Circ :=
  gCondAddConst bits qs (sub (pow (lit 2) bits) Nv) flagPos

/-! ## Comparisons -/

/-- `compareConst`: sets `flag` from the carry of `target + (2^bits − N)`, then uncomputes. -/
def gCompareConst (bits qs Nv flagPos : GExpr) : Circ :=
  let c := sub (pow (lit 2) bits) Nv
  gPrepareConstRead bits qs c ⨾ gMajChain bits qs
    ⨾ CX (add qs (mul (lit 2) bits)) flagPos
    ⨾ gMajChainInv bits qs ⨾ gPrepareConstRead bits qs c

/-- `controlledCompareConst`: the control-masked variant of `compareConst`. -/
def gControlledCompareConst (bits qs c ctrlIdx flagPos : GExpr) : Circ :=
  let cc := sub (pow (lit 2) bits) c
  gPrepareMaskedConstRead bits qs cc ctrlIdx ⨾ gMajChain bits qs
    ⨾ CX (add qs (mul (lit 2) bits)) flagPos
    ⨾ gMajChainInv bits qs ⨾ gPrepareMaskedConstRead bits qs cc ctrlIdx

/-! ## Controlled modular add-constant (the mod-reduction core) -/

/-- `condAdd(c) ; compare(N) ; condSub(N) ; ctrlCompare(c) ; CX(ctrl,flag)`. -/
def gControlledModAddConstCandidate (bits qs Nv c ctrlIdx flagPos : GExpr) : Circ :=
  gCondAddConst bits qs c ctrlIdx
    ⨾ gCompareConst bits qs Nv flagPos
    ⨾ gCondSubConst bits qs Nv flagPos
    ⨾ gControlledCompareConst bits qs c ctrlIdx flagPos
    ⨾ CX ctrlIdx flagPos

/-- Total controlled mod-`N` add-constant: identity when `c = 0`. -/
def gControlledModAddConst (bits qs Nv c ctrlIdx flagPos : GExpr) : Circ :=
  ite (GPred.isZero c) skip (gControlledModAddConstCandidate bits qs Nv c ctrlIdx flagPos)

/-! ## Layout -/

/-- `mult_control_idx bits j = 2 + (2·bits + 1) + j` — multiplier bit `j`. -/
def multControlIdx (bits j : GExpr) : GExpr :=
  add (add (lit 2) (add (mul (lit 2) bits) (lit 1))) j

/-- `modmult_target_idx i = 2 + 2·i + 1` — accumulator bit `i`. -/
def multTargetIdx (i : GExpr) : GExpr := add (add (lit 2) (mul (lit 2) i)) (lit 1)

/-! ## Shift-and-add multiplier -/

/-- One shift-and-add step: conditionally add `(a·2^j) mod N`, controlled by multiplier bit `j`
    (`q_start = 2`, `flagPos = 1`, exactly as the repo's `modmult_step_gate`). -/
def gModMultStep (bits Nv a j : GExpr) : Circ :=
  gControlledModAddConst bits (lit 2) Nv (mod (mul a (pow (lit 2) j)) Nv)
    (multControlIdx bits j) (lit 1)

/-- `const_gate(a)`: all `bits` shift-and-add steps. The binder is `"w"` (multiplier-bit index),
    deliberately distinct from the phase-qubit binder `"j"` used by the Shor loop, so that an
    argument mentioning the outer `j` is not captured here. -/
def gModMultConst (bits Nv a : GExpr) : Circ :=
  forRange "w" (lit 0) bits (gModMultStep bits Nv a (var "w"))

/-! ## Swaps -/

/-- `qubit_swap a b = CX a b ; CX b a ; CX a b`. -/
def gQubitSwap (a b : GExpr) : Circ := CX a b ⨾ CX b a ⨾ CX a b

/-- Accumulator ↔ multiplier register swap. -/
def gSwapAccMult (bits : GExpr) : Circ :=
  forRange "s" (lit 0) bits (gQubitSwap (multTargetIdx (var "s")) (multControlIdx bits (var "s")))

/-- Reverse-pairing register swap: `(offA + r) ↔ (offB + (n-1-r))`. -/
def gReverseRegisterSwap (n offA offB : GExpr) : Circ :=
  forRange "r" (lit 0) n
    (gQubitSwap (add offA (var "r")) (add offB (sub (sub n (lit 1)) (var "r"))))

/-- Layout adapter between the external data register and the shifted multiplier register. -/
def gEncodeAdapter (bits : GExpr) : Circ :=
  gReverseRegisterSwap bits (lit 0) (add bits (multControlIdx bits (lit 0)))

/-! ## THE modular multiplier -/

/-- In-place `x ↦ (a·x) mod N`: `const(a) ; swap ; const((N-ainv) mod N)`. -/
def gModMultInPlace (bits Nv a ainv : GExpr) : Circ :=
  gModMultConst bits Nv a ⨾ gSwapAccMult bits ⨾ gModMultConst bits Nv (mod (sub Nv ainv) Nv)

/-- **THE modular multiplier (MCP layout)**: `encode ; shift bits (in-place) ; encode`.
    Parametric in `bits`, `N`, `a`, `ainv`. -/
def gModMultMCP (bits Nv a ainv : GExpr) : Circ :=
  gEncodeAdapter bits ⨾ Circ.shift bits (gModMultInPlace bits Nv a ainv) ⨾ gEncodeAdapter bits

end FormalRV.Shor.Program.Arith
