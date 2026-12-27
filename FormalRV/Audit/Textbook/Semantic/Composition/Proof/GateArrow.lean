import FormalRV.Audit.Textbook.Semantic.Composition.Proof.ModMulRows

/-!
# The `Gate` arrow and the `modMulMCP` row

`modMulMCP`'s `@ shift(bits)` offset is solved by the `Gate` arrow of
`CircBaseComGateFragment`: the tower from `qubitSwap` and `swapAccMult` through the loops, the
Cuccaro chain, the prepare folds, `adder` and `cAddModN`'s statements up to `modMulInPlace`, the
capstone that `modMulMCP`'s parse is `modmult_MCP_gate`, the channel `modMulMCP_channel`, and the
last basis row `modMulMCP_correct`.
-/

open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisAncillaFreshness

namespace FormalRV.QParamSpec.CorpusShor

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail

open FormalRV.QParamSpec.QParamSpec.Meaning FormalRV.Framework.BaseCom Matrix FormalRV.Arithmetic

/-! ## §N.34 The `Gate` arrow — `modMulMCP`'s offset, solved by what already exists

**The offset problem is already solved in the tree, twice over.**
`straightLine_c_eval_pureOf` (`CircTwoRailBridge.lean:88`) takes an `off` directly and concludes
`c_eval C (pureOf f) = pureOf (Gate.applyNat (gateShift off g) f)`.  And `Circ.toGate?` handles
`.embed o b` by applying `gateShift (o.eval)` at its own arm (`GateLang.lean:1530`).  So `modMulMCP`
does not need a `toBaseCom` transport at all — it needs the `Gate` arrow, which is offset-free, and
lets the existing bridge supply the shift.

I built a Com-level `comShift` for this first and deleted it (`dd2ba610`).  It was a second rail:
the tree already carries `gateShift` (`QParam/GateLang.lean:567`) and `Gate.shift`
(`Arithmetic/ModMult/ModMultDef.lean:84`), which are character-identical to each other — a
pre-existing duplicate — and `comShift` would have made a third.  **Search for the existing arrow
before building a transport.**

These two lemmas are the loop shape on the `Gate` arrow, twins of §10's `toBaseCom_unrollAsc`.
`Circ.toGate?`'s arms are structurally parallel to `Circ.toBaseCom`'s, so every pin on the corpus's
lowering tower has a short `toGate?` twin — no `dim`, no `Com`, no `off`.

`straightLine` and `slFwd` both exclude `.embed` (`| _ => false`), which is why the top-level
`modMulMCP` body cannot be handed to `straightLine_c_eval_pureOf` whole.  Decompose the three
statements with §13's `c_eval_useq_basis` and give the middle one to `embed_c_eval_pureOf`, which is
written for exactly that shape: a straight-line body under one `embed`. -/

section GateArrow
open FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment

/-- the ascending loop, through the `Gate` arrow — the twin of §10's `toBaseCom_unrollAsc`. -/
theorem toGate?_unrollAsc (env : VarEnv) (aenv : ArrEnv)
    (g : Nat → Circ) (gt : Nat → Gate)
    (hg : ∀ k, (g k).toGate? env aenv = some (gt k)) : ∀ n,
    (FormalRV.QParam.unrollAsc g n).toGate? env aenv
      = some ((List.range n).foldl (fun acc k => Gate.seq acc (gt k)) Gate.I) := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [FormalRV.QParam.unrollAsc_succ, List.range_succ, List.foldl_append,
          List.foldl_cons, List.foldl_nil]
      show (match (FormalRV.QParam.unrollAsc g m).toGate? env aenv, (g m).toGate? env aenv with
            | some x, some y => some (Gate.seq x y)
            | _, _ => none) = _
      rw [ih, hg m]

/-- the ascending loop stays inside the straight-line fragment. -/
theorem straightLine_unrollAsc (g : Nat → Circ) (hg : ∀ k, straightLine (g k) = true) : ∀ n,
    straightLine (FormalRV.QParam.unrollAsc g n) = true := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [FormalRV.QParam.unrollAsc_succ]
      show (straightLine _ && straightLine _) = true
      rw [ih, hg m]; rfl

/-! ### the `Gate`-arrow tower, first rung: `qubitSwap` and `swapAccMult`

**The leaf pins are `rfl`.**  `Circ.toGate?` and `straightLine` on an elaborated leaf reduce
outright — no `show`, no `simp`.  A gadget pin is then its `toBaseCom` twin with `dim`, `venv` and
`off` deleted, which is why this arrow is the cheap one to climb.

The cell is elaborated under `("s", 0+s) :: env` but `toGate?` is called with the outer `env`, so
the two envs must be separate parameters (`env1`, `env2`).  They may differ freely: the elaborated
circuit carries `GExpr.lit` wires, so `toGate?`'s env never reads anything.
`0+s` again — `simpa using` normalises the cell pin onto `saA s` / `saB bits s`, exactly as
`swapAccMult_lower_G` does on the `toBaseCom` side. -/

theorem qubitSwap_toGate (A B F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
      (Circ.call "qubitSwap" [GExpr.lit A, GExpr.lit B] MapExpr.idM)).toGate? env2 []
      = some (qubit_swap A B) := rfl

theorem qubitSwap_straightLine (A B F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
      (Circ.call "qubitSwap" [GExpr.lit A, GExpr.lit B] MapExpr.idM)) = true := rfl

theorem swapAccMult_toGate (bits F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+10) env1
      (Circ.call "swapAccMult" [GExpr.lit bits] MapExpr.idM)).toGate? env2 []
      = some ((List.range bits).foldl
          (fun acc s => Gate.seq acc (qubit_swap (saA s) (saB bits s))) Gate.I) := by
  show (FormalRV.QParam.unrollAsc
          (fun s => FormalRV.QParam.elabAt shGadgets [] (F+8) (("s", 0+s) :: env1)
            (Circ.call "qubitSwap"
              [GExpr.lit (2 + 2*(0+s) + 1), GExpr.lit (2 + (2*bits+1) + (0+s))]
              MapExpr.idM)) bits).toGate? env2 [] = _
  exact toGate?_unrollAsc env2 [] _ (fun s => qubit_swap (saA s) (saB bits s))
    (fun s => by
      simpa using! qubitSwap_toGate (2 + 2*(0+s) + 1) (2 + (2*bits+1) + (0+s)) F _ env2) bits

theorem swapAccMult_straightLine (bits F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+10) env
      (Circ.call "swapAccMult" [GExpr.lit bits] MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.unrollAsc
          (fun s => FormalRV.QParam.elabAt shGadgets [] (F+8) (("s", 0+s) :: env)
            (Circ.call "qubitSwap"
              [GExpr.lit (2 + 2*(0+s) + 1), GExpr.lit (2 + (2*bits+1) + (0+s))]
              MapExpr.idM)) bits) = true
  exact straightLine_unrollAsc _ (fun s => qubitSwap_straightLine _ _ F _) bits
/-- the swap fold is the previous design's `modmult_swap_acc_mult_aux` — the Gate-arrow twin of
    §N.33's `swapFold_eq_gateCom`, same induction. -/
theorem swapGateFold (bits : Nat) : ∀ k,
    (List.range k).foldl
        (fun acc s => Gate.seq acc (qubit_swap (saA s) (saB bits s))) Gate.I
      = modmult_swap_acc_mult_aux bits k := by
  intro k
  induction k with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      rfl

/-- `swapAccMult`'s parse, on the `Gate` arrow, is `modmult_swap_acc_mult`. -/
theorem swapAccMult_toGate_gate (bits F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+10) env1
      (Circ.call "swapAccMult" [GExpr.lit bits] MapExpr.idM)).toGate? env2 []
      = some (modmult_swap_acc_mult bits) := by
  rw [swapAccMult_toGate, swapGateFold]
  rfl

/-! ### the `Gate`-arrow tower, rungs 2–3: the head/down loops and the whole Cuccaro chain

`toGate?_unrollHead` / `toGate?_downFrom` and their `straightLine` twins complete the three loop
shapes on this arrow (§N.34 did `unrollAsc`).  With them, `majChain`, `umaChainRev` and their cells
are one `show` + one `rw` each — the same proof as the `toBaseCom` twin with `dim`, `venv` and `off`
deleted, and reusing the very same `cuccaro_*_eq_{head,down}Gate` bridges.

`straightLine_unrollHead` must be `induction n generalizing g` — `unrollHead_succ` peels the front
with a shifted body (`fun k => g (k+1)`), so a fixed `g` cannot carry the induction. `downFrom`
instead generalises the seed, which is why `straightLine_downFrom` takes `seedC` after `n`.
The cell fuels are `F+2+4`, not `F+4`: `majChain`'s own call costs 2 before the cells start. -/

theorem toGate?_unrollHead (env : VarEnv) (aenv : ArrEnv) :
    ∀ (n : Nat) (g : Nat → Circ) (gt : Nat → Gate),
      (∀ k, (g k).toGate? env aenv = some (gt k)) →
      (FormalRV.QParam.unrollHead g n).toGate? env aenv = some (headGate gt n) := by
  intro n
  induction n with
  | zero => intro g gt _; rfl
  | succ m ih =>
      intro g gt hg
      rw [FormalRV.QParam.unrollHead_succ]
      show (match (g 0).toGate? env aenv,
                  (FormalRV.QParam.unrollHead (fun k => g (k+1)) m).toGate? env aenv with
            | some x, some y => some (Gate.seq x y)
            | _, _ => none) = _
      rw [hg 0, ih (fun k => g (k+1)) (fun k => gt (k+1)) (fun k => hg (k+1))]
      rfl

theorem toGate?_downFrom (env : VarEnv) (aenv : ArrEnv)
    (g : Nat → Circ) (gt : Nat → Gate)
    (hg : ∀ k, (g k).toGate? env aenv = some (gt k)) :
    ∀ (n : Nat) (seedC : Circ) (seedG : Gate),
      seedC.toGate? env aenv = some seedG →
      (FormalRV.QParam.downFrom g seedC n).toGate? env aenv
        = some (downGate gt seedG n) := by
  intro n
  induction n with
  | zero => intro seedC seedG hs; exact hs
  | succ m ih =>
      intro seedC seedG hs
      rw [FormalRV.QParam.downFrom_succ]
      refine ih (seedC ⨾ g m) (Gate.seq seedG (gt m)) ?_
      show (match seedC.toGate? env aenv, (g m).toGate? env aenv with
            | some x, some y => some (Gate.seq x y)
            | _, _ => none) = _
      rw [hs, hg m]

theorem straightLine_unrollHead (g : Nat → Circ) (hg : ∀ k, straightLine (g k) = true) :
    ∀ n, straightLine (FormalRV.QParam.unrollHead g n) = true := by
  intro n
  induction n generalizing g with
  | zero => rfl
  | succ m ih =>
      rw [FormalRV.QParam.unrollHead_succ]
      show (straightLine _ && straightLine _) = true
      rw [hg 0, ih (fun k => g (k+1)) (fun k => hg (k+1))]; rfl

theorem straightLine_downFrom (g : Nat → Circ) (hg : ∀ k, straightLine (g k) = true) :
    ∀ (n : Nat) (seedC : Circ), straightLine seedC = true →
      straightLine (FormalRV.QParam.downFrom g seedC n) = true := by
  intro n
  induction n with
  | zero => intro seedC hs; exact hs
  | succ m ih =>
      intro seedC hs
      rw [FormalRV.QParam.downFrom_succ]
      refine ih (seedC ⨾ g m) ?_
      show (straightLine _ && straightLine _) = true
      rw [hs, hg m]; rfl

theorem majCell_toGate (a F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) env1
        (Circ.call "MAJ" (litTriple a) MapExpr.idM)).toGate? env2 []
      = some (cuccaro_MAJ a (a+1) (a+2)) := rfl

theorem umaCell_toGate (a F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) env1
        (Circ.call "UMA" (litTriple a) MapExpr.idM)).toGate? env2 []
      = some (cuccaro_UMA a (a+1) (a+2)) := rfl

theorem majCell_straightLine (a F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+4) env1
      (Circ.call "MAJ" (litTriple a) MapExpr.idM)) = true := rfl

theorem umaCell_straightLine (a F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+4) env1
      (Circ.call "UMA" (litTriple a) MapExpr.idM)) = true := rfl

theorem majChain_toGate (N B F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
        (Circ.call "majChain" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toGate? env2 []
      = some (cuccaro_maj_chain N B) := by
  show (FormalRV.QParam.unrollHead
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+2+4) (("k", 0+k) :: env1)
            (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N).toGate? env2 [] = _
  rw [toGate?_unrollHead env2 [] N _
        (fun k => cuccaro_MAJ (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => by simpa using! majCell_toGate (B + 2*(0+k)) (F+2) _ env2),
      cuccaro_maj_chain_eq_headGate N B]

theorem umaChainRev_toGate (N B F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
        (Circ.call "umaChainRev" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toGate? env2 []
      = some (cuccaro_uma_chain_reverse N B) := by
  show (FormalRV.QParam.downFrom
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+2+4) (("k", k) :: env1)
            (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) Circ.skip N).toGate? env2 [] = _
  rw [toGate?_downFrom env2 [] _
        (fun k => cuccaro_UMA (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => umaCell_toGate (B + 2*k) (F+2) _ env2) N Circ.skip Gate.I rfl,
      cuccaro_uma_chain_reverse_eq_downGate N B]

theorem majChain_straightLine (N B F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
      (Circ.call "majChain" [GExpr.lit N, GExpr.lit B] MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.unrollHead
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+2+4) (("k", 0+k) :: env)
            (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N) = true
  exact straightLine_unrollHead _ (fun k => majCell_straightLine _ (F+2) _) N

theorem umaChainRev_straightLine (N B F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
      (Circ.call "umaChainRev" [GExpr.lit N, GExpr.lit B] MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.downFrom
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+2+4) (("k", k) :: env)
            (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) Circ.skip N) = true
  exact straightLine_downFrom _ (fun k => umaCell_straightLine _ (F+2) _) N Circ.skip rfl

/-! ### the `Gate`-arrow tower, rungs 4–5: the prep folds and `majChainInv`

`pcGate` / `pmGate` are the Gate-arrow cells, and their folds are `cuccaro_prepareConstRead` and
`sqir_prepareMaskedConstRead` on the nose — the same `List.range_succ` + `List.foldl_append`
induction as §N.26's `caPM_eq_gateCom`, with `rfl` for the step.

The prep bodies are the first cells whose cell depends on `("b", k)`: `pcBodyL` / `pmBodyL` are
`Circ.ite (GPred.testBit …)`, so the pin needs `FormalRV.QParam.elab_ite` and a `by_cases` on
`Nat.testBit C k`, exactly as `pcCell_lower_G` does.  After elaboration the result is env-free
(a literal `X`/`CX` or `skip`), which is why `toGate?`'s own env can still be arbitrary.
`cuccaro_prepareConstRead` uses `cond`, not `if` — rewrite with the Bool equation
(`hb : Nat.testBit C k = false`), not with the `¬` form `by_cases` hands you. -/

def pcGate (B C k : Nat) : Gate := cond (Nat.testBit C k) (Gate.X (B + 2*k + 2)) Gate.I
def pmGate (B C FL k : Nat) : Gate := cond (Nat.testBit C k) (Gate.CX FL (B + 2*k + 2)) Gate.I

theorem pcCell_toGate (B C k F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env1)
        (pcBodyL B C)).toGate? env2 [] = some (pcGate B C k) := by
  rw [Nat.zero_add]
  unfold pcGate
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = true := hbit
    rw [FormalRV.QParam.elab_ite, hp, hbit]; rfl
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = false := by
      simpa using! hbit
    have hb : Nat.testBit C k = false := by simpa using! hbit
    rw [FormalRV.QParam.elab_ite, hp, hb]; rfl

theorem pmCell_toGate (B C FL k F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env1)
        (pmBodyL B C FL)).toGate? env2 [] = some (pmGate B C FL k) := by
  rw [Nat.zero_add]
  unfold pmGate
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = true := hbit
    rw [FormalRV.QParam.elab_ite, hp, hbit]; rfl
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = false := by
      simpa using! hbit
    have hb : Nat.testBit C k = false := by simpa using! hbit
    rw [FormalRV.QParam.elab_ite, hp, hb]; rfl

theorem pcCell_straightLine (B C k F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env1)
      (pcBodyL B C)) = true := by
  rw [Nat.zero_add]
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = true := hbit
    rw [FormalRV.QParam.elab_ite, hp]; rfl
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = false := by
      simpa using! hbit
    rw [FormalRV.QParam.elab_ite, hp]; rfl

theorem pmCell_straightLine (B C FL k F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env1)
      (pmBodyL B C FL)) = true := by
  rw [Nat.zero_add]
  by_cases hbit : Nat.testBit C k
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = true := hbit
    rw [FormalRV.QParam.elab_ite, hp]; rfl
  · have hp : (GPred.testBit (GExpr.lit C) (GExpr.var "b")).eval (("b", k) :: env1) [] = false := by
      simpa using! hbit
    rw [FormalRV.QParam.elab_ite, hp]; rfl

theorem pcGateFold (B C : Nat) : ∀ bits,
    (List.range bits).foldl (fun acc k => Gate.seq acc (pcGate B C k)) Gate.I
      = cuccaro_prepareConstRead bits B C := by
  intro bits
  induction bits with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl

theorem pmGateFold (B C FL : Nat) : ∀ bits,
    (List.range bits).foldl (fun acc k => Gate.seq acc (pmGate B C FL k)) Gate.I
      = sqir_prepareMaskedConstRead bits B C FL := by
  intro bits
  induction bits with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl

theorem prepConst_toGate (bits B C F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
        (Circ.call "prepConst" [GExpr.lit bits, GExpr.lit B, GExpr.lit C]
          MapExpr.idM)).toGate? env2 []
      = some (cuccaro_prepareConstRead bits B C) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env1)
            (pcBodyL B C)) bits).toGate? env2 [] = _
  rw [toGate?_unrollAsc env2 [] _ (fun k => pcGate B C k)
        (fun k => pcCell_toGate B C k F env1 env2) bits, pcGateFold]

theorem prepMasked_toGate (bits B C FL F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
        (Circ.call "prepMasked" [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
          MapExpr.idM)).toGate? env2 []
      = some (sqir_prepareMaskedConstRead bits B C FL) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env1)
            (pmBodyL B C FL)) bits).toGate? env2 [] = _
  rw [toGate?_unrollAsc env2 [] _ (fun k => pmGate B C FL k)
        (fun k => pmCell_toGate B C FL k F env1 env2) bits, pmGateFold]

theorem prepConst_straightLine (bits B C F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
      (Circ.call "prepConst" [GExpr.lit bits, GExpr.lit B, GExpr.lit C] MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env)
            (pcBodyL B C)) bits) = true
  exact straightLine_unrollAsc _ (fun k => pcCell_straightLine B C k F env) bits

theorem prepMasked_straightLine (bits B C FL F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
      (Circ.call "prepMasked" [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
        MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+6) (("b", 0+k) :: env)
            (pmBodyL B C FL)) bits) = true
  exact straightLine_unrollAsc _ (fun k => pmCell_straightLine B C FL k F env) bits

theorem majinvCell_toGate (a F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) env1
        (Circ.call "MAJinv" (litTriple a) MapExpr.idM)).toGate? env2 []
      = some (cuccaro_MAJ_inv a (a+1) (a+2)) := rfl

theorem majinvCell_straightLine (a F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+4) env1
      (Circ.call "MAJinv" (litTriple a) MapExpr.idM)) = true := rfl

theorem majChainInv_toGate (N B F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
        (Circ.call "majChainInv" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toGate? env2 []
      = some (cuccaro_maj_chain_inv N B) := by
  show (FormalRV.QParam.downFrom
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+2+4) (("k", k) :: env1)
            (Circ.call "MAJinv" (litTriple (B + 2*k)) MapExpr.idM)) Circ.skip N).toGate? env2 [] = _
  rw [toGate?_downFrom env2 [] _
        (fun k => cuccaro_MAJ_inv (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => majinvCell_toGate (B + 2*k) (F+2) _ env2) N Circ.skip Gate.I rfl,
      cuccaro_maj_chain_inv_eq_downGate N B]

theorem majChainInv_straightLine (N B F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
      (Circ.call "majChainInv" [GExpr.lit N, GExpr.lit B] MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.downFrom
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+2+4) (("k", k) :: env)
            (Circ.call "MAJinv" (litTriple (B + 2*k)) MapExpr.idM)) Circ.skip N) = true
  exact straightLine_downFrom _ (fun k => majinvCell_straightLine _ (F+2) _) N Circ.skip rfl

/-! ### the `Gate`-arrow tower, rungs 6–7: `adder` and `cAddModN`'s four statements

`toGate?_seq` / `straightLine_seq` are the twins of §13's `toBaseCom_seq`, and with them a
five-statement gadget is one `show` naming the `Circ.seq` spine plus one nested `exact`.

A leaf pin needs a literal successor in its fuel.  `cxLit_toGate` at a bare `F` is not `rfl`:
`elabAt` matches on the fuel first, so a symbolic `F` is stuck.  State it at `F+1`.
`adder`'s cells are at `F+4` from an outer `F+8`, but a standalone `majChain` call at `F+8` has
its cells at `F+6`.  Hence the unroll-level lemmas alongside the gadget-level ones. -/

theorem toGate?_seq (env : VarEnv) (aenv : ArrEnv) (a b : Circ) (x y : Gate)
    (ha : a.toGate? env aenv = some x) (hb : b.toGate? env aenv = some y) :
    (Circ.seq a b).toGate? env aenv = some (Gate.seq x y) := by
  show (match a.toGate? env aenv, b.toGate? env aenv with
        | some x, some y => some (Gate.seq x y)
        | _, _ => none) = _
  rw [ha, hb]

theorem straightLine_seq (a b : Circ) (ha : straightLine a = true) (hb : straightLine b = true) :
    straightLine (Circ.seq a b) = true := by
  show (straightLine a && straightLine b) = true
  rw [ha, hb]; rfl

theorem majChain_unroll_toGate (N B F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.unrollHead
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", 0+k) :: env1)
          (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N).toGate? env2 []
      = some (cuccaro_maj_chain N B) := by
  rw [toGate?_unrollHead env2 [] N _
        (fun k => cuccaro_MAJ (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => by simpa using! majCell_toGate (B + 2*(0+k)) F _ env2),
      cuccaro_maj_chain_eq_headGate N B]

theorem umaChainRev_unroll_toGate (N B F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.unrollDown
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", k) :: env1)
          (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) N).toGate? env2 []
      = some (cuccaro_uma_chain_reverse N B) := by
  show (FormalRV.QParam.downFrom _ Circ.skip N).toGate? env2 [] = _
  rw [toGate?_downFrom env2 [] _
        (fun k => cuccaro_UMA (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => umaCell_toGate (B + 2*k) F _ env2) N Circ.skip Gate.I rfl,
      cuccaro_uma_chain_reverse_eq_downGate N B]

theorem majChain_unroll_straightLine (N B F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.unrollHead
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", 0+k) :: env)
          (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N) = true :=
  straightLine_unrollHead _ (fun k => majCell_straightLine _ F _) N

theorem umaChainRev_unroll_straightLine (N B F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.unrollDown
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", k) :: env)
          (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) N) = true :=
  straightLine_downFrom _ (fun k => umaCell_straightLine _ F _) N Circ.skip rfl

theorem adder_toGate (N B F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
        (Circ.call "adder" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toGate? env2 []
      = some (cuccaro_n_bit_adder_full N B) := by
  show (match (FormalRV.QParam.unrollHead
                 (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", 0+k) :: env1)
                   (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N).toGate? env2 [],
              (FormalRV.QParam.unrollDown
                 (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", k) :: env1)
                   (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) N).toGate? env2 [] with
         | some x, some y => some (Gate.seq x y)
         | _, _ => none) = _
  rw [majChain_unroll_toGate N B F env1 env2, umaChainRev_unroll_toGate N B F env1 env2]
  rfl

theorem adder_straightLine (N B F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
      (Circ.call "adder" [GExpr.lit N, GExpr.lit B] MapExpr.idM)) = true := by
  show (straightLine (FormalRV.QParam.unrollHead
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", 0+k) :: env)
            (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N)
        && straightLine (FormalRV.QParam.unrollDown
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", k) :: env)
            (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) N)) = true
  rw [majChain_unroll_straightLine N B F env, umaChainRev_unroll_straightLine N B F env]; rfl

theorem condAdd_toGate (bits B C FL F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+11) env1
        (Circ.call "condAdd" [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
          MapExpr.idM)).toGate? env2 []
      = some (sqir_conditionalAddConstGate bits B C FL) := by
  show (match (FormalRV.QParam.elabAt shGadgets [] (F+9) env1
                (Circ.call "prepMasked"
                  [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
                  MapExpr.idM)).toGate? env2 [],
              (Circ.seq
                (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
                  (Circ.call "adder" [GExpr.lit bits, GExpr.lit B] MapExpr.idM))
                (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
                  (Circ.call "prepMasked"
                    [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
                    MapExpr.idM))).toGate? env2 [] with
         | some x, some y => some (Gate.seq x y)
         | _, _ => none) = _
  rw [prepMasked_toGate bits B C FL (F+1) env1 env2]
  show (match (some _ : Option Gate),
              (match (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
                        (Circ.call "adder" [GExpr.lit bits, GExpr.lit B]
                          MapExpr.idM)).toGate? env2 [],
                    (FormalRV.QParam.elabAt shGadgets [] (F+8) env1
                        (Circ.call "prepMasked"
                          [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
                          MapExpr.idM)).toGate? env2 [] with
               | some x, some y => some (Gate.seq x y)
               | _, _ => none) with
         | some x, some y => some (Gate.seq x y)
         | _, _ => none) = _
  rw [adder_toGate bits B F env1 env2, prepMasked_toGate bits B C FL F env1 env2]
  rfl

theorem condAdd_straightLine (bits B C FL F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+11) env
      (Circ.call "condAdd" [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
        MapExpr.idM)) = true := by
  show (straightLine (FormalRV.QParam.elabAt shGadgets [] (F+9) env
          (Circ.call "prepMasked"
            [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL] MapExpr.idM))
        && (straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
              (Circ.call "adder" [GExpr.lit bits, GExpr.lit B] MapExpr.idM))
            && straightLine (FormalRV.QParam.elabAt shGadgets [] (F+8) env
              (Circ.call "prepMasked"
                [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit FL]
                MapExpr.idM)))) = true
  rw [prepMasked_straightLine bits B C FL (F+1) env, adder_straightLine bits B F env,
      prepMasked_straightLine bits B C FL F env]; rfl

theorem cxLit_toGate (a b F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+1) env1
      (Circ.CX (GExpr.lit a) (GExpr.lit b))).toGate? env2 [] = some (Gate.CX a b) := rfl

theorem cxLit_straightLine (a b F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+1) env1
      (Circ.CX (GExpr.lit a) (GExpr.lit b))) = true := rfl

theorem compareConst_toGate (bits B N FL F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+13) env1
        (Circ.call "compareConst" [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
          MapExpr.idM)).toGate? env2 []
      = some (sqir_style_compareConst_candidate bits B N FL) := by
  show (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _)))).toGate? env2 [] = _
  exact toGate?_seq env2 [] _ _ _ _ (prepConst_toGate bits B (2^bits - N) (F+3) env1 env2)
    (toGate?_seq env2 [] _ _ _ _ (majChain_toGate bits B (F+2) env1 env2)
      (toGate?_seq env2 [] _ _ _ _ (cxLit_toGate (B + 2*bits) FL (F+8) env1 env2)
        (toGate?_seq env2 [] _ _ _ _ (majChainInv_toGate bits B F env1 env2)
          (prepConst_toGate bits B (2^bits - N) F env1 env2))))

theorem compareConst_straightLine (bits B N FL F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+13) env
      (Circ.call "compareConst" [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
        MapExpr.idM)) = true := by
  show straightLine (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _)))) = true
  exact straightLine_seq _ _ (prepConst_straightLine bits B (2^bits - N) (F+3) env)
    (straightLine_seq _ _ (majChain_straightLine bits B (F+2) env)
      (straightLine_seq _ _ (cxLit_straightLine (B + 2*bits) FL (F+8) env)
        (straightLine_seq _ _ (majChainInv_straightLine bits B F env)
          (prepConst_straightLine bits B (2^bits - N) F env))))

theorem ctrlCompare_toGate (bits B C CT FL F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+13) env1
        (Circ.call "ctrlCompare"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
          MapExpr.idM)).toGate? env2 []
      = some (sqir_controlledCompareConst bits B C CT FL) := by
  show (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _)))).toGate? env2 [] = _
  exact toGate?_seq env2 [] _ _ _ _ (prepMasked_toGate bits B (2^bits - C) CT (F+3) env1 env2)
    (toGate?_seq env2 [] _ _ _ _ (majChain_toGate bits B (F+2) env1 env2)
      (toGate?_seq env2 [] _ _ _ _ (cxLit_toGate (B + 2*bits) FL (F+8) env1 env2)
        (toGate?_seq env2 [] _ _ _ _ (majChainInv_toGate bits B F env1 env2)
          (prepMasked_toGate bits B (2^bits - C) CT F env1 env2))))

theorem ctrlCompare_straightLine (bits B C CT FL F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+13) env
      (Circ.call "ctrlCompare"
        [GExpr.lit bits, GExpr.lit B, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
        MapExpr.idM)) = true := by
  show straightLine (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _)))) = true
  exact straightLine_seq _ _ (prepMasked_straightLine bits B (2^bits - C) CT (F+3) env)
    (straightLine_seq _ _ (majChain_straightLine bits B (F+2) env)
      (straightLine_seq _ _ (cxLit_straightLine (B + 2*bits) FL (F+8) env)
        (straightLine_seq _ _ (majChainInv_straightLine bits B F env)
          (prepMasked_straightLine bits B (2^bits - C) CT F env))))

/-! ### the `Gate`-arrow tower, top: `cAddModN` → `modMulConst` → `modMulInPlace`

The tower is complete: `modMulInPlace`'s parse, on the `Gate` arrow, is
`modmult_inplace_candidate` — and it is straight-line, which is the pair
`embed_c_eval_pureOf` asks for.  `modMulMCP`'s embedded statement is now reachable.

`mcCell_toGate` is where the two envs earn their keep: the cell is elaborated under
`("w", 0+k) :: env1` and its `toGate?` runs at `env2`.  Everything below it inherits the split. -/

theorem condSub_toGate (bits B N FL F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+12) env1
        (Circ.call "condSub" [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
          MapExpr.idM)).toGate? env2 []
      = some (sqir_conditionalSubConstGate bits B N FL) :=
  condAdd_toGate bits B (2^bits - N) FL F env1 env2

theorem condSub_straightLine (bits B N FL F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+12) env
      (Circ.call "condSub" [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit FL]
        MapExpr.idM)) = true :=
  condAdd_straightLine bits B (2^bits - N) FL F env

set_option maxHeartbeats 1000000 in
theorem cAddModN_toGate (bits B N C CT FL F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+19) env1
        (Circ.call "cAddModN"
          [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
          MapExpr.idM)).toGate? env2 []
      = some (sqir_style_controlledModAddConst_gate bits B N C CT FL) := by
  show (FormalRV.QParam.elabAt shGadgets [] (F+18) env1
          (Circ.ite (GPred.isZero (GExpr.lit C)) Circ.skip _)).toGate? env2 [] = _
  rw [FormalRV.QParam.elab_ite]
  unfold sqir_style_controlledModAddConst_gate
  by_cases hC : C = 0
  · rw [ite_eq_left (show (GPred.isZero (GExpr.lit C)).eval env1 [] = true by
          simp [GPred.eval, nexpr_eval, hC]), ite_eq_left hC]
    rfl
  · rw [ite_eq_right (show ¬ ((GPred.isZero (GExpr.lit C)).eval env1 [] = true) by
          simp [GPred.eval, nexpr_eval, hC]), ite_eq_right hC]
    show (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _)))).toGate? env2 [] = _
    exact toGate?_seq env2 [] _ _ _ _ (condAdd_toGate bits B C CT (F+5) env1 env2)
      (toGate?_seq env2 [] _ _ _ _ (compareConst_toGate bits B N FL (F+2) env1 env2)
        (toGate?_seq env2 [] _ _ _ _ (condSub_toGate bits B N FL (F+2) env1 env2)
          (toGate?_seq env2 [] _ _ _ _ (ctrlCompare_toGate bits B C CT FL F env1 env2)
            (cxLit_toGate CT FL (F+12) env1 env2))))

set_option maxHeartbeats 1000000 in
theorem cAddModN_straightLine (bits B N C CT FL F : Nat) (env : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+19) env
      (Circ.call "cAddModN"
        [GExpr.lit bits, GExpr.lit B, GExpr.lit N, GExpr.lit C, GExpr.lit CT, GExpr.lit FL]
        MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.elabAt shGadgets [] (F+18) env
          (Circ.ite (GPred.isZero (GExpr.lit C)) Circ.skip _)) = true
  rw [FormalRV.QParam.elab_ite]
  by_cases hC : C = 0
  · rw [ite_eq_left (show (GPred.isZero (GExpr.lit C)).eval env [] = true by
          simp [GPred.eval, nexpr_eval, hC])]
    rfl
  · rw [ite_eq_right (show ¬ ((GPred.isZero (GExpr.lit C)).eval env [] = true) by
          simp [GPred.eval, nexpr_eval, hC])]
    show straightLine (Circ.seq _ (Circ.seq _ (Circ.seq _ (Circ.seq _ _)))) = true
    exact straightLine_seq _ _ (condAdd_straightLine bits B C CT (F+5) env)
      (straightLine_seq _ _ (compareConst_straightLine bits B N FL (F+2) env)
        (straightLine_seq _ _ (condSub_straightLine bits B N FL (F+2) env)
          (straightLine_seq _ _ (ctrlCompare_straightLine bits B C CT FL F env)
            (cxLit_straightLine CT FL (F+12) env))))

theorem prefixGateFold (bits N a : Nat) : ∀ n,
    (List.range n).foldl (fun acc k => Gate.seq acc (modmult_step_gate bits N a k)) Gate.I
      = modmult_prefix_gate bits N a n := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl

theorem mcCell_toGate (bits N a k F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+19) (("w", 0+k) :: env1)
      (Circ.call "cAddModN"
        [GExpr.lit bits, GExpr.lit 2, GExpr.lit N,
         ((GExpr.lit a).mul ((GExpr.lit 2).pow (GExpr.var "w"))).mod (GExpr.lit N),
         ((GExpr.lit 2).add (((GExpr.lit 2).mul (GExpr.lit bits)).add
            (GExpr.lit 1))).add (GExpr.var "w"),
         GExpr.lit 1]
        (MapExpr.gen (GExpr.var "#i")))).toGate? env2 []
      = some (modmult_step_gate bits N a k) := by
  have h : modmult_step_gate bits N a k
      = sqir_style_controlledModAddConst_gate bits 2 N
          ((a * 2^(0+k)) % N) (2 + (2*bits+1) + (0+k)) 1 := by
    rw [Nat.zero_add]; rfl
  rw [h]
  exact cAddModN_toGate bits 2 N ((a * 2^(0+k)) % N)
    (2 + (2*bits+1) + (0+k)) 1 F (("w", 0+k) :: env1) env2

theorem mcCell_straightLine (bits N a k F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+19) (("w", 0+k) :: env1)
      (Circ.call "cAddModN"
        [GExpr.lit bits, GExpr.lit 2, GExpr.lit N,
         ((GExpr.lit a).mul ((GExpr.lit 2).pow (GExpr.var "w"))).mod (GExpr.lit N),
         ((GExpr.lit 2).add (((GExpr.lit 2).mul (GExpr.lit bits)).add
            (GExpr.lit 1))).add (GExpr.var "w"),
         GExpr.lit 1]
        (MapExpr.gen (GExpr.var "#i")))) = true :=
  cAddModN_straightLine bits 2 N ((a * 2^(0+k)) % N)
    (2 + (2*bits+1) + (0+k)) 1 F (("w", 0+k) :: env1)

theorem modMulConst_toGate (bits N a F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+21) env1
        (Circ.call "modMulConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit a]
          MapExpr.idM)).toGate? env2 []
      = some (modmult_const_gate bits N a) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+19) (("w", 0+k) :: env1)
            (Circ.call "cAddModN"
              [GExpr.lit bits, GExpr.lit 2, GExpr.lit N,
               ((GExpr.lit a).mul ((GExpr.lit 2).pow (GExpr.var "w"))).mod (GExpr.lit N),
               ((GExpr.lit 2).add (((GExpr.lit 2).mul (GExpr.lit bits)).add
                  (GExpr.lit 1))).add (GExpr.var "w"),
               GExpr.lit 1]
              (MapExpr.gen (GExpr.var "#i")))) bits).toGate? env2 [] = _
  rw [toGate?_unrollAsc env2 [] _ (fun k => modmult_step_gate bits N a k)
        (fun k => mcCell_toGate bits N a k F env1 env2) bits, prefixGateFold]
  rfl

theorem modMulConst_straightLine (bits N a F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+21) env1
      (Circ.call "modMulConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit a]
        MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt shGadgets [] (F+19) (("w", 0+k) :: env1)
            (Circ.call "cAddModN" _ (MapExpr.gen (GExpr.var "#i")))) bits) = true
  exact straightLine_unrollAsc _ (fun k => mcCell_straightLine bits N a k F env1) bits

theorem modMulInPlace_toGate (bits N a ainv F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+24) env1
        (Circ.call "modMulInPlace"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
          MapExpr.idM)).toGate? env2 []
      = some (modmult_inplace_candidate bits N a ainv) := by
  show (Circ.seq
      (FormalRV.QParam.elabAt shGadgets [] (F+1+21) env1
        (Circ.call "modMulConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit a] MapExpr.idM))
      (Circ.seq
        (FormalRV.QParam.elabAt shGadgets [] (F+11+10) env1
          (Circ.call "swapAccMult" [GExpr.lit bits] MapExpr.idM))
        (FormalRV.QParam.elabAt shGadgets [] (F+21) env1
          (Circ.call "modMulConst"
            [GExpr.lit bits, GExpr.lit N, GExpr.lit ((N - ainv) % N)]
            MapExpr.idM)))).toGate? env2 [] = _
  exact toGate?_seq env2 [] _ _ _ _ (modMulConst_toGate bits N a (F+1) env1 env2)
    (toGate?_seq env2 [] _ _ _ _ (swapAccMult_toGate_gate bits (F+11) env1 env2)
      (modMulConst_toGate bits N ((N - ainv) % N) F env1 env2))

theorem modMulInPlace_straightLine (bits N a ainv F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+24) env1
      (Circ.call "modMulInPlace"
        [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
        MapExpr.idM)) = true := by
  show straightLine (Circ.seq _ (Circ.seq _ _)) = true
  exact straightLine_seq _ _ (modMulConst_straightLine bits N a (F+1) env1)
    (straightLine_seq _ _ (swapAccMult_straightLine bits (F+11) env1)
      (modMulConst_straightLine bits N ((N - ainv) % N) F env1))

/-! ### the `Gate`-arrow tower, capstone: `modMulMCP`'s parse is `modmult_MCP_gate`

`Circ.toGate?` applies `gateShift` at its own `.embed` arm, so the `@ shift(bits)` block costs
nothing here — `toGate?_embed` is three lines and the offset comes out of the arrow itself.  This is
what made the Com-level transport unnecessary.

`gateShift` (`QParam/GateLang.lean:567`) and `Gate.shift` (`ModMult/ModMultDef.lean:84`) are
character-identical but separate defs, so they are not defeq at a symbolic gate —
`FormalRV.Shor.ProgramAdapters.Equiv.gateShift_eq_shift` is the five-line induction that joins them.  See
[[gate-wire-shift-exists-four-times]]: there is a third copy (`shiftGate`) with the offset on the
right.

The embed passes fuel through: from an outer `F+27` the statements sit at `F+25`, `F+24`, `F+24`,
and the `modMulInPlace` call inside the embed is also at `F+24`. -/

theorem revSwapGateFold (n oA oB : Nat) : ∀ k,
    (List.range k).foldl
        (fun acc r => Gate.seq acc (qubit_swap (oA + r) (oB + (n-1-r)))) Gate.I
      = reverse_register_swap_aux n oA oB k := by
  intro k; induction k with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl

theorem revRegSwap_toGate (n oA oB F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+10) env1
        (Circ.call "revRegSwap" [GExpr.lit n, GExpr.lit oA, GExpr.lit oB]
          MapExpr.idM)).toGate? env2 []
      = some (reverse_register_swap n oA oB) := by
  show (FormalRV.QParam.unrollAsc
          (fun r => FormalRV.QParam.elabAt shGadgets [] (F+8) (("r", 0+r) :: env1)
            (Circ.call "qubitSwap"
              [GExpr.lit (oA + (0+r)), GExpr.lit (oB + (n-1-(0+r)))] MapExpr.idM))
          n).toGate? env2 [] = _
  rw [toGate?_unrollAsc env2 [] _ (fun r => qubit_swap (oA + r) (oB + (n-1-r)))
        (fun r => by simpa using! qubitSwap_toGate (oA + (0+r)) (oB + (n-1-(0+r))) F _ env2) n,
      revSwapGateFold]
  rfl

theorem revRegSwap_straightLine (n oA oB F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+10) env1
      (Circ.call "revRegSwap" [GExpr.lit n, GExpr.lit oA, GExpr.lit oB] MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.unrollAsc
          (fun r => FormalRV.QParam.elabAt shGadgets [] (F+8) (("r", 0+r) :: env1)
            (Circ.call "qubitSwap" _ MapExpr.idM)) n) = true
  exact straightLine_unrollAsc _ (fun r => qubitSwap_straightLine _ _ F _) n

theorem encodeAdapter_toGate (bits F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+11) env1
        (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM)).toGate? env2 []
      = some (encode_to_mult_adapter bits) := by
  show (FormalRV.QParam.elabAt shGadgets [] (F+10) env1
          (Circ.call "revRegSwap"
            [GExpr.lit bits, GExpr.lit 0, GExpr.lit (bits + (2 + (2*bits+1) + 0))]
            MapExpr.idM)).toGate? env2 [] = _
  rw [revRegSwap_toGate bits 0 (bits + (2 + (2*bits+1) + 0)) F env1 env2]
  rfl

theorem encodeAdapter_straightLine (bits F : Nat) (env1 : VarEnv) :
    straightLine (FormalRV.QParam.elabAt shGadgets [] (F+11) env1
      (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM)) = true := by
  show straightLine (FormalRV.QParam.elabAt shGadgets [] (F+10) env1
          (Circ.call "revRegSwap"
            [GExpr.lit bits, GExpr.lit 0, GExpr.lit (bits + (2 + (2*bits+1) + 0))]
            MapExpr.idM)) = true
  exact revRegSwap_straightLine bits 0 (bits + (2 + (2*bits+1) + 0)) F env1

theorem toGate?_embed (env : VarEnv) (aenv : ArrEnv) (o : GExpr) (b : Circ) (g : Gate)
    (h : b.toGate? env aenv = some g) :
    (Circ.embed o b).toGate? env aenv = some (gateShift (o.eval env aenv) g) := by
  show (match b.toGate? env aenv with
        | some g => some (gateShift (o.eval env aenv) g)
        | none => none) = _
  rw [h]

/-- **`modMulMCP`'s parse is `modmult_MCP_gate`** — the `@ shift(bits)` included,
    because `Circ.toGate?` applies `gateShift` at its own `.embed` arm. -/
theorem modMulMCP_toGate (bits N a ainv F : Nat) (env1 env2 : VarEnv) :
    (FormalRV.QParam.elabAt shGadgets [] (F+27) env1
      (Circ.call "modMulMCP"
        [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
        MapExpr.idM)).toGate? env2 []
      = some (modmult_MCP_gate bits N a ainv) := by
  show (Circ.seq
      (FormalRV.QParam.elabAt shGadgets [] (F+14+11) env1
        (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM))
      (Circ.seq
        (Circ.embed (GExpr.lit bits)
          (FormalRV.QParam.elabAt shGadgets [] (F+24) env1
            (Circ.call "modMulInPlace"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
              MapExpr.idM)))
        (FormalRV.QParam.elabAt shGadgets [] (F+13+11) env1
          (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM)))).toGate? env2 [] = _
  rw [toGate?_seq env2 [] _ _ _ _ (encodeAdapter_toGate bits (F+14) env1 env2)
        (toGate?_seq env2 [] _ _ _ _
          (toGate?_embed env2 [] (GExpr.lit bits) _ _
            (modMulInPlace_toGate bits N a ainv F env1 env2))
          (encodeAdapter_toGate bits (F+13) env1 env2))]
  show some (Gate.seq _ (Gate.seq (gateShift bits _) _)) = _
  rw [FormalRV.Shor.ProgramAdapters.Equiv.gateShift_eq_shift]
  rfl

/-! ### The `modMulMCP` channel — the `@ shift(bits)` statement, discharged

`straightLine` and `slFwd` both exclude `.embed`, so the body cannot go to
`straightLine_c_eval_pureOf` whole.  Split the three statements with §13's `c_eval_useq_basis` and
give the middle to `embed_c_eval_pureOf`, which is written for exactly that shape.  The two adapters
sit at offset 0 and are ordinary `gateCom`s.

`embed_c_eval_pureOf` uses one env for both the `toGate?` arrow and `toBaseCom`'s `venv`, so it
must be instantiated at `venv` — and then its `hg` wants `modMulInPlace_toGate … env venv`, the
elaboration env and the arrow env genuinely differing.
The embedded command cannot be named as a `gateCom` (that is the transport this rail does not
have), so obtain it from `straightLine_lowers`' `isSome` and let `hC` determine `Cm`.
`Gate.shift_wellTyped` concludes at `off + dim`, so `bits + (3*bits+3) = 4*bits+3` — exactly the
block's declared width. -/

theorem revSwapFold_eq_gateCom (dim n oA oB : Nat) : ∀ k,
    (List.range k).foldl
        (fun acc r => Com.useq acc (QftInv.swp dim (oA + r) (oB + (n-1-r)))) Com.cskip
      = gateCom dim (reverse_register_swap_aux n oA oB k) := by
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]; rfl

theorem encodeAdapter_lower_gate (dim bits F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+11) env
        (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (encode_to_mult_adapter bits)) := by
  rw [encodeAdapter_lower_G dim bits F env venv,
      show (3*bits+3) = bits + (2 + (2*bits+1) + 0) from by omega,
      revSwapFold_eq_gateCom dim bits 0 (bits + (2 + (2*bits+1) + 0)) bits]
  rfl

/-- **The channel** — `modMulMCP`'s lowering relabels basis states by
    `modmult_MCP_gate`.  The `@ shift(bits)` statement goes through `embed_c_eval_pureOf`;
    the two adapters are ordinary `gateCom`s at offset 0. -/
theorem modMulMCP_channel (dim bits N a ainv F : Nat) (env venv : List (String × Nat))
    (hd : 0 < dim) (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hdim : 4*bits+3 ≤ dim)
    (hwtA : Gate.WellTyped dim (encode_to_mult_adapter bits))
    (Cm : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt shGadgets [] (F+27) env
            (Circ.call "modMulMCP"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm)
    (f : Nat → Bool) :
    c_eval Cm (pureOf dim f)
      = pureOf dim (Gate.applyNat (modmult_MCP_gate bits N a ainv) f) := by
  have hwtI : Gate.WellTyped dim (gateShift (0 + bits)
      (modmult_inplace_candidate bits N a ainv)) := by
    rw [FormalRV.Shor.ProgramAdapters.Equiv.gateShift_eq_shift, Nat.zero_add]
    refine Gate.WellTyped.mono (dim := bits + (3*bits+3)) ?_ (by omega)
    exact Gate.shift_wellTyped
      (modmult_inplace_candidate_wellTyped_tight bits N a ainv (3*bits+3) hb1 (le_refl _))
  obtain ⟨e', he'⟩ : ∃ e', (FormalRV.QParam.elabAt shGadgets [] (F+24) env
      (Circ.call "modMulInPlace"
        [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
        MapExpr.idM)).toBaseCom [] dim venv (0 + bits) = some e' :=
    Option.isSome_iff_exists.mp
      (straightLine_lowers dim [] _ (modMulInPlace_straightLine bits N a ainv F env) venv
        (0 + bits) _ (modMulInPlace_toGate bits N a ainv F env venv))
  have hE : (Circ.embed (GExpr.lit bits)
      (FormalRV.QParam.elabAt shGadgets [] (F+24) env
        (Circ.call "modMulInPlace"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
          MapExpr.idM))).toBaseCom [] dim venv 0 = some e' := he'
  have hCm : Cm = Com.useq (gateCom dim (encode_to_mult_adapter bits))
      (Com.useq e' (gateCom dim (encode_to_mult_adapter bits))) := by
    have hC' : (Circ.seq
        (FormalRV.QParam.elabAt shGadgets [] (F+14+11) env
          (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM))
        (Circ.seq
          (Circ.embed (GExpr.lit bits)
            (FormalRV.QParam.elabAt shGadgets [] (F+24) env
              (Circ.call "modMulInPlace"
                [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
                MapExpr.idM)))
          (FormalRV.QParam.elabAt shGadgets [] (F+13+11) env
            (Circ.call "encodeAdapter" [GExpr.lit bits] MapExpr.idM)))).toBaseCom
              [] dim venv 0 = some Cm := hC
    rw [toBaseCom_seq [] venv 0 _ _ _ _ (encodeAdapter_lower_gate dim bits (F+14) env venv)
          (toBaseCom_seq [] venv 0 _ _ _ _ hE
            (encodeAdapter_lower_gate dim bits (F+13) env venv))] at hC'
    exact (Option.some.inj hC').symm
  subst hCm
  rw [c_eval_useq_basis _ _ _ _ (fun g => c_eval_gateCom _ hwtA g)
        (fun g => c_eval_useq_basis _ _ _ _
          (fun h => FormalRV.Shor.ProgramAdapters.CircTwoRailBridge.embed_c_eval_pureOf
            dim hd [] (GExpr.lit bits) _
            (modMulInPlace_straightLine bits N a ainv F env) venv 0 _
            (modMulInPlace_toGate bits N a ainv F env venv) hwtI _ hE h)
          (fun h => c_eval_gateCom _ hwtA h) g) f]
  show _ = pureOf dim (Gate.applyNat (Gate.seq _ (Gate.seq _ _)) f)
  simp only [Gate.applyNat_seq, FormalRV.Shor.ProgramAdapters.Equiv.gateShift_eq_shift, Nat.zero_add]
  rfl

/-! ## The `modMulMCP` row, closed — the last basis row of the corpus

`encodeDataZeroAnc n anc x = nat_to_funbool (n+anc) (x * 2^anc)` is big-endian, so at wire `q < n`
it reads `Nat.testBit x (n-1-q)` — which is exactly `testBit_revN`, i.e. the corpus's
`|rev(bits,u)⟩_q[0,bits)`.  The two encodings are the same function, and the `anc` never shows: above
`bits` every wire is `false` in both.  That is why the corpus's `4*bits+3` and the layer's
`3*bits+11` never had to be reconciled.

The row is an assembly: `modMulMCP_channel` for the semantics, `modMulMCP_basisOf` for the
encoding, `mcpCells` for the per-cell obligation, and `modmult_MCP_gate_apply_encode` — which
already existed — for the mathematics `x ↦ (a*x) % N`.

The fuel is `F+(bits+2)`: `sh_rev_value` needs `F+(w+2)` for the `rev` application and `F+(w+1)`
for its arguments, so the row's `specTriple` runs at the higher one.
`refine ⟨?_, ?_⟩` before `simp only [huj]` — the driver's `act` reaches the goal as an unreduced
beta-redex `(fun c' => …) cc`, and `simp only` will not rewrite under it.  Splitting the conjunction
first forces the reduction. -/

theorem mcpEnc_at (bits anc x q : Nat) (hq : q < bits) :
    encodeDataZeroAnc bits anc x q = Nat.testBit x (bits - 1 - q) := by
  show decide ((x * 2^anc) / 2^(bits + anc - 1 - q) % 2 = 1) = _
  rw [show bits + anc - 1 - q = (bits - 1 - q) + anc from by omega, pow_add,
      Nat.mul_div_mul_right _ _ (Nat.two_pow_pos anc), Nat.testBit_eq_decide_div_mod_eq]

theorem mcpEnc_off (bits anc x q : Nat) (hq : bits ≤ q) (h0 : 0 < anc) :
    encodeDataZeroAnc bits anc x q = false := by
  show decide ((x * 2^anc) / 2^(bits + anc - 1 - q) % 2 = 1) = false
  simp only [decide_eq_false_iff_not]
  have hdvd : 2^(bits + anc - 1 - q) ∣ 2^anc := pow_dvd_pow 2 (by omega)
  obtain ⟨c, hc⟩ := hdvd
  have hc2 : 2 ∣ c := by
    have h1 : 2^(bits + anc - 1 - q) * 2 ∣ 2^anc := by
      rw [← pow_succ]; exact pow_dvd_pow 2 (by omega)
    obtain ⟨e, he⟩ := h1
    refine ⟨e, ?_⟩
    have := hc.symm.trans he
    have hp : 0 < 2^(bits + anc - 1 - q) := Nat.two_pow_pos _
    exact Nat.eq_of_mul_eq_mul_left hp (by rw [this]; ring)
  rw [hc, ← Nat.mul_assoc, Nat.mul_comm x, Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  obtain ⟨e, he⟩ := hc2
  rw [he, show x * (2 * e) = 2 * (x * e) from by ring, Nat.mul_mod_right]
  omega

abbrev mcpData : Band := Band.range Space.q (SExpr.lit 0) (SExpr.var "bits")
abbrev mcpZero : Band := Band.range Space.q (SExpr.var "bits")
  (((SExpr.lit 4).mul (SExpr.var "bits")).add (SExpr.lit 3))

abbrev mcpWv (val : SExpr) : Writer :=
  (Writer.ketE (SExpr.app "rev" [SExpr.var "bits", val]) mcpData).tensor
    (Writer.ketConst false mcpZero)

theorem modMulMCP_assumes :
    shModMulMCPReq.assumes = some { ket := Ket.w (mcpWv (SExpr.var "u")) } := rfl

theorem modMulMCP_ensures :
    shModMulMCPReq.ensures = some { ket := Ket.w (mcpWv
      (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N"))) } := rfl

theorem modMulMCP_binders : shModMulMCPReq.binders = [("u", some (SExpr.var "N"))] := rfl

theorem wires_mcpData (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c mcpData = strideWires 0 1 bits := by
  rw [wires_range_q de F c _ _ 0 bits (evalF_lit_any _ _ _ _) hn]
  congr 1

theorem wires_mcpZero (de : DefEnv) (F : Nat) (c : Ctx) (bits : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ)) :
    Band.wires de F c mcpZero = strideWires bits 1 (3*bits+3) := by
  rw [wires_range_q de F c _ _ bits (4*bits+3) hn
        (evalF_add_nat _ _ _ _ _ (4*bits) 3 (evalF_mul_nat _ _ _ _ _ 4 bits (evalF_lit_any _ _ _ _) hn)
          (evalF_lit_any _ _ _ _))]
  congr 1; omega

theorem modMulMCP_basisOf (F : Nat) (c : Ctx) (bits jx : Nat) (val : SExpr)
    (hn : SExpr.evalF shDefs (F+(bits+1)) c (SExpr.var "bits") = (bits : ℂ))
    (hn2 : SExpr.evalF shDefs (F+(bits+2)) c (SExpr.var "bits") = (bits : ℂ))
    (hx : SExpr.evalF shDefs (F+(bits+1)) c val = (jx : ℂ))
    (hb1 : 1 ≤ bits) :
    basisOf shDefs (F+(bits+2)) c (mcpWv val) (fun _ => false)
      = encodeDataZeroAnc bits (sqir_modmult_rev_anc bits) jx := by
  show (Band.wires shDefs (F+(bits+2)) c mcpZero).foldl (fun g q => setAt g q false)
        (writeBits (Band.wires shDefs (F+(bits+2)) c mcpData)
          (toN (SExpr.evalF shDefs (F+(bits+2)) c (SExpr.app "rev" [SExpr.var "bits", val])))
          (fun _ => false)) = _
  rw [wires_mcpData shDefs _ c bits hn2, wires_mcpZero shDefs _ c bits hn2,
      valN_toN (sh_rev_value F c (SExpr.var "bits") val bits jx hn hx)]
  funext q
  have hanc : 0 < sqir_modmult_rev_anc bits := by unfold sqir_modmult_rev_anc; omega
  by_cases hlo : q < bits
  · obtain ⟨j, hj, rfl⟩ : ∃ j, j < bits ∧ q = 0 + 1*j := ⟨q, hlo, by omega⟩
    rw [foldl_setAtC_notMem false _ _ (0 + 1*j) (by
          intro y hy; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy; omega),
        writeBits_stride_at 0 1 (revN bits jx) (by omega) bits _ j hj,
        testBit_revN bits jx j hj, mcpEnc_at bits _ jx (0 + 1*j) (by omega)]
    congr 1; omega
  · rw [Nat.not_lt] at hlo
    rw [mcpEnc_off bits _ jx q hlo hanc]
    by_cases hhi : q < 4*bits+3
    · exact foldl_setAtBit_mem false _ _ q
        (show q ∈ strideWires bits 1 (3*bits+3) from
          List.mem_map.mpr ⟨q - bits, List.mem_range.mpr (by omega), by omega⟩)
    · rw [foldl_setAtC_notMem false _ _ q (by
            intro y hy; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
            have := List.mem_range.mp hi; omega),
          writeBits_stride_off 0 1 (revN bits jx) bits _ q (by intro i hi; omega)]

theorem mcpCells (F : Nat) (c : Ctx) (dim bits jx : Nat) (val : SExpr)
    (hn : SExpr.evalF shDefs (F+(bits+1)) c (SExpr.var "bits") = (bits : ℂ))
    (hn2 : SExpr.evalF shDefs (F+(bits+2)) c (SExpr.var "bits") = (bits : ℂ))
    (hx : SExpr.evalF shDefs (F+(bits+1)) c val = (jx : ℂ))
    (hb1 : 1 ≤ bits) (hdim : 4*bits+3 ≤ dim) :
    ∀ p ∈ writerCells shDefs (F+(bits+2)) c (mcpWv val),
      p.1 < dim ∧ encodeDataZeroAnc bits (sqir_modmult_rev_anc bits) jx p.1 = p.2 := by
  intro p hp
  have hanc : 0 < sqir_modmult_rev_anc bits := by unfold sqir_modmult_rev_anc; omega
  simp only [writerCells, List.mem_append,
    wires_mcpData shDefs _ c bits hn2, wires_mcpZero shDefs _ c bits hn2,
    valN_toN (sh_rev_value F c (SExpr.var "bits") val bits jx hn hx), List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 0 1 bits q hq
    refine ⟨by simp only [hqe]; omega, ?_⟩
    simp only [hqe]
    rw [mcpEnc_at bits _ jx (0 + 1*q.2) (by omega), testBit_revN bits jx q.2 hlt]
    congr 1; omega
  · obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem bits 1 (3*bits+3) q hq
    exact ⟨by simp only [hqe]; omega,
      by simp only [hqe]; exact mcpEnc_off bits _ jx (bits + 1*q.2) (by omega) hanc⟩

set_option maxHeartbeats 4000000 in
theorem revRegSwap_wellTyped_tight (n oA oB dim : Nat)
    (hA : oA + n ≤ dim) (hB : oB + n ≤ dim) (hdisj : oA + n ≤ oB) (hn : 0 < n) :
    ∀ k, k ≤ n → Gate.WellTyped dim (reverse_register_swap_aux n oA oB k) := by
  intro k
  induction k with
  | zero => intro _; show 0 < dim; omega
  | succ m ih =>
      intro hk
      exact ⟨ih (by omega),
        qubit_swap_wellTyped dim _ _ (by omega) (by omega) (by omega)⟩

/-- the adapter is well-typed at the corpus's own declared width. -/
theorem encode_to_mult_adapter_wellTyped_tight (bits dim : Nat)
    (hb1 : 1 ≤ bits) (hdim : 4*bits+3 ≤ dim) :
    Gate.WellTyped dim (encode_to_mult_adapter bits) := by
  show Gate.WellTyped dim (reverse_register_swap bits 0 (bits + mult_control_idx bits 0))
  have hmc : bits + mult_control_idx bits 0 = 3*bits+3 := by
    show bits + (2 + (2*bits + 1) + 0) = _; omega
  rw [hmc]
  exact revRegSwap_wellTyped_tight bits 0 (3*bits+3) dim (by omega) (by omega)
    (by omega) (by omega) bits (le_refl _)

/-- the row's `hC2` is inhabited — the corpus's `modMulMCP` really does lower. -/
theorem modMulMCP_lowers (dim bits N a ainv G : Nat) (env venv : List (String × Nat)) :
    ∃ Cm : BaseCom dim, (FormalRV.QParam.elabAt shGadgets [] (G+27) env
        (Circ.call "modMulMCP"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
          MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm := by
  obtain ⟨e', he'⟩ : ∃ e', (FormalRV.QParam.elabAt shGadgets [] (G+24) env
      (Circ.call "modMulInPlace"
        [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
        MapExpr.idM)).toBaseCom [] dim venv (0 + bits) = some e' :=
    Option.isSome_iff_exists.mp
      (FormalRV.Shor.ProgramAdapters.CircBaseComGateFragment.straightLine_lowers dim [] _
        (modMulInPlace_straightLine bits N a ainv G env) venv (0 + bits) _
        (modMulInPlace_toGate bits N a ainv G env venv))
  exact ⟨_, toBaseCom_seq [] venv 0 _ _ _ _
    (encodeAdapter_lower_gate dim bits (G+14) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _ he'
      (encodeAdapter_lower_gate dim bits (G+13) env venv))⟩

/-- **The `modMulMCP` row** — the last basis row of the corpus.

    Unlike every other `_correct`, this one takes the lowering as a hypothesis rather than
    naming its command as a `gateCom`.  The middle statement sits under an `embed`, and the rail
    has no `toBaseCom` transport to a non-zero offset — `embed_c_eval_pureOf` gives its channel
    without ever naming its `Com`.  So `hC2` plays the role `_meets_its_spec` plays elsewhere, and
    there is no separate `_meets_its_spec` for this row. -/
theorem modMulMCP_correct (F : Nat) (c : Ctx) (dim bits N a ainv : Nat)
    (hnc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hac : c.lookupVar "a" = (a : ℂ))
    (hd : 0 < dim) (hb1 : 1 ≤ bits) (hN0 : 0 < N) (h2N : 2*N ≤ 2^bits)
    (hle : ainv ≤ N) (hinv : (a * ainv) % N = 1) (hdim : 4*bits+3 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) (Cm : BaseCom dim)
    (hC2 : (FormalRV.QParam.elabAt shGadgets [] (G+27) env
            (Circ.call "modMulMCP"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv]
              MapExpr.idM)).toBaseCom [] dim venv 0 = some Cm) :
    specTriple shModMulMCPReq shDefs (F+(bits+2)) c dim Cm := by
  have hwtA : Gate.WellTyped dim (encode_to_mult_adapter bits) :=
    encode_to_mult_adapter_wellTyped_tight bits dim hb1 hdim
  refine specTriple_of_basis_relabel shModMulMCPReq shDefs (F+(bits+2)) c dim Cm _ _
    (fun c' => encodeDataZeroAnc bits (sqir_modmult_rev_anc bits)
      ((a * toN (SExpr.evalF shDefs (F+(bits+1)) c' (SExpr.var "u"))) % N))
    modMulMCP_assumes modMulMCP_ensures rfl rfl ?_
  rw [modMulMCP_binders]
  intro ju hju
  set cc := c.withVar "u" ((ju : Nat) : ℂ) with hccx
  have hn : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "bits") = (bits : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hnc)
  have hN : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "N") = (N : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hNc)
  have ha : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "a") = (a : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; simpa [Ctx.withVar, Ctx.lookupVar] using! hac)
  have hu : ∀ f, SExpr.evalF shDefs f cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hccx]; rfl)
  have hjuN : ju < N := by
    rwa [valN_toN (valN_var _ _ _ _ N (by simpa [Ctx.lookupVar] using! hNc))] at hju
  have hens : SExpr.evalF shDefs (F+(bits+1)) cc
      (SExpr.mod (SExpr.mul (.var "a") (.var "u")) (.var "N")) = (((a*ju) % N : Nat) : ℂ) :=
    valN_mod _ _ _ _ _ (a*ju) N (evalF_mul_nat _ _ _ _ _ a ju (ha _) (hu _)) (hN _) hN0
  have huj : toN (SExpr.evalF shDefs (F+(bits+1)) cc (SExpr.var "u")) = ju :=
    valN_toN (hu (F+(bits+1)))
  refine ⟨?_, ?_⟩
  · simp only [huj]
    exact mcpCells F cc dim bits ((a*ju) % N) _ (hn _) (hn _) hens hb1 hdim
  simp only [huj]
  rw [modMulMCP_basisOf F cc bits ju (SExpr.var "u") (hn _) (hn _) (hu _) hb1,
      modMulMCP_channel dim bits N a ainv G env venv hd hb1 hN0 h2N hdim hwtA Cm hC2,
      modmult_MCP_gate_apply_encode bits N a ainv ju hb1 hN0 (by omega) h2N hle hjuN hinv]

end GateArrow

/-- **Anti-vacuity.**  Every hypothesis of `modMulMCP_correct` is inhabited at a real setting:
    `bits=3, N=3, a=1, ainv=1` (so `(a*ainv) % N = 1`) at the block's declared `dim = 4*bits+3 = 15`,
    with `hC2` supplied by the corpus's own lowering via `modMulMCP_lowers`. -/
theorem modMulMCP_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "bits" = ((3 : Nat) : ℂ)) (hNc : c.lookupVar "N" = ((3 : Nat) : ℂ))
    (hac : c.lookupVar "a" = ((1 : Nat) : ℂ)) :
    ∃ Cm : BaseCom 15, specTriple shModMulMCPReq shDefs (F+(3+2)) c 15 Cm := by
  obtain ⟨Cm, hCm⟩ := modMulMCP_lowers 15 3 3 1 1 0 [] []
  exact ⟨Cm, modMulMCP_correct F c 15 3 3 1 1 hnc hNc hac
    (by omega) (by omega) (by omega) (by norm_num) (by omega) (by norm_num) (by omega)
    0 [] [] Cm hCm⟩

end FormalRV.QParamSpec.CorpusShor
