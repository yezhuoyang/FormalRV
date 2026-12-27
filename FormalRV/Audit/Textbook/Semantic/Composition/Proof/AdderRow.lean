import FormalRV.Audit.Textbook.Semantic.Composition.Proof.BindingsAndFirstRows

/-!
# The verified Cuccaro arithmetic on the corpus rail, and the `adder` row

`cuccaro_meets_the_corpus_rail` carries `cuccaro_adder_correct` onto `c_eval` through `gateCom`; the
lowering pins of the `MAJ`/`UMA` cells and of the `majChain`, `umaChainRev` and `majChainInv` chains,
stated env- and argument-general so a composite can quote them (`majCell_lower_G`, `adder_lower`);
and the `adder` row `adder_correct`, assembled from the Cuccaro correctness, the chain shapes and the
band encoding of `CorpusArithCuccaroRail`.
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

/-! ## §N The verified arithmetic layer, speaking on the corpus rail

**DO NOT RE-PROVE THE ADDER.**  `FormalRV/Arithmetic/Cuccaro/` already carries the semantic
correctness of the previous design's Vanilla Shor arithmetic, and it is the SAME CIRCUIT this file's
`.prog` describes:

| `Shor.prog`                                    | `FormalRV/Arithmetic/Cuccaro/`                |
|---------------------------------------------------|-----------------------------------------------|
| `MAJ(a,b,cw) = CX(cw,b); CX(cw,a); CCX(a,b,cw)`   | `cuccaro_MAJ a b c` — VERBATIM                |
| `majChain(n, base)` (`headfirst`, right-nested)    | `cuccaro_maj_chain n q_start`                 |
| `umaChainRev(n, base)` (descending)                | `cuccaro_uma_chain_reverse n q_start`         |
| `adder(n, base) = majChain ⨾ umaChainRev`          | `cuccaro_n_bit_adder_full n q_start`          |

`cuccaro_adder_correct` gives `(a + b) % 2^bits` on the target register, with the read register
preserved and the carry restored (`cuccaro_adder_correct_full`).  `BasisRail` §12's
`c_eval_gateCom` carries that from `Gate.applyNat` onto `c_eval`, because the two layers already
agree on the basis action — `Gate.applyNat (CX c t) f = update f t (xor (f t) (f c))` IS
`c_eval_cx_basis`'s right-hand side.

SO THE `adder` ROW'S REMAINING JOB IS **SHAPE, NOT SEMANTICS**: an induction relating the
lowering of `Circ`'s `unrollHead` / `unrollDown` to `cuccaro_maj_chain` /
`cuccaro_uma_chain_reverse`'s recursion, and then §9e's strided-band reader to move between
`cuccaro_target_val` and `|·⟩_q[base+1, base + 2*n : 2)`.  That is the next row, and it is bounded.

NOT YET DONE, stated so it cannot be read as more than it is: the theorem below is the
ARITHMETIC half on the rail at an ARBITRARY well-typed `dim`.  It is not yet bound to
`maAdderReq`/`shAdderReq`'s parse — no `_lower` pin connects `Circ.call "adder"` to
`cuccaro_n_bit_adder_full` yet, so this closes NO row and is not counted as one. -/

theorem cuccaro_meets_the_corpus_rail (bits q_start a b dim : Nat)
    (ha : a < 2 ^ bits) (hb : b < 2 ^ bits)
    (hwt : Gate.WellTyped dim (cuccaro_n_bit_adder_full bits q_start)) :
    c_eval (gateCom dim (cuccaro_n_bit_adder_full bits q_start))
        (pureOf dim (cuccaro_input_F q_start false a b))
      = pureOf dim (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
          (cuccaro_input_F q_start false a b))
    ∧ cuccaro_target_val bits q_start
        (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
          (cuccaro_input_F q_start false a b)) = (a + b) % 2 ^ bits
    ∧ cuccaro_read_val bits q_start
        (Gate.applyNat (cuccaro_n_bit_adder_full bits q_start)
          (cuccaro_input_F q_start false a b)) = a :=
  ⟨c_eval_gateCom _ hwt _,
   cuccaro_adder_correct bits q_start a b ha hb,
   (cuccaro_adder_correct_full bits q_start a b ha hb).2.2.1⟩

/-! ### the shape half, for the forward chain

§12 gave the semantics; this gives the shape.  `majChain`'s body is `for 0 ≤ k < n headfirst`,
which `elab_forRangeH` makes `unrollHead` by `rfl`, and `unrollHead_succ` peels the FRONT with a
SHIFTED body — exactly `cuccaro_maj_chain (n+1) q = MAJ q ⨾ cuccaro_maj_chain n (q+2)`.  The shift
`q ↦ q+2` is the only content.  The two shape identities, `cuccaro_maj_chain_eq_headGate` and
`cuccaro_uma_chain_reverse_eq_downGate`, are in `Arithmetic/Corpus/CorpusArithCuccaroRail`. -/

/-! the two cell call-terms, named once -/

/-! ### The pins, env- and arg-general — what a composite can actually quote

A pin stated at ONE env and ONE arg spelling is unusable inside a composite.  When `condAdd`
inlines, `elabAt` literalises its arguments (`elab_call_idM`), so the inner call reads
`call "adder" [lit bits, lit B]` — not `[var "n", var "base"]` — and it is elaborated in
**condAdd's** env, not `[("n", N), ("base", B)]`.  Neither matches the pin as first written.

The fix costs nothing, because `elabAt` literalises the arguments IMMEDIATELY: two calls whose
args EVALUATE the same in their own envs reduce to the same term in one step.  So a pin stated at
LITERAL args and an ARBITRARY env is defeq to every spelling of the same call, and each
originally-stated pin below is now literally `pin_G … _ _` — one derivation, quoted twice.

The one place this does NOT paper over is `0 + k`: `Nat.add 0 k` does not reduce at a symbolic
`k`, so a chain pin must be stated with the `0 + k` the unroller actually emits. -/

theorem majCell_lower_G (dim a F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) env
        (Circ.call "MAJ" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_MAJ a (a+1) (a+2))) := by
  have h : (FormalRV.QParam.elabAt shGadgets [] (F+4) env
      (Circ.call "MAJ" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CNOT (0+(a+2)) (0+(a+1))))
               (Com.useq (Com.embedU (BaseUCom.CNOT (0+(a+2)) (0+a)))
                 (Com.embedU (BaseUCom.CCX (0+a) (0+(a+1)) (0+(a+2)))))) := rfl
  rw [h]
  simp only [Nat.zero_add]
  rfl

theorem umaCell_lower_G (dim a F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) env
        (Circ.call "UMA" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_UMA a (a+1) (a+2))) := by
  have h : (FormalRV.QParam.elabAt shGadgets [] (F+4) env
      (Circ.call "UMA" (litTriple a) MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.useq (Com.embedU (BaseUCom.CCX (0+a) (0+(a+1)) (0+(a+2))))
               (Com.useq (Com.embedU (BaseUCom.CNOT (0+(a+2)) (0+a)))
                 (Com.embedU (BaseUCom.CNOT (0+a) (0+(a+1)))))) := rfl
  rw [h]
  simp only [Nat.zero_add]
  rfl

/-! ## the chain pins -/

theorem majChain_unroll_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollHead
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", 0+k) :: env)
          (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_maj_chain N B)) := by
  rw [toBaseCom_unrollHead_gate [] venv 0 N _
        (fun k => cuccaro_MAJ (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => by simpa using! majCell_lower_G dim (B + 2*(0+k)) F _ venv),
      cuccaro_maj_chain_eq_headGate N B]

theorem umaChainRev_unroll_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.unrollDown
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", k) :: env)
          (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) N).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_uma_chain_reverse N B)) := by
  show (FormalRV.QParam.downFrom _ Circ.skip N).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_downFrom_gate [] venv 0 _
        (fun k => cuccaro_UMA (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))
        (fun k => umaCell_lower_G dim (B + 2*k) F _ venv) N Circ.skip Gate.I rfl,
      cuccaro_uma_chain_reverse_eq_downGate N B]

theorem majChain_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env
        (Circ.call "majChain" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_maj_chain N B)) :=
  majChain_unroll_lower_G dim N B (F+2) env venv

theorem umaChainRev_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env
        (Circ.call "umaChainRev" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_uma_chain_reverse N B)) :=
  umaChainRev_unroll_lower_G dim N B (F+2) env venv

theorem adder_lower_G (dim N B F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) env
        (Circ.call "adder" [GExpr.lit N, GExpr.lit B] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (cuccaro_n_bit_adder_full N B)) := by
  show (match (FormalRV.QParam.unrollHead
                 (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", 0+k) :: env)
                   (Circ.call "MAJ" (litTriple (B + 2*(0+k))) MapExpr.idM)) N).toBaseCom
                     [] dim venv 0,
               (FormalRV.QParam.unrollDown
                 (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) (("k", k) :: env)
                   (Circ.call "UMA" (litTriple (B + 2*k)) MapExpr.idM)) N).toBaseCom
                     [] dim venv 0 with
         | some x, some y => some (Com.useq x y)
         | _, _ => none) = _
  rw [majChain_unroll_lower_G dim N B F env venv, umaChainRev_unroll_lower_G dim N B F env venv]
  rfl

abbrev cellArgs : List GExpr :=
  [GExpr.add (GExpr.var "base") (GExpr.mul (GExpr.lit 2) (GExpr.var "k")),
   GExpr.add (GExpr.add (GExpr.var "base") (GExpr.mul (GExpr.lit 2) (GExpr.var "k"))) (GExpr.lit 1),
   GExpr.add (GExpr.add (GExpr.var "base") (GExpr.mul (GExpr.lit 2) (GExpr.var "k"))) (GExpr.lit 2)]

/-- FUEL-GENERALISED at `F+4` — the body is `seq _ (seq _ _)`, so four `+1`s are needed before
    every leaf literalises.  A cell lemma at a LITERAL fuel cannot be reused inside a composite,
    which is the `gidneyForward` lesson. -/
theorem majCell_lower (dim N B k F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) [("k", k), ("n", N), ("base", B)]
        (Circ.call "MAJ" cellArgs MapExpr.idM)).toBaseCom [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_MAJ (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))) :=
  majCell_lower_G dim (B + 2*k) F _ _

theorem umaCell_lower (dim N B k F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+4) [("k", k), ("n", N), ("base", B)]
        (Circ.call "UMA" cellArgs MapExpr.idM)).toBaseCom [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_UMA (B + 2*k) (B + 2*k + 1) (B + 2*k + 2))) :=
  umaCell_lower_G dim (B + 2*k) F _ _

/-! ### the chain lowerings, fuel-generalised so both callers can use them -/

theorem majChain_unroll_lower (dim N B F : Nat) :
    (FormalRV.QParam.unrollHead
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) [("k", 0+k), ("n", N), ("base", B)]
          (Circ.call "MAJ" cellArgs MapExpr.idM)) N).toBaseCom [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_maj_chain N B)) :=
  majChain_unroll_lower_G dim N B F _ _

theorem umaChainRev_unroll_lower (dim N B F : Nat) :
    (FormalRV.QParam.unrollDown
        (fun k => FormalRV.QParam.elabAt shGadgets [] (F+4) [("k", k), ("n", N), ("base", B)]
          (Circ.call "UMA" cellArgs MapExpr.idM)) N).toBaseCom [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_uma_chain_reverse N B)) :=
  umaChainRev_unroll_lower_G dim N B F _ _

/-- the pin, FUEL-GENERAL.  A COMPOSITE gadget hands its inner calls whatever fuel is left
    over, never the literal `8`, so every pin a composite quotes has to stay open in `F`.
    Nothing in the proof changed — the reduction was structural in the fuel all along; the literal
    `8` was an accident of how the first row was written, not a constraint. -/
theorem adder_lower_F (dim N B F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) [("n", N), ("base", B)]
        (Circ.call "adder" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_n_bit_adder_full N B)) :=
  adder_lower_G dim N B F _ _

/-- the literal-fuel pin the existing rows quote, as `F = 0` of the general one. -/
theorem adder_lower (dim N B : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
        (Circ.call "adder" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_n_bit_adder_full N B)) := adder_lower_F dim N B 0

/-- **`Shor.prog`'s `majChain` IS THE VERIFIED `cuccaro_maj_chain`.** -/
theorem majChain_lower_F (dim N B F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) [("n", N), ("base", B)]
        (Circ.call "majChain" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_maj_chain N B)) :=
  majChain_lower_G dim N B F _ _

theorem majChain_lower (dim N B : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
        (Circ.call "majChain" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_maj_chain N B)) := majChain_lower_F dim N B 0

/-- **…and `umaChainRev` IS `cuccaro_uma_chain_reverse`.** -/
theorem umaChainRev_lower_F (dim N B F : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] (F+8) [("n", N), ("base", B)]
        (Circ.call "umaChainRev" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_uma_chain_reverse N B)) :=
  umaChainRev_lower_G dim N B F _ _

theorem umaChainRev_lower (dim N B : Nat) :
    (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
        (Circ.call "umaChainRev" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
          [] dim [("n", N), ("base", B)] 0
      = some (gateCom dim (cuccaro_uma_chain_reverse N B)) := umaChainRev_lower_F dim N B 0

/-! ### §N.2 The writer side: the corpus's `assumes` assignment is Cuccaro's input encoding

This is the half `adder_lower` does not give.  `adder`'s `assumes` is a left-associated tensor of
three writers — `|0⟩_q[base]`, `|v⟩_q[base+1, base+2n : 2)`, `|u⟩_q[base+2, base+2n+1 : 2)` — and
`basisOf (.tensor l r) f = basisOf r (basisOf l f)`, so reading a wire back means knowing which
band owns it; §9e's `writeBits_stride_at` / `_off` give that.

The encodings agree: `cuccaro_input_F` puts the carry at offset `0`, `b` on the odd offsets and `a`
on the even ones, so Cuccaro's `b` is the corpus's `v` and Cuccaro's `a` is the corpus's `u`, wire
for wire.  The binder bounds `u < 2^n` and `v < 2^n` are load-bearing off the band: past
`base + 2*n` the corpus writes nothing (`false`) while `cuccaro_input_F` still reads
`v.testBit ((i-1)/2)`, and only the bound makes those agree.  `omega` does the parity and range
arithmetic because the stride is the literal `2`; at a symbolic stride it could not (see §9e).

The three bands as wire lists (`wires_carry`, `wires_odd`, `wires_even`) and the assignment
`adder_basisOf` are in `Arithmetic/Corpus/CorpusArithCuccaroRail`. -/

/-! ## §N.3 The `adder` row, assembled from existing proofs

    circuit    `adder_lower`          the parse is `cuccaro_n_bit_adder_full`
    semantics  `c_eval_gateCom` (§12)  `Gate.applyNat` facts become `c_eval` facts
    assumes    `adder_basisOf`        the parsed assignment is `cuccaro_input_F`
    ensures    `cuccaro_adder_correct_full` + `cuccaro_{target,read}_val_testBit`

The three `ensures` cell families come from existing lemmas: the carry wire from
`cuccaro_adder_correct_full`'s fourth conjunct, the sum band from `cuccaro_target_val_testBit`
composed with `cuccaro_target_val … = (u+v) % 2^n`, and the read band from
`cuccaro_read_val_testBit` composed with `cuccaro_read_val … = u`.  No arithmetic is proved here.

`underBinders` at two binders costs one extra `intro` pair; the bounds it hands over
(`ju, jv < 2^n`) are what `adder_basisOf` needs off the band. -/

/-! ## the pins -/

theorem adder_binders : shAdderReq.binders
    = [("u", some (SExpr.pow (.lit 2) (.var "n"))), ("v", some (SExpr.pow (.lit 2) (.var "n")))] :=
  rfl

theorem adder_assumes : shAdderReq.assumes
    = some { ket := .w (Writer.tensor
        (Writer.tensor (Writer.ketConst false (Band.one Space.q (.var "base")))
          (Writer.ketE (.var "v")
            (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
              (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
        (Writer.ketE (.var "u")
          (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
            (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 1))
            (.lit 2)))) } := rfl

theorem adder_ensures : shAdderReq.ensures
    = some { ket := .w (Writer.tensor
        (Writer.tensor (Writer.ketConst false (Band.one Space.q (.var "base")))
          (Writer.ketE (SExpr.mod (SExpr.add (.var "u") (.var "v")) (SExpr.pow (.lit 2) (.var "n")))
            (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
              (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
        (Writer.ketE (.var "u")
          (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
            (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 1))
            (.lit 2)))) } := rfl

/-! ## The row -/

set_option maxHeartbeats 4000000 in
theorem adder_correct (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) :
    specTriple shAdderReq shDefs F c dim (gateCom dim (cuccaro_n_bit_adder_full N B)) := by
  have hwt : Gate.WellTyped dim (cuccaro_n_bit_adder_full N B) :=
    Gate.WellTyped.mono
      (cuccaro_adder_correct_full N B 0 0 (Nat.two_pow_pos N)
        (Nat.two_pow_pos N)).1 (by omega)
  refine specTriple_of_basis_relabel shAdderReq shDefs F c dim _ _ _
    (fun c' => Gate.applyNat (cuccaro_n_bit_adder_full N B)
        (basisOf shDefs F c'
          (Writer.tensor
            (Writer.tensor (Writer.ketConst false (Band.one Space.q (.var "base")))
              (Writer.ketE (.var "v")
                (Band.strided Space.q (SExpr.add (.var "base") (.lit 1))
                  (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 2))))
            (Writer.ketE (.var "u")
              (Band.strided Space.q (SExpr.add (.var "base") (.lit 2))
                (SExpr.add (SExpr.add (.var "base") (SExpr.mul (.lit 2) (.var "n"))) (.lit 1))
                (.lit 2)))) (fun _ => false)))
    adder_assumes adder_ensures rfl rfl ?_
  rw [adder_binders]
  intro ju hju jv hjv
  -- the two binder bounds ARE `< 2^N`
  set cc := (c.withVar "u" ((ju : Nat) : ℂ)).withVar "v" ((jv : Nat) : ℂ) with hcc
  have hlb : ∀ (d : Ctx), d = cc → d.lookupVar "base" = (B : ℂ) := by
    intro d hd; rw [hd, hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using! hbc
  have hln : ∀ (d : Ctx), d = cc → d.lookupVar "n" = (N : ℂ) := by
    intro d hd; rw [hd, hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using! hnc
  have hb : SExpr.evalF shDefs F cc (SExpr.var "base") = (B : ℂ) :=
    valN_var _ _ _ _ _ (hlb cc rfl)
  have hn : SExpr.evalF shDefs F cc (SExpr.var "n") = (N : ℂ) :=
    valN_var _ _ _ _ _ (hln cc rfl)
  have hu : SExpr.evalF shDefs F cc (SExpr.var "u") = ((ju : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hv : SExpr.evalF shDefs F cc (SExpr.var "v") = ((jv : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hpow : ∀ (d : Ctx), SExpr.evalF shDefs F d (SExpr.var "n") = (N : ℂ) →
      toN (SExpr.evalF shDefs F d (SExpr.pow (.lit 2) (.var "n"))) = 2^N := by
    intro d hd; exact valN_toN (valN_pow _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) hd)
  have hjuN : ju < 2^N := by
    rw [hpow c (valN_var _ _ _ _ _ hnc)] at hju; exact hju
  have hjvN : jv < 2^N := by
    rw [hpow (c.withVar "u" ((ju : Nat) : ℂ))
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using! hnc))] at hjv
    exact hjv
  -- the assumes assignment IS Cuccaro's input encoding
  have hin := adder_basisOf shDefs F cc B N ju jv hb hn hu hv hjuN hjvN
  set f' := Gate.applyNat (cuccaro_n_bit_adder_full N B) (cuccaro_input_F B false ju jv) with hf'
  have hfull := cuccaro_adder_correct_full N B ju jv hjuN hjvN
  refine ⟨?_, ?_⟩
  · -- the ensures CELLS
    intro p hp
    simp only [writerCells, wires_carry shDefs F cc B hb, wires_odd shDefs F cc B N hb hn,
               wires_even shDefs F cc B N hb hn, List.mem_append] at hp
    have hV : toN (SExpr.evalF shDefs F cc
        (SExpr.mod (SExpr.add (.var "u") (.var "v")) (SExpr.pow (.lit 2) (.var "n"))))
        = (ju + jv) % 2^N :=
      valN_toN (valN_mod _ _ _ _ _ (ju+jv) (2^N)
        (evalF_add_nat _ _ _ _ _ ju jv hu hv)
        (valN_pow _ _ _ _ _ 2 N (evalF_lit_any _ _ _ _) hn) (Nat.two_pow_pos N))
    simp only [hin]
    rcases hp with (hp | hp) | hp
    · -- the CARRY wire
      simp only [List.zipIdx, List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact ⟨by omega, by rw [← hf']; exact hfull.2.2.2⟩
    · -- the SUM band
      simp only [hV, List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+1) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, ← hf']
      have := cuccaro_target_val_testBit N B f' q.2 hlt
      rw [hfull.2.1] at this
      rw [show B + 1 + 2 * q.2 = B + 2 * q.2 + 1 by omega, ← this]
    · -- the READ band, restored
      simp only [List.mem_map] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem (B+2) 2 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, ← hf', valN_toN hu]
      have := cuccaro_read_val_testBit N B f' q.2 hlt
      rw [hfull.2.2.1] at this
      rw [show B + 2 + 2 * q.2 = B + 2 * q.2 + 2 by omega, ← this]
  · -- the CHANNEL — §12, verbatim
    exact c_eval_gateCom _ hwt _

/-- **THE TWO HALVES MEET** for the Shor adder. -/
theorem adder_meets_its_spec (F : Nat) (c : Ctx) (dim N B : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hbc : c.lookupVar "base" = (B : ℂ))
    (hdim : B + 2*N + 1 ≤ dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt shGadgets [] 8 [("n", N), ("base", B)]
            (Circ.call "adder" [GExpr.var "n", GExpr.var "base"] MapExpr.idM)).toBaseCom
              [] dim [("n", N), ("base", B)] 0 = some C) :
    specTriple shAdderReq shDefs F c dim C := by
  rw [adder_lower] at hC
  cases hC
  exact adder_correct F c dim N B hnc hbc hdim

/-- ANTI-VACUITY: `B + 2*N + 1 ≤ dim` and `hC` discharged together at the SMALLEST legal
    setting (`n = 1`, `base = 0`, `dim = 3`), with `hC` from the corpus's own lowering. -/
theorem adder_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((1 : Nat) : ℂ)) (hbc : c.lookupVar "base" = ((0 : Nat) : ℂ)) :
    specTriple shAdderReq shDefs F c 3 (gateCom 3 (cuccaro_n_bit_adder_full 1 0)) :=
  adder_meets_its_spec F c 3 1 0 hnc hbc (by omega) _ (adder_lower 3 1 0)

end FormalRV.QParamSpec.CorpusShor
