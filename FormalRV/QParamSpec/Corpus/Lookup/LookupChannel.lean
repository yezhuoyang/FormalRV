/-
  **TARGET C — THE `lookup` ROW AGAINST `lookup`'s OWN CHANNEL, AT A SYMBOLIC DEPTH.**

  `SegCohAssemble.lookup_row_generic_at_packed_layout` proves the `lookup` row for the channel
  `Com.useq (Com.embedU (BaseUCom.X (2d+W))) C` with `C` the SEGMENT lowering.  What was NOT proved
  at symbolic `d` is that this IS `lookup`'s own lowering — `LookupGeneric.lkupC_split` pins it at
  `d = 1` only.  This file closes that, and with it the CLASSICAL-OFFSET question:
  `40_Lookup.prog`'s program line writes the `cb` argument `0`, the reader injects `ctlW + 1`
  (`Proof.lkProgC_pin`), and `segEnvP` — the env the three rows are stated at — carries
  `cb = 2d + W + 1`.  §2 shows those are the SAME literal, by `rfl`, at every depth.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Lookup.SegCohAssemble

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 800000

namespace FormalRV.QParamSpec.CorpusLookup.LookupChannel

open FormalRV.QParamSpec.CorpusLookup
open FormalRV.QParamSpec.CorpusLookup.SegCohLowering
open FormalRV.QParamSpec.CorpusLookup.SegCohGeneric
open FormalRV.QParamSpec.CorpusLookup.SegCohNonConst
open FormalRV.QParamSpec.CorpusLookup.SegCohAssemble
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.CorpusLookup.SegCohSpecSide
open FormalRV.QParam
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)

/-! ## §1 THE PROGRAM'S OWN `VarEnv` — the SEVEN `params` of `40_Lookup.prog`, and no more. -/

/-- ⚠ exactly the file's `params  d, W, addrBase, ancBase, posBase, posStride, ctlW` line, at the
    packed layout.  It does NOT bind `segLen`/`segStride`/`base`/`tOff`/`cb` — those are supplied
    by the CALL, which is the whole point of this file. -/
def lkProgEnvP (extra : VarEnv) (d W : Nat) : VarEnv :=
  ("d", d) :: ("W", W) :: ("addrBase", 0) :: ("ancBase", d) :: ("posBase", 2*d) ::
  ("posStride", 1) :: ("ctlW", 2*d + W) :: extra

/-- ★ it is NOT `segEnvP` — the caller's environment is genuinely poorer than the callee's, so
    nothing below is smuggling the callee's twelve bindings into the program. -/
theorem lkProgEnvP_is_not_segEnvP : lkProgEnvP [] 1 2 ≠ segEnvP [] 1 2 := by decide

/-- ★ …and it IS the environment the shipped `d = 1` point uses. -/
theorem lkProgEnvP_is_envL : lkProgEnvP [] 1 2 = LookupD1.envL := rfl

/-! ## §2 ★★★★★★★ THE PEEL — `lookup`'s body, two `call` levels down, at a SYMBOLIC depth

`lkProgC` is `X(ctlW) ; unaryQROMCoh(d, W, addrBase, ancBase, posBase, posStride, ctlW, 0, 0, cb)`
with `cb = ctlW + 1` INJECTED BY THE READER (`Proof.lkProgC_pin`); `unaryQROMCoh`'s body is one
`call` to `unaryQROMSegCoh` supplying `segLen := W`, `segStride := 0` and passing the rest through.
Both calls are peeled here, in ONE `rfl`, and what comes out is the SAME `segB` term
`SegCohAssemble` §7 is about.

⚠ FUEL: `6d + 10`, i.e. THREE more than the callee's `6d + 7` — one level for the `seq`, one for
each of the two `call`s.  §6 pins that this is tight at `d = 1`. -/

theorem lkProgC_elab_gen (aenv : ArrEnv) (extra : VarEnv) (d W : Nat) :
    elabAt lkGadgets aenv (6*d + 10) (lkProgEnvP extra d W) lkProgC
      = Circ.seq (Circ.X (.lit (2*d + W)))
          (elabAt lkGadgets aenv (6*d + 7) (lkProgEnvP extra d W)
            (segB d W 0 d (2*d) 1 W 0 (2*d + W) 0 0 (2*d + W + 1))) := rfl

/-- ★★★★★★ **THE CLASSICAL-OFFSET STEP, AS ONE `rfl`, AT A SYMBOLIC DEPTH.**

`40_Lookup.prog:26` writes the `cb` argument `0`; the reader injects the unit's declared `q:` width
`ctlW + 1`.  At the packed layout that is `2d + W + 1` — which is EXACTLY the `cb` slot `segEnvP`
carries, i.e. the record base every one of the three proved rows is stated at.  So the program line
and the gadget call DO reconcile: the `cb` literal that reaches `unaryQROMSegCoh` through the
program is `2d + W + 1`.  **This is stated on the CALL NODE `lkProgC_pin` exhibits**, so it is
about the reader's injected argument and not about a hand-written lookalike. -/
theorem lkProgC_cb_is_ctlW_succ (aenv : ArrEnv) (extra : VarEnv) (d W : Nat) :
    elabAt lkGadgets aenv (6*d + 9) (lkProgEnvP extra d W)
        (Circ.call "unaryQROMCoh"
          [.var "d", .var "W", .var "addrBase", .var "ancBase", .var "posBase", .var "posStride",
           .var "ctlW", .lit 0, .lit 0, (GExpr.var "ctlW").add (.lit 1)]
          (MapExpr.gen (.var "#i")))
      = elabAt lkGadgets aenv (6*d + 7) (lkProgEnvP extra d W)
          (segB d W 0 d (2*d) 1 W 0 (2*d + W) 0 0 (2*d + W + 1)) := rfl

/-- ⚠⚠ **AND THE `.prog` TEXT'S `0` REALLY IS NOT WHAT IS ELABORATED.**  Replacing the injected
    `ctlW + 1` by the literal `0` the source line writes gives a DIFFERENT term — so
    `lkProgC_cb_is_ctlW_succ` is load-bearing, not a restatement. -/
theorem the_source_line_cb_zero_is_a_different_term :
    elabAt lkGadgets (aenvOf (fun k => k + 1)) 15 (lkProgEnvP [] 1 2)
        (Circ.call "unaryQROMCoh"
          [.var "d", .var "W", .var "addrBase", .var "ancBase", .var "posBase", .var "posStride",
           .var "ctlW", .lit 0, .lit 0, .lit 0]
          (MapExpr.gen (.var "#i")))
      ≠ elabAt lkGadgets (aenvOf (fun k => k + 1)) 15 (lkProgEnvP [] 1 2)
          (Circ.call "unaryQROMCoh"
            [.var "d", .var "W", .var "addrBase", .var "ancBase", .var "posBase", .var "posStride",
             .var "ctlW", .lit 0, .lit 0, (GExpr.var "ctlW").add (.lit 1)]
            (MapExpr.gen (.var "#i"))) := by decide

/-- ★ the same `segB` is the term `segEnvP` reaches through `unaryQROMCoh`'s body
    (`SegCohAssemble` §11) — so the caller's route and the callee-env route MEET. -/
theorem lkProgC_tail_is_the_segEnvP_target (aenv : ArrEnv) (extra : VarEnv) (d W : Nat) :
    elabAt lkGadgets aenv (6*d + 8) (segEnvP extra d W)
        FormalRV.QParamSpec.CorpusLookup.CohD2.lkCohBody
      = elabAt lkGadgets aenv (6*d + 7) (segEnvP extra d W)
          (segB d W 0 d (2*d) 1 W 0 (2*d + W) 0 0 (2*d + W + 1)) :=
  lkCohBody_elab_gen aenv extra d W

/-! ## §3 THE TAIL'S LOWERING, AT THE PROGRAM'S OWN `VarEnv`

`SegCohAssemble.packed_lowering` is stated at `segEnvP`.  `segB_lowering_gen`, which it is built
from, is generic in `env : VarEnv` — so the very same lowering is available at `lkProgEnvP`, with
no env-independence lemma needed. -/

theorem lkProgTail_lowering (extra : VarEnv) (d W : Nat) (tv : ℕ → ℕ) :
    ∃ C : BaseCom (2*d + W + 2^d),
      (elabAt lkGadgets (aenvOf tv) (6*d + 7) (lkProgEnvP extra d W)
          (segB d W 0 d (2*d) 1 W 0 (2*d + W) 0 0 (2*d + W + 1))).toBaseCom
          (aenvOf tv) (2*d + W + 2^d) (lkProgEnvP extra d W) 0 = some C
        ∧ ∀ ρ, c_eval C ρ
            = c_eval (segChanG (2*d + W + 2^d) 0 d
                (leafFamT (2*d + W + 2^d) W (2*d) 1 W 0 tv) d (2*d + W) (2*d + W + 1) 0) ρ := by
  obtain ⟨-, C, hC, hCe⟩ :=
    segB_lowering_gen d W 0 d (2*d) 1 W 0 (2*d + W) 0 0 (2*d + W + 1) (2*d + W + 2^d)
      (lkProgEnvP extra d W) (aenvOf tv)
  exact ⟨C, hC, hCe⟩

/-! ## §4 THE `X(ctlW)` HEAD, LOWERED -/

theorem X_head_toBaseCom (aenv : ArrEnv) (env : VarEnv) (dim n : Nat) :
    (Circ.X (.lit n)).toBaseCom aenv dim env 0 = some (Com.embedU (BaseUCom.X n)) := by
  show some (Com.embedU (BaseUCom.X (0 + n))) = _
  rw [Nat.zero_add]

/-! ## §5 ★★★★★★★ `lkupC_split_generic` — THE DELIVERABLE -/

/-- ★★★★★★★ **`LookupGeneric.lkupC_split` AT A SYMBOLIC DEPTH.**

At `d = 1` `lkupC_split` pins `lkupC = Com.useq (Com.embedU (BaseUCom.X 4)) lkupTail` by `rfl`
against the REAL lowering.  This is the same statement with every numeral replaced by its
parameter: `lookup`'s OWN elaborate-then-lower is `X(ctlW)` in front of the SEGMENT channel `C`,
and `C` is the channel `SegCohAssemble` §7 proves the three rows about (`segChanG` at the packed
leaf family).  No hypothesis on `d`, on `W`, or on the table. -/
theorem lkupC_split_generic (extra : VarEnv) (d W : Nat) (tv : ℕ → ℕ) :
    ∃ C : BaseCom (2*d + W + 2^d),
      (elabAt lkGadgets (aenvOf tv) (6*d + 7) (lkProgEnvP extra d W)
          (segB d W 0 d (2*d) 1 W 0 (2*d + W) 0 0 (2*d + W + 1))).toBaseCom
          (aenvOf tv) (2*d + W + 2^d) (lkProgEnvP extra d W) 0 = some C
        ∧ (elabAt lkGadgets (aenvOf tv) (6*d + 10) (lkProgEnvP extra d W) lkProgC).toBaseCom
            (aenvOf tv) (2*d + W + 2^d) (lkProgEnvP extra d W) 0
          = some (Com.useq (Com.embedU (BaseUCom.X (2*d + W))) C)
        ∧ ∀ ρ, c_eval C ρ
            = c_eval (segChanG (2*d + W + 2^d) 0 d
                (leafFamT (2*d + W + 2^d) W (2*d) 1 W 0 tv) d (2*d + W) (2*d + W + 1) 0) ρ := by
  obtain ⟨C, hC, hCe⟩ := lkProgTail_lowering extra d W tv
  refine ⟨C, hC, ?_, hCe⟩
  rw [lkProgC_elab_gen]
  exact FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq (2*d + W + 2^d) (aenvOf tv)
    (lkProgEnvP extra d W) 0 _ _ _ C
    (X_head_toBaseCom (aenvOf tv) (lkProgEnvP extra d W) (2*d + W + 2^d) (2*d + W)) hC

/-! ## §5b ★★★★★★ THE SPLIT AT AN **ARBITRARY** LAYOUT

★ Nothing in §2–§5 needed the packed layout: the peel is `rfl` at any `addrBase/ancBase/posBase/
posStride/ctlW`, and `segB_lowering_gen` has no layout hypothesis either.  So the channel identity
— the part `SegCohAssemble` §10 does NOT have — is available at the general layout already; what
§10's residual is missing is the SPEC side, not this.

⚠ AND THE PROGRAM PINS `cb`.  §10's residual quantifies `cb` with `ct < cb`; the `lookup` PROGRAM
does not — the reader injects `cb = ctlW + 1` (§2), so the program's instance of the residual is
the one at `cb = ct + 1`, which satisfies `ct < cb` outright. -/

/-- the file's seven `params`, at an ARBITRARY layout. -/
def lkProgEnv (extra : VarEnv) (d W addrB ancB posB posS ct : Nat) : VarEnv :=
  ("d", d) :: ("W", W) :: ("addrBase", addrB) :: ("ancBase", ancB) :: ("posBase", posB) ::
  ("posStride", posS) :: ("ctlW", ct) :: extra

theorem lkProgEnvP_is_lkProgEnv (extra : VarEnv) (d W : Nat) :
    lkProgEnvP extra d W = lkProgEnv extra d W 0 d (2*d) 1 (2*d + W) := rfl

/-- ★★★★★★ **THE PEEL AT AN ARBITRARY LAYOUT** — same `rfl`, and the `cb` literal it produces is
    `ct + 1` at every layout, never the `0` the source line writes. -/
theorem lkProgC_elab_general (aenv : ArrEnv) (extra : VarEnv)
    (d W addrB ancB posB posS ct : Nat) :
    elabAt lkGadgets aenv (6*d + 10) (lkProgEnv extra d W addrB ancB posB posS ct) lkProgC
      = Circ.seq (Circ.X (.lit ct))
          (elabAt lkGadgets aenv (6*d + 7) (lkProgEnv extra d W addrB ancB posB posS ct)
            (segB d W addrB ancB posB posS W 0 ct 0 0 (ct + 1))) := rfl

/-- ★★★★★★ **`lkupC_split_generic` AT AN ARBITRARY LAYOUT AND AN ARBITRARY `dim`.** -/
theorem lkupC_split_at_a_general_layout (extra : VarEnv)
    (d W addrB ancB posB posS ct dim : Nat) (tv : ℕ → ℕ) :
    ∃ C : BaseCom dim,
      (elabAt lkGadgets (aenvOf tv) (6*d + 7) (lkProgEnv extra d W addrB ancB posB posS ct)
          (segB d W addrB ancB posB posS W 0 ct 0 0 (ct + 1))).toBaseCom
          (aenvOf tv) dim (lkProgEnv extra d W addrB ancB posB posS ct) 0 = some C
        ∧ (elabAt lkGadgets (aenvOf tv) (6*d + 10)
              (lkProgEnv extra d W addrB ancB posB posS ct) lkProgC).toBaseCom
            (aenvOf tv) dim (lkProgEnv extra d W addrB ancB posB posS ct) 0
          = some (Com.useq (Com.embedU (BaseUCom.X ct)) C)
        ∧ ∀ ρ, c_eval C ρ
            = c_eval (segChanG dim addrB ancB (leafFamT dim W posB posS W 0 tv)
                d ct (ct + 1) 0) ρ := by
  obtain ⟨-, C, hC, hCe⟩ :=
    segB_lowering_gen d W addrB ancB posB posS W 0 ct 0 0 (ct + 1) dim
      (lkProgEnv extra d W addrB ancB posB posS ct) (aenvOf tv)
  refine ⟨C, hC, ?_, hCe⟩
  rw [lkProgC_elab_general]
  exact FormalRV.Shor.ProgramAdapters.CircBaseComBridge.toBaseCom_seq dim (aenvOf tv)
    (lkProgEnv extra d W addrB ancB posB posS ct) 0 _ _ _ C
    (X_head_toBaseCom (aenvOf tv) (lkProgEnv extra d W addrB ancB posB posS ct) dim ct) hC

/-! ## §6 ★★★★★★★ THE ROW, AGAINST `lookup`'s OWN LOWERING -/

/-- ★★★★★★★ **THE `lookup` ROW OF `40_Lookup.prog`, AT A SYMBOLIC DEPTH AND AN ARBITRARY Nat
TABLE, ABOUT THE CHANNEL THE PROGRAM ITSELF LOWERS TO.**

`SegCohAssemble.lookup_row_generic_at_packed_layout` produced the row for a HAND-BUILT channel
`Com.useq (Com.embedU (BaseUCom.X (2d+W))) C`; the `∃ C … = some C` it carries is about the
CALLEE's elaborate.  Here the `= some …` is about `lkProgC` — the parse of the `program lookup`
block — so the row is about `lookup`'s own compilation.

⚠ NAMING: NOT `_correct`.  Generic in `d`, `W` (up to the evaluator's fuel `64`) and in the table,
but the LAYOUT is still the packed one (`SegCohAssemble` §10's residual is unchanged by this
file). -/
theorem lookup_row_generic_against_its_own_lowering (extra : VarEnv) (d W : Nat)
    (tf : ℕ → ℂ) (tv : ℕ → ℕ) (htf : ∀ k, tf k = ((tv k : Nat):ℂ)) (hW : W + 2 ≤ 64) :
    ∃ C : BaseCom (2*d + W + 2^d),
      (elabAt lkGadgets (aenvOf tv) (6*d + 10) (lkProgEnvP extra d W) lkProgC).toBaseCom
          (aenvOf tv) (2*d + W + 2^d) (lkProgEnvP extra d W) 0 = some C
        ∧ specTriple lkLookupReq lkDefs 64 (segCtxG d W W 0 tf) (2*d + W + 2^d) C := by
  have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
  obtain ⟨C, -, hprog, hCe⟩ := lkupC_split_generic extra d W tv
  refine ⟨Com.useq (Com.embedU (BaseUCom.X (2*d + W))) C, hprog, ?_⟩
  exact FormalRV.QParamSpec.CorpusLookup.SegToCoh.lookup_row_of_lkSeg_row_generic lkDefs 64
    (2*d + W + 2^d) (2*d + W) (segCtxG d W W 0 tf) C
    FormalRV.QParamSpec.CorpusLookup.SegToCoh.lkDefs_u_fresh (by norm_num) (by omega)
    (segCtxG_ctlW d W W 0 tf) (segCtxG_tOff d W W 0 tf) (segCtxG_base d W W 0 tf)
    (lkSeg_row_generic_of_residual d W W 0 tf C
      (lkSegResidualG_holds_packed d W tf tv htf hW C hCe))

/-! ## §7 ⚠⚠ THE CONTROLS -/

/-- ★★★★★ **THE GENERIC SPLIT REPRODUCES THE SHIPPED `d = 1` PIN, ON THE NOSE.**
    `6*1 + 10 = 16` is `LookupD1`'s own fuel; `2*1 + 2 + 2^1 = 6` is its own `dim`;
    `lkProgEnvP [] 1 2` is its own `envL`; and the right-hand side is `LookupGeneric.lkupTail`,
    which is `lkupC` minus its `X(4)`.  So `C` above is not a degenerate witness. -/
theorem lkupC_split_generic_is_the_d1_pin :
    (elabAt lkGadgets (aenvOf (fun k => k + 1)) (6*1 + 10) (lkProgEnvP [] 1 2) lkProgC).toBaseCom
        (aenvOf (fun k => k + 1)) (2*1 + 2 + 2^1) (lkProgEnvP [] 1 2) 0
      = some (Com.useq (Com.embedU (BaseUCom.X 4)) LookupGeneric.lkupTail) := rfl

/-- …and the whole thing is `LookupD1.lkupC`, the `Option.get` of the ACTUAL lowering. -/
theorem lkupC_split_generic_is_lkupC :
    (elabAt lkGadgets (aenvOf (fun k => k + 1)) (6*1 + 10) (lkProgEnvP [] 1 2) lkProgC).toBaseCom
        (aenvOf (fun k => k + 1)) (2*1 + 2 + 2^1) (lkProgEnvP [] 1 2) 0
      = some LookupD1.lkupC := rfl

/-- ⚠ **THE FUEL `6d + 10` IS TIGHT AT `d = 1`** — one less and the term is not ground.
    (`LookupD1.lkup_ground_fuel`, restated at the generic env by `lkProgEnvP_is_envL`.) -/
theorem lkProgC_fuel_is_tight_at_d1 :
    isGround (elabAt lkGadgets (aenvOf (fun k => k + 1)) (6*1 + 9) (lkProgEnvP [] 1 2) lkProgC)
        = false
      ∧ isGround (elabAt lkGadgets (aenvOf (fun k => k + 1)) (6*1 + 10) (lkProgEnvP [] 1 2)
          lkProgC) = true := ⟨rfl, rfl⟩

/-- ★ **THE RECURSION REALLY RUNS THROUGH THE PROGRAM** — at `d = 3` with the NON-CONSTANT table
    `tvNC`, `lkProgC`'s elaborate is ground and writes `2^3 - 1 = 7` distinct record wires.  So the
    `∃ C` is not satisfied by a `cskip`, and the two `call` levels are really being crossed. -/
theorem lkProgC_at_d3_really_unrolls :
    (FormalRV.QParamSpec.CorpusLookup.ListDriverLane.recLits
        (elabAt lkGadgets (aenvOf tvNC) (6*3 + 10) (lkProgEnvP [] 3 2) lkProgC)).length = 2 ^ 3 - 1
      ∧ isGround (elabAt lkGadgets (aenvOf tvNC) (6*3 + 10) (lkProgEnvP [] 3 2) lkProgC)
          = true := ⟨by decide, by decide⟩

/-- ⚠ and the record wires it writes are the band `[cb, cb + 2^d - 2] = [9, 10, ..., 15]` at
    `d = 3, W = 2` — i.e. `cb = 2*3 + 2 + 1 = 9`, the INJECTED record base, not `0`. -/
theorem lkProgC_at_d3_records_from_cb :
    FormalRV.QParamSpec.CorpusLookup.ListDriverLane.recLits
        (elabAt lkGadgets (aenvOf tvNC) (6*3 + 10) (lkProgEnvP [] 3 2) lkProgC)
      = [9, 10, 11, 12, 13, 14, 15] := by decide

/-- ★★★★★ **THE WITNESS `C` IS PINNED, NOT MERELY EXISTENTIAL** — at `d = 1` any `C` satisfying
    the middle conjunct of `lkupC_split_generic` IS `LookupGeneric.lkupTail`. -/
theorem lkupC_split_generic_witness_at_d1 (C : BaseCom (2*1 + 2 + 2^1))
    (h : (elabAt lkGadgets (aenvOf (fun k => k + 1)) (6*1 + 10) (lkProgEnvP [] 1 2)
            lkProgC).toBaseCom (aenvOf (fun k => k + 1)) (2*1 + 2 + 2^1) (lkProgEnvP [] 1 2) 0
        = some (Com.useq (Com.embedU (BaseUCom.X (2*1 + 2))) C)) :
    C = LookupGeneric.lkupTail := by
  rw [lkupC_split_generic_is_the_d1_pin] at h
  injection h with h1
  injection h1 with _ h3
  exact h3.symm

/-! ## §8 THE AXIOM AUDIT -/

#print axioms lkProgEnvP_is_not_segEnvP
#print axioms lkProgEnvP_is_lkProgEnv
#print axioms lkProgC_elab_general
#print axioms lkupC_split_at_a_general_layout
#print axioms lkupC_split_generic_witness_at_d1
#print axioms lkProgEnvP_is_envL
#print axioms lkProgC_elab_gen
#print axioms lkProgC_cb_is_ctlW_succ
#print axioms the_source_line_cb_zero_is_a_different_term
#print axioms lkProgC_tail_is_the_segEnvP_target
#print axioms lkProgTail_lowering
#print axioms X_head_toBaseCom
#print axioms lkupC_split_generic
#print axioms lookup_row_generic_against_its_own_lowering
#print axioms lkupC_split_generic_is_the_d1_pin
#print axioms lkupC_split_generic_is_lkupC
#print axioms lkProgC_fuel_is_tight_at_d1
#print axioms lkProgC_at_d3_really_unrolls
#print axioms lkProgC_at_d3_records_from_cb

end FormalRV.QParamSpec.CorpusLookup.LookupChannel
