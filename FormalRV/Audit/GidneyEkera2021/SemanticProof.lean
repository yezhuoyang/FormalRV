/-
  FormalRV.Audit.GidneyEkera2021.SemanticProof — ★★★★★ **GE2021's `assumes`/`ensures` COLUMN,
  GADGET BY GADGET, AS THE PARSE OF `60_GE2021.prog`.**

  ⚠ REBUILD MARKER 2026-08-25/a: a `.prog` edit does NOT invalidate this olean (lake does not track
  `.prog`, and `touch` does not help — it hashes content).  After editing `60_GE2021.prog`, change
  THIS file or every constant below silently keeps the OLD parse.

  ## ★★★ WHAT THIS FILE IS

  The SEMANTIC half of the audit, beside `ResourceProof.lean`'s COST half and on the same
  canonical path.  Two lemma shapes per row and nothing else:

    `<g>_lower`   : `(elabAt geGadgets … (Circ.call "<g>" …)).toBaseCom … = some <C>`
                    -- the parsed CALL lowers to a NAMED `BaseCom`
    `<g>_correct` : `specTriple <parsedReq> geDefs <fuel> <ctx> dim <C>`
                    -- …and that `BaseCom` satisfies the PARSED block

  ⚠⚠ **THE OBLIGATION IS THE PARSE.**  Every `specTriple` below is applied to a
  `qparmspec_def` constant read off `60_GE2021.prog` by the elaborator — never to a `SpecBlock`
  written in Lean.  A row that restated the block in Lean would prove the same mathematics beside
  the artifact and say nothing about it.

  ## ★★ NOTHING IS RE-DERIVED

  `FormalRV/QParamSpec/Corpus/Rail.lean` is the whole calculus: §4 `specTriple_of_basis_relabel`
  is the driver, §2's `c_eval_x_basis` is the gate. This file contributes no semantics.

  ## ⚠⚠ WHAT IS AND IS NOT PROVED HERE — said before any coverage number

  `specTriple` is the `assumes ⟹ ensures` column ONLY.  `outcomes` is a SEPARATE obligation
  (`Meaning.specOutcomes`, the Born read-off) and is proved for nothing here; `resource` is
  `ResourceProof.lean`'s.  A row below closes ONE of a block's four columns.

  ⚠ `specTriple` is PHASE-BLIND (`spectriple-is-phase-blind`), so a row that closes here has said
  nothing about a global phase.  None of the rows below carries one.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Corpus.Rail
import FormalRV.QParamSpec.QParamFromProg
import FormalRV.QParamSpec.FromProg
import FormalRV.QParamSpec.QParamBinding

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParam (elabAt)
-- ⚠ `c_eval` is `FormalRV.Framework.BaseCom.c_eval`; without this open every mention of it in a
--   `show` becomes an unknown identifier rather than a shape mismatch.
open FormalRV.Framework.BaseCom

/-! ## §1 THE FILE, BOUND — every constant is the elaborator reading the artifact off disk -/

prog_env geGadgets from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
qparmspec_defs geDefs from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"

qparmspec_def geHoldCtrlReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog" for "holdCtrl"

/-- ★ The shape of the file, pinned, so a drifting `.prog` moves this line rather than leaving the
constants above silently rebound.  ⚠ Same number `ResourceProof.lean` pins — deliberately, so the
two halves of the audit cannot come to be about different files. -/
theorem geGadgets_count : geGadgets.length = 35 := rfl

/-! ## §1b ★★★★★★ THE `Nat` MODEL OF `xorBitAt` AND `copyWindow` — the arithmetic half of
`copyWindowTo`, with NO parse in it

★ Written first and kept separate on purpose: these are statements about `Nat`, so they can be read
and checked without any of the `.prog` machinery, and a fuel-bookkeeping mistake in the value chain
(§3) cannot silently change what they say.

    define xorBitAt(x, p, v)  = x%2^p + 2^p*(bit(x, p) ⊕ v) + 2^(p+1)*(x >> (p+1))
    define copyWindow(0,   f, w, yBase, j, addrBase) = f
    define copyWindow(n+1, f, w, yBase, j, addrBase) =
             xorBitAt(copyWindow(n, …), copyTgt(addrBase, n), bit(f, copySrc(w, yBase, j, n)))

⚠ `xorBitAt` is "x with bit p replaced by `x_p ⊕ v`" written out in ARITHMETIC, and the three
summands occupy DISJOINT bit ranges — below `p`, exactly `p`, and above `p`.  That is the whole
content, and `Nat.testBit_two_pow_mul_add` is the primitive that reads it. -/

/-- ★ `bit` is 0 or 1 — the bound every `xorBitAt` step needs. -/
theorem bitN_lt_two (x k : Nat) : bitN x k < 2 := by
  unfold bitN; cases Nat.testBit x k <;> decide

/-- the `.prog`'s `xorBitAt`, as a `Nat` function.  ⚠ Transcribed operator-for-operator, NOT
simplified to `x ^^^ (v * 2^p)` — the row must be about what the artifact says. -/
def xorBitAtN (x p v : Nat) : Nat :=
  x % 2^p + 2^p * (Nat.xor (bitN x p) v) + 2^(p+1) * (x >>> (p+1))

/-- ★ the regrouping that makes the three summands one `2^p * _ + lo`, which is the shape
`Nat.testBit_two_pow_mul_add` consumes. -/
theorem xorBitAtN_group (x p v : Nat) :
    xorBitAtN x p v = 2^p * (Nat.xor (bitN x p) v + 2 * (x >>> (p+1))) + x % 2^p := by
  unfold xorBitAtN
  have h : (2:Nat)^(p+1) = 2^p * 2 := by rw [pow_succ]
  rw [h]; ring

/-- ★★★★★ **`xorBitAt` TOUCHES BIT `p` AND NOTHING ELSE** — the off-bit half. -/
theorem testBit_xorBitAtN_off (x p v q : Nat) (hv : v < 2) (hq : q ≠ p) :
    Nat.testBit (xorBitAtN x p v) q = Nat.testBit x q := by
  have hb : Nat.xor (bitN x p) v < 2 := by
    unfold bitN; cases Nat.testBit x p <;> interval_cases v <;> decide
  rw [xorBitAtN_group,
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt x (Nat.two_pow_pos p)) q]
  by_cases hlt : q < p
  · rw [if_pos hlt, Nat.testBit_mod_two_pow]
    simp [hlt]
  · rw [if_neg hlt]
    have hgt : p + 1 ≤ q := by omega
    -- above `p` the value is the shifted tail, and the shift composes
    rw [show Nat.xor (bitN x p) v + 2 * (x >>> (p+1))
           = 2^1 * (x >>> (p+1)) + Nat.xor (bitN x p) v from by ring,
        Nat.testBit_two_pow_mul_add _ (by simpa using hb) (q - p)]
    rw [if_neg (by omega), Nat.testBit_shiftRight]
    congr 1
    omega

/-- ★★★★★ …and the AT-bit half: bit `p` becomes `x_p ⊕ v`. -/
theorem testBit_xorBitAtN_at (x p v : Nat) (hv : v < 2) :
    Nat.testBit (xorBitAtN x p v) p = xor (Nat.testBit x p) (decide (v = 1)) := by
  have hb : Nat.xor (bitN x p) v < 2 := by
    unfold bitN; cases Nat.testBit x p <;> interval_cases v <;> decide
  rw [xorBitAtN_group,
      Nat.testBit_two_pow_mul_add _ (Nat.mod_lt x (Nat.two_pow_pos p)) p,
      if_neg (by omega),
      show Nat.xor (bitN x p) v + 2 * (x >>> (p+1))
         = 2^1 * (x >>> (p+1)) + Nat.xor (bitN x p) v from by ring,
      Nat.testBit_two_pow_mul_add _ (by simpa using hb) (p - p),
      if_pos (by omega)]
  unfold bitN
  cases hx : Nat.testBit x p <;> interval_cases v <;> simp [Nat.testBit] <;> decide

/-- the `.prog`'s `copyWindow`, as a `Nat` function.  ⚠ The recursion variable is the FIRST
argument and counts trips, exactly as the `define`'s `0` / `n+1` split does. -/
def copyWindowN (f w yBase j addrBase : Nat) : Nat → Nat
  | 0     => f
  | n + 1 => xorBitAtN (copyWindowN f w yBase j addrBase n) (addrBase + n)
               (bitN f (yBase + j * w + n))

/-- ★★★★★★ **WHAT `copyWindow` DOES TO EACH WIRE** — and it is the whole mathematical content of
the row.  Trip `i` XORs source bit `i` into target wire `addrBase + i`; every other wire is
untouched.

⚠ THE DISJOINTNESS `requires` IS LOAD-BEARING HERE AND NOWHERE ELSE: without it a later trip could
read a wire an earlier trip had already written, and `f`'s bit would not be the source. -/
theorem testBit_copyWindowN_off (f w yBase j addrBase : Nat) :
    ∀ (n q : Nat), (∀ i, i < n → q ≠ addrBase + i) →
      Nat.testBit (copyWindowN f w yBase j addrBase n) q = Nat.testBit f q := by
  intro n
  induction n with
  | zero => intro q _; rfl
  | succ m ih =>
      intro q hq
      show Nat.testBit (xorBitAtN (copyWindowN f w yBase j addrBase m) (addrBase + m) _) q = _
      rw [testBit_xorBitAtN_off _ _ _ _ (bitN_lt_two f _) (hq m (by omega))]
      exact ih q (fun i hi => hq i (by omega))

theorem testBit_copyWindowN_at (f w yBase j addrBase : Nat) :
    ∀ (n i : Nat), i < n →
      Nat.testBit (copyWindowN f w yBase j addrBase n) (addrBase + i)
        = xor (Nat.testBit f (addrBase + i)) (Nat.testBit f (yBase + j * w + i)) := by
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ m ih =>
      intro i hi
      show Nat.testBit (xorBitAtN (copyWindowN f w yBase j addrBase m) (addrBase + m)
             (bitN f (yBase + j * w + m))) (addrBase + i) = _
      by_cases him : i = m
      · subst him
        rw [testBit_xorBitAtN_at _ _ _ (bitN_lt_two f _),
            -- the accumulated value still carries `f`'s bit at the target, because earlier trips
            -- wrote only targets `addrBase + i'` with `i' < i`
            testBit_copyWindowN_off f w yBase j addrBase i (addrBase + i)
              (fun i' hi' => by omega)]
        unfold bitN
        cases Nat.testBit f (yBase + j * w + i) <;> simp
      · have hne : addrBase + i ≠ addrBase + m := by omega
        rw [testBit_xorBitAtN_off _ _ _ _ (bitN_lt_two f _) hne]
        exact ih i (by omega)

/-! ## §2 `holdCtrl` — ONE `X`, NO BINDER

The whole block, as parsed:

    gadget holdCtrl[q: ctrl + 1](ctrl):
      X(ctrl)

    spec holdCtrl:
      requires  ctrl < dim
      assumes   {{ |0⟩_q[ctrl] }}
      ensures   {{ |1⟩_q[ctrl] }}

★ It is the smallest genuine triple in the three papers: no binder, one wire, one gate.  It is
here FIRST because everything above it in the difficulty order reuses this exact skeleton —
`_lower` by `rfl` at a stated fuel, then §4's driver fed one basis action. -/

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**, so a block with only an
`assumes` is an obligation nobody can discharge.  This says the block below is a real target. -/
theorem geHoldCtrlReq_is_a_full_triple :
    (geHoldCtrlReq.assumes.isSome && geHoldCtrlReq.ensures.isSome) = true := rfl

theorem geHoldCtrlReq_names_its_unit : geHoldCtrlReq.unit = "holdCtrl" := rfl

/-- ★★ …and the two assertions are the ones this file's proof is about, PINNED against the parse.
⚠ Not decoration: §4's driver takes `hA`/`hE` as `rfl`, and a `.prog` edit that changed `|0⟩` to
`|+⟩` would silently move the driver onto a writer whose `isBasisWriter` is FALSE.  This line
breaks first. -/
theorem geHoldCtrlReq_assertions :
    geHoldCtrlReq.assumes
        = some { ket := .w (.ketConst false (.one .q (.var "ctrl"))) }
      ∧ geHoldCtrlReq.ensures
        = some { ket := .w (.ketConst true (.one .q (.var "ctrl"))) }
      ∧ geHoldCtrlReq.binders = [] :=
  ⟨rfl, rfl, rfl⟩

/-! ### §2a THE CIRCUIT — the parsed CALL, lowered

⚠⚠ THE FUEL IS PART OF THE STATEMENT, AND `F+1` IS NOT ENOUGH — measured, not guessed.  A `.call`
consumes one level and the LEAF consumes another (`Elab.elab_X` fires at `f+1`), so a one-gate
gadget lowers at `F+2`.  At `F+1` the body sits UN-ELABORATED at symbolic fuel and the `rfl` fails
with a metavariable mismatch that points at the call, not at the gate.  `CorpusArithCuccaro`'s
`ccMajCell_lower` is the same arithmetic at `F+4` (call + two `seq` + leaf). -/

theorem holdCtrl_lower (dim cw F : Nat) (env venv : List (String × Nat)) :
    (elabAt geGadgets [] (F+2) env
        (Circ.call "holdCtrl" [GExpr.lit cw] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.embedU (BaseUCom.X cw)) := by
  have h : (elabAt geGadgets [] (F+2) env
      (Circ.call "holdCtrl" [GExpr.lit cw] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (Com.embedU (BaseUCom.X (0 + cw))) := rfl
  rw [h, Nat.zero_add]

/-! ### §2b THE ROW — §4's driver, fed one basis action

★ The action is `update _ cw true`: the `assumes` writes `false` on wire `cw`, `X` flips it, and
the `ensures` reads `true` there.  That is the ENTIRE content of the row; the driver discharges
the matrix algebra and the projector support. -/

/-- ★★★★ **`holdCtrl` MEETS ITS PARSED `assumes`/`ensures`.**

⚠ `hlook` is what ties the block's variable name to the wire the circuit touches.  Without it the
row would be about `SExpr.var "ctrl"` evaluated in an arbitrary context — and an unbound name
evaluates to `0`, i.e. the row would silently be about wire 0 (`specFreeName` vacuity). -/
theorem holdCtrl_correct (F dim cw : Nat) (c : Ctx)
    (hlook : c.lookupVar "ctrl" = ((cw : ℕ) : ℂ)) (hdim : cw < dim) :
    specTriple geHoldCtrlReq geDefs F c dim (Com.embedU (BaseUCom.X cw)) := by
  have hw : Band.wires geDefs F c (Band.one Space.q (SExpr.var "ctrl")) = [cw] :=
    wires_one_q geDefs F c (SExpr.var "ctrl") cw (valN_var _ _ _ _ _ hlook)
  -- the assignment the `assumes` writer names, and what it reads on `cw`.
  set g : BasisFn := basisOf geDefs F c (.ketConst false (.one .q (.var "ctrl"))) (fun _ => false)
    with hg
  have hgcw : g cw = false := by
    simp [hg, basisOf, hw, setAt]
  refine specTriple_of_basis_relabel geHoldCtrlReq geDefs F c dim _ _ _
    (fun _ => update g cw true) rfl rfl rfl rfl ?_
  show (∀ p ∈ writerCells geDefs F c (.ketConst true (.one .q (.var "ctrl"))),
          p.1 < dim ∧ (update g cw true) p.1 = p.2)
       ∧ c_eval (Com.embedU (BaseUCom.X cw)) (pureOf dim g) = pureOf dim (update g cw true)
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hw, List.zipIdx, List.map_cons, List.map_nil,
               List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨hdim, by simp [update]⟩
  · have := c_eval_x_basis dim cw hdim g
    rw [hgcw] at this
    simpa [pureOf] using this

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  `holdCtrl_correct` takes two hypotheses; a row whose
hypotheses were unsatisfiable would be green and empty (`unsatisfiable-hypothesis-passes-every-gate`).
This discharges both at the LIBRARY context — `ctxOf` of the block's own parse — so the witness is
not a hand-built `Ctx` chosen to make the lookup work. -/
theorem holdCtrl_meets_its_spec (F dim cw : Nat) (hdim : cw < dim) :
    specTriple geHoldCtrlReq geDefs F (ctxOf geHoldCtrlReq dim [("ctrl", cw)]) dim
      (Com.embedU (BaseUCom.X cw)) :=
  holdCtrl_correct F dim cw _ (by simp [ctxOf, natEnv, Ctx.lookupVar]) hdim

/-- ★ …and the CIRCUIT half at the same instance: the object the row is about IS what the parsed
call lowers to.  ⚠ Stated separately on purpose — `holdCtrl_correct` alone would be a claim about
a `BaseCom` that nothing connects to `60_GE2021.prog`. -/
theorem holdCtrl_spec_is_about_the_parsed_call (F dim cw : Nat) (hdim : cw < dim)
    (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt geGadgets [] (F+2) env
          (Circ.call "holdCtrl" [GExpr.lit cw] MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple geHoldCtrlReq geDefs F (ctxOf geHoldCtrlReq dim [("ctrl", cw)]) dim C :=
  ⟨_, holdCtrl_lower dim cw F env venv, holdCtrl_meets_its_spec F dim cw hdim⟩

/-- ⚠ …and the hypothesis IS inhabited, at a concrete width. -/
theorem holdCtrl_is_satisfiable :
    ∃ C : BaseCom 4,
      (elabAt geGadgets [] 2 [] (Circ.call "holdCtrl" [GExpr.lit 3] MapExpr.idM)).toBaseCom
          [] 4 [] 0 = some C
      ∧ specTriple geHoldCtrlReq geDefs 0 (ctxOf geHoldCtrlReq 4 [("ctrl", 3)]) 4 C :=
  holdCtrl_spec_is_about_the_parsed_call 0 4 3 (by omega) [] []

end FormalRV.Audit.GidneyEkera2021.SemanticProof
