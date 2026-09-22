/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaroChain — ★★★★★★
  **THE REMAINING FIFTEEN RESOURCE COLUMNS OF `FormalRV/Arithmetic/Cuccaro/cuccaro.prog`.**

  ★ WHAT THIS FILE CLOSES.  `CorpusArithResource` closed the three ALL-LITERAL cuccaro rows
  (`ccMAJ`, `ccUMA`, `ccMAJinv`); `CorpusArithResourceCuccaro` closed five parametric ones
  (`ccUmaChainRev`, `ccMajChainInv`, `ccPrepareConstRead`, `ccPrepareMaskedConstRead`,
  `ccSubConstReverseOnly`).  This file closes the OTHER FIFTEEN — the whole modular-arithmetic
  cascade from `ccMajChain` up to `ccCtrlModAddConst` — and with it `cuccaro.prog`'s resource
  column is COMPLETE: 23 gadgets, 23 discharged `specCostOK`s.

  ## ⚠⚠⚠ §8 OF THE SIBLING FILE IS STALE, AND THAT IS THE FINDING

  `CorpusArithResourceCuccaro` §8 records **"FOURTEEN of the twenty cuccaro rows are blocked, and
  ALL FOURTEEN are blocked by ONE hole"** — the missing `unrollHead` cost rule, said to be reachable
  only through `FormalRV.QParam.ExI.cost?_unrollHead`, whose module does not compile on HEAD.

  **NONE OF THAT IS TRUE ANY MORE, AND TWO OF THE FOURTEEN WERE ALREADY PROVED WHEN IT WAS
  WRITTEN.**  Measured, not argued:

    * `CorpusArithResourceSmall.cost_unrollHead_const` (`:631`) IS the head-first cost rule.  It is
      derived from `ledger_unrollHead_const` (`:596`) in that same file, so it does **not** import
      `ExI_Adder` and the red edge is irrelevant to it.
    * `CorpusArithResourceSmall.ccMajChain_cost` (`:713`) and `ccAdder_cost` (`:736`) are the
      finished cost lemmas for two of the fourteen, at abstract `n`, abstract base and abstract
      fuel.  They were written for the five `runway.prog` rows and nobody told the Cuccaro lane.
    * ⚠ They are stated over `orwG` — `runway.prog`'s `prog_env`.  `runway.prog` line 1 is
      `use ../Cuccaro/cuccaro.prog`, and `use` SPLICES TEXTUALLY, so `elabAt` on the `ccMajChain`
      subtree is DEFEQ across the two envs and both lemmas transport by `rfl` at symbolic width,
      symbolic base and symbolic fuel.  §1 below is that transport and it is three lines.

  So the hole was never fourteen rows deep.  Once `ccMajChain` and `ccAdder` are in hand the other
  thirteen are `cost_seq` compositions of lemmas that already existed — which is exactly what §8's
  own dependency table predicted would happen.  ★ THE HABIT THAT FOUND IT: `grep` for the missing
  lemma's STATEMENT before quoting a refusal.

  ## ⚠ AND EVERY ONE OF THE FIFTEEN DECLARED BLOCKS IS RIGHT

  All fifteen were priced through `Circ.cost?` at two or more parameter points with DIFFERENT
  popcounts before a line of proof was written; every one AGREES with `cuccaro.prog`.  No `.prog`
  line was touched.  §14 pins the measured points as theorems so that stays true.

  ## THE SIX PIECES, AND THE TWO CONSOLIDATIONS

  Each row carries `_resource_is_the_parse` (`rfl`, read out with `#eval repr`),
  `_resource_is_not_empty`, `_cost`, `_specCostOK`, `_refutes_a_wrong_clifford` at an ARBITRARY
  `Cost` plus an inhabited instance, and `#print axioms`.  Fifteen copies of that would be
  ~1500 lines of near-identical text, so two things are factored out ONCE:

    * §2 — the SIX `clifford` SHAPES.  Every row's `clifford` line is one of six SExpr trees over
      `m*bits`, a literal, and `popc(bits, ·)` at either a bare parameter or `2^bits − p`.  Six
      value lemmas cover all fifteen.
    * §3 — `refutes_clifford_of_value`, ONE negative-control driver.  Given the block's `clifford`
      entry and its value, it refuses every `Cost` that disagrees.  Fifteen refutations become
      fifteen one-liners, and the driver is stated over an ARBITRARY `SpecBlock` so it is the
      rail, not a copy.

  ⚠⚠ `specCostOK` CONSTRAINS FIVE KEYS — toffoli / t / clifford / rot / meas.  `depth`,
  `toffdepth`, `ops`, `qubits` dispatch to `True`.  The `trivial`s are one per line so that stays
  visible: those keys are DECORATION, not claims.

  ⚠ NO LOOP INDUCTION IS WRITTEN HERE.  The only loops in this cascade are inside `ccMajChain`,
  `ccUmaChainRev`, `ccMajChainInv`, `ccPrepareConstRead` and `ccPrepareMaskedConstRead`, and all
  five are already priced elsewhere.  Everything in this file is `cost_seq`, `elab_ite_true`, or a
  citation.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean, and `touch` does not either
  (lake hashes content).  After editing `cuccaro.prog`, change THIS file or the `rfl`-pinned
  parses below silently keep the OLD text.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro
import FormalRV.Arithmetic.Corpus.CorpusArithResourceSmall
open FormalRV.QParamSpec.BasisCostAlgebra

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisRail

namespace FormalRV.QParamSpec.CorpusArithResourceCuccaroChain

open FormalRV.QParamSpec.CorpusArithResource (cucG cucGD)
open FormalRV.QParamSpec.CorpusArithResourceCuccaro
  (popc_value_gen cuc_popc_lookup cuc_bit_lookup
   ccPrepC_cost_G ccPrepM_cost_G ccMajChainInv_cost_G ccUmaChainRev_cost_G)
open FormalRV.QParamSpec.BasisCostAlgebra (popcN cost_seq cost_add_eq)

/-! ## §1 ★★★★★★ THE TRANSPORT — `ccMajChain` AND `ccAdder`, FROM THE `runway.prog` LANE

★★ THIS IS THE WHOLE "BLOCKER".  `CorpusArithResourceSmall` proved both lemmas over `orwG`
because the five runway rows could not be stated without them.  `runway.prog` opens with
`use ../Cuccaro/cuccaro.prog`, `use` is FILE INCLUSION, and `elabAt` literalises arguments and
then looks the callee up by name — so the elaborated `ccMajChain` subtree is the SAME `Circ` under
either env and the transport is `rfl`.

⚠ THIS IS NOT A RE-PROOF AND MUST NEVER BECOME ONE.  If a future edit makes these fail, the right
repair is at `CorpusArithResourceSmall`, not a second head-first induction here — §8 of the
sibling file already rejected writing one, for the right reason, and that judgement stands even
though its premise was wrong. -/

/-- ★★★★★ `ccMajChain` COSTS `n` TOFFOLI / `7n` T / `2n` CLIFFORD, over `cuccaro.prog`'s OWN env.
    Cited verbatim from the runway lane; the two environments are joined by `use`. -/
theorem ccMajChain_cost (N B F : Nat) (eenv lenv : VarEnv) :
    Circ.cost? lenv [] (elabAt cucG [] (F+8) eenv
        (Circ.call "ccMajChain" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
      = some { t := 7*N, toff := N, cliff := 2*N, rot := 0, meas := 0 } :=
  FormalRV.QParamSpec.CorpusArithResourceSmall.ccMajChain_cost N B F eenv lenv []

/-- ★★★★★ `ccAdder` COSTS `2n` / `14n` / `4n`, over `cuccaro.prog`'s own env. -/
theorem ccAdder_cost (N B F : Nat) (eenv lenv : VarEnv) :
    Circ.cost? lenv [] (elabAt cucG [] (F+9) eenv
        (Circ.call "ccAdder" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
      = some { t := 14*N, toff := 2*N, cliff := 4*N, rot := 0, meas := 0 } :=
  FormalRV.QParamSpec.CorpusArithResourceSmall.ccAdder_cost N B F eenv lenv []

/-! ## §2 ★★★★★ THE SIX `clifford` SHAPES, AS VALUES

★ Every `clifford` line in `cuccaro.prog`'s cascade is built from three pieces: `m * bits`, a bare
literal, and `popc(bits, ·)` at either a parameter or `2^bits − parameter`.  The six lemmas below
cover all fifteen rows.  Nothing here is new mathematics — `valN_*` is `BasisRail` §8 and
`popc_value_gen` is the sibling file's §1; what is new is that the fifteen rows now share ONE
value path instead of fifteen.

⚠⚠ THE FUEL IS `F+2` WHEREVER A `popc` APPEARS.  `popc`'s body calls `bit`, so one unit enters
`popc` and a second enters `bit`; a row stated at `F+1` would bottom out inside the `Σ` and read
`0` at every summand — a well-typed FALSE claim, silently.  The `popc`-free rows (§4, §5) are
stated at arbitrary fuel and that difference is real, not cosmetic.

⚠⚠ `SExpr.sub` IS TRUE SUBTRACTION OVER ℂ AND `Cost.cliff` IS ℕ.  They agree only under
`p ≤ 2^bits`, which is exactly what every `2^bits − p` row's own `requires` carries (`N ≤ 2^bits`,
`cst < N`).  `hle` below IS that hypothesis; a version without it would be FALSE, not merely
unprovable, and the failure would be silent. -/

/-- `bits`, as the `.prog` writes it. -/
abbrev bitsE : SExpr := SExpr.var "bits"

/-- `m * bits`. -/
abbrev linE (m : Nat) : SExpr := SExpr.mul (SExpr.lit m) bitsE

/-- `popc(bits, e)`. -/
abbrev popcE (e : SExpr) : SExpr := SExpr.app "popc" [bitsE, e]

/-- `2^bits − v`. -/
abbrev subE (v : String) : SExpr := SExpr.sub (SExpr.pow (SExpr.lit 2) bitsE) (SExpr.var v)

/-- §2.1 `m * bits`. -/
theorem v_lin (F : Nat) (c : Ctx) (B m : Nat) (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) :
    SExpr.evalF cucGD F c (linE m) = ((m * B : Nat) : ℂ) :=
  valN_mul cucGD F c _ _ m B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb)

/-- §2.2 `2^bits − v`, under the row's own `v ≤ 2^bits`. -/
theorem v_sub (F : Nat) (c : Ctx) (B V : Nat) (v : String)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hv : c.lookupVar v = ((V : ℕ) : ℂ))
    (hle : V ≤ 2^B) :
    SExpr.evalF cucGD F c (subE v) = ((2^B - V : Nat) : ℂ) :=
  valN_sub cucGD F c _ _ (2^B) V
    (valN_pow cucGD F c _ _ 2 B (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hb))
    (valN_var _ _ _ _ _ hv) hle

/-- §2.3 `popc(bits, v)` at a bare parameter. -/
theorem v_popc (F : Nat) (c : Ctx) (B V : Nat) (v : String)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hv : c.lookupVar v = ((V : ℕ) : ℂ)) :
    SExpr.evalF cucGD (F+2) c (popcE (SExpr.var v)) = ((popcN V B : Nat) : ℂ) :=
  popc_value_gen cucGD cuc_popc_lookup cuc_bit_lookup F c _ _ B V
    (valN_var _ _ _ _ _ hb) (valN_var _ _ _ _ _ hv)

/-- §2.4 `popc(bits, 2^bits − v)`. -/
theorem v_popc_sub (F : Nat) (c : Ctx) (B V : Nat) (v : String)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hv : c.lookupVar v = ((V : ℕ) : ℂ))
    (hle : V ≤ 2^B) :
    SExpr.evalF cucGD (F+2) c (popcE (subE v)) = ((popcN (2^B - V) B : Nat) : ℂ) :=
  popc_value_gen cucGD cuc_popc_lookup cuc_bit_lookup F c _ _ B (2^B - V)
    (valN_var _ _ _ _ _ hb) (v_sub (F+1) c B V v hb hv hle)

/-- §2.5 SHAPE A — `(m * bits) + (k * popc(bits, v))`.  `ccAddConst`, `ccCondAdd`. -/
theorem v_A (F : Nat) (c : Ctx) (B V m k : Nat) (v : String)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hv : c.lookupVar v = ((V : ℕ) : ℂ)) :
    SExpr.evalF cucGD (F+2) c
        (SExpr.add (linE m) (SExpr.mul (SExpr.lit k) (popcE (SExpr.var v))))
      = ((m*B + k * popcN V B : Nat) : ℂ) :=
  valN_add cucGD (F+2) c _ _ (m*B) (k * popcN V B)
    (v_lin (F+2) c B m hb)
    (valN_mul cucGD (F+2) c _ _ k (popcN V B) (valN_lit _ _ _ _) (v_popc F c B V v hb hv))

/-- §2.6 SHAPE B — `(m * bits) + (k * popc(bits, 2^bits − v))`.  `ccSubConst`, `ccCondSub`. -/
theorem v_B (F : Nat) (c : Ctx) (B V m k : Nat) (v : String)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hv : c.lookupVar v = ((V : ℕ) : ℂ))
    (hle : V ≤ 2^B) :
    SExpr.evalF cucGD (F+2) c
        (SExpr.add (linE m) (SExpr.mul (SExpr.lit k) (popcE (subE v))))
      = ((m*B + k * popcN (2^B - V) B : Nat) : ℂ) :=
  valN_add cucGD (F+2) c _ _ (m*B) (k * popcN (2^B - V) B)
    (v_lin (F+2) c B m hb)
    (valN_mul cucGD (F+2) c _ _ k (popcN (2^B - V) B) (valN_lit _ _ _ _)
      (v_popc_sub F c B V v hb hv hle))

/-- §2.7 SHAPE C — `(m * bits) + popc(bits, 2^bits − v)`, the UNSCALED popcount.
    `ccCompareConstForward` is the only row with a bare `popc` term and that is not an accident:
    it is the only one that reads the constant ONCE instead of preparing and unpreparing it. -/
theorem v_C (F : Nat) (c : Ctx) (B V m : Nat) (v : String)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hv : c.lookupVar v = ((V : ℕ) : ℂ))
    (hle : V ≤ 2^B) :
    SExpr.evalF cucGD (F+2) c (SExpr.add (linE m) (popcE (subE v)))
      = ((m*B + popcN (2^B - V) B : Nat) : ℂ) :=
  valN_add cucGD (F+2) c _ _ (m*B) (popcN (2^B - V) B)
    (v_lin (F+2) c B m hb) (v_popc_sub F c B V v hb hv hle)

/-- §2.8 SHAPE D — `(m * bits) + j + (k * popc(bits, 2^bits − v))`.
    `ccCompareConst` (`v = N`), `ccCtrlCompareConst` (`v = cst`), `ccBoundedReduce` (`v = M`). -/
theorem v_D (F : Nat) (c : Ctx) (B V m j k : Nat) (v : String)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hv : c.lookupVar v = ((V : ℕ) : ℂ))
    (hle : V ≤ 2^B) :
    SExpr.evalF cucGD (F+2) c
        (SExpr.add (SExpr.add (linE m) (SExpr.lit j))
          (SExpr.mul (SExpr.lit k) (popcE (subE v))))
      = ((m*B + j + k * popcN (2^B - V) B : Nat) : ℂ) :=
  valN_add cucGD (F+2) c _ _ (m*B + j) (k * popcN (2^B - V) B)
    (valN_add cucGD (F+2) c _ _ (m*B) j (v_lin (F+2) c B m hb) (valN_lit _ _ _ _))
    (valN_mul cucGD (F+2) c _ _ k (popcN (2^B - V) B) (valN_lit _ _ _ _)
      (v_popc_sub F c B V v hb hv hle))

/-- §2.9 SHAPE E — `(m * bits) + j + (k₁ * popc(bits, cst)) + (k₂ * popc(bits, 2^bits − N))`.
    `ccModAddSkeleton`, `ccModAddDirty`. -/
theorem v_E (F : Nat) (c : Ctx) (B C NN m j k₁ k₂ : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hle : NN ≤ 2^B) :
    SExpr.evalF cucGD (F+2) c
        (SExpr.add
          (SExpr.add (SExpr.add (linE m) (SExpr.lit j))
            (SExpr.mul (SExpr.lit k₁) (popcE (SExpr.var "cst"))))
          (SExpr.mul (SExpr.lit k₂) (popcE (subE "N"))))
      = ((m*B + j + k₁ * popcN C B + k₂ * popcN (2^B - NN) B : Nat) : ℂ) :=
  valN_add cucGD (F+2) c _ _ (m*B + j + k₁ * popcN C B) (k₂ * popcN (2^B - NN) B)
    (valN_add cucGD (F+2) c _ _ (m*B + j) (k₁ * popcN C B)
      (valN_add cucGD (F+2) c _ _ (m*B) j (v_lin (F+2) c B m hb) (valN_lit _ _ _ _))
      (valN_mul cucGD (F+2) c _ _ k₁ (popcN C B) (valN_lit _ _ _ _) (v_popc F c B C "cst" hb hc)))
    (valN_mul cucGD (F+2) c _ _ k₂ (popcN (2^B - NN) B) (valN_lit _ _ _ _)
      (v_popc_sub F c B NN "N" hb hn hle))

/-- §2.10 SHAPE F — SHAPE E plus `(k₃ * popc(bits, 2^bits − cst))`.
    `ccModAddClean`, `ccModAddCleanGate`, `ccCtrlModAddConst`.

    ★ THAT THE SAME TREE SERVES ALL THREE IS THE POINT: `ccModAddCleanGate` is `ccModAddClean` at a
    fixed wire layout and `ccCtrlModAddConst` is its controlled cousin, and all three carry
    IDENTICAL `resource` lines — which the measured columns of §12/§13 confirm rather than assume. -/
theorem v_F (F : Nat) (c : Ctx) (B C NN m j k₁ k₂ k₃ : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ))
    (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hleN : NN ≤ 2^B) (hleC : C ≤ 2^B) :
    SExpr.evalF cucGD (F+2) c
        (SExpr.add
          (SExpr.add
            (SExpr.add (SExpr.add (linE m) (SExpr.lit j))
              (SExpr.mul (SExpr.lit k₁) (popcE (SExpr.var "cst"))))
            (SExpr.mul (SExpr.lit k₂) (popcE (subE "N"))))
          (SExpr.mul (SExpr.lit k₃) (popcE (subE "cst"))))
      = ((m*B + j + k₁ * popcN C B + k₂ * popcN (2^B - NN) B
            + k₃ * popcN (2^B - C) B : Nat) : ℂ) :=
  valN_add cucGD (F+2) c _ _
    (m*B + j + k₁ * popcN C B + k₂ * popcN (2^B - NN) B) (k₃ * popcN (2^B - C) B)
    (v_E F c B C NN m j k₁ k₂ hb hc hn hleN)
    (valN_mul cucGD (F+2) c _ _ k₃ (popcN (2^B - C) B) (valN_lit _ _ _ _)
      (v_popc_sub F c B C "cst" hb hc hleC))

/-! ## §3 ⚠⚠ THE NEGATIVE-CONTROL DRIVER — ONE LEMMA, FIFTEEN CONTROLS

★★★★★ Everything else in this file shows the block is SATISFIED by the priced cost.  Only a
refutation shows the column can REJECT, and a column that cannot reject is green and dead.

★ THE DRIVER IS OVER AN ARBITRARY `SpecBlock`, so it is a rail rather than a copy: hand it the
block's `clifford` entry, that entry's VALUE, and any `Cost` whose `cliff` differs, and it refuses.
The fifteen rows below each spend it twice — once at an arbitrary `Cost` (the general claim) and
once at a concrete one (so the general claim is INHABITED and not a statement about an empty set).

⚠ `clifford` IS THE RIGHT KEY TO CONTROL ON.  It is the only one of the five that is
DATA-DEPENDENT in this cascade — `toffoli`/`t` are functions of `bits` alone, `rot`/`meas` are `0`.
A control on `rot` would pass for the wrong reason. -/

/-- ★★★★★★ **THE REFUTATION DRIVER.**  ⚠ The type ascription on `h2` is what REDUCES
    `specCostOK`'s `match` on the literal key — without it the `have` is stuck and the proof
    fails with a goal that looks like a unification bug. -/
theorem refutes_clifford_of_value {b : SpecBlock} {e : SExpr} {F : Nat} {c : Ctx} {v : Nat}
    (hmem : (ResKey.clifford, e) ∈ b.resource)
    (hval : SExpr.evalF cucGD F c e = ((v : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ v) :
    ¬ specCostOK b cucGD F c k := by
  intro h
  have h2 : ((k.cliff : ℕ) : ℤ) = toI (SExpr.evalF cucGD F c e) := h _ _ hmem
  rw [← toI_of_natCast_eq (m := v) hval] at h2
  exact hk (by exact_mod_cast h2)

/-- ⚠⚠ AND THE DRIVER ITSELF IS NOT VACUOUS.  Without this, `refutes_clifford_of_value` could be
    a lemma about an unsatisfiable `hmem` and every control below would be a statement about
    nothing.  `ccPrepareConstRead`'s block really does carry a `clifford` entry. -/
theorem the_driver_has_an_inhabited_hypothesis :
    ∃ e : SExpr, (ResKey.clifford, e)
      ∈ FormalRV.QParamSpec.CorpusArithResourceCuccaro.rPrepC.resource :=
  ⟨SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"], by
    rw [FormalRV.QParamSpec.CorpusArithResourceCuccaro.ccPrepareConstRead_resource_is_the_parse]
    simp⟩

#print axioms refutes_clifford_of_value
#print axioms the_driver_has_an_inhabited_hypothesis


/-! ## §4 `ccMajChain` — the head-first chain

⚠ NOTE THE FUEL: arbitrary `F`, not `F+2`.  This row's `resource` line names no `define`, so no
fuel is spent entering `popc`.  Where a row DOES name one the statement changes and §2 says why. -/

qparmspec_def rMajChain from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccMajChain"

theorem ccMajChain_resource_is_the_parse :
    rMajChain.resource
      = [(ResKey.toffoli, SExpr.var "n"),
         (ResKey.t, SExpr.mul (SExpr.lit 7) (SExpr.var "n")),
         (ResKey.clifford, SExpr.mul (SExpr.lit 2) (SExpr.var "n")),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.depth, SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 1)),
         (ResKey.toffdepth, SExpr.var "n"),
         (ResKey.ops, SExpr.mul (SExpr.lit 3) (SExpr.var "n")),
         (ResKey.qubits, SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 1))] := rfl

theorem ccMajChain_resource_is_not_empty : rMajChain.resource ≠ [] := by
  rw [ccMajChain_resource_is_the_parse]; simp

theorem ccMajChain_specCostOK (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) :
    specCostOK rMajChain cucGD F c { t := 7*N, toff := N, cliff := 2*N, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccMajChain_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := N) (valN_var _ _ _ _ _ hn)
  · exact toI_of_natCast_eq (m := 7*N)
      (valN_mul cucGD F c _ _ 7 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
  · exact toI_of_natCast_eq (m := 2*N)
      (valN_mul cucGD F c _ _ 2 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `depth`     is NOT a `specCostOK` key
  · trivial   -- ⚠ `toffdepth` is NOT a `specCostOK` key
  · trivial   -- ⚠ `ops`       is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits`    is NOT a `specCostOK` key

theorem ccMajChain_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 2*N) :
    ¬ specCostOK rMajChain cucGD F c k :=
  refutes_clifford_of_value
    (by rw [ccMajChain_resource_is_the_parse]; simp)
    (valN_mul cucGD F c _ _ 2 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn)) k hk

theorem ccMajChain_refutes_five_at_two (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK rMajChain cucGD F c { cliff := 5 } :=
  ccMajChain_refutes_a_wrong_clifford F c 2 hn { cliff := 5 } (by decide)

#print axioms ccMajChain_specCostOK
#print axioms ccMajChain_refutes_a_wrong_clifford


/-! ## §5 `ccAdder` — the two chains in sequence -/

qparmspec_def rAdder from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccAdder"

theorem ccAdder_resource_is_the_parse :
    rAdder.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) (SExpr.var "n")),
         (ResKey.t, SExpr.mul (SExpr.lit 14) (SExpr.var "n")),
         (ResKey.clifford, SExpr.mul (SExpr.lit 4) (SExpr.var "n")),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.depth, SExpr.add (SExpr.mul (SExpr.lit 5) (SExpr.var "n")) (SExpr.lit 1)),
         (ResKey.toffdepth, SExpr.mul (SExpr.lit 2) (SExpr.var "n")),
         (ResKey.ops, SExpr.mul (SExpr.lit 6) (SExpr.var "n")),
         (ResKey.qubits, SExpr.add (SExpr.mul (SExpr.lit 2) (SExpr.var "n")) (SExpr.lit 1))] := rfl

theorem ccAdder_resource_is_not_empty : rAdder.resource ≠ [] := by
  rw [ccAdder_resource_is_the_parse]; simp

theorem ccAdder_specCostOK (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) :
    specCostOK rAdder cucGD F c { t := 14*N, toff := 2*N, cliff := 4*N, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccAdder_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*N)
      (valN_mul cucGD F c _ _ 2 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
  · exact toI_of_natCast_eq (m := 14*N)
      (valN_mul cucGD F c _ _ 14 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
  · exact toI_of_natCast_eq (m := 4*N)
      (valN_mul cucGD F c _ _ 4 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial
  · trivial
  · trivial

theorem ccAdder_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 4*N) :
    ¬ specCostOK rAdder cucGD F c k :=
  refutes_clifford_of_value
    (by rw [ccAdder_resource_is_the_parse]; simp)
    (valN_mul cucGD F c _ _ 4 N (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hn)) k hk

theorem ccAdder_refutes_five_at_two (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK rAdder cucGD F c { cliff := 5 } :=
  ccAdder_refutes_a_wrong_clifford F c 2 hn { cliff := 5 } (by decide)

/-- The exact checked cost of the paper's two-bit Cuccaro instance. -/
theorem ccAdder_two_bit_cost :
    Circ.cost? [] [] (elabAt cucG [] 9 []
        (Circ.call "ccAdder" [GExpr.lit 2, GExpr.lit 0] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 8, rot := 0, meas := 0 } := by
  simpa using ccAdder_cost 2 0 0 [] []

#print axioms ccAdder_specCostOK
#print axioms ccAdder_refutes_a_wrong_clifford
#print axioms ccAdder_two_bit_cost


/-! ## §6 ★★★★★ `ccAddConst` — `prep ⨾ ccAdder ⨾ prep`, THE FIRST COMPOSITE

★ THE FUEL ARITHMETIC, ONCE, BECAUSE EVERY ROW BELOW REPEATS IT.  `elab_call_idM` spends ONE unit
entering the call, and `elab_seq` spends ONE PER NESTING LEVEL of the right-nested body.  A
`k`-statement body from outer fuel `f` therefore lands statement `i` at `f − 1 − i` for
`i < k − 1`, and the LAST TWO both at `f − (k − 1)`.  Here `k = 3` and the deepest citation is
`ccAdder_cost`, which needs `F+9`, so the row is stated at `F+12`.

⚠ STATED IN A GENERAL `cE` — that is not decoration.  `ccSubConst`'s body passes
`(2^bits) − N`, an EXPRESSION, so a literal-only lemma could not be cited there. -/

qparmspec_def rAddConst from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccAddConst"

theorem ccAddConst_resource_is_the_parse :
    rAddConst.resource
      = [(ResKey.toffoli, linE 2), (ResKey.t, linE 14),
         (ResKey.clifford,
           SExpr.add (linE 4) (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.add (linE 6) (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 1))] := rfl

theorem ccAddConst_resource_is_not_empty : rAddConst.resource ≠ [] := by
  rw [ccAddConst_resource_is_the_parse]; simp

/-- ★★★★★ **THE PRICED PARSE**, at an ARBITRARY constant EXPRESSION `cE`. -/
theorem ccAddConst_cost_G (F B BA : Nat) (cE : GExpr) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+12) env
        (Circ.call "ccAddConst" [GExpr.lit B, GExpr.lit BA, cE] MapExpr.idM))
      = some { t := 14*B, toff := 2*B, cliff := 4*B + 2 * popcN (cE.eval env []) B,
               rot := 0, meas := 0 } := by
  show (Circ.seq
      (elabAt cucG [] (F+10) env (Circ.call "ccPrepareConstRead"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit (cE.eval env [])] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+9) env (Circ.call "ccAdder"
          [GExpr.lit B, GExpr.lit BA] MapExpr.idM))
        (elabAt cucG [] (F+9) env (Circ.call "ccPrepareConstRead"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit (cE.eval env [])] MapExpr.idM)))).costN? 0 env []
      = _
  refine Eq.trans (cost_seq
    (ccPrepC_cost_G (F+2) env (GExpr.lit B) (GExpr.lit BA) (GExpr.lit (cE.eval env [])))
    (cost_seq (ccAdder_cost B BA F env env)
      (ccPrepC_cost_G (F+1) env (GExpr.lit B) (GExpr.lit BA)
        (GExpr.lit (cE.eval env []))))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  and_intros <;> first | trivial | omega

theorem ccAddConst_cost (F B BA C : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+12) env
        (Circ.call "ccAddConst" [GExpr.lit B, GExpr.lit BA, GExpr.lit C] MapExpr.idM))
      = some { t := 14*B, toff := 2*B, cliff := 4*B + 2 * popcN C B, rot := 0, meas := 0 } :=
  ccAddConst_cost_G F B BA (GExpr.lit C) env

theorem ccAddConst_specCostOK (F : Nat) (c : Ctx) (B C : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ)) :
    specCostOK rAddConst cucGD (F+2) c
      { t := 14*B, toff := 2*B, cliff := 4*B + 2 * popcN C B, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccAddConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*B) (v_lin (F+2) c B 2 hb)
  · exact toI_of_natCast_eq (m := 14*B) (v_lin (F+2) c B 14 hb)
  · exact toI_of_natCast_eq (m := 4*B + 2 * popcN C B) (v_A F c B C 4 2 "cst" hb hc)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- ⚠ `ops`    is NOT a `specCostOK` key
  · trivial   -- ⚠ `qubits` is NOT a `specCostOK` key

theorem ccAddConst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ 4*B + 2 * popcN C B) :
    ¬ specCostOK rAddConst cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccAddConst_resource_is_the_parse]; simp)
    (v_A F c B C 4 2 "cst" hb hc) k hk

/-- ⚠ INHABITED at `bits = 4`, `cst = 5`: the true `clifford` is `16 + 2·2 = 20`. -/
theorem ccAddConst_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rAddConst cucGD (F+2) c { cliff := 5 } :=
  ccAddConst_refutes_a_wrong_clifford F c 4 5 hb hc { cliff := 5 } (by decide)

#print axioms ccAddConst_specCostOK
#print axioms ccAddConst_refutes_a_wrong_clifford


/-! ## §7 `ccSubConst` — `ccAddConst` at `2^bits − N`, and the ℕ-MONUS BOUNDARY

⚠⚠ The cost side's argument is `GExpr.sub`, which is ℕ MONUS; the `resource` line's is
`SExpr.sub`, which is TRUE subtraction over ℂ.  They agree only under `N ≤ 2^bits` — the row's own
`requires`.  §2's `hle` is that hypothesis and §2.2 is where it is spent. -/

qparmspec_def rSubConst from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccSubConst"

theorem ccSubConst_resource_is_the_parse :
    rSubConst.resource
      = [(ResKey.toffoli, linE 2), (ResKey.t, linE 14),
         (ResKey.clifford, SExpr.add (linE 4) (SExpr.mul (SExpr.lit 2) (popcE (subE "N")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.add (linE 6) (SExpr.mul (SExpr.lit 2) (popcE (subE "N")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 1))] := rfl

theorem ccSubConst_resource_is_not_empty : rSubConst.resource ≠ [] := by
  rw [ccSubConst_resource_is_the_parse]; simp

/-- ⚠⚠ **THE INTERMEDIATE STEP MUST LAND ON A `Circ.seq`, NOT ON ANOTHER `Circ.call`.**  The
    obvious proof — unfold one level to `ccAddConst` and cite `ccAddConst_cost_G` — TIMES OUT at
    200 000 heartbeats, and the reason is worth recording: an `elabAt … (call …)` on the RIGHT of
    the defeq is itself reducible, so `isDefEq` whnfs it too and walks the whole
    `ccAddConst → ccAdder → ccMajChain` expansion instead of matching structurally.  Unfolding TWO
    levels to the three-statement body gives both sides a `Circ.seq` head, the match is
    constructor-wise, and the check is cheap.  ⚠ `ccCondSub_cost` has the same shape for the same
    reason; both were measured, not guessed.

    ★ The `cst` argument arrives ALREADY EVALUATED — `elab_call_idM` literalises before it
    substitutes — so the inner `prep` calls carry `2^B − NN` as a `GExpr.lit`, and the ℕ-monus is
    fixed at that point rather than under the ℂ-valued `resource` line. -/
theorem ccSubConst_cost (F B BA NN : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+13) env
        (Circ.call "ccSubConst" [GExpr.lit B, GExpr.lit BA, GExpr.lit NN] MapExpr.idM))
      = some { t := 14*B, toff := 2*B, cliff := 4*B + 2 * popcN (2^B - NN) B,
               rot := 0, meas := 0 } := by
  show (Circ.seq
      (elabAt cucG [] (F+10) env (Circ.call "ccPrepareConstRead"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit (2^B - NN)] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+9) env (Circ.call "ccAdder"
          [GExpr.lit B, GExpr.lit BA] MapExpr.idM))
        (elabAt cucG [] (F+9) env (Circ.call "ccPrepareConstRead"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit (2^B - NN)] MapExpr.idM)))).costN? 0 env []
      = _
  refine Eq.trans (cost_seq
    (ccPrepC_cost_G (F+2) env (GExpr.lit B) (GExpr.lit BA) (GExpr.lit (2^B - NN)))
    (cost_seq (ccAdder_cost B BA F env env)
      (ccPrepC_cost_G (F+1) env (GExpr.lit B) (GExpr.lit BA)
        (GExpr.lit (2^B - NN))))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  and_intros <;> first | trivial | omega

theorem ccSubConst_specCostOK (F : Nat) (c : Ctx) (B NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ))
    (hle : NN ≤ 2^B) :
    specCostOK rSubConst cucGD (F+2) c
      { t := 14*B, toff := 2*B, cliff := 4*B + 2 * popcN (2^B - NN) B, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccSubConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*B) (v_lin (F+2) c B 2 hb)
  · exact toI_of_natCast_eq (m := 14*B) (v_lin (F+2) c B 14 hb)
  · exact toI_of_natCast_eq (m := 4*B + 2 * popcN (2^B - NN) B) (v_B F c B NN 4 2 "N" hb hn hle)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccSubConst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ))
    (hle : NN ≤ 2^B) (k : Cost) (hk : k.cliff ≠ 4*B + 2 * popcN (2^B - NN) B) :
    ¬ specCostOK rSubConst cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccSubConst_resource_is_the_parse]; simp)
    (v_B F c B NN 4 2 "N" hb hn hle) k hk

/-- ⚠ INHABITED at `bits = 4`, `N = 5`: `16 + 2·popc(4, 11) = 16 + 6 = 22`. -/
theorem ccSubConst_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rSubConst cucGD (F+2) c { cliff := 5 } :=
  ccSubConst_refutes_a_wrong_clifford F c 4 5 hb hn (by decide) { cliff := 5 } (by decide)

#print axioms ccSubConst_specCostOK
#print axioms ccSubConst_refutes_a_wrong_clifford


/-! ## §8 `ccCompareConstForward` — `prep ⨾ ccMajChain`, the UNSCALED popcount row -/

qparmspec_def rCmpFwd from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccCompareConstForward"

theorem ccCompareConstForward_resource_is_the_parse :
    rCmpFwd.resource
      = [(ResKey.toffoli, bitsE), (ResKey.t, linE 7),
         (ResKey.clifford, SExpr.add (linE 2) (popcE (subE "N"))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.add (linE 3) (popcE (subE "N"))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 1))] := rfl

theorem ccCompareConstForward_resource_is_not_empty : rCmpFwd.resource ≠ [] := by
  rw [ccCompareConstForward_resource_is_the_parse]; simp

theorem ccCompareConstForward_cost (F B BA NN : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+10) env
        (Circ.call "ccCompareConstForward" [GExpr.lit B, GExpr.lit BA, GExpr.lit NN]
          MapExpr.idM))
      = some { t := 7*B, toff := B, cliff := 2*B + popcN (2^B - NN) B,
               rot := 0, meas := 0 } := by
  show (Circ.seq
      (elabAt cucG [] (F+8) env (Circ.call "ccPrepareConstRead"
        [GExpr.lit B, GExpr.lit BA,
         GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit NN)] MapExpr.idM))
      (elabAt cucG [] (F+8) env (Circ.call "ccMajChain"
        [GExpr.lit B, GExpr.lit BA] MapExpr.idM))).costN? 0 env [] = _
  refine Eq.trans (cost_seq
    (ccPrepC_cost_G F env (GExpr.lit B) (GExpr.lit BA)
      (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit NN)))
    (ccMajChain_cost B BA F env env)) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  and_intros <;> first | trivial | omega

theorem ccCompareConstForward_specCostOK (F : Nat) (c : Ctx) (B NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ))
    (hle : NN ≤ 2^B) :
    specCostOK rCmpFwd cucGD (F+2) c
      { t := 7*B, toff := B, cliff := 2*B + popcN (2^B - NN) B, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccCompareConstForward_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := B) (valN_var _ _ _ _ _ hb)
  · exact toI_of_natCast_eq (m := 7*B) (v_lin (F+2) c B 7 hb)
  · exact toI_of_natCast_eq (m := 2*B + popcN (2^B - NN) B) (v_C F c B NN 2 "N" hb hn hle)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccCompareConstForward_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ))
    (hle : NN ≤ 2^B) (k : Cost) (hk : k.cliff ≠ 2*B + popcN (2^B - NN) B) :
    ¬ specCostOK rCmpFwd cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccCompareConstForward_resource_is_the_parse]; simp)
    (v_C F c B NN 2 "N" hb hn hle) k hk

/-- ⚠ INHABITED at `bits = 4`, `N = 5`: `8 + popc(4, 11) = 8 + 3 = 11`. -/
theorem ccCompareConstForward_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rCmpFwd cucGD (F+2) c { cliff := 5 } :=
  ccCompareConstForward_refutes_a_wrong_clifford F c 4 5 hb hn (by decide) { cliff := 5 }
    (by decide)

#print axioms ccCompareConstForward_specCostOK
#print axioms ccCompareConstForward_refutes_a_wrong_clifford


/-! ## §9 `ccCompareConst` — FOUR statements, and the `+1` is the bare `CX`

★ The `+ 1` in `(4 * bits) + 1 + (2 * popc(…))` is not slack: it is the single `CX(base+2*bits,
flag)` that copies the comparison bit out before the chain is uncomputed.  The proof spends it as
a `have`, never as an inline `(rfl : T)` — ⚠ an inline ascription inside `refine` lets `refine`
solve the implicit from the GOAL, and a defeq-but-unreduced term then reaches `omega`. -/

qparmspec_def rCmp from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccCompareConst"

theorem ccCompareConst_resource_is_the_parse :
    rCmp.resource
      = [(ResKey.toffoli, linE 2), (ResKey.t, linE 14),
         (ResKey.clifford,
           SExpr.add (SExpr.add (linE 4) (SExpr.lit 1))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "N")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add (SExpr.add (linE 6) (SExpr.lit 1))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "N")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 2))] := rfl

theorem ccCompareConst_resource_is_not_empty : rCmp.resource ≠ [] := by
  rw [ccCompareConst_resource_is_the_parse]; simp

theorem ccCompareConst_cost (F B BA NN FL : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+12) env
        (Circ.call "ccCompareConst" [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL]
          MapExpr.idM))
      = some { t := 14*B, toff := 2*B, cliff := 4*B + 1 + 2 * popcN (2^B - NN) B,
               rot := 0, meas := 0 } := by
  have hcx : Circ.cost? env [] (elabAt cucG [] (F+9) env
      (Circ.CX (GExpr.add (GExpr.lit BA) (GExpr.mul (GExpr.lit 2) (GExpr.lit B)))
        (GExpr.lit FL))) = some ({ cliff := 1 } : Cost) := rfl
  show (Circ.seq
      (elabAt cucG [] (F+10) env (Circ.call "ccCompareConstForward"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit NN] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+9) env
          (Circ.CX (GExpr.add (GExpr.lit BA) (GExpr.mul (GExpr.lit 2) (GExpr.lit B)))
            (GExpr.lit FL)))
        (Circ.seq
          (elabAt cucG [] (F+8) env (Circ.call "ccMajChainInv"
            [GExpr.lit B, GExpr.lit BA] MapExpr.idM))
          (elabAt cucG [] (F+8) env (Circ.call "ccPrepareConstRead"
            [GExpr.lit B, GExpr.lit BA,
             GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit NN)]
            MapExpr.idM))))).costN? 0 env [] = _
  refine Eq.trans (cost_seq (ccCompareConstForward_cost F B BA NN env)
    (cost_seq hcx
      (cost_seq (ccMajChainInv_cost_G F env (GExpr.lit B) (GExpr.lit BA))
        (ccPrepC_cost_G F env (GExpr.lit B) (GExpr.lit BA)
          (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit NN)))))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  and_intros <;> first | trivial | omega

theorem ccCompareConst_specCostOK (F : Nat) (c : Ctx) (B NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ))
    (hle : NN ≤ 2^B) :
    specCostOK rCmp cucGD (F+2) c
      { t := 14*B, toff := 2*B, cliff := 4*B + 1 + 2 * popcN (2^B - NN) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccCompareConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*B) (v_lin (F+2) c B 2 hb)
  · exact toI_of_natCast_eq (m := 14*B) (v_lin (F+2) c B 14 hb)
  · exact toI_of_natCast_eq (m := 4*B + 1 + 2 * popcN (2^B - NN) B)
      (v_D F c B NN 4 1 2 "N" hb hn hle)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccCompareConst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ))
    (hle : NN ≤ 2^B) (k : Cost) (hk : k.cliff ≠ 4*B + 1 + 2 * popcN (2^B - NN) B) :
    ¬ specCostOK rCmp cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccCompareConst_resource_is_the_parse]; simp)
    (v_D F c B NN 4 1 2 "N" hb hn hle) k hk

/-- ⚠ INHABITED at `bits = 4`, `N = 5`: `16 + 1 + 2·3 = 23`. -/
theorem ccCompareConst_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rCmp cucGD (F+2) c { cliff := 5 } :=
  ccCompareConst_refutes_a_wrong_clifford F c 4 5 hb hn (by decide) { cliff := 5 } (by decide)

#print axioms ccCompareConst_specCostOK
#print axioms ccCompareConst_refutes_a_wrong_clifford


/-! ## §10 `ccCondAdd` — `ccAddConst` with the constant read through a CONTROL

⚠ THE `clifford` LINE IS THE SAME AS `ccAddConst`'S AND THAT IS CORRECT, NOT A COPY-PASTE.  The
masked read replaces each `X` by a `CX`; both are one Clifford, so the popcount term is unchanged
while the CIRCUIT is not.  The `qubits` key moves (`+1` for the control) and it is not a
`specCostOK` key — which is exactly the kind of difference the five-key restriction cannot see. -/

qparmspec_def rCondAdd from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccCondAdd"

theorem ccCondAdd_resource_is_the_parse :
    rCondAdd.resource
      = [(ResKey.toffoli, linE 2), (ResKey.t, linE 14),
         (ResKey.clifford,
           SExpr.add (linE 4) (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.add (linE 6) (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 2))] := rfl

theorem ccCondAdd_resource_is_not_empty : rCondAdd.resource ≠ [] := by
  rw [ccCondAdd_resource_is_the_parse]; simp

theorem ccCondAdd_cost_G (F B BA CT : Nat) (cE : GExpr) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+12) env
        (Circ.call "ccCondAdd" [GExpr.lit B, GExpr.lit BA, cE, GExpr.lit CT] MapExpr.idM))
      = some { t := 14*B, toff := 2*B, cliff := 4*B + 2 * popcN (cE.eval env []) B,
               rot := 0, meas := 0 } := by
  show (Circ.seq
      (elabAt cucG [] (F+10) env (Circ.call "ccPrepareMaskedConstRead"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit (cE.eval env []), GExpr.lit CT] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+9) env (Circ.call "ccAdder"
          [GExpr.lit B, GExpr.lit BA] MapExpr.idM))
        (elabAt cucG [] (F+9) env (Circ.call "ccPrepareMaskedConstRead"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit (cE.eval env []), GExpr.lit CT]
          MapExpr.idM)))).costN? 0 env [] = _
  refine Eq.trans (cost_seq
    (ccPrepM_cost_G (F+2) env (GExpr.lit B) (GExpr.lit BA) (GExpr.lit (cE.eval env []))
      (GExpr.lit CT))
    (cost_seq (ccAdder_cost B BA F env env)
      (ccPrepM_cost_G (F+1) env (GExpr.lit B) (GExpr.lit BA) (GExpr.lit (cE.eval env []))
        (GExpr.lit CT)))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  and_intros <;> first | trivial | omega

theorem ccCondAdd_cost (F B BA C CT : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+12) env
        (Circ.call "ccCondAdd" [GExpr.lit B, GExpr.lit BA, GExpr.lit C, GExpr.lit CT]
          MapExpr.idM))
      = some { t := 14*B, toff := 2*B, cliff := 4*B + 2 * popcN C B, rot := 0, meas := 0 } :=
  ccCondAdd_cost_G F B BA CT (GExpr.lit C) env

theorem ccCondAdd_specCostOK (F : Nat) (c : Ctx) (B C : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ)) :
    specCostOK rCondAdd cucGD (F+2) c
      { t := 14*B, toff := 2*B, cliff := 4*B + 2 * popcN C B, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccCondAdd_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*B) (v_lin (F+2) c B 2 hb)
  · exact toI_of_natCast_eq (m := 14*B) (v_lin (F+2) c B 14 hb)
  · exact toI_of_natCast_eq (m := 4*B + 2 * popcN C B) (v_A F c B C 4 2 "cst" hb hc)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccCondAdd_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ 4*B + 2 * popcN C B) :
    ¬ specCostOK rCondAdd cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccCondAdd_resource_is_the_parse]; simp)
    (v_A F c B C 4 2 "cst" hb hc) k hk

theorem ccCondAdd_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rCondAdd cucGD (F+2) c { cliff := 5 } :=
  ccCondAdd_refutes_a_wrong_clifford F c 4 5 hb hc { cliff := 5 } (by decide)

#print axioms ccCondAdd_specCostOK
#print axioms ccCondAdd_refutes_a_wrong_clifford


/-! ## §11 `ccCondSub` — `ccCondAdd` at `2^bits − N` -/

qparmspec_def rCondSub from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccCondSub"

theorem ccCondSub_resource_is_the_parse :
    rCondSub.resource
      = [(ResKey.toffoli, linE 2), (ResKey.t, linE 14),
         (ResKey.clifford, SExpr.add (linE 4) (SExpr.mul (SExpr.lit 2) (popcE (subE "N")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops, SExpr.add (linE 6) (SExpr.mul (SExpr.lit 2) (popcE (subE "N")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 2))] := rfl

theorem ccCondSub_resource_is_not_empty : rCondSub.resource ≠ [] := by
  rw [ccCondSub_resource_is_the_parse]; simp

theorem ccCondSub_cost (F B BA NN CT : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+13) env
        (Circ.call "ccCondSub" [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit CT]
          MapExpr.idM))
      = some { t := 14*B, toff := 2*B, cliff := 4*B + 2 * popcN (2^B - NN) B,
               rot := 0, meas := 0 } := by
  -- ⚠ TWO levels, for the reason recorded at `ccSubConst_cost`: stopping at the `ccCondAdd` call
  -- leaves a reducible `elabAt … (call …)` on the right and `isDefEq` walks the whole expansion.
  show (Circ.seq
      (elabAt cucG [] (F+10) env (Circ.call "ccPrepareMaskedConstRead"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit (2^B - NN), GExpr.lit CT] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+9) env (Circ.call "ccAdder"
          [GExpr.lit B, GExpr.lit BA] MapExpr.idM))
        (elabAt cucG [] (F+9) env (Circ.call "ccPrepareMaskedConstRead"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit (2^B - NN), GExpr.lit CT]
          MapExpr.idM)))).costN? 0 env [] = _
  refine Eq.trans (cost_seq
    (ccPrepM_cost_G (F+2) env (GExpr.lit B) (GExpr.lit BA) (GExpr.lit (2^B - NN))
      (GExpr.lit CT))
    (cost_seq (ccAdder_cost B BA F env env)
      (ccPrepM_cost_G (F+1) env (GExpr.lit B) (GExpr.lit BA) (GExpr.lit (2^B - NN))
        (GExpr.lit CT)))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  and_intros <;> first | trivial | omega

theorem ccCondSub_specCostOK (F : Nat) (c : Ctx) (B NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ))
    (hle : NN ≤ 2^B) :
    specCostOK rCondSub cucGD (F+2) c
      { t := 14*B, toff := 2*B, cliff := 4*B + 2 * popcN (2^B - NN) B, rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccCondSub_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*B) (v_lin (F+2) c B 2 hb)
  · exact toI_of_natCast_eq (m := 14*B) (v_lin (F+2) c B 14 hb)
  · exact toI_of_natCast_eq (m := 4*B + 2 * popcN (2^B - NN) B) (v_B F c B NN 4 2 "N" hb hn hle)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccCondSub_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ))
    (hle : NN ≤ 2^B) (k : Cost) (hk : k.cliff ≠ 4*B + 2 * popcN (2^B - NN) B) :
    ¬ specCostOK rCondSub cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccCondSub_resource_is_the_parse]; simp)
    (v_B F c B NN 4 2 "N" hb hn hle) k hk

theorem ccCondSub_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rCondSub cucGD (F+2) c { cliff := 5 } :=
  ccCondSub_refutes_a_wrong_clifford F c 4 5 hb hn (by decide) { cliff := 5 } (by decide)

#print axioms ccCondSub_specCostOK
#print axioms ccCondSub_refutes_a_wrong_clifford


/-! ## §12 `ccCtrlCompareConst` — FIVE statements, the deepest ordinary composite

⚠ THE `popc` IS AT `2^bits − cst`, NOT AT `cst`.  This row and `ccCompareConst` have the SAME
clifford SHAPE at DIFFERENT arguments, which is why §2.8 is parameterised by the variable name
rather than written twice.  A copy would have made a substitution error invisible. -/

qparmspec_def rCtrlCmp from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccCtrlCompareConst"

theorem ccCtrlCompareConst_resource_is_the_parse :
    rCtrlCmp.resource
      = [(ResKey.toffoli, linE 2), (ResKey.t, linE 14),
         (ResKey.clifford,
           SExpr.add (SExpr.add (linE 4) (SExpr.lit 1))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add (SExpr.add (linE 6) (SExpr.lit 1))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 3))] := rfl

theorem ccCtrlCompareConst_resource_is_not_empty : rCtrlCmp.resource ≠ [] := by
  rw [ccCtrlCompareConst_resource_is_the_parse]; simp

theorem ccCtrlCompareConst_cost (F B BA C CT FL : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+13) env
        (Circ.call "ccCtrlCompareConst"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit C, GExpr.lit CT, GExpr.lit FL] MapExpr.idM))
      = some { t := 14*B, toff := 2*B, cliff := 4*B + 1 + 2 * popcN (2^B - C) B,
               rot := 0, meas := 0 } := by
  have hcx : Circ.cost? env [] (elabAt cucG [] (F+9) env
      (Circ.CX (GExpr.add (GExpr.lit BA) (GExpr.mul (GExpr.lit 2) (GExpr.lit B)))
        (GExpr.lit FL))) = some ({ cliff := 1 } : Cost) := rfl
  show (Circ.seq
      (elabAt cucG [] (F+11) env (Circ.call "ccPrepareMaskedConstRead"
        [GExpr.lit B, GExpr.lit BA,
         GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit C),
         GExpr.lit CT] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+10) env (Circ.call "ccMajChain"
          [GExpr.lit B, GExpr.lit BA] MapExpr.idM))
        (Circ.seq
          (elabAt cucG [] (F+9) env
            (Circ.CX (GExpr.add (GExpr.lit BA) (GExpr.mul (GExpr.lit 2) (GExpr.lit B)))
              (GExpr.lit FL)))
          (Circ.seq
            (elabAt cucG [] (F+8) env (Circ.call "ccMajChainInv"
              [GExpr.lit B, GExpr.lit BA] MapExpr.idM))
            (elabAt cucG [] (F+8) env (Circ.call "ccPrepareMaskedConstRead"
              [GExpr.lit B, GExpr.lit BA,
               GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit C),
               GExpr.lit CT] MapExpr.idM)))))).costN? 0 env [] = _
  refine Eq.trans (cost_seq
    (ccPrepM_cost_G (F+3) env (GExpr.lit B) (GExpr.lit BA)
      (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit C)) (GExpr.lit CT))
    (cost_seq (ccMajChain_cost B BA (F+2) env env)
      (cost_seq hcx
        (cost_seq (ccMajChainInv_cost_G F env (GExpr.lit B) (GExpr.lit BA))
          (ccPrepM_cost_G F env (GExpr.lit B) (GExpr.lit BA)
            (GExpr.sub (GExpr.pow (GExpr.lit 2) (GExpr.lit B)) (GExpr.lit C))
            (GExpr.lit CT)))))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, GExpr.eval_var, GExpr.eval_lit, GExpr.eval_add, GExpr.eval_sub, GExpr.eval_mul, GExpr.eval_div, GExpr.eval_pow, GExpr.eval_mod, GExpr.eval_idx, GExpr.eval_ifLt, GExpr.eval_tableMax, GExpr.eval_recBand]
  and_intros <;> first | trivial | omega

theorem ccCtrlCompareConst_specCostOK (F : Nat) (c : Ctx) (B C : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hle : C ≤ 2^B) :
    specCostOK rCtrlCmp cucGD (F+2) c
      { t := 14*B, toff := 2*B, cliff := 4*B + 1 + 2 * popcN (2^B - C) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccCtrlCompareConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2*B) (v_lin (F+2) c B 2 hb)
  · exact toI_of_natCast_eq (m := 14*B) (v_lin (F+2) c B 14 hb)
  · exact toI_of_natCast_eq (m := 4*B + 1 + 2 * popcN (2^B - C) B)
      (v_D F c B C 4 1 2 "cst" hb hc hle)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccCtrlCompareConst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hle : C ≤ 2^B) (k : Cost) (hk : k.cliff ≠ 4*B + 1 + 2 * popcN (2^B - C) B) :
    ¬ specCostOK rCtrlCmp cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccCtrlCompareConst_resource_is_the_parse]; simp)
    (v_D F c B C 4 1 2 "cst" hb hc hle) k hk

theorem ccCtrlCompareConst_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rCtrlCmp cucGD (F+2) c { cliff := 5 } :=
  ccCtrlCompareConst_refutes_a_wrong_clifford F c 4 5 hb hc (by decide) { cliff := 5 } (by decide)

#print axioms ccCtrlCompareConst_specCostOK
#print axioms ccCtrlCompareConst_refutes_a_wrong_clifford


/-! ## §13 `ccBoundedReduce` — compare, conditionally subtract, compare AGAIN

★ THE THIRD LEG IS NOT A FLAG UNCOMPUTE and the `.prog` margin proves it in the legacy layer.  For
the RESOURCE column that distinction is invisible — three legs cost three legs — but it is the
reason the `clifford` coefficient is `6·popc` and not `4·popc`: TWO comparators, not one plus an
uncompute.  ⚠ So the `6` is load-bearing evidence about the circuit, not a fitted constant. -/

qparmspec_def rBounded from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccBoundedReduce"

theorem ccBoundedReduce_resource_is_the_parse :
    rBounded.resource
      = [(ResKey.toffoli, linE 6), (ResKey.t, linE 42),
         (ResKey.clifford,
           SExpr.add (SExpr.add (linE 12) (SExpr.lit 2))
             (SExpr.mul (SExpr.lit 6) (popcE (subE "M")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add (SExpr.add (linE 18) (SExpr.lit 2))
             (SExpr.mul (SExpr.lit 6) (popcE (subE "M")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 2))] := rfl

theorem ccBoundedReduce_resource_is_not_empty : rBounded.resource ≠ [] := by
  rw [ccBoundedReduce_resource_is_the_parse]; simp

theorem ccBoundedReduce_cost (F B BA M FL : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+16) env
        (Circ.call "ccBoundedReduce"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit M, GExpr.lit FL] MapExpr.idM))
      = some { t := 42*B, toff := 6*B, cliff := 12*B + 2 + 6 * popcN (2^B - M) B,
               rot := 0, meas := 0 } := by
  show (Circ.seq
      (elabAt cucG [] (F+14) env (Circ.call "ccCompareConst"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit M, GExpr.lit FL] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+13) env (Circ.call "ccCondSub"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit M, GExpr.lit FL] MapExpr.idM))
        (elabAt cucG [] (F+13) env (Circ.call "ccCompareConst"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit M, GExpr.lit FL]
          MapExpr.idM)))).costN? 0 env [] = _
  refine Eq.trans (cost_seq (ccCompareConst_cost (F+2) B BA M FL env)
    (cost_seq (ccCondSub_cost F B BA M FL env)
      (ccCompareConst_cost (F+1) B BA M FL env))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem ccBoundedReduce_specCostOK (F : Nat) (c : Ctx) (B M : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hm : c.lookupVar "M" = ((M : ℕ) : ℂ))
    (hle : M ≤ 2^B) :
    specCostOK rBounded cucGD (F+2) c
      { t := 42*B, toff := 6*B, cliff := 12*B + 2 + 6 * popcN (2^B - M) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccBoundedReduce_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 6*B) (v_lin (F+2) c B 6 hb)
  · exact toI_of_natCast_eq (m := 42*B) (v_lin (F+2) c B 42 hb)
  · exact toI_of_natCast_eq (m := 12*B + 2 + 6 * popcN (2^B - M) B)
      (v_D F c B M 12 2 6 "M" hb hm hle)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccBoundedReduce_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B M : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hm : c.lookupVar "M" = ((M : ℕ) : ℂ))
    (hle : M ≤ 2^B) (k : Cost) (hk : k.cliff ≠ 12*B + 2 + 6 * popcN (2^B - M) B) :
    ¬ specCostOK rBounded cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccBoundedReduce_resource_is_the_parse]; simp)
    (v_D F c B M 12 2 6 "M" hb hm hle) k hk

/-- ⚠ INHABITED at `bits = 4`, `M = 5`: `48 + 2 + 6·3 = 68`. -/
theorem ccBoundedReduce_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hm : c.lookupVar "M" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rBounded cucGD (F+2) c { cliff := 5 } :=
  ccBoundedReduce_refutes_a_wrong_clifford F c 4 5 hb hm (by decide) { cliff := 5 } (by decide)

#print axioms ccBoundedReduce_specCostOK
#print axioms ccBoundedReduce_refutes_a_wrong_clifford


/-! ## §14 `ccModAddSkeleton` — add the constant, then compare -/

qparmspec_def rSkeleton from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccModAddSkeleton"

theorem ccModAddSkeleton_resource_is_the_parse :
    rSkeleton.resource
      = [(ResKey.toffoli, linE 4), (ResKey.t, linE 28),
         (ResKey.clifford,
           SExpr.add
             (SExpr.add (SExpr.add (linE 8) (SExpr.lit 1))
               (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "N")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add
             (SExpr.add (SExpr.add (linE 12) (SExpr.lit 1))
               (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "N")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 2))] := rfl

theorem ccModAddSkeleton_resource_is_not_empty : rSkeleton.resource ≠ [] := by
  rw [ccModAddSkeleton_resource_is_the_parse]; simp

theorem ccModAddSkeleton_cost (F B BA NN C FL : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+14) env
        (Circ.call "ccModAddSkeleton"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit C, GExpr.lit FL] MapExpr.idM))
      = some { t := 28*B, toff := 4*B,
               cliff := 8*B + 1 + 2 * popcN C B + 2 * popcN (2^B - NN) B,
               rot := 0, meas := 0 } := by
  show (Circ.seq
      (elabAt cucG [] (F+12) env (Circ.call "ccAddConst"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit C] MapExpr.idM))
      (elabAt cucG [] (F+12) env (Circ.call "ccCompareConst"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL]
        MapExpr.idM))).costN? 0 env [] = _
  refine Eq.trans (cost_seq (ccAddConst_cost F B BA C env)
    (ccCompareConst_cost F B BA NN FL env)) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem ccModAddSkeleton_specCostOK (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hle : NN ≤ 2^B) :
    specCostOK rSkeleton cucGD (F+2) c
      { t := 28*B, toff := 4*B, cliff := 8*B + 1 + 2 * popcN C B + 2 * popcN (2^B - NN) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccModAddSkeleton_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 4*B) (v_lin (F+2) c B 4 hb)
  · exact toI_of_natCast_eq (m := 28*B) (v_lin (F+2) c B 28 hb)
  · exact toI_of_natCast_eq (m := 8*B + 1 + 2 * popcN C B + 2 * popcN (2^B - NN) B)
      (v_E F c B C NN 8 1 2 2 hb hc hn hle)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccModAddSkeleton_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hle : NN ≤ 2^B)
    (k : Cost) (hk : k.cliff ≠ 8*B + 1 + 2 * popcN C B + 2 * popcN (2^B - NN) B) :
    ¬ specCostOK rSkeleton cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccModAddSkeleton_resource_is_the_parse]; simp)
    (v_E F c B C NN 8 1 2 2 hb hc hn hle) k hk

/-- ⚠ INHABITED at `bits = 4`, `cst = 3`, `N = 5`: `32 + 1 + 2·2 + 2·3 = 43`. -/
theorem ccModAddSkeleton_refutes_five_at_four_three_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((3 : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rSkeleton cucGD (F+2) c { cliff := 5 } :=
  ccModAddSkeleton_refutes_a_wrong_clifford F c 4 3 5 hb hc hn (by decide) { cliff := 5 }
    (by decide)

#print axioms ccModAddSkeleton_specCostOK
#print axioms ccModAddSkeleton_refutes_a_wrong_clifford


/-! ## §15 `ccModAddDirty` — the skeleton plus the conditional subtract -/

qparmspec_def rDirty from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccModAddDirty"

theorem ccModAddDirty_resource_is_the_parse :
    rDirty.resource
      = [(ResKey.toffoli, linE 6), (ResKey.t, linE 42),
         (ResKey.clifford,
           SExpr.add
             (SExpr.add (SExpr.add (linE 12) (SExpr.lit 1))
               (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
             (SExpr.mul (SExpr.lit 4) (popcE (subE "N")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add
             (SExpr.add (SExpr.add (linE 18) (SExpr.lit 1))
               (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
             (SExpr.mul (SExpr.lit 4) (popcE (subE "N")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 2))] := rfl

theorem ccModAddDirty_resource_is_not_empty : rDirty.resource ≠ [] := by
  rw [ccModAddDirty_resource_is_the_parse]; simp

theorem ccModAddDirty_cost (F B BA NN C FL : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+16) env
        (Circ.call "ccModAddDirty"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit C, GExpr.lit FL] MapExpr.idM))
      = some { t := 42*B, toff := 6*B,
               cliff := 12*B + 1 + 2 * popcN C B + 4 * popcN (2^B - NN) B,
               rot := 0, meas := 0 } := by
  show (Circ.seq
      (elabAt cucG [] (F+14) env (Circ.call "ccAddConst"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit C] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+13) env (Circ.call "ccCompareConst"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL] MapExpr.idM))
        (elabAt cucG [] (F+13) env (Circ.call "ccCondSub"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL]
          MapExpr.idM)))).costN? 0 env [] = _
  refine Eq.trans (cost_seq (ccAddConst_cost (F+2) B BA C env)
    (cost_seq (ccCompareConst_cost (F+1) B BA NN FL env)
      (ccCondSub_cost F B BA NN FL env))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem ccModAddDirty_specCostOK (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hle : NN ≤ 2^B) :
    specCostOK rDirty cucGD (F+2) c
      { t := 42*B, toff := 6*B, cliff := 12*B + 1 + 2 * popcN C B + 4 * popcN (2^B - NN) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccModAddDirty_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 6*B) (v_lin (F+2) c B 6 hb)
  · exact toI_of_natCast_eq (m := 42*B) (v_lin (F+2) c B 42 hb)
  · exact toI_of_natCast_eq (m := 12*B + 1 + 2 * popcN C B + 4 * popcN (2^B - NN) B)
      (v_E F c B C NN 12 1 2 4 hb hc hn hle)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccModAddDirty_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hle : NN ≤ 2^B)
    (k : Cost) (hk : k.cliff ≠ 12*B + 1 + 2 * popcN C B + 4 * popcN (2^B - NN) B) :
    ¬ specCostOK rDirty cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccModAddDirty_resource_is_the_parse]; simp)
    (v_E F c B C NN 12 1 2 4 hb hc hn hle) k hk

/-- ⚠ INHABITED at `bits = 4`, `cst = 3`, `N = 5`: `48 + 1 + 2·2 + 4·3 = 65`. -/
theorem ccModAddDirty_refutes_five_at_four_three_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((3 : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rDirty cucGD (F+2) c { cliff := 5 } :=
  ccModAddDirty_refutes_a_wrong_clifford F c 4 3 5 hb hc hn (by decide) { cliff := 5 } (by decide)

#print axioms ccModAddDirty_specCostOK
#print axioms ccModAddDirty_refutes_a_wrong_clifford


/-! ## §16 ★★★★★ `ccModAddClean` — the dirty add, a SECOND comparison, and an `X`

★ THE `+3` IS THREE NAMED GATES: one `CX` inside each of the two `ccCompareConst` legs, plus the
final `X(flag)` that completes the complement argument.  Reading it as "three units of slack"
would be wrong — this is the row where the flag is retired, and the arithmetic says so. -/

qparmspec_def rClean from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccModAddClean"

theorem ccModAddClean_resource_is_the_parse :
    rClean.resource
      = [(ResKey.toffoli, linE 8), (ResKey.t, linE 56),
         (ResKey.clifford,
           SExpr.add
             (SExpr.add
               (SExpr.add (SExpr.add (linE 16) (SExpr.lit 3))
                 (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
               (SExpr.mul (SExpr.lit 4) (popcE (subE "N"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add
             (SExpr.add
               (SExpr.add (SExpr.add (linE 24) (SExpr.lit 3))
                 (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
               (SExpr.mul (SExpr.lit 4) (popcE (subE "N"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 2))] := rfl

theorem ccModAddClean_resource_is_not_empty : rClean.resource ≠ [] := by
  rw [ccModAddClean_resource_is_the_parse]; simp

theorem ccModAddClean_cost (F B BA NN C FL : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+18) env
        (Circ.call "ccModAddClean"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit C, GExpr.lit FL] MapExpr.idM))
      = some { t := 56*B, toff := 8*B,
               cliff := 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B
                          + 2 * popcN (2^B - C) B,
               rot := 0, meas := 0 } := by
  have hx : Circ.cost? env [] (elabAt cucG [] (F+15) env (Circ.X (GExpr.lit FL)))
      = some ({ cliff := 1 } : Cost) := rfl
  show (Circ.seq
      (elabAt cucG [] (F+16) env (Circ.call "ccModAddDirty"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit C, GExpr.lit FL] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+15) env (Circ.call "ccCompareConst"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit C, GExpr.lit FL] MapExpr.idM))
        (elabAt cucG [] (F+15) env (Circ.X (GExpr.lit FL))))).costN? 0 env [] = _
  refine Eq.trans (cost_seq (ccModAddDirty_cost F B BA NN C FL env)
    (cost_seq (ccCompareConst_cost (F+3) B BA C FL env) hx)) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem ccModAddClean_specCostOK (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hleN : NN ≤ 2^B) (hleC : C ≤ 2^B) :
    specCostOK rClean cucGD (F+2) c
      { t := 56*B, toff := 8*B,
        cliff := 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B + 2 * popcN (2^B - C) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccModAddClean_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 8*B) (v_lin (F+2) c B 8 hb)
  · exact toI_of_natCast_eq (m := 56*B) (v_lin (F+2) c B 56 hb)
  · exact toI_of_natCast_eq
      (m := 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B + 2 * popcN (2^B - C) B)
      (v_F F c B C NN 16 3 2 4 2 hb hc hn hleN hleC)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccModAddClean_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hleN : NN ≤ 2^B) (hleC : C ≤ 2^B)
    (k : Cost)
    (hk : k.cliff ≠ 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B
            + 2 * popcN (2^B - C) B) :
    ¬ specCostOK rClean cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccModAddClean_resource_is_the_parse]; simp)
    (v_F F c B C NN 16 3 2 4 2 hb hc hn hleN hleC) k hk

/-- ⚠ INHABITED at `bits = 4`, `cst = 3`, `N = 5`: `64 + 3 + 2·2 + 4·3 + 2·3 = 89`. -/
theorem ccModAddClean_refutes_five_at_four_three_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((3 : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rClean cucGD (F+2) c { cliff := 5 } :=
  ccModAddClean_refutes_a_wrong_clifford F c 4 3 5 hb hc hn (by decide) (by decide)
    { cliff := 5 } (by decide)

#print axioms ccModAddClean_specCostOK
#print axioms ccModAddClean_refutes_a_wrong_clifford


/-! ## §17 `ccModAddCleanGate` — THE GUARDED ROW, and why `cst = CC+1` is the honest statement

⚠⚠ THE BODY IS `if not cst = 0:`, SO AN UNCONDITIONAL COST LINE WOULD BE FALSE AT `cst = 0` — an
unfired body costs NOTHING.  The `.prog`'s own margin says exactly this and the `requires` carries
`0 < cst`.  So the row is stated on the FIRING arm, at `cst = CC + 1`.

★ AND THE GUARD IS DISCHARGED STRUCTURALLY, NOT BY A CASE SPLIT.  At `GExpr.lit (CC+1)` the
elaborator's `GPred.eval` computes `Nat.beq (Nat.succ CC) 0`, which reduces to `false` by the
MATCH — no hypothesis about `CC` is needed — so `elab_ite_true` applies with a `rfl` witness at
symbolic `CC`.  This is the same mechanism that closed `gidLast`/`gidLastRev`.

⚠ AND THE GUARD IS LOAD-BEARING: §19 shows the same gadget at `cst = 0` prices at `clifford 0`,
so a symbolic-`cst` row would be FALSE, not merely unprovable. -/

qparmspec_def rCleanGate from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccModAddCleanGate"

theorem ccModAddCleanGate_resource_is_the_parse :
    rCleanGate.resource
      = [(ResKey.toffoli, linE 8), (ResKey.t, linE 56),
         (ResKey.clifford,
           SExpr.add
             (SExpr.add
               (SExpr.add (SExpr.add (linE 16) (SExpr.lit 3))
                 (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
               (SExpr.mul (SExpr.lit 4) (popcE (subE "N"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add
             (SExpr.add
               (SExpr.add (SExpr.add (linE 24) (SExpr.lit 3))
                 (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
               (SExpr.mul (SExpr.lit 4) (popcE (subE "N"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 2))] := rfl

theorem ccModAddCleanGate_resource_is_not_empty : rCleanGate.resource ≠ [] := by
  rw [ccModAddCleanGate_resource_is_the_parse]; simp

theorem ccModAddCleanGate_cost (F B NN CC : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+20) env
        (Circ.call "ccModAddCleanGate"
          [GExpr.lit B, GExpr.lit NN, GExpr.lit (CC+1)] MapExpr.idM))
      = some { t := 56*B, toff := 8*B,
               cliff := 16*B + 3 + 2 * popcN (CC+1) B + 4 * popcN (2^B - NN) B
                          + 2 * popcN (2^B - (CC+1)) B,
               rot := 0, meas := 0 } := by
  show Circ.cost? env [] (elabAt cucG [] (F+19) env
      (Circ.ite (GPred.nonzero (GExpr.lit (CC+1)))
        (Circ.call "ccModAddClean"
          [GExpr.lit B, GExpr.lit 2, GExpr.lit NN, GExpr.lit (CC+1), GExpr.lit 1] MapExpr.idM)
        Circ.skip)) = _
  rw [FormalRV.QParam.elab_ite_true cucG [] (F+18) env
    (show (GPred.nonzero (GExpr.lit (CC+1))).eval env [] = true from rfl) _ _]
  exact ccModAddClean_cost F B 2 NN (CC+1) 1 env

theorem ccModAddCleanGate_specCostOK (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hleN : NN ≤ 2^B) (hleC : C ≤ 2^B) :
    specCostOK rCleanGate cucGD (F+2) c
      { t := 56*B, toff := 8*B,
        cliff := 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B + 2 * popcN (2^B - C) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccModAddCleanGate_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 8*B) (v_lin (F+2) c B 8 hb)
  · exact toI_of_natCast_eq (m := 56*B) (v_lin (F+2) c B 56 hb)
  · exact toI_of_natCast_eq
      (m := 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B + 2 * popcN (2^B - C) B)
      (v_F F c B C NN 16 3 2 4 2 hb hc hn hleN hleC)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccModAddCleanGate_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hleN : NN ≤ 2^B) (hleC : C ≤ 2^B)
    (k : Cost)
    (hk : k.cliff ≠ 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B
            + 2 * popcN (2^B - C) B) :
    ¬ specCostOK rCleanGate cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccModAddCleanGate_resource_is_the_parse]; simp)
    (v_F F c B C NN 16 3 2 4 2 hb hc hn hleN hleC) k hk

theorem ccModAddCleanGate_refutes_five_at_four_three_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((3 : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rCleanGate cucGD (F+2) c { cliff := 5 } :=
  ccModAddCleanGate_refutes_a_wrong_clifford F c 4 3 5 hb hc hn (by decide) (by decide)
    { cliff := 5 } (by decide)

#print axioms ccModAddCleanGate_specCostOK
#print axioms ccModAddCleanGate_refutes_a_wrong_clifford


/-! ## §18 ★★★★★★ `ccCtrlModAddConst` — THE TOP OF THE CASCADE

★ FIVE statements under a guard, citing FOUR of the rows above plus one `CX`.  Its `resource` line
is IDENTICAL to `ccModAddClean`'s, and that is a claim about the circuit, not a coincidence: the
controlled cousin replaces `X(flag)` by `CX(ctl, flag)` and the second comparison by its controlled
form, and BOTH substitutions are Clifford-for-Clifford.  §19 confirms it at two widths. -/

qparmspec_def rCtrlModAdd from "FormalRV/Arithmetic/Cuccaro/cuccaro.prog" for "ccCtrlModAddConst"

theorem ccCtrlModAddConst_resource_is_the_parse :
    rCtrlModAdd.resource
      = [(ResKey.toffoli, linE 8), (ResKey.t, linE 56),
         (ResKey.clifford,
           SExpr.add
             (SExpr.add
               (SExpr.add (SExpr.add (linE 16) (SExpr.lit 3))
                 (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
               (SExpr.mul (SExpr.lit 4) (popcE (subE "N"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0),
         (ResKey.ops,
           SExpr.add
             (SExpr.add
               (SExpr.add (SExpr.add (linE 24) (SExpr.lit 3))
                 (SExpr.mul (SExpr.lit 2) (popcE (SExpr.var "cst"))))
               (SExpr.mul (SExpr.lit 4) (popcE (subE "N"))))
             (SExpr.mul (SExpr.lit 2) (popcE (subE "cst")))),
         (ResKey.qubits, SExpr.add (linE 2) (SExpr.lit 3))] := rfl

theorem ccCtrlModAddConst_resource_is_not_empty : rCtrlModAdd.resource ≠ [] := by
  rw [ccCtrlModAddConst_resource_is_the_parse]; simp

theorem ccCtrlModAddConst_cost (F B BA NN CC CT FL : Nat) (env : VarEnv) :
    Circ.cost? env [] (elabAt cucG [] (F+19) env
        (Circ.call "ccCtrlModAddConst"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit (CC+1), GExpr.lit CT,
           GExpr.lit FL] MapExpr.idM))
      = some { t := 56*B, toff := 8*B,
               cliff := 16*B + 3 + 2 * popcN (CC+1) B + 4 * popcN (2^B - NN) B
                          + 2 * popcN (2^B - (CC+1)) B,
               rot := 0, meas := 0 } := by
  have hcx : Circ.cost? env [] (elabAt cucG [] (F+13) env
      (Circ.CX (GExpr.lit CT) (GExpr.lit FL))) = some ({ cliff := 1 } : Cost) := rfl
  show Circ.cost? env [] (elabAt cucG [] (F+18) env
      (Circ.ite (GPred.nonzero (GExpr.lit (CC+1)))
        (Circ.seq
          (Circ.call "ccCondAdd"
            [GExpr.lit B, GExpr.lit BA, GExpr.lit (CC+1), GExpr.lit CT] MapExpr.idM)
          (Circ.seq
            (Circ.call "ccCompareConst"
              [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL] MapExpr.idM)
            (Circ.seq
              (Circ.call "ccCondSub"
                [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL] MapExpr.idM)
              (Circ.seq
                (Circ.call "ccCtrlCompareConst"
                  [GExpr.lit B, GExpr.lit BA, GExpr.lit (CC+1), GExpr.lit CT, GExpr.lit FL]
                  MapExpr.idM)
                (Circ.CX (GExpr.lit CT) (GExpr.lit FL))))))
        Circ.skip)) = _
  rw [FormalRV.QParam.elab_ite_true cucG [] (F+17) env
    (show (GPred.nonzero (GExpr.lit (CC+1))).eval env [] = true from rfl) _ _]
  show (Circ.seq
      (elabAt cucG [] (F+16) env (Circ.call "ccCondAdd"
        [GExpr.lit B, GExpr.lit BA, GExpr.lit (CC+1), GExpr.lit CT] MapExpr.idM))
      (Circ.seq
        (elabAt cucG [] (F+15) env (Circ.call "ccCompareConst"
          [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL] MapExpr.idM))
        (Circ.seq
          (elabAt cucG [] (F+14) env (Circ.call "ccCondSub"
            [GExpr.lit B, GExpr.lit BA, GExpr.lit NN, GExpr.lit FL] MapExpr.idM))
          (Circ.seq
            (elabAt cucG [] (F+13) env (Circ.call "ccCtrlCompareConst"
              [GExpr.lit B, GExpr.lit BA, GExpr.lit (CC+1), GExpr.lit CT, GExpr.lit FL]
              MapExpr.idM))
            (elabAt cucG [] (F+13) env
              (Circ.CX (GExpr.lit CT) (GExpr.lit FL))))))).costN? 0 env [] = _
  refine Eq.trans (cost_seq (ccCondAdd_cost (F+4) B BA (CC+1) CT env)
    (cost_seq (ccCompareConst_cost (F+3) B BA NN FL env)
      (cost_seq (ccCondSub_cost (F+1) B BA NN FL env)
        (cost_seq (ccCtrlCompareConst_cost F B BA (CC+1) CT FL env) hcx)))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem ccCtrlModAddConst_specCostOK (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hleN : NN ≤ 2^B) (hleC : C ≤ 2^B) :
    specCostOK rCtrlModAdd cucGD (F+2) c
      { t := 56*B, toff := 8*B,
        cliff := 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B + 2 * popcN (2^B - C) B,
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ccCtrlModAddConst_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 8*B) (v_lin (F+2) c B 8 hb)
  · exact toI_of_natCast_eq (m := 56*B) (v_lin (F+2) c B 56 hb)
  · exact toI_of_natCast_eq
      (m := 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B + 2 * popcN (2^B - C) B)
      (v_F F c B C NN 16 3 2 4 2 hb hc hn hleN hleC)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial
  · trivial

theorem ccCtrlModAddConst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C NN : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((NN : ℕ) : ℂ)) (hleN : NN ≤ 2^B) (hleC : C ≤ 2^B)
    (k : Cost)
    (hk : k.cliff ≠ 16*B + 3 + 2 * popcN C B + 4 * popcN (2^B - NN) B
            + 2 * popcN (2^B - C) B) :
    ¬ specCostOK rCtrlModAdd cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccCtrlModAddConst_resource_is_the_parse]; simp)
    (v_F F c B C NN 16 3 2 4 2 hb hc hn hleN hleC) k hk

theorem ccCtrlModAddConst_refutes_five_at_four_three_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((3 : ℕ) : ℂ))
    (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rCtrlModAdd cucGD (F+2) c { cliff := 5 } :=
  ccCtrlModAddConst_refutes_a_wrong_clifford F c 4 3 5 hb hc hn (by decide) (by decide)
    { cliff := 5 } (by decide)

#print axioms ccCtrlModAddConst_specCostOK
#print axioms ccCtrlModAddConst_refutes_a_wrong_clifford


/-! ## §19 ⚠⚠ ANTI-VACUITY — THE PARAMETRIC THEOREMS REPRODUCE THE MEASURED WALK

★ Each `_cost` above is a claim at ABSTRACT parameters.  These instantiate it at concrete ones and
pin the SAME numbers `#eval Circ.cost? …` reports, so the parametric statements are not merely
well-typed: they reproduce the shipped pricer's answers.

⚠⚠ THE POINTS ARE CHOSEN WITH DIFFERENT POPCOUNTS ON PURPOSE.  `popc(4,5) = 2`, `popc(4,15) = 4`,
`popc(4,0) = 0`, `popc(8,170) = 4`, `popc(4,11) = 3`, `popc(4,13) = 3`, `popc(8,86) = 4`,
`popc(8,171) = 5`.  A single point — or two symmetric ones — would not separate `popcN` from any
other function of `bits`: TWO AGREEING POINTS ARE ONE POINT, and that trap has already cost this
campaign a false row elsewhere. -/

theorem the_popcounts_used_here_really_differ :
    popcN 5 4 = 2 ∧ popcN 15 4 = 4 ∧ popcN 0 4 = 0 ∧ popcN 170 8 = 4
      ∧ popcN 11 4 = 3 ∧ popcN 13 4 = 3 ∧ popcN 86 8 = 4 ∧ popcN 171 8 = 5 := by decide

/-- ★ THE MEASURED CLIFFORDS, AS NUMBERS.  Each example below leaves its `clifford` in the
    `popcN` form the theorem produces; these are the numerals `#eval Circ.cost? …` printed, so the
    two halves are pinned separately and neither can drift to meet the other. -/
theorem the_measured_cliffords :
    4*4 + 2*popcN 5 4 = 20
      ∧ 4*4 + 2*popcN 15 4 = 24
      ∧ 4*5 + 2*popcN 0 5 = 20
      ∧ 4*4 + 2*popcN (2^4-5) 4 = 22
      ∧ 2*4 + popcN (2^4-5) 4 = 11
      ∧ 4*4 + 1 + 2*popcN (2^4-5) 4 = 23
      ∧ 4*8 + 2*popcN 170 8 = 40
      ∧ 12*4 + 2 + 6*popcN (2^4-5) 4 = 68
      ∧ 8*4 + 1 + 2*popcN 3 4 + 2*popcN (2^4-5) 4 = 43
      ∧ 12*4 + 1 + 2*popcN 3 4 + 4*popcN (2^4-5) 4 = 65
      ∧ 16*4 + 3 + 2*popcN 3 4 + 4*popcN (2^4-5) 4 + 2*popcN (2^4-3) 4 = 89
      ∧ 16*8 + 3 + 2*popcN 85 8 + 4*popcN (2^8-170) 8 + 2*popcN (2^8-85) 8 = 165 := by
  decide

example : Circ.cost? [] [] (elabAt cucG [] 40 []
    (Circ.call "ccAddConst" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5] MapExpr.idM))
      = some { t := 56, toff := 8, cliff := 4*4 + 2*popcN 5 4, rot := 0, meas := 0 } :=
  ccAddConst_cost 28 4 0 5 []

example : Circ.cost? [] [] (elabAt cucG [] 40 []
    (Circ.call "ccAddConst" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 15] MapExpr.idM))
      = some { t := 56, toff := 8, cliff := 4*4 + 2*popcN 15 4, rot := 0, meas := 0 } :=
  ccAddConst_cost 28 4 0 15 []

/-- ⚠ A ZERO-POPCOUNT POINT.  `cst = 0` makes the two `prep` legs EMPTY, so this separates the
    `4·bits` term from the `2·popc` term — the one thing a nonzero point cannot do. -/
example : Circ.cost? [] [] (elabAt cucG [] 40 []
    (Circ.call "ccAddConst" [GExpr.lit 5, GExpr.lit 3, GExpr.lit 0] MapExpr.idM))
      = some { t := 70, toff := 10, cliff := 4*5 + 2*popcN 0 5, rot := 0, meas := 0 } :=
  ccAddConst_cost 28 5 3 0 []

example : Circ.cost? [] [] (elabAt cucG [] 44 []
    (Circ.call "ccSubConst" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5] MapExpr.idM))
      = some { t := 56, toff := 8, cliff := 4*4 + 2*popcN (2^4-5) 4, rot := 0, meas := 0 } :=
  ccSubConst_cost 31 4 0 5 []

example : Circ.cost? [] [] (elabAt cucG [] 44 []
    (Circ.call "ccCompareConstForward" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5] MapExpr.idM))
      = some { t := 28, toff := 4, cliff := 2*4 + popcN (2^4-5) 4, rot := 0, meas := 0 } :=
  ccCompareConstForward_cost 34 4 0 5 []

example : Circ.cost? [] [] (elabAt cucG [] 44 []
    (Circ.call "ccCompareConst" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 20]
      MapExpr.idM))
      = some { t := 56, toff := 8, cliff := 4*4 + 1 + 2*popcN (2^4-5) 4, rot := 0, meas := 0 } :=
  ccCompareConst_cost 32 4 0 5 20 []

example : Circ.cost? [] [] (elabAt cucG [] 44 []
    (Circ.call "ccCondAdd" [GExpr.lit 8, GExpr.lit 0, GExpr.lit 170, GExpr.lit 30]
      MapExpr.idM))
      = some { t := 112, toff := 16, cliff := 4*8 + 2*popcN 170 8, rot := 0, meas := 0 } :=
  ccCondAdd_cost 32 8 0 170 30 []

example : Circ.cost? [] [] (elabAt cucG [] 44 []
    (Circ.call "ccCondSub" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 20] MapExpr.idM))
      = some { t := 56, toff := 8, cliff := 4*4 + 2*popcN (2^4-5) 4, rot := 0, meas := 0 } :=
  ccCondSub_cost 31 4 0 5 20 []

example : Circ.cost? [] [] (elabAt cucG [] 44 []
    (Circ.call "ccCtrlCompareConst"
      [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 20, GExpr.lit 21] MapExpr.idM))
      = some { t := 56, toff := 8, cliff := 4*4 + 1 + 2*popcN (2^4-5) 4, rot := 0, meas := 0 } :=
  ccCtrlCompareConst_cost 31 4 0 5 20 21 []

example : Circ.cost? [] [] (elabAt cucG [] 48 []
    (Circ.call "ccBoundedReduce" [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 20]
      MapExpr.idM))
      = some { t := 168, toff := 24, cliff := 12*4 + 2 + 6*popcN (2^4-5) 4,
               rot := 0, meas := 0 } :=
  ccBoundedReduce_cost 32 4 0 5 20 []

example : Circ.cost? [] [] (elabAt cucG [] 48 []
    (Circ.call "ccModAddSkeleton"
      [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 3, GExpr.lit 20] MapExpr.idM))
      = some { t := 112, toff := 16, cliff := 8*4 + 1 + 2*popcN 3 4 + 2*popcN (2^4-5) 4,
               rot := 0, meas := 0 } :=
  ccModAddSkeleton_cost 34 4 0 5 3 20 []

example : Circ.cost? [] [] (elabAt cucG [] 48 []
    (Circ.call "ccModAddDirty"
      [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 3, GExpr.lit 20] MapExpr.idM))
      = some { t := 168, toff := 24, cliff := 12*4 + 1 + 2*popcN 3 4 + 4*popcN (2^4-5) 4,
               rot := 0, meas := 0 } :=
  ccModAddDirty_cost 32 4 0 5 3 20 []

example : Circ.cost? [] [] (elabAt cucG [] 52 []
    (Circ.call "ccModAddClean"
      [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 3, GExpr.lit 20] MapExpr.idM))
      = some { t := 224, toff := 32,
               cliff := 16*4 + 3 + 2*popcN 3 4 + 4*popcN (2^4-5) 4 + 2*popcN (2^4-3) 4,
               rot := 0, meas := 0 } :=
  ccModAddClean_cost 34 4 0 5 3 20 []

/-- ★ AT `bits = 8` TOO — a SECOND width with DIFFERENT popcounts on all three terms
    (`popc(8,85) = 4`, `popc(8,86) = 4`, `popc(8,171) = 5`), so the three coefficients
    `2 / 4 / 2` are separated rather than fitted. -/
example : Circ.cost? [] [] (elabAt cucG [] 52 []
    (Circ.call "ccModAddClean"
      [GExpr.lit 8, GExpr.lit 0, GExpr.lit 170, GExpr.lit 85, GExpr.lit 30] MapExpr.idM))
      = some { t := 448, toff := 64,
               cliff := 16*8 + 3 + 2*popcN 85 8 + 4*popcN (2^8-170) 8 + 2*popcN (2^8-85) 8,
               rot := 0, meas := 0 } :=
  ccModAddClean_cost 34 8 0 170 85 30 []

example : Circ.cost? [] [] (elabAt cucG [] 56 []
    (Circ.call "ccModAddCleanGate" [GExpr.lit 4, GExpr.lit 5, GExpr.lit 3] MapExpr.idM))
      = some { t := 224, toff := 32,
               cliff := 16*4 + 3 + 2*popcN 3 4 + 4*popcN (2^4-5) 4 + 2*popcN (2^4-3) 4,
               rot := 0, meas := 0 } :=
  ccModAddCleanGate_cost 36 4 5 2 []

/-- ★ AND THE TOP OF THE CASCADE LANDS ON THE SAME NUMBER AS `ccModAddClean` — measured, not
    assumed.  That is the claim §18's margin makes about the controlled cousin. -/
example : Circ.cost? [] [] (elabAt cucG [] 52 []
    (Circ.call "ccCtrlModAddConst"
      [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 3, GExpr.lit 20, GExpr.lit 21]
      MapExpr.idM))
      = some { t := 224, toff := 32,
               cliff := 16*4 + 3 + 2*popcN 3 4 + 4*popcN (2^4-5) 4 + 2*popcN (2^4-3) 4,
               rot := 0, meas := 0 } :=
  ccCtrlModAddConst_cost 33 4 0 5 2 20 21 []

/-- ⚠⚠⚠ **THE GUARD IS LOAD-BEARING AND HERE IS THE PROOF.**  At `cst = 0` the body of
    `ccModAddCleanGate` does NOT fire and the gadget costs NOTHING — so the `resource` line, which
    declares `16·bits + 3 + …`, would be FALSE if the row were stated at symbolic `cst`.  §17's
    restriction to `cst = CC + 1` is therefore a statement about the circuit, not a convenience. -/
theorem ccModAddCleanGate_costs_nothing_at_cst_zero :
    Circ.cost? [] [] (elabAt cucG [] 56 []
        (Circ.call "ccModAddCleanGate" [GExpr.lit 4, GExpr.lit 5, GExpr.lit 0] MapExpr.idM))
      = some ({ t := 0, toff := 0, cliff := 0, rot := 0, meas := 0 } : Cost) := rfl

theorem ccCtrlModAddConst_costs_nothing_at_cst_zero :
    Circ.cost? [] [] (elabAt cucG [] 52 []
        (Circ.call "ccCtrlModAddConst"
          [GExpr.lit 4, GExpr.lit 0, GExpr.lit 5, GExpr.lit 0, GExpr.lit 20, GExpr.lit 21]
          MapExpr.idM))
      = some ({ t := 0, toff := 0, cliff := 0, rot := 0, meas := 0 } : Cost) := rfl

#print axioms ccModAddCleanGate_costs_nothing_at_cst_zero
#print axioms ccCtrlModAddConst_costs_nothing_at_cst_zero


/-! ## §20 ⚠ WHAT THIS FILE DOES **NOT** CLOSE

★ `cuccaro.prog`'s RESOURCE column is now complete — all 23 gadgets carry a discharged
`specCostOK`.  Three things remain open and none of them is a resource row:

  1. **The four DECORATION keys.**  `depth`, `toffdepth`, `ops`, `qubits` dispatch to `True` inside
     `specCostOK`.  Every `trivial` above is a key that is *declared and unchecked*.  Closing them
     is a change to `QParamSpec` itself, not to this lane, and it is real scoped work.
  2. **The STATE column.**  `specTriple` for these fifteen is untouched here; the resource column
     is independent of it by construction (`Circ.cost?` walks the elaborated `Circ` directly, with
     no `toBaseCom`, no `Gate`, no basis action), which is exactly why it was reachable first.
  3. **`specSat`.**  Zero uses repo-wide.  A discharged `specCostOK` plus a discharged `specTriple`
     is not yet the conjunction the obligation names.

⚠ AND ONE STANDING CAVEAT.  The `_resource_is_the_parse` pins are `rfl` against the olean's cached
parse.  A `.prog` edit does NOT invalidate this olean.  If `cuccaro.prog` changes, touch this file
or every claim above silently keeps the OLD text — that failure mode has already produced a
green-and-wrong column elsewhere in this tree. -/

end FormalRV.QParamSpec.CorpusArithResourceCuccaroChain
