import FormalRV.Arithmetic.Corpus.CorpusArithResourceCuccaro
import FormalRV.Arithmetic.Corpus.CorpusArithResourceSmall

/-!
# Resource rows of the Cuccaro chains, adders and comparisons

The rows of `ccMajChain`, `ccAdder`, `ccAddConst`, `ccSubConst`, `ccCompareConstForward`,
`ccCompareConst`, `ccCondAdd` and `ccCondSub`. `CorpusArithResourceCuccaroChain` continues with
the controlled comparison and the modular adders.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

open FormalRV.QParamSpec
open FormalRV.QParamSpec.Meaning
open FormalRV.QParam.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisRail

namespace FormalRV.QParamSpec.CorpusArithResourceCuccaroChain

open FormalRV.QParamSpec.CorpusArithResource (cucG cucGD)
open FormalRV.QParamSpec.CorpusArithResourceCuccaro
  (popc_value_gen cuc_popc_lookup cuc_bit_lookup
   ccPrepC_cost_G ccPrepM_cost_G ccMajChainInv_cost_G ccUmaChainRev_cost_G)
open FormalRV.QParamSpec.BasisCostAlgebra (popcN cost_seq cost_add_eq)

/-! ## §1 The transport — `ccMajChain` and `ccAdder`, from the `runway.prog` proofs

This is the whole "blocker".  `CorpusArithResourceSmall` proved both lemmas over `orwG`
because the five runway rows could not be stated without them.  `runway.prog` opens with
`use ../Cuccaro/cuccaro.prog`, `use` is file inclusion, and `elabAt` literalises arguments and
then looks the callee up by name — so the elaborated `ccMajChain` subtree is the same `Circ` under
either env and the transport is `rfl`.

The head-first induction is proved once, in `CorpusArithResourceSmall`. -/

/-- `ccMajChain` costs `n` Toffoli / `7n` T / `2n` Clifford, over `cuccaro.prog`'s own env.
    Cited verbatim from the runway proofs; the two environments are joined by `use`. -/
theorem ccMajChain_cost (N B F : Nat) (eenv lenv : VarEnv) :
    Circ.cost? lenv [] (elabAt cucG [] (F+8) eenv
        (Circ.call "ccMajChain" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
      = some { t := 7*N, toff := N, cliff := 2*N, rot := 0, meas := 0 } :=
  FormalRV.QParamSpec.CorpusArithResourceSmall.ccMajChain_cost N B F eenv lenv []

/-- `ccAdder` costs `2n` / `14n` / `4n`, over `cuccaro.prog`'s own env. -/
theorem ccAdder_cost (N B F : Nat) (eenv lenv : VarEnv) :
    Circ.cost? lenv [] (elabAt cucG [] (F+9) eenv
        (Circ.call "ccAdder" [GExpr.lit N, GExpr.lit B] MapExpr.idM))
      = some { t := 14*N, toff := 2*N, cliff := 4*N, rot := 0, meas := 0 } :=
  FormalRV.QParamSpec.CorpusArithResourceSmall.ccAdder_cost N B F eenv lenv []

/-! ## §2 The six `clifford` shapes, as values

Every `clifford` line in `cuccaro.prog`'s cascade is built from three pieces: `m * bits`, a bare
literal, and `popc(bits, ·)` at either a parameter or `2^bits − parameter`.  The six lemmas below
cover all fifteen rows.  Nothing here is new mathematics — `valN_*` is `BasisRail` §8 and
`popc_value_gen` is the sibling file's §1; what is new is that the fifteen rows now share one
value path instead of fifteen.

The fuel is `F+2` wherever a `popc` appears.  `popc`'s body calls `bit`, so one unit enters
`popc` and a second enters `bit`; a row stated at `F+1` would bottom out inside the `Σ` and read
`0` at every summand — a well-typed false claim, silently.  The `popc`-free rows (§4, §5) are
stated at arbitrary fuel and that difference is real, not cosmetic.

`SExpr.sub` is true subtraction over ℂ and `Cost.cliff` is ℕ.  They agree only under
`p ≤ 2^bits`, which is exactly what every `2^bits − p` row's own `requires` carries (`N ≤ 2^bits`,
`cst < N`).  `hle` below is that hypothesis; a version without it would be false, not merely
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
  evalF_mul_nat cucGD F c _ _ m B (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hb)

/-- §2.2 `2^bits − v`, under the row's own `v ≤ 2^bits`. -/
theorem v_sub (F : Nat) (c : Ctx) (B V : Nat) (v : String)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hv : c.lookupVar v = ((V : ℕ) : ℂ))
    (hle : V ≤ 2^B) :
    SExpr.evalF cucGD F c (subE v) = ((2^B - V : Nat) : ℂ) :=
  valN_sub cucGD F c _ _ (2^B) V
    (valN_pow cucGD F c _ _ 2 B (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hb))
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

/-- §2.5 shape A — `(m * bits) + (k * popc(bits, v))`.  `ccAddConst`, `ccCondAdd`. -/
theorem v_A (F : Nat) (c : Ctx) (B V m k : Nat) (v : String)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hv : c.lookupVar v = ((V : ℕ) : ℂ)) :
    SExpr.evalF cucGD (F+2) c
        (SExpr.add (linE m) (SExpr.mul (SExpr.lit k) (popcE (SExpr.var v))))
      = ((m*B + k * popcN V B : Nat) : ℂ) :=
  evalF_add_nat cucGD (F+2) c _ _ (m*B) (k * popcN V B)
    (v_lin (F+2) c B m hb)
    (evalF_mul_nat cucGD (F+2) c _ _ k (popcN V B) (evalF_lit_any _ _ _ _) (v_popc F c B V v hb hv))

/-- §2.6 shape B — `(m * bits) + (k * popc(bits, 2^bits − v))`.  `ccSubConst`, `ccCondSub`. -/
theorem v_B (F : Nat) (c : Ctx) (B V m k : Nat) (v : String)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hv : c.lookupVar v = ((V : ℕ) : ℂ))
    (hle : V ≤ 2^B) :
    SExpr.evalF cucGD (F+2) c
        (SExpr.add (linE m) (SExpr.mul (SExpr.lit k) (popcE (subE v))))
      = ((m*B + k * popcN (2^B - V) B : Nat) : ℂ) :=
  evalF_add_nat cucGD (F+2) c _ _ (m*B) (k * popcN (2^B - V) B)
    (v_lin (F+2) c B m hb)
    (evalF_mul_nat cucGD (F+2) c _ _ k (popcN (2^B - V) B) (evalF_lit_any _ _ _ _)
      (v_popc_sub F c B V v hb hv hle))

/-- §2.7 shape C — `(m * bits) + popc(bits, 2^bits − v)`, the unscaled popcount.
    `ccCompareConstForward` is the only row with a bare `popc` term and that is not an accident:
    it is the only one that reads the constant once instead of preparing and unpreparing it. -/
theorem v_C (F : Nat) (c : Ctx) (B V m : Nat) (v : String)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hv : c.lookupVar v = ((V : ℕ) : ℂ))
    (hle : V ≤ 2^B) :
    SExpr.evalF cucGD (F+2) c (SExpr.add (linE m) (popcE (subE v)))
      = ((m*B + popcN (2^B - V) B : Nat) : ℂ) :=
  evalF_add_nat cucGD (F+2) c _ _ (m*B) (popcN (2^B - V) B)
    (v_lin (F+2) c B m hb) (v_popc_sub F c B V v hb hv hle)

/-- §2.8 shape D — `(m * bits) + j + (k * popc(bits, 2^bits − v))`.
    `ccCompareConst` (`v = N`), `ccCtrlCompareConst` (`v = cst`), `ccBoundedReduce` (`v = M`). -/
theorem v_D (F : Nat) (c : Ctx) (B V m j k : Nat) (v : String)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hv : c.lookupVar v = ((V : ℕ) : ℂ))
    (hle : V ≤ 2^B) :
    SExpr.evalF cucGD (F+2) c
        (SExpr.add (SExpr.add (linE m) (SExpr.lit j))
          (SExpr.mul (SExpr.lit k) (popcE (subE v))))
      = ((m*B + j + k * popcN (2^B - V) B : Nat) : ℂ) :=
  evalF_add_nat cucGD (F+2) c _ _ (m*B + j) (k * popcN (2^B - V) B)
    (evalF_add_nat cucGD (F+2) c _ _ (m*B) j (v_lin (F+2) c B m hb) (evalF_lit_any _ _ _ _))
    (evalF_mul_nat cucGD (F+2) c _ _ k (popcN (2^B - V) B) (evalF_lit_any _ _ _ _)
      (v_popc_sub F c B V v hb hv hle))

/-- §2.9 shape E — `(m * bits) + j + (k₁ * popc(bits, cst)) + (k₂ * popc(bits, 2^bits − N))`.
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
  evalF_add_nat cucGD (F+2) c _ _ (m*B + j + k₁ * popcN C B) (k₂ * popcN (2^B - NN) B)
    (evalF_add_nat cucGD (F+2) c _ _ (m*B + j) (k₁ * popcN C B)
      (evalF_add_nat cucGD (F+2) c _ _ (m*B) j (v_lin (F+2) c B m hb) (evalF_lit_any _ _ _ _))
      (evalF_mul_nat cucGD (F+2) c _ _ k₁ (popcN C B) (evalF_lit_any _ _ _ _)
        (v_popc F c B C "cst" hb hc)))
    (evalF_mul_nat cucGD (F+2) c _ _ k₂ (popcN (2^B - NN) B) (evalF_lit_any _ _ _ _)
      (v_popc_sub F c B NN "N" hb hn hle))

/-- §2.10 shape F — shape E plus `(k₃ * popc(bits, 2^bits − cst))`.
    `ccModAddClean`, `ccModAddCleanGate`, `ccCtrlModAddConst`.

    That the same tree serves all three is the point: `ccModAddCleanGate` is `ccModAddClean` at a
    fixed wire layout and `ccCtrlModAddConst` is its controlled cousin, and all three carry
    identical `resource` lines — which the measured columns of §12/§13 confirm rather than
    assume. -/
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
  evalF_add_nat cucGD (F+2) c _ _
    (m*B + j + k₁ * popcN C B + k₂ * popcN (2^B - NN) B) (k₃ * popcN (2^B - C) B)
    (v_E F c B C NN m j k₁ k₂ hb hc hn hleN)
    (evalF_mul_nat cucGD (F+2) c _ _ k₃ (popcN (2^B - C) B) (evalF_lit_any _ _ _ _)
      (v_popc_sub F c B C "cst" hb hc hleC))

/-! ## §3 The negative-control driver — one lemma, fifteen controls

Everything else in this file shows the block is satisfied by the priced cost.  Only a
refutation shows the column can reject, and a column that cannot reject is green and dead.

The driver is over an arbitrary `SpecBlock`, so it is a rail rather than a copy: hand it the
block's `clifford` entry, that entry's value, and any `Cost` whose `cliff` differs, and it refuses.
The fifteen rows below each spend it twice — once at an arbitrary `Cost` (the general claim) and
once at a concrete one (so the general claim is inhabited and not a statement about an empty set).

`clifford` is the right key to control on.  It is the only one of the five that is
data-dependent in this cascade — `toffoli`/`t` are functions of `bits` alone, `rot`/`meas` are `0`.
A control on `rot` would pass for the wrong reason. -/

/-- **The refutation driver.**  The type ascription on `h2` is what reduces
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

/-- And the driver itself is not vacuous.  Without this, `refutes_clifford_of_value` could be
    a lemma about an unsatisfiable `hmem` and every control below would be a statement about
    nothing.  `ccPrepareConstRead`'s block really does carry a `clifford` entry. -/
theorem the_driver_has_an_inhabited_hypothesis :
    ∃ e : SExpr, (ResKey.clifford, e)
      ∈ FormalRV.QParamSpec.CorpusArithResourceCuccaro.rPrepC.resource :=
  ⟨SExpr.app "popc" [SExpr.var "bits", SExpr.var "cst"], by
    rw [FormalRV.QParamSpec.CorpusArithResourceCuccaro.ccPrepareConstRead_resource_is_the_parse]
    simp⟩

/-! ## §4 `ccMajChain` — the head-first chain

Note the fuel: arbitrary `F`, not `F+2`.  This row's `resource` line names no `define`, so no
fuel is spent entering `popc`.  Where a row does name one the statement changes and §2 says why. -/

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
      (evalF_mul_nat cucGD F c _ _ 7 N (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn))
  · exact toI_of_natCast_eq (m := 2*N)
      (evalF_mul_nat cucGD F c _ _ 2 N (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · trivial   -- `depth`     is not a `specCostOK` key
  · trivial   -- `toffdepth` is not a `specCostOK` key
  · trivial   -- `ops`       is not a `specCostOK` key
  · trivial   -- `qubits`    is not a `specCostOK` key

theorem ccMajChain_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (N : Nat)
    (hn : c.lookupVar "n" = ((N : ℕ) : ℂ)) (k : Cost) (hk : k.cliff ≠ 2*N) :
    ¬ specCostOK rMajChain cucGD F c k :=
  refutes_clifford_of_value
    (by rw [ccMajChain_resource_is_the_parse]; simp)
    (evalF_mul_nat cucGD F c _ _ 2 N (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn)) k hk

theorem ccMajChain_refutes_five_at_two (F : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((2 : ℕ) : ℂ)) :
    ¬ specCostOK rMajChain cucGD F c { cliff := 5 } :=
  ccMajChain_refutes_a_wrong_clifford F c 2 hn { cliff := 5 } (by decide)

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
      (evalF_mul_nat cucGD F c _ _ 2 N (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn))
  · exact toI_of_natCast_eq (m := 14*N)
      (evalF_mul_nat cucGD F c _ _ 14 N (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn))
  · exact toI_of_natCast_eq (m := 4*N)
      (evalF_mul_nat cucGD F c _ _ 4 N (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn))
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
    (evalF_mul_nat cucGD F c _ _ 4 N (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hn)) k hk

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

/-! ## §6 `ccAddConst`: `prep ⨾ ccAdder ⨾ prep`

The fuel arithmetic is the same in every row below. `elab_call_idM` spends one unit
entering the call, and `elab_seq` spends one per nesting level of the right-nested body.  A
`k`-statement body from outer fuel `f` therefore lands statement `i` at `f − 1 − i` for
`i < k − 1`, and the last two both at `f − (k − 1)`.  Here `k = 3` and the deepest citation is
`ccAdder_cost`, which needs `F+9`, so the row is stated at `F+12`.

The cost lemma is stated for an arbitrary expression `cE`, because the body of `ccSubConst` passes
the expression `(2^bits) − N` and not a literal. -/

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

/-- **The priced parse**, at an arbitrary constant expression `cE`. -/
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
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, nexpr_eval]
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
  · trivial   -- `ops`    is not a `specCostOK` key
  · trivial   -- `qubits` is not a `specCostOK` key

theorem ccAddConst_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (B C : Nat)
    (hb : c.lookupVar "bits" = ((B : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((C : ℕ) : ℂ))
    (k : Cost) (hk : k.cliff ≠ 4*B + 2 * popcN C B) :
    ¬ specCostOK rAddConst cucGD (F+2) c k :=
  refutes_clifford_of_value
    (by rw [ccAddConst_resource_is_the_parse]; simp)
    (v_A F c B C 4 2 "cst" hb hc) k hk

/-- Inhabited at `bits = 4`, `cst = 5`: the true `clifford` is `16 + 2·2 = 20`. -/
theorem ccAddConst_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hc : c.lookupVar "cst" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rAddConst cucGD (F+2) c { cliff := 5 } :=
  ccAddConst_refutes_a_wrong_clifford F c 4 5 hb hc { cliff := 5 } (by decide)

/-! ## §7 `ccSubConst` — `ccAddConst` at `2^bits − N`, and the ℕ-monus boundary

The cost side's argument is `GExpr.sub`, which is ℕ monus; the `resource` line's is
`SExpr.sub`, which is true subtraction over ℂ.  They agree only under `N ≤ 2^bits` — the row's own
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

/-- **The priced parse of `ccSubConst`.** The `show` unfolds two levels, to the three-statement
body, so that both sides have a `Circ.seq` head and match constructor by constructor. Unfolding one
level, to the call of `ccAddConst`, makes `isDefEq` walk the whole expansion of the callee and
exceeds 200 000 heartbeats.

The argument `cst` arrives evaluated, since `elab_call_idM` literalises before it substitutes. The
inner `prep` calls therefore carry `2^B − NN` as a `GExpr.lit`, with the truncated subtraction of
ℕ. -/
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
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, nexpr_eval]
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

/-- Inhabited at `bits = 4`, `N = 5`: `16 + 2·popc(4, 11) = 16 + 6 = 22`. -/
theorem ccSubConst_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rSubConst cucGD (F+2) c { cliff := 5 } :=
  ccSubConst_refutes_a_wrong_clifford F c 4 5 hb hn (by decide) { cliff := 5 } (by decide)

/-! ## §8 `ccCompareConstForward` — `prep ⨾ ccMajChain`, the unscaled popcount row -/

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
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, nexpr_eval]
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

/-- Inhabited at `bits = 4`, `N = 5`: `8 + popc(4, 11) = 8 + 3 = 11`. -/
theorem ccCompareConstForward_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rCmpFwd cucGD (F+2) c { cliff := 5 } :=
  ccCompareConstForward_refutes_a_wrong_clifford F c 4 5 hb hn (by decide) { cliff := 5 }
    (by decide)

/-! ## §9 `ccCompareConst` — four statements, and the `+1` is the bare `CX`

The `+ 1` in `(4 * bits) + 1 + (2 * popc(…))` is not slack: it is the single `CX(base+2*bits,
flag)` that copies the comparison bit out before the chain is uncomputed.  The proof spends it as
a `have`, never as an inline `(rfl : T)` — an inline ascription inside `refine` lets `refine`
solve the implicit from the goal, and a defeq-but-unreduced term then reaches `omega`. -/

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
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, nexpr_eval]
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

/-- Inhabited at `bits = 4`, `N = 5`: `16 + 1 + 2·3 = 23`. -/
theorem ccCompareConst_refutes_five_at_four_five (F : Nat) (c : Ctx)
    (hb : c.lookupVar "bits" = ((4 : ℕ) : ℂ)) (hn : c.lookupVar "N" = ((5 : ℕ) : ℂ)) :
    ¬ specCostOK rCmp cucGD (F+2) c { cliff := 5 } :=
  ccCompareConst_refutes_a_wrong_clifford F c 4 5 hb hn (by decide) { cliff := 5 } (by decide)

/-! ## §10 `ccCondAdd` — `ccAddConst` with the constant read through a control

The `clifford` line is the same as `ccAddConst`'S and that is correct, not a copy-paste.  The
masked read replaces each `X` by a `CX`; both are one Clifford, so the popcount term is unchanged
while the circuit is not.  The `qubits` key moves (`+1` for the control) and it is not a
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
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, nexpr_eval]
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
  -- Two levels, as in `ccSubConst_cost`: stopping at the `ccCondAdd` call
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
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, nexpr_eval]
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

end FormalRV.QParamSpec.CorpusArithResourceCuccaroChain
