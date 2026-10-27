import FormalRV.Audit.CainXu2026.Resource.Logical.Gadgets.Loops.OutOfPlace

/-!
# CainXu2026 resource proof: Draper's mod-2ⁿ in-place adder

The columns of `qclaInPlace`, `qclaInPlaceStd`, `qclaPieceAdd` and `qclaPieceAddC`. The carry tree
runs at width `n − 1`, so the count needs a second log, `lgM1N`, which the `.prog` writes in-line
from `lg`; `lgM1_bounds` discharges the carry tree's side condition `2^lgM1 ≤ n−1 < 2·2^lgM1` in
both of its cases, and `lgM1_switches` exercises both. The other columns are single calls to
`qclaInPlace` at three register geometries and share one spec half (`ip_spec_half`). `2 < n` is
carried through every theorem.
-/

open FormalRV.QParamSpec.BasisCostAlgebra

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.ResourceProof

-- `Binding` carries `ctxOf`; without it `cxCtx` would elaborate to an auto-bound implicit and
-- the theorems would be about nothing, which is why `autoImplicit` is off.
open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Audit.CainXu2026.ProgramProof
open FormalRV.QParam (elabAt)

open FormalRV.QParamSpec.BasisRail (binWeight wgt_eq_binWeight log_eq_of_pow_le
  draperPSum draperGSum draperCSum toN_cast)

/-! ## §17 **DRAPER'S MOD-2ⁿ IN-PLACE ADDER — SIX MORE COLUMNS, AND A SECOND LOG**

`qclaInPlace`, `qclaInPlaceStd`, `qclaPieceAdd`, `qclaPieceAddC`.

**THE ONE PIECE OF REAL MATHEMATICS HERE IS `lgM1`.**  `mod-2n-sec` runs the carry tree at
width `n − 1`, so its count is in `w(n−1)` and `⌊log(n−1)⌋` — a SECOND log.  An earlier note in the
`.prog` predicted that this forces a second log PARAMETER threaded through `qclaPieceAdd` /
`qclaRunwayAdd` and the `Std` placements; that prediction was wrong, and
§17a is why: `2^lg ≤ n < 2·2^lg` DETERMINES `⌊log(n−1)⌋`, and the `.prog` writes it in-line as
`lg - 1 + ((n - 2^lg) - (n - 2^lg - 1))` — an indicator built from truncated subtraction, because
`GExpr` (the CIRCUIT index language) has no `ilog2` and the `.prog` conditional is parsed at the
wrong precedence.

`lgM1_bounds` DISCHARGES THE SIDE CONDITION rather than assuming it: `2^lgM1 ≤ n−1 < 2·2^lgM1`,
which is what §15's carry-tree lemmas demand at width `n−1`.  IT HAS TWO CASES AND BOTH ARE
REAL — at `n = 2^lg` the indicator is `0` and `lgM1` reads `lg − 1`, everywhere else it reads `lg`.
`lgM1_switches` measures both branches; a proof that saw only one would be a proof about half the
widths.

THE OTHER FIVE COLUMNS ARE FREE ONCE `qclaInPlace` IS PRICED.  `qclaInPlaceStd`,
`qclaPieceAdd` and `qclaPieceAddC` are SINGLE CALLS to it at three different register geometries
(and the geometry cannot move the vector — `Circ.costN?` prices by constructor).

`2 < n` IS CARRIED EXPLICITLY through every theorem below, and it is not decoration: at `n = 2`
steps 6 and 8 are the width-`0` call `qclaInitP(0, …)`, and the Clifford identity
`n + (n−1) + (n−1) + (n−2) + (n−2) + (n−1) = 6n − 7` is false under ℕ monus below it. -/

/-! ### §17a `lgM1` — THE SECOND LOG, DERIVED RATHER THAN THREADED -/

/-- ⌊log(n−1)⌋, written the only way the CIRCUIT index language can write it.  `GExpr` has no
    `ilog2` (it is a SPEC leaf only) and the `.prog` conditional is parsed at the wrong precedence,
    so the indicator `[n > 2^lg]` is spelled as a truncated subtraction `d − (d − 1)`. -/
def lgM1N (n lg : Nat) : Nat := lg - 1 + ((n - 2 ^ lg) - (n - 2 ^ lg - 1))

/-- **THE SIDE CONDITION `qclaInPlace` OWES ITS CARRY TREE, DISCHARGED.**
    `2^lg ≤ n < 2·2^lg` and `2 < n` force `2^lgM1 ≤ n−1 < 2·2^lgM1`, so §15's lemmas apply at
    width `n−1`.  TWO CASES AND BOTH ARE REAL: at `n = 2^lg` the indicator is `0` and `lgM1`
    reads `lg − 1`; everywhere else it reads `lg`.  A proof that handled only one would be a
    proof about half the widths. -/
theorem lgM1_bounds (n lg : Nat) (hn : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    2 ^ lgM1N n lg ≤ n - 1 ∧ n - 1 < 2 * 2 ^ lgM1N n lg := by
  have hlg1 : 1 ≤ lg := by
    rcases Nat.eq_zero_or_pos lg with rfl | h
    · simp at hhi; omega
    · exact h
  obtain ⟨m, rfl⟩ : ∃ m, lg = m + 1 := ⟨lg - 1, by omega⟩
  have hpow : (2 : Nat) ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  have hone : 1 ≤ (2 : Nat) ^ m := Nat.one_le_two_pow
  by_cases hd : n = 2 ^ (m + 1)
  · have hL : lgM1N n (m + 1) = m := by
      simp only [lgM1N, hd, Nat.sub_self, Nat.zero_sub, Nat.add_zero, Nat.add_sub_cancel]
    rw [hL]; omega
  · have hgt : 2 ^ (m + 1) < n := by omega
    have hL : lgM1N n (m + 1) = m + 1 := by
      simp only [lgM1N, Nat.add_sub_cancel]
      omega
    rw [hL]; omega

/-! ### §17b THE `*_defines` PINS -/

theorem qclaInPlace_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaInPlace" = some d
      ∧ d.params = ["n", "lg", "qa", "qb", "st", "qz", "qx"]
      ∧ d.body =
          Circ.seq
            (Circ.call "qclaInitG" [GExpr.sub (GExpr.var "n") (GExpr.lit 1), GExpr.var "qa",
              GExpr.var "qb", GExpr.var "st", GExpr.var "qz"] (MapExpr.gen (GExpr.var "#i")))
            (Circ.seq
              (Circ.call "qclaInitP" [GExpr.var "n", GExpr.var "qa", GExpr.var "qb",
                GExpr.var "st"] (MapExpr.gen (GExpr.var "#i")))
              (Circ.seq
                (Circ.call "qclaCarry" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                  GExpr.add (GExpr.sub (GExpr.var "lg") (GExpr.lit 1))
                    (GExpr.sub (GExpr.sub (GExpr.var "n") (GExpr.pow (GExpr.lit 2) (GExpr.var "lg")))
                      (GExpr.sub (GExpr.sub (GExpr.var "n")
                        (GExpr.pow (GExpr.lit 2) (GExpr.var "lg"))) (GExpr.lit 1))),
                  GExpr.var "qb", GExpr.var "st", GExpr.var "qz", GExpr.var "qx"]
                  (MapExpr.gen (GExpr.var "#i")))
                (Circ.seq
                  (Circ.call "qclaSumIn" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                    GExpr.add (GExpr.var "qb") (GExpr.var "st"), GExpr.var "st",
                    GExpr.add (GExpr.var "qz") (GExpr.lit 1)] (MapExpr.gen (GExpr.var "#i")))
                  (Circ.seq
                    (Circ.call "qclaNotB" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                      GExpr.var "qb", GExpr.var "st"] (MapExpr.gen (GExpr.var "#i")))
                    (Circ.seq
                      (Circ.call "qclaInitP" [GExpr.sub (GExpr.var "n") (GExpr.lit 2),
                        GExpr.add (GExpr.var "qa") (GExpr.var "st"),
                        GExpr.add (GExpr.var "qb") (GExpr.var "st"), GExpr.var "st"]
                        (MapExpr.gen (GExpr.var "#i")))
                      (Circ.seq
                        (Circ.call "qclaComputeInv" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                          GExpr.add (GExpr.sub (GExpr.var "lg") (GExpr.lit 1))
                            (GExpr.sub (GExpr.sub (GExpr.var "n")
                              (GExpr.pow (GExpr.lit 2) (GExpr.var "lg")))
                              (GExpr.sub (GExpr.sub (GExpr.var "n")
                                (GExpr.pow (GExpr.lit 2) (GExpr.var "lg"))) (GExpr.lit 1))),
                          GExpr.var "qa", GExpr.var "qb", GExpr.var "st", GExpr.var "qz",
                          GExpr.var "qx"] (MapExpr.gen (GExpr.var "#i")))
                        (Circ.call "qclaNotB" [GExpr.sub (GExpr.var "n") (GExpr.lit 1),
                          GExpr.var "qb", GExpr.var "st"]
                          (MapExpr.gen (GExpr.var "#i"))))))))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaInPlaceStd_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaInPlaceStd" = some d
      ∧ d.params = ["n", "lg"]
      ∧ d.body =
          Circ.call "qclaInPlace" [GExpr.var "n", GExpr.var "lg", GExpr.lit 0, GExpr.var "n",
            GExpr.lit 1, GExpr.mul (GExpr.lit 2) (GExpr.var "n"),
            GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "n")) (GExpr.lit 1)]
            (MapExpr.gen (GExpr.var "#i")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaPieceAdd_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaPieceAdd" = some d
      ∧ d.params = ["n", "lg", "qbase", "qanc"]
      ∧ d.body =
          Circ.call "qclaInPlace" [GExpr.var "n", GExpr.var "lg",
            GExpr.add (GExpr.var "qbase") (GExpr.lit 2),
            GExpr.add (GExpr.var "qbase") (GExpr.lit 1), GExpr.lit 2, GExpr.var "qanc",
            GExpr.add (GExpr.add (GExpr.var "qanc") (GExpr.var "n")) (GExpr.lit 1)]
            (MapExpr.gen (GExpr.var "#i")) :=
  ⟨_, rfl, rfl, rfl⟩

theorem qclaPieceAddC_defines :
    ∃ d : GadgetDef, GadgetEnv.find cxGadgets "qclaPieceAddC" = some d
      ∧ d.params = ["n", "lg", "accBase", "addBase", "qanc"]
      ∧ d.body =
          Circ.call "qclaInPlace" [GExpr.var "n", GExpr.var "lg", GExpr.var "addBase",
            GExpr.var "accBase", GExpr.lit 1, GExpr.var "qanc",
            GExpr.add (GExpr.add (GExpr.var "qanc") (GExpr.var "n")) (GExpr.lit 1)]
            (MapExpr.gen (GExpr.var "#i")) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ### §17c THE COST WITNESSES -/

/-- `mod-2n-sec`'s ten steps: `2(n−1)` init-G Toffolis and TWO `(n−1)`-bit carry trees. -/
def ipToffN (n lg : Nat) : Nat := 2 * (n - 1) + 2 * carryToffN (n - 1) (lgM1N n lg)

def ipCost (n lg : Nat) : Cost :=
  { t := 7 * ipToffN n lg, toff := ipToffN n lg, cliff := 6 * n - 7 }

/-! ### §17d THE PRICING LEMMAS

`maxHeartbeats` IS RAISED FOR THIS ONE PROOF AND ONLY THIS ONE.  `qclaInPlace`'s body is EIGHT
calls deep in a right-nested `⨾`, so the `elab_seq` chain alone is seven peels and the final
`Cost` equation carries eight summands; the default budget is not enough to check the `⨾`-tree by
`whnf`.  Nothing about the proof changes — no `native_decide`, no `decide`, no extra axiom. -/

set_option maxHeartbeats 1000000 in
theorem qclaInPlace_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) (hn : 2 < nv) :
    (elabAt cxGadgets aenv (f + 21) eenv
        (Circ.call "qclaInPlace" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv
      = some (ipCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaInPlace_defines
  set NL : GExpr :=
    GExpr.add (GExpr.sub (.lit (lgE.eval eenv aenv)) (.lit 1))
      (GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv))
          (GExpr.pow (.lit 2) (.lit (lgE.eval eenv aenv))))
        (GExpr.sub (GExpr.sub (.lit (nE.eval eenv aenv))
          (GExpr.pow (.lit 2) (.lit (lgE.eval eenv aenv)))) (.lit 1))) with hNL
  have hNLv : NL.eval eenv aenv = lgM1N nv lgv := by
    rw [hNL]; simp [nexpr_eval, hnE, hlgE, lgM1N]
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qaE, qbE, stE, qzE, qxE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.seq
          (Circ.call "qclaInitG"
            [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1), .lit (qaE.eval eenv aenv),
             .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv)]
            (MapExpr.gen (.var "#i")))
          (Circ.seq
            (Circ.call "qclaInitP"
              [.lit (nE.eval eenv aenv), .lit (qaE.eval eenv aenv), .lit (qbE.eval eenv aenv),
               .lit (stE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
            (Circ.seq
              (Circ.call "qclaCarry"
                [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1), NL,
                 .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv),
                 .lit (qzE.eval eenv aenv), .lit (qxE.eval eenv aenv)]
                (MapExpr.gen (.var "#i")))
              (Circ.seq
                (Circ.call "qclaSumIn"
                  [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1),
                   GExpr.add (.lit (qbE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
                   .lit (stE.eval eenv aenv),
                   GExpr.add (.lit (qzE.eval eenv aenv)) (.lit 1)] (MapExpr.gen (.var "#i")))
                (Circ.seq
                  (Circ.call "qclaNotB"
                    [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1), .lit (qbE.eval eenv aenv),
                     .lit (stE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
                  (Circ.seq
                    (Circ.call "qclaInitP"
                      [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 2),
                       GExpr.add (.lit (qaE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
                       GExpr.add (.lit (qbE.eval eenv aenv)) (.lit (stE.eval eenv aenv)),
                       .lit (stE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
                    (Circ.seq
                      (Circ.call "qclaComputeInv"
                        [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1), NL,
                         .lit (qaE.eval eenv aenv), .lit (qbE.eval eenv aenv),
                         .lit (stE.eval eenv aenv), .lit (qzE.eval eenv aenv),
                         .lit (qxE.eval eenv aenv)] (MapExpr.gen (.var "#i")))
                      (Circ.call "qclaNotB"
                        [GExpr.sub (.lit (nE.eval eenv aenv)) (.lit 1),
                         .lit (qbE.eval eenv aenv), .lit (stE.eval eenv aenv)]
                        (MapExpr.gen (.var "#i"))))))))) := by
    rw [hparams, hbody, hNL]; rfl
  show (elabAt cxGadgets aenv (f + 20 + 1) eenv
    (Circ.call "qclaInPlace" [nE, lgE, qaE, qbE, stE, qzE, qxE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 20) eenv hfind
        [nE, lgE, qaE, qbE, stE, qzE, qxE] hm, hsub,
      show f + 20 = f + 19 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 19 = f + 18 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 18 = f + 17 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 17 = f + 16 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 16 = f + 15 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 15 = f + 14 + 1 from rfl, FormalRV.QParam.elab_seq,
      show f + 14 = f + 13 + 1 from rfl, FormalRV.QParam.elab_seq]
  refine Eq.trans (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
    (qclaInitG_elab_cost (aenv := aenv) eenv lenv (f + 16) _ _ _ _ _
      (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [nexpr_eval, hnE]))
    (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
      (qclaInitP_elab_cost (aenv := aenv) eenv lenv (f + 15) _ _ _ _
        (MapExpr.gen (.var "#i")) rfl nv hnE)
      (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
        (qclaCarry_elab_cost (aenv := aenv) eenv lenv (f + 7) _ _ _ _ _ _
          (MapExpr.gen (.var "#i")) rfl (nv - 1) (lgM1N nv lgv)
          (by simp [nexpr_eval, hnE]) hNLv)
        (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
          (qclaSumIn_elab_cost (aenv := aenv) eenv lenv (f + 13) _ _ _ _
            (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [nexpr_eval, hnE]))
          (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
            (qclaNotB_elab_cost (aenv := aenv) eenv lenv (f + 12) _ _ _
              (MapExpr.gen (.var "#i")) rfl (nv - 1) (by simp [nexpr_eval, hnE]))
            (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
              (qclaInitP_elab_cost (aenv := aenv) eenv lenv (f + 11) _ _ _ _
                (MapExpr.gen (.var "#i")) rfl (nv - 2) (by simp [nexpr_eval, hnE]))
              (FormalRV.QParamSpec.BasisCostAlgebra.cost_seq
                (qclaComputeInv_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
                  (MapExpr.gen (.var "#i")) rfl (nv - 1) (lgM1N nv lgv)
                  (by simp [nexpr_eval, hnE]) hNLv)
                (qclaNotB_elab_cost (aenv := aenv) eenv lenv (f + 10) _ _ _
                  (MapExpr.gen (.var "#i")) rfl (nv - 1)
                  (by simp [nexpr_eval, hnE]))))))))) ?_
  simp only [Option.some_inj, ipCost, ipToffN, initGCost, initPCost, carryCost, computeCost,
    sumInCost, notBCost, toffCost, FormalRV.QParamSpec.BasisCostAlgebra.cost_add_eq, Cost.mk.injEq]
  and_intros <;> first | trivial | omega

theorem qclaInPlaceStd_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) (hn : 2 < nv) :
    (elabAt cxGadgets aenv (f + 22) eenv
        (Circ.call "qclaInPlaceStd" [nE, lgE] m)).costN? 0 lenv aenv = some (ipCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaInPlaceStd_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.call "qclaInPlace"
          [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit 0,
           .lit (nE.eval eenv aenv), .lit 1,
           GExpr.mul (.lit 2) (.lit (nE.eval eenv aenv)),
           GExpr.add (GExpr.mul (.lit 3) (.lit (nE.eval eenv aenv))) (.lit 1)]
          (MapExpr.gen (.var "#i")) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 21 + 1) eenv
    (Circ.call "qclaInPlaceStd" [nE, lgE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 21) eenv hfind [nE, lgE] hm, hsub]
  exact qclaInPlace_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
    (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE hn

theorem qclaPieceAdd_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE qbaseE qancE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) (hn : 2 < nv) :
    (elabAt cxGadgets aenv (f + 22) eenv
        (Circ.call "qclaPieceAdd" [nE, lgE, qbaseE, qancE] m)).costN? 0 lenv aenv
      = some (ipCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaPieceAdd_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, qbaseE, qancE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.call "qclaInPlace"
          [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv),
           GExpr.add (.lit (qbaseE.eval eenv aenv)) (.lit 2),
           GExpr.add (.lit (qbaseE.eval eenv aenv)) (.lit 1), .lit 2,
           .lit (qancE.eval eenv aenv),
           GExpr.add (GExpr.add (.lit (qancE.eval eenv aenv)) (.lit (nE.eval eenv aenv)))
             (.lit 1)] (MapExpr.gen (.var "#i")) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 21 + 1) eenv
    (Circ.call "qclaPieceAdd" [nE, lgE, qbaseE, qancE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 21) eenv hfind
        [nE, lgE, qbaseE, qancE] hm, hsub]
  exact qclaInPlace_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
    (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE hn

theorem qclaPieceAddC_elab_cost {aenv : ArrEnv} (eenv lenv : VarEnv) (f : Nat)
    (nE lgE accE addE qancE : GExpr) (m : MapExpr) (hm : m.isId = true) (nv lgv : Nat)
    (hnE : nE.eval eenv aenv = nv) (hlgE : lgE.eval eenv aenv = lgv) (hn : 2 < nv) :
    (elabAt cxGadgets aenv (f + 22) eenv
        (Circ.call "qclaPieceAddC" [nE, lgE, accE, addE, qancE] m)).costN? 0 lenv aenv
      = some (ipCost nv lgv) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := qclaPieceAddC_defines
  have hsub : d.body.substE (d.params.zip
      ([nE, lgE, accE, addE, qancE].map (fun e => GExpr.lit (e.eval eenv aenv))))
      = Circ.call "qclaInPlace"
          [.lit (nE.eval eenv aenv), .lit (lgE.eval eenv aenv), .lit (addE.eval eenv aenv),
           .lit (accE.eval eenv aenv), .lit 1, .lit (qancE.eval eenv aenv),
           GExpr.add (GExpr.add (.lit (qancE.eval eenv aenv)) (.lit (nE.eval eenv aenv)))
             (.lit 1)] (MapExpr.gen (.var "#i")) := by
    rw [hparams, hbody]; rfl
  show (elabAt cxGadgets aenv (f + 21 + 1) eenv
    (Circ.call "qclaPieceAddC" [nE, lgE, accE, addE, qancE] m)).costN? 0 lenv aenv = _
  rw [FormalRV.QParam.elab_call_idM cxGadgets aenv (f + 21) eenv hfind
        [nE, lgE, accE, addE, qancE] hm, hsub]
  exact qclaInPlace_elab_cost (aenv := aenv) eenv lenv f _ _ _ _ _ _ _
    (MapExpr.gen (.var "#i")) rfl nv lgv hnE hlgE hn

/-! ### §17e THE `define` VALUES -/

-- NOT `private`: `mulInPlaceConst`'s Σ (§19, now `Resource/MulSigma.lean`) spends this lemma,
--   and a `private` cannot cross a module boundary.  The split of 2026-08-26 is what made that
--   visible; nothing else about it changed.
theorem look_n1p (c : Ctx) (v : ℂ) :
    ({ c with vars := ("n", v) :: c.vars } : Ctx).lookupVar "n" = v := by simp [Ctx.lookupVar]

private theorem look_n2p (c : Ctx) (v w : ℂ) :
    ({ c with vars := ("n", v) :: ("lg", w) :: c.vars } : Ctx).lookupVar "n" = v := by
  simp [Ctx.lookupVar]

private theorem look_lg2p (c : Ctx) (v w : ℂ) :
    ({ c with vars := ("n", v) :: ("lg", w) :: c.vars } : Ctx).lookupVar "lg" = w := by
  simp [Ctx.lookupVar]

theorem ipToff_lookup :
    cxDefs.find? (fun p => p.1 == "ipToff")
      = some ("ipToff", ⟨["n", "lg"], [],
          SExpr.sub (SExpr.sub (SExpr.sub (SExpr.mul (.lit 10) (.var "n"))
              (SExpr.mul (.lit 6) (SExpr.app "wgt" [SExpr.sub (.var "n") (.lit 1)])))
            (SExpr.mul (.lit 6) (SExpr.ilog2 (SExpr.sub (.var "n") (.lit 1)))))
            (.lit 12)⟩) := rfl

theorem ipCliffD_lookup :
    cxDefs.find? (fun p => p.1 == "ipCliffD")
      = some ("ipCliffD", ⟨["n"], [],
          SExpr.add (SExpr.sub (SExpr.mul (.lit 4) (.var "n")) (.lit 5))
                    (SExpr.sub (SExpr.mul (.lit 2) (.var "n")) (.lit 2))⟩) := rfl

/-- `wgt` AT AN ARBITRARY ARGUMENT — `wgt_value` is the `N := .var "n"` instance, and
    `qclaInPlace`'s line needs `wgt(n − 1)`. -/
theorem wgt_value_at (F : Nat) (c : Ctx) (N : SExpr) (mv : Nat)
    (hN : SExpr.evalF cxDefs (F + 2) c N = ((mv : ℕ) : ℂ)) :
    SExpr.evalF cxDefs (F + 3) c (SExpr.app "wgt" [N]) = ((binWeight mv : ℕ) : ℂ) := by
  rw [show F + 3 = (F + 2) + 1 from rfl,
      evalF_app1_unfold "wgt" "n" _ wgt_lookup (F + 2) c N, hN,
      popCount_app_value F { c with vars := ("n", ((mv : ℕ) : ℂ)) :: c.vars }
        (.var "n") (.var "n") mv mv
        (by rw [evalF_var_any]; simp [Ctx.lookupVar])
        (by rw [evalF_var_any]; simp [Ctx.lookupVar]),
      wgt_eq_binWeight]

/-- **`ipToff(n, lg)` READS AS THE CIRCUIT'S OWN TOFFOLI COUNT.**
    `mod-2n-sec`, `log-adder.tex:654`: `10n − 6w(n−1) − 6⌊log(n−1)⌋ − 12`; the circuit runs
    `2(n−1)` init-G Toffolis and TWO `(n−1)`-bit carry trees.  `⌊log(n−1)⌋` is `lgM1N n lg`
    only because `lgM1_bounds` says so — that side condition is discharged, not assumed. -/
theorem ipToff_value_at (F : Nat) (c : Ctx) (A B : SExpr) (nv lgv : Nat)
    (hA : SExpr.evalF cxDefs (F + 4) c A = ((nv : ℕ) : ℂ))
    (hB : SExpr.evalF cxDefs (F + 4) c B = ((lgv : ℕ) : ℂ))
    (hgt : 2 < nv) (hlo : 2 ^ lgv ≤ nv) (hhi : nv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "ipToff" [A, B])
      = ((ipToffN nv lgv : ℕ) : ℂ) := by
  obtain ⟨hb1, hb2⟩ := lgM1_bounds nv lgv hgt hlo hhi
  rw [show F + 5 = (F + 4) + 1 from rfl,
      evalF_app2_unfold "ipToff" "n" "lg" _ ipToff_lookup (F + 4) c A B]
  simp only [hA, hB]
  have hsub1 : ∀ G : Nat, SExpr.evalF cxDefs G
      ({ c with vars := ("n", ((nv : ℕ) : ℂ)) :: ("lg", ((lgv : ℕ) : ℂ)) :: c.vars } : Ctx)
      (SExpr.sub (.var "n") (.lit 1)) = (((nv - 1 : ℕ)) : ℂ) := by
    intro G
    rw [evalF_sub_any, evalF_var_any, evalF_lit_any, look_n2p]
    have h2 := congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) (show (nv - 1) + 1 = nv by omega)
    push_cast at h2 ⊢
    first | linear_combination -h2 | linear_combination h2
  rw [show F + 4 = (F + 1) + 3 from rfl]
  simp only [evalF_sub_any, evalF_mul_any, evalF_lit_any, evalF_ilog2_any, evalF_var_any,
    hsub1, wgt_value_at (F + 1) _ _ (nv - 1) (hsub1 (F + 1 + 2)), toN_cast,
    log_eq_of_pow_le (nv - 1) (lgM1N nv lgv) hb1 hb2, look_n2p]
  have hp := pRounds_add (nv - 1) (lgM1N nv lgv) hb1 hb2
  have hg := gRounds_add (nv - 1) (lgM1N nv lgv) hb1 hb2
  have hc := cRounds_add (nv - 1) (lgM1N nv lgv) hb1 hb2
  have key : ipToffN nv lgv + 6 * binWeight (nv - 1) + 6 * lgM1N nv lgv + 12 = 10 * nv := by
    simp only [ipToffN, carryToffN]; omega
  have h2 := congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) key
  push_cast at h2 ⊢
  first | linear_combination -h2 | linear_combination h2

/-- The `.var "n"` / `.var "lg"` instance — the shape §17f's own line writes.  `qclaRunwayAdd`'s
    line calls the SAME `define` at `plen`, which is why the general form above exists. -/
theorem ipToff_value (F : Nat) (c : Ctx) (nv lgv : Nat)
    (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ)) (hlg : c.lookupVar "lg" = ((lgv : ℕ) : ℂ))
    (hgt : 2 < nv) (hlo : 2 ^ lgv ≤ nv) (hhi : nv < 2 * 2 ^ lgv) :
    SExpr.evalF cxDefs (F + 5) c (SExpr.app "ipToff" [.var "n", .var "lg"])
      = ((ipToffN nv lgv : ℕ) : ℂ) :=
  ipToff_value_at F c (.var "n") (.var "lg") nv lgv
    (by rw [evalF_var_any]; exact hn) (by rw [evalF_var_any]; exact hlg) hgt hlo hhi

theorem ipCliffD_value_at (F : Nat) (c : Ctx) (A : SExpr) (nv : Nat)
    (hA : SExpr.evalF cxDefs F c A = ((nv : ℕ) : ℂ)) (hgt : 2 < nv) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "ipCliffD" [A])
      = ((6 * nv - 7 : ℕ) : ℂ) := by
  rw [evalF_app1_unfold "ipCliffD" "n" _ ipCliffD_lookup F c A, hA]
  simp only [evalF_var_any, evalF_add_any, evalF_sub_any, evalF_mul_any, evalF_lit_any,
    look_n1p]
  have h2 := congrArg (fun m : ℕ => ((m : ℕ) : ℂ)) (show (6 * nv - 7) + 7 = 6 * nv by omega)
  push_cast at h2 ⊢
  first | linear_combination -h2 | linear_combination h2

theorem ipCliffD_value (F : Nat) (c : Ctx) (nv : Nat) (hn : c.lookupVar "n" = ((nv : ℕ) : ℂ))
    (hgt : 2 < nv) :
    SExpr.evalF cxDefs (F + 1) c (SExpr.app "ipCliffD" [.var "n"])
      = ((6 * nv - 7 : ℕ) : ℂ) :=
  ipCliffD_value_at F c (.var "n") nv (by rw [evalF_var_any]; exact hn) hgt

/-! ### §17f THE PARSE PINS, THE SPEC HALVES AND THE COLUMNS -/

theorem ipToff_at_ctx (dim n lg : Nat) (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SExpr.evalF cxDefs 64 (cxCtxNL dim n lg) (SExpr.app "ipToff" [.var "n", .var "lg"])
      = ((ipToffN n lg : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 59 + 5 from rfl]
  exact ipToff_value 59 (cxCtxNL dim n lg) n lg (look_nNL dim n lg) (look_lgNL dim n lg)
    hgt hlo hhi

theorem ipCliffD_at_ctx (dim n lg : Nat) (hgt : 2 < n) :
    SExpr.evalF cxDefs 64 (cxCtxNL dim n lg) (SExpr.app "ipCliffD" [.var "n"])
      = ((6 * n - 7 : ℕ) : ℂ) := by
  rw [show (64 : Nat) = 63 + 1 from rfl]
  exact ipCliffD_value 63 (cxCtxNL dim n lg) n (look_nNL dim n lg) hgt

theorem qclaInPlace_resource_is_the_parse :
    cxInPlaceReq.resource =
      [ (ResKey.toffoli, .app "ipToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "ipToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "ipCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "ipToff" [.var "n", .var "lg"])
          (.app "ipCliffD" [.var "n"])) ] := rfl

theorem qclaInPlaceStd_resource_is_the_parse :
    cxInPlaceStdReq.resource =
      [ (ResKey.toffoli, .app "ipToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "ipToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "ipCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "ipToff" [.var "n", .var "lg"])
          (.app "ipCliffD" [.var "n"])) ] := rfl

theorem qclaPieceAdd_resource_is_the_parse :
    cxPieceAddReq.resource =
      [ (ResKey.toffoli, .app "ipToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "ipToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "ipCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "ipToff" [.var "n", .var "lg"])
          (.app "ipCliffD" [.var "n"])) ] := rfl

theorem qclaPieceAddC_resource_is_the_parse :
    cxPieceAddCReq.resource =
      [ (ResKey.toffoli, .app "ipToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "ipToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "ipCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "ipToff" [.var "n", .var "lg"])
          (.app "ipCliffD" [.var "n"])) ] := rfl

/-- THE FOUR IN-PLACE COLUMNS SHARE ONE SPEC HALF — the parsed lines are IDENTICAL, so this is
    stated once over the block and instantiated four times.  It is NOT one theorem about four
    blocks: each `*_resource_is_the_parse` is its own `rfl` against its own `qparmspec_def`. -/
theorem ip_spec_half {B : SpecBlock} (dim n lg : Nat)
    (hB : B.resource =
      [ (ResKey.toffoli, .app "ipToff" [.var "n", .var "lg"])
      , (ResKey.t, .mul (.lit 7) (.app "ipToff" [.var "n", .var "lg"]))
      , (ResKey.clifford, .app "ipCliffD" [.var "n"])
      , (ResKey.rot, .lit 0), (ResKey.meas, .lit 0)
      , (ResKey.ops, .add (.app "ipToff" [.var "n", .var "lg"])
          (.app "ipCliffD" [.var "n"])) ])
    (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    specCostOK B cxDefs 64 (cxCtxNL dim n lg) (ipCost n lg) := by
  intro key val hmem
  rw [hB] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · exact toI_of_natCast_eq (m := ipToffN n lg) (ipToff_at_ctx dim n lg hgt hlo hhi)
  · refine toI_of_natCast_eq (m := 7 * ipToffN n lg) ?_
    rw [evalF_mul_any, evalF_lit_any, ipToff_at_ctx dim n lg hgt hlo hhi]
    push_cast; ring
  · exact toI_of_natCast_eq (m := 6 * n - 7) (ipCliffD_at_ctx dim n lg hgt)
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · exact toI_of_natCast_eq (m := 0) (by simp [evalF_lit'])
  · trivial

theorem qclaInPlace_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE qaE qbE stE qzE qxE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 21) env
        (Circ.call "qclaInPlace" [nE, lgE, qaE, qbE, stE, qzE, qxE] m))
      cxInPlaceReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaInPlace_elab_cost env env off nE lgE qaE qbE stE qzE qxE m hm n lg hnE hlgE hgt)
    (ip_spec_half dim n lg qclaInPlace_resource_is_the_parse hgt hlo hhi)

theorem qclaInPlaceStd_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 22) env (Circ.call "qclaInPlaceStd" [nE, lgE] m))
      cxInPlaceStdReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaInPlaceStd_elab_cost env env off nE lgE m hm n lg hnE hlgE hgt)
    (ip_spec_half dim n lg qclaInPlaceStd_resource_is_the_parse hgt hlo hhi)

theorem qclaPieceAdd_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE qbaseE qancE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 22) env
        (Circ.call "qclaPieceAdd" [nE, lgE, qbaseE, qancE] m))
      cxPieceAddReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaPieceAdd_elab_cost env env off nE lgE qbaseE qancE m hm n lg hnE hlgE hgt)
    (ip_spec_half dim n lg qclaPieceAdd_resource_is_the_parse hgt hlo hhi)

theorem qclaPieceAddC_R_count_parsed_holds (dim n lg : Nat) (env : VarEnv) (off : Nat)
    (nE lgE accE addE qancE : GExpr) (m : MapExpr) (hm : m.isId = true)
    (hnE : nE.eval env [] = n) (hlgE : lgE.eval env [] = lg)
    (hgt : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg) :
    SpecCost env []
      (elabAt cxGadgets [] (off + 22) env
        (Circ.call "qclaPieceAddC" [nE, lgE, accE, addE, qancE] m))
      cxPieceAddCReq cxDefs 64 (cxCtxNL dim n lg) :=
  Meaning.SpecCost.intro
    (qclaPieceAddC_elab_cost env env off nE lgE accE addE qancE m hm n lg hnE hlgE hgt)
    (ip_spec_half dim n lg qclaPieceAddC_resource_is_the_parse hgt hlo hhi)

/-! ### §17g ANTI-VACUITY AND THE CONTROLS -/

theorem qclaInPlaceStd_column_is_satisfiable :
    SpecCost [("n", 5), ("lg", 2)] []
      (elabAt cxGadgets [] (0 + 22) [("n", 5), ("lg", 2)]
        (Circ.call "qclaInPlaceStd" [.var "n", .var "lg"] MapExpr.idM))
      cxInPlaceStdReq cxDefs 64 (cxCtxNL 64 5 2) :=
  qclaInPlaceStd_R_count_parsed_holds 64 5 2 [("n", 5), ("lg", 2)] 0
    (.var "n") (.var "lg") MapExpr.idM rfl rfl rfl (by norm_num) (by norm_num) (by norm_num)

/-- THE `lgM1` INDICATOR REALLY DOES SWITCH, and both branches are exercised: at `n = 4 = 2^2`
    it reads `1`, at `n = 5` it reads `2`.  A proof that only ever saw one branch would be a proof
    about half the widths. -/
theorem lgM1_switches : lgM1N 4 2 = 1 ∧ lgM1N 5 2 = 2 ∧ lgM1N 8 3 = 2 ∧ lgM1N 9 3 = 3 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- …and Draper's `mod-2n-sec` count and the circuit's agree at BOTH branches:
    `10·4 − 6·w(3) − 6·⌊log 3⌋ − 12 = 40 − 12 − 6 − 12 = 10` and
    `10·5 − 6·w(4) − 6·⌊log 4⌋ − 12 = 50 − 6 − 12 − 12 = 20`. -/
theorem ip_toffoli_agrees_at_both_branches :
    ipToffN 4 2 = 10 ∧ ipToffN 5 2 = 20 ∧ binWeight 3 = 2 ∧ binWeight 4 = 1 :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem qclaInPlaceStd_unelaborated_call_refuses_to_price (env : VarEnv) :
    Circ.cost? env []
      (elabAt cxGadgets [] 0 env (Circ.call "qclaInPlaceStd" [.lit 5, .lit 2] MapExpr.idM))
      = none := rfl

theorem qclaInPlaceStd_at_twentytwo_peels_reads_the_vector :
    Circ.cost? [] []
      (elabAt cxGadgets [] 22 [] (Circ.call "qclaInPlaceStd" [.lit 5, .lit 2] MapExpr.idM))
      = some { t := 140, toff := 20, cliff := 23 } := rfl

end FormalRV.Audit.CainXu2026.ResourceProof
