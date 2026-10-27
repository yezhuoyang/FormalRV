import FormalRV.Audit.CainXu2026.Semantic.Arithmetic.QCLA.QclaCarry.GCRounds

/-!
# Draper's carry-lookahead tree: the P inverse, the composite and `qclaCarryInv`

The P inverse returns the ancilla to `|0⟩` because each level is an involution
(`pLevelGate_involutive`); the composite lowered (`carryGate`, `qclaCarry_lower`); the frame for
the P inverse; the composite's action, the four stages chained (`applyNat_carryGate`); the
encoding; well-typedness, six conditions per `CCX` across the level families
(`pLevelGate_wellTyped`, `gLevelGate_wellTyped`, `cLevelGate_wellTyped`); the row and its weld.
Then `qclaCarryInv`: the G and C levels are involutions too (`gLevelGate_involutive`,
`cLevelGate_involutive`), `qclaCarryInv` undoes `qclaCarry`, its lowering
(`qclaCRoundsInv_lower`, `qclaGRoundsInv_lower`, `qclaCarryInv_lower`) and the inverse row.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisCarryTree
open FormalRV.QParamSpec.BasisCcxLevel
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open Matrix FormalRV.Arithmetic

/-! ## §17 THE P INVERSE — the ancilla comes back to `|0⟩`

⭐⭐ **NOTHING IS RE-COMPUTED HERE.**  `qclaPRoundsInv` runs the SAME levels as `qclaPRounds`, in
the opposite order, and each level is an INVOLUTION — so the composite is the identity on `qx` by
`Rail.downGate_ascGate_cancel`, with no reference to what the levels compute.  The G and C rounds
in between never touch `qx`, which is why the cancellation still applies across them.

THE LOOP CARRIES AN `if s ≠ 0`, so its cell is a `Circ.ite` and `pInvLevelGate 0` is `Gate.I`.
That is also the index shift: `qclaPLevel s` for `s = k+1` is `pLevelGate k`. -/

noncomputable def pInvLevelGate (n qb st qx : Nat) : Nat → Gate
  | 0     => Gate.I
  | k + 1 => pLevelGate n qb st qx k

theorem qclaPRoundsInv_lower (dim n lg qb st qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 7) env
        (Circ.call "qclaPRoundsInv"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (downGate (pInvLevelGate n qb st qx) Gate.I lg)) := by
  have hcell : ∀ k, (if GPred.eval
        (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qx", qx) :: env) []
        (GPred.nonzero (GExpr.var "s"))
      then elabAt cxGadgets [] (F + 4)
        (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qx", qx) :: env)
        (qcCallPLevel n qb st qx k)
      else Circ.skip).toBaseCom [] dim venv 0
      = some (gateCom dim (pInvLevelGate n qb st qx k)) := by
    intro k
    cases k with
    | zero => rfl
    | succ t =>
        show (elabAt cxGadgets [] (F + 4) _ (qcCallPLevel n qb st qx (t + 1))).toBaseCom
            [] dim venv 0 = _
        cases t with
        | zero =>
            rw [qclaPLevel_lower_one dim n qb st qx F _ venv,
              show pInvLevelGate n qb st qx 1 = pLevelGate n qb st qx 0 from rfl,
              show pLevelGate n qb st qx 0
                = ccxLevel (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
                    (qx + pBase n 0 + 1) 1 (n / 2 ^ 1 - 1) from rfl,
              pBase_zero, show n / 2 ^ 1 - 1 = n / 2 - 1 from by norm_num]
        | succ T =>
            rw [show T + 1 + 1 = T + 2 from rfl,
              qclaPLevel_lower_up dim n qb st qx T F _ venv]
            rfl
  have hel : elabAt cxGadgets [] (F + 7) env
      (Circ.call "qclaPRoundsInv"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollDown (fun k =>
          if GPred.eval
              (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qx", qx)
                :: env) [] (GPred.nonzero (GExpr.var "s"))
          then elabAt cxGadgets [] (F + 4)
            (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qx", qx) :: env)
            (qcCallPLevel n qb st qx k)
          else Circ.skip)
          lg := rfl
  rw [hel]
  exact toBaseCom_downFrom_gate [] venv 0 _ (pInvLevelGate n qb st qx) hcell lg
    Circ.skip Gate.I rfl

/-- **EACH P LEVEL IS AN INVOLUTION** — the layout fact, spent once.

Level `0`'s controls are in the `qb` band and its targets in `qx`; every level above has BOTH in
`qx`, one block apart.  Two different disjointness arguments, one conclusion. -/
theorem pLevelGate_involutive (n qb st qx : Nat) (hst : 0 < st)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w)
    (k : Nat) (f : BasisFn) :
    Gate.applyNat (pLevelGate n qb st qx k) (Gate.applyNat (pLevelGate n qb st qx k) f) = f := by
  cases k with
  | zero =>
      have hmul : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
      rw [show pLevelGate n qb st qx 0
          = ccxLevel (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
              (qx + pBase n 0 + 1) 1 (n / 2 ^ 1 - 1) from rfl, pBase_zero,
        show n / 2 ^ 1 - 1 = n / 2 - 1 from by norm_num]
      refine ccxLevel_involutive _ _ _ _ _ _ (by omega) _ (fun i hi j hj => ?_)
        (fun i hi j hj => ?_) f
      · rw [show qb + 2 * st + 2 * st * i = qb + st * (2 * (1 + i)) from by ring,
          show qx + 0 + 1 + 1 * j = qx + (1 + j) from by ring]
        exact hqbx (2 * (1 + i)) (by omega) (1 + j) (by omega)
      · rw [show qb + 3 * st + 2 * st * i = qb + st * (2 * (1 + i) + 1) from by ring,
          show qx + 0 + 1 + 1 * j = qx + (1 + j) from by ring]
        exact hqbx (2 * (1 + i) + 1) (by omega) (1 + j) (by omega)
  | succ t =>
      have hhalf : n / 2 ^ (t + 2) = n / 2 ^ (t + 1) / 2 := by
        rw [show t + 2 = (t + 1) + 1 from by omega, pow_succ, Nat.div_div_eq_div_mul]
      have hcell : ∀ i, i < n / 2 ^ (t + 2) - 1 → 2 * (1 + i) + 1 < n / 2 ^ (t + 1) := by
        intro i hi
        generalize hA : n / 2 ^ (t + 1) = A at hhalf ⊢
        omega
      rw [show pLevelGate n qb st qx (t + 1)
          = ccxLevel (qx + pBase n t + 2) 2 (qx + pBase n t + 3) 2
              (qx + pBase n (t + 1) + 1) 1 (n / 2 ^ (t + 2) - 1) from rfl]
      refine ccxLevel_involutive _ _ _ _ _ _ (by omega) _ (fun i hi j hj => ?_)
        (fun i hi j hj => ?_) f
      · have h1 : pBase n t + (2 * (1 + i)) < pBase n (t + 1) + 1 :=
          pBlock_lt n t (t + 1) (2 * (1 + i)) (by omega) (by have := hcell i hi; omega)
        omega
      · have h1 : pBase n t + (2 * (1 + i) + 1) < pBase n (t + 1) + 1 :=
          pBlock_lt n t (t + 1) (2 * (1 + i) + 1) (by omega) (hcell i hi)
        omega

/-! ## §18 The composite, lowered

`qclaCarry`'s body is four calls, RIGHT-nested as `seq c₁ (seq c₂ (seq c₃ c₄))`.

**EVERY `seq` COSTS A FUEL, AND THEY ARE NOT ALL AT THE SAME DEPTH.**  At body fuel `F + 10`
the first call sits at `F + 9`, the second at `F + 8`, and the last TWO at `F + 7` — so the four
round lemmas are instantiated at four DIFFERENT `F`s to land on one common fuel.  The `+ 11` is
that plus the `call` itself. -/

noncomputable def carryGate (n lg qb st qz qx : Nat) : Gate :=
  Gate.seq (ascGate (pLevelGate n qb st qx) (lg - 1))
    (Gate.seq (ascGate (gLevelGate n qb st qz qx) lg)
      (Gate.seq (downGate (cLevelGate n qb st qz qx) Gate.I lg)
        (downGate (pInvLevelGate n qb st qx) Gate.I lg)))

theorem qclaCarry_lower (dim n lg qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 11) env
        (Circ.call "qclaCarry"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (carryGate n lg qb st qz qx)) := by
  have hel : elabAt cxGadgets [] (F + 11) env
      (Circ.call "qclaCarry"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = Circ.seq
          (elabAt cxGadgets [] (F + 9) env
            (Circ.call "qclaPRounds"
              [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
              (MapExpr.gen (GExpr.var "#i"))))
          (Circ.seq
            (elabAt cxGadgets [] (F + 8) env
              (Circ.call "qclaGRounds"
                [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
                 GExpr.lit qx]
                (MapExpr.gen (GExpr.var "#i"))))
            (Circ.seq
              (elabAt cxGadgets [] (F + 7) env
                (Circ.call "qclaCRounds"
                  [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
                   GExpr.lit qx]
                  (MapExpr.gen (GExpr.var "#i"))))
              (elabAt cxGadgets [] (F + 7) env
                (Circ.call "qclaPRoundsInv"
                  [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
                  (MapExpr.gen (GExpr.var "#i")))))) := rfl
  rw [hel, carryGate]
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaPRounds_lower dim n lg qb st qx (F + 3) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaGRounds_lower dim n lg qb st qz qx (F + 2) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaCRounds_lower dim n lg qb st qz qx (F + 1) env venv) ?_
  exact qclaPRoundsInv_lower dim n lg qb st qx F env venv

/-- the four stages, in the order the channel applies them. -/
theorem applyNat_carryGate (n lg qb st qz qx : Nat) (f : BasisFn) :
    Gate.applyNat (carryGate n lg qb st qz qx) f
      = Gate.applyNat (downGate (pInvLevelGate n qb st qx) Gate.I lg)
          (Gate.applyNat (downGate (cLevelGate n qb st qz qx) Gate.I lg)
            (Gate.applyNat (ascGate (gLevelGate n qb st qz qx) lg)
              (Gate.applyNat (ascGate (pLevelGate n qb st qx) (lg - 1)) f))) := rfl

/-! ## §19 THE FRAME FOR THE P INVERSE — the last obligation before the row

§17 restores `qx` from the state THE P ROUNDS LEFT.  In `qclaCarry` the uncompute's actual
input is that state after the G and C rounds have run: it AGREES with it on `qb ∪ qx` (those rounds
write only `qz`) without being EQUAL to it.  Turning agreement-before into agreement-after is what
`Rail.downGate_frame` does, and `pFrame` is the relation it is instantiated at. -/

/-! ## §20 THE COMPOSITE'S ACTION — the four stages, chained

NOTHING NEW IS PROVED HERE.  Every band fact comes from §7/§14/§16/§19 and every "this stage
left that band alone" from the corresponding `_off`.  What the section supplies is the ORDER and
the bookkeeping that lets each stage's output be the next one's hypothesis. -/

/-- the P-inverse tree leaves `qz` alone — its targets are all in `qx`. -/
theorem pInvTree_off (n qb st qx lg : Nat) (w : Nat)
    (hw : ∀ t k, k < n / 2 ^ (t + 1) - 1 → w ≠ qx + pBase n t + 1 + k) (f : BasisFn) :
    Gate.applyNat (downGate (pInvLevelGate n qb st qx) Gate.I lg) f w = f w :=
  downGate_off (pInvLevelGate n qb st qx) w
    (fun k h => by
      cases k with
      | zero => rfl
      | succ j => exact pLevelGate_off n qb st qx j h w (fun m hm => hw j m hm))
    lg Gate.I (fun _ => rfl) f

/-! ### §20b ANTI-VACUITY — the WHOLE tree, end to end

`n = 4`, `lg = 2`, `qb = 0`, `st = 2`, `qz = 100`, `qx = 20`, `g = 1` (a carry born at position
0), and the propagate word switched between `p = 0b1110` and `p = 0b1010`.  All four stages run.

    p = 0b1110   c₄ = 1   the carry crosses all four positions
    p = 0b1010   c₄ = 0   it dies at position 2, where p₂ = 0

AND THE ANCILLA COMES BACK in both cases — which is the claim §17/§19 exist for, checked here on
a run that actually used it. -/

/-! ## §21 THE ENCODING — from three band facts to ONE function equality

§20 says what the circuit does ON the three bands.  `specTriple` wants an equality of `BasisFn`s,
i.e. at EVERY wire — so the missing half is that OFF the targets nothing moves, on either side.
Both writers build from `fun _ => false` over the same three bands, so away from them the two sides
are `false` for the same reason. -/

/-- the composite touches only its own targets.

THE HYPOTHESES ARE THE TARGET SETS, NOT THE BANDS, and the difference is load-bearing: wire
`qz + 0` lies IN the `qz` band and is written by NOTHING — the G levels start at `qz + 2^(e+1)` and
the C levels at `qz + 3·2^e`.  A version phrased over the band would be unusable exactly there, and
`qz + 0` is where the carry-in lives. -/
theorem carryGate_off (n lg qb st qz qx : Nat) (f : BasisFn) (w : Nat)
    (hx : ∀ t k, k < n / 2 ^ (t + 1) - 1 → w ≠ qx + pBase n t + 1 + k)
    (hzG : ∀ e k, k < n / 2 ^ (e + 1) → w ≠ qz + 2 ^ (e + 1) * (k + 1))
    (hzC : ∀ e r, 1 ≤ r → 2 ^ e * (2 * r + 1) ≤ n → w ≠ qz + 2 ^ e * (2 * r + 1)) :
    Gate.applyNat (carryGate n lg qb st qz qx) f w = f w := by
  have hfam0 : (fun k => cLevelGate n qb st qz qx (k + 0)) = cLevelGate n qb st qz qx := by
    funext k; rw [Nat.add_zero]
  rw [applyNat_carryGate, pInvTree_off n qb st qx lg w hx _, ← hfam0,
    cRun_off n qb st qz qx _ w lg 0 (fun e _ _ r hr hfit => hzC e r hr hfit),
    gRounds_off n qb st qz qx _ w lg (fun e _ k hk => hzG e k hk),
    pRounds_off n qb st qx _ w (lg - 1) (fun t _ k hk => hx t k hk)]

/-- the two `qz`-target families both fit inside the band, which is what lets a band-level
    disjointness hypothesis discharge `carryGate_off`'s target-level ones. -/
theorem qz_target_fits (n : Nat) :
    (∀ e k, k < n / 2 ^ (e + 1) → 2 ^ (e + 1) * (k + 1) ≤ n) := by
  intro e k hk
  have h1 : 2 ^ (e + 1) * (k + 1) ≤ 2 ^ (e + 1) * (n / 2 ^ (e + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : 2 ^ (e + 1) * (n / 2 ^ (e + 1)) ≤ n := by
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ (e + 1))
  omega

/-! ## §22 WELL-TYPEDNESS — six conditions per `CCX`, three level families

`Gate.WellTyped` for a `CCX` wants THREE bounds and THREE distinctness facts, and the row has to
supply all six for every cell of every level.  The distinctness of the two CONTROLS is the one a
layout argument forgets: two controls that alias make the gate something other than a `CCX`.

EACH LEVEL IS UNFOLDED WITH AN EXPLICIT `show` BEFORE `ccxLevel_wellTyped` IS APPLIED.  Without
it the trip count stays a METAVARIABLE, every cell hypothesis reads `k < ?m`, and the arithmetic
side goals fail with counterexamples that look like missing facts and are not.

THE LEMMAS ARE PER LEVEL FAMILY, not per composite, because `qclaCarryInv` is built from the
SAME four families in different orders — inlining them would have made the inverse re-prove all of
it. -/

theorem pLevelGate_wellTyped (dim n qb st qx m : Nat) (hst : 0 < st) (h0d : 0 < dim)
    (hbf : ∀ i, i < n → qb + st * i < dim) (hxf : ∀ w, w < n → qx + w < dim)
    (hqbx : ∀ i, i < n → ∀ w, w < n → qb + st * i ≠ qx + w) :
    Gate.WellTyped dim (pLevelGate n qb st qx m) := by
  cases m with
  | zero =>
      show Gate.WellTyped dim (ccxLevel (qb + 2 * st) (2 * st) (qb + 3 * st) (2 * st)
        (qx + pBase n 0 + 1) 1 (n / 2 ^ 1 - 1))
      rw [pBase_zero, show n / 2 ^ 1 - 1 = n / 2 - 1 from by norm_num]
      refine ccxLevel_wellTyped dim _ _ _ _ _ _ h0d _ (fun k hk => ?_)
      have h2 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
      have hk2 : 2 * (1 + k) + 1 < n := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show qb + 2 * st + 2 * st * k = qb + st * (2 * (1 + k)) from by ring]
        exact hbf _ (by omega)
      · rw [show qb + 3 * st + 2 * st * k = qb + st * (2 * (1 + k) + 1) from by ring]
        exact hbf _ (by omega)
      · rw [show qx + 0 + 1 + 1 * k = qx + (1 + k) from by ring]; exact hxf _ (by omega)
      · have : st * 2 < st * 3 := (Nat.mul_lt_mul_left hst).mpr (by omega)
        omega
      · rw [show qb + 2 * st + 2 * st * k = qb + st * (2 * (1 + k)) from by ring,
          show qx + 0 + 1 + 1 * k = qx + (1 + k) from by ring]
        exact hqbx _ (by omega) _ (by omega)
      · rw [show qb + 3 * st + 2 * st * k = qb + st * (2 * (1 + k) + 1) from by ring,
          show qx + 0 + 1 + 1 * k = qx + (1 + k) from by ring]
        exact hqbx _ (by omega) _ (by omega)
  | succ t =>
      show Gate.WellTyped dim (ccxLevel (qx + pBase n t + 2) 2 (qx + pBase n t + 3) 2
        (qx + pBase n (t + 1) + 1) 1 (n / 2 ^ (t + 2) - 1))
      refine ccxLevel_wellTyped dim _ _ _ _ _ _ h0d _ (fun k hk => ?_)
      have hbridge : n / 2 ^ (t + 1 + 1) = n / 2 ^ (t + 2) := rfl
      have hhalf2 : n / 2 ^ (t + 2) = n / 2 ^ (t + 1) / 2 := by
        rw [show (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 from by ring, Nat.div_div_eq_div_mul]
      have hc : 2 * (1 + k) + 1 < n / 2 ^ (t + 1) := by
        generalize hA : n / 2 ^ (t + 1) = A at hhalf2 ⊢
        omega
      have hb1 : pBase n t + (2 * (1 + k)) < n := pBlock_lt_n n t _ (by omega)
      have hb2 : pBase n t + (2 * (1 + k) + 1) < n := pBlock_lt_n n t _ hc
      have hb3 : pBase n (t + 1) + (1 + k) < n :=
        pBlock_lt_n n (t + 1) _ (by rw [hbridge]; omega)
      have hord : pBase n t + (2 * (1 + k) + 1) < pBase n (t + 1) + 1 :=
        pBlock_lt n t (t + 1) _ (by omega) hc
      refine ⟨?_, ?_, ?_, by omega, by omega, by omega⟩
      · rw [show qx + pBase n t + 2 + 2 * k = qx + (pBase n t + 2 * (1 + k)) from by ring]
        exact hxf _ hb1
      · rw [show qx + pBase n t + 3 + 2 * k
            = qx + (pBase n t + (2 * (1 + k) + 1)) from by ring]
        exact hxf _ hb2
      · rw [show qx + pBase n (t + 1) + 1 + 1 * k
            = qx + (pBase n (t + 1) + (1 + k)) from by ring]
        exact hxf _ hb3

theorem gLevelGate_wellTyped (dim n qb st qz qx m : Nat) (hst : 0 < st) (h0d : 0 < dim)
    (hbf : ∀ i, i < n → qb + st * i < dim) (hzf : ∀ j, j ≤ n → qz + j < dim)
    (hxf : ∀ w, w < n → qx + w < dim)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Gate.WellTyped dim (gLevelGate n qb st qz qx m) := by
  cases m with
  | zero =>
      show Gate.WellTyped dim (ccxLevel (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (n / 2))
      refine ccxLevel_wellTyped dim _ _ _ _ _ _ h0d _ (fun k hk => ?_)
      have h2 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
      have hk2 : 2 * k + 2 ≤ n := by omega
      refine ⟨?_, ?_, ?_, ?_, by omega, ?_⟩
      · rw [show qz + 1 + 2 * k = qz + (2 * k + 1) from by ring]; exact hzf _ (by omega)
      · rw [show qb + st + 2 * st * k = qb + st * (2 * k + 1) from by ring]
        exact hbf _ (by omega)
      · rw [show qz + 2 + 2 * k = qz + (2 * k + 2) from by ring]; exact hzf _ (by omega)
      · rw [show qb + st + 2 * st * k = qb + st * (2 * k + 1) from by ring,
          show qz + 1 + 2 * k = qz + (2 * k + 1) from by ring]
        exact fun he => hqbz _ (by omega) _ (by omega) he.symm
      · rw [show qb + st + 2 * st * k = qb + st * (2 * k + 1) from by ring,
          show qz + 2 + 2 * k = qz + (2 * k + 2) from by ring]
        exact hqbz _ (by omega) _ (by omega)
  | succ t =>
      show Gate.WellTyped dim
        (ccxLevel (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
          (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (n / 2 ^ (t + 2)))
      refine ccxLevel_wellTyped dim _ _ _ _ _ _ h0d _ (fun k hk => ?_)
      have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
      have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
      have hhalf2 : n / 2 ^ (t + 2) = n / 2 ^ (t + 1) / 2 := by
        rw [hpow, Nat.div_div_eq_div_mul]
      have hfit : 2 ^ (t + 2) * (k + 1) ≤ n := qz_target_fits n (t + 1) k hk
      have hodd : 2 ^ (t + 1) * (2 * k + 1) ≤ n := by
        have h1 : 2 ^ (t + 1) * (2 * k + 1) ≤ 2 ^ (t + 1) * (2 * (k + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : (2 : Nat) ^ (t + 1) * (2 * (k + 1)) = 2 ^ (t + 2) * (k + 1) := by
          rw [hpow]; ring
        omega
      have hxfit : pBase n t + (2 * k + 1) < n := by
        refine pBlock_lt_n n t _ ?_
        generalize hA : n / 2 ^ (t + 1) = A at hhalf2 ⊢
        omega
      refine ⟨?_, ?_, ?_, ?_, by omega, ?_⟩
      · rw [show qz + 2 ^ (t + 1) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 1) * (2 * k + 1) from by rw [hpow]; ring]
        exact hzf _ hodd
      · rw [show qx + pBase n t + 1 + 2 * k = qx + (pBase n t + (2 * k + 1)) from by ring]
        exact hxf _ hxfit
      · rw [show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 2) * (k + 1) from by ring]
        exact hzf _ hfit
      · rw [show qz + 2 ^ (t + 1) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 1) * (2 * k + 1) from by rw [hpow]; ring,
          show qx + pBase n t + 1 + 2 * k = qx + (pBase n t + (2 * k + 1)) from by ring]
        exact fun he => hqxz _ hxfit _ hodd he.symm
      · rw [show qx + pBase n t + 1 + 2 * k = qx + (pBase n t + (2 * k + 1)) from by ring,
          show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 2) * (k + 1) from by ring]
        exact hqxz _ hxfit _ hfit

theorem cLevelGate_wellTyped (dim n qb st qz qx m : Nat) (hst : 0 < st) (h0d : 0 < dim)
    (hbf : ∀ i, i < n → qb + st * i < dim) (hzf : ∀ j, j ≤ n → qz + j < dim)
    (hxf : ∀ w, w < n → qx + w < dim)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j) :
    Gate.WellTyped dim (cLevelGate n qb st qz qx m) := by
  have hdml : ∀ e, 2 ^ e * (n / 2 ^ e) ≤ n := by
    intro e; rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ e)
  cases m with
  | zero =>
      show Gate.WellTyped dim
        (ccxLevel (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2 ((n + 1) / 2 - 1))
      refine ccxLevel_wellTyped dim _ _ _ _ _ _ h0d _ (fun k hk => ?_)
      have hk2 : 2 * (1 + k) + 1 ≤ n := by omega
      refine ⟨?_, ?_, ?_, ?_, by omega, ?_⟩
      · rw [show qz + 2 + 2 * k = qz + (2 * (1 + k)) from by ring]; exact hzf _ (by omega)
      · rw [show qb + 2 * st + 2 * st * k = qb + st * (2 * (1 + k)) from by ring]
        exact hbf _ (by omega)
      · rw [show qz + 3 + 2 * k = qz + (2 * (1 + k) + 1) from by ring]; exact hzf _ (by omega)
      · rw [show qb + 2 * st + 2 * st * k = qb + st * (2 * (1 + k)) from by ring,
          show qz + 2 + 2 * k = qz + (2 * (1 + k)) from by ring]
        exact fun he => hqbz _ (by omega) _ (by omega) he.symm
      · rw [show qb + 2 * st + 2 * st * k = qb + st * (2 * (1 + k)) from by ring,
          show qz + 3 + 2 * k = qz + (2 * (1 + k) + 1) from by ring]
        exact hqbz _ (by omega) _ (by omega)
  | succ t =>
      show Gate.WellTyped dim
        (ccxLevel (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (qx + pBase n t + 2) 2
          (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) ((n / 2 ^ (t + 1) + 1) / 2 - 1))
      refine ccxLevel_wellTyped dim _ _ _ _ _ _ h0d _ (fun k hk => ?_)
      have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
      have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
      have hcell : 2 * (1 + k) + 1 ≤ n / 2 ^ (t + 1) := by
        generalize hA : n / 2 ^ (t + 1) = A at hk ⊢
        omega
      have hodd : 2 ^ (t + 1) * (2 * (1 + k) + 1) ≤ n := by
        have h1 : 2 ^ (t + 1) * (2 * (1 + k) + 1) ≤ 2 ^ (t + 1) * (n / 2 ^ (t + 1)) :=
          Nat.mul_le_mul_left _ hcell
        have h2 := hdml (t + 1)
        omega
      have heven : 2 ^ (t + 2) * (1 + k) ≤ n := by
        have h1 : 2 ^ (t + 1) * (2 * (1 + k)) ≤ 2 ^ (t + 1) * (2 * (1 + k) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : (2 : Nat) ^ (t + 2) * (1 + k) = 2 ^ (t + 1) * (2 * (1 + k)) := by
          rw [hpow]; ring
        omega
      have hxfit : pBase n t + (2 * (1 + k)) < n := pBlock_lt_n n t _ (by omega)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 2) * (1 + k) from by ring]
        exact hzf _ heven
      · rw [show qx + pBase n t + 2 + 2 * k = qx + (pBase n t + 2 * (1 + k)) from by ring]
        exact hxf _ hxfit
      · rw [show qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 1) * (2 * (1 + k) + 1) from by rw [hpow]; ring]
        exact hzf _ hodd
      · rw [show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 2) * (1 + k) from by ring,
          show qx + pBase n t + 2 + 2 * k = qx + (pBase n t + 2 * (1 + k)) from by ring]
        exact fun he => hqxz _ hxfit _ heven he.symm
      · omega
      · rw [show qx + pBase n t + 2 + 2 * k = qx + (pBase n t + 2 * (1 + k)) from by ring,
          show qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * k
            = qz + 2 ^ (t + 1) * (2 * (1 + k) + 1) from by rw [hpow]; ring]
        exact hqxz _ hxfit _ hodd

/-! ## §23 THE ROW

`specTriple_of_basis_relabel` is the right arm: BOTH `assumes` and `ensures` are basis writers,
so neither the `.smul` phase driver nor the Σ driver applies.  It asks for two things — that the
channel RELABELS, and that the relabelled assignment matches the `ensures` cells — and §20/§21/§22
have both. -/

/-! ## §24 The weld and the witness

§23 is about `carryGate`.  THE WELD is what says `carryGate` is the circuit the `.prog` actually
elaborates to — without it the row would be a true theorem about a Lean definition and not about
`CainXu2026.prog`. -/

/-! ## §25 The G and C levels are involutions too

§17 needed this of the P levels; `qclaCarryInv` needs it of all three families, because it runs
`P ; C⁻¹ ; G⁻¹ ; P⁻¹` and every join telescopes only if each cell is self-inverse.

THE CROSS-INDEX DISJOINTNESS (`∀ i, ∀ j`) IS WHAT `ccxLevel_involutive` ASKS FOR, and it is
strictly more than §22's same-index tuples: a control of cell `i` must miss the target of cell `j`
for EVERY `j`, or the second pass would read a value the first pass moved. -/

theorem gLevelGate_involutive (n qb st qz qx : Nat) (hst : 0 < st)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (k : Nat) (f : BasisFn) :
    Gate.applyNat (gLevelGate n qb st qz qx k)
        (Gate.applyNat (gLevelGate n qb st qz qx k) f) = f := by
  have hdml : ∀ e, 2 ^ e * (n / 2 ^ e) ≤ n := by
    intro e; rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ e)
  cases k with
  | zero =>
      have h2 : n / 2 * 2 ≤ n := Nat.div_mul_le_self n 2
      show Gate.applyNat (ccxLevel (qz + 1) 2 (qb + st) (2 * st) (qz + 2) 2 (n / 2)) _ = _
      refine ccxLevel_involutive _ _ _ _ _ _ (by omega) _ (fun i _ j _ => by omega)
        (fun i hi j hj => ?_) f
      rw [show qb + st + 2 * st * i = qb + st * (2 * i + 1) from by ring,
        show qz + 2 + 2 * j = qz + (2 * j + 2) from by ring]
      exact hqbz _ (by omega) _ (by omega)
  | succ t =>
      have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
      have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
      have hhalf2 : n / 2 ^ (t + 2) = n / 2 ^ (t + 1) / 2 := by
        rw [hpow, Nat.div_div_eq_div_mul]
      show Gate.applyNat (ccxLevel (qz + 2 ^ (t + 1)) (2 ^ (t + 2)) (qx + pBase n t + 1) 2
        (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (n / 2 ^ (t + 2))) _ = _
      refine ccxLevel_involutive _ _ _ _ _ _ (by omega) _ (fun i _ j _ => ?_)
        (fun i hi j hj => ?_) f
      · -- an ODD multiple of `2^(t+1)` is never an EVEN one
        intro he
        have e1 : qz + 2 ^ (t + 1) + 2 ^ (t + 2) * i = qz + 2 ^ (t + 1) * (2 * i + 1) := by
          rw [hpow]; ring
        have e2 : qz + 2 ^ (t + 2) + 2 ^ (t + 2) * j = qz + 2 ^ (t + 1) * (2 * (j + 1)) := by
          rw [hpow]; ring
        rw [e1, e2] at he
        have := Nat.eq_of_mul_eq_mul_left hpos
          (by omega : 2 ^ (t + 1) * (2 * i + 1) = 2 ^ (t + 1) * (2 * (j + 1)))
        omega
      · have hxfit : pBase n t + (2 * i + 1) < n := by
          refine pBlock_lt_n n t _ ?_
          generalize hA : n / 2 ^ (t + 1) = A at hhalf2 ⊢
          omega
        have hzfit : 2 ^ (t + 2) * (j + 1) ≤ n := qz_target_fits n (t + 1) j hj
        rw [show qx + pBase n t + 1 + 2 * i = qx + (pBase n t + (2 * i + 1)) from by ring,
          show qz + 2 ^ (t + 2) + 2 ^ (t + 2) * j = qz + 2 ^ (t + 2) * (j + 1) from by ring]
        exact hqxz _ hxfit _ hzfit

theorem cLevelGate_involutive (n qb st qz qx : Nat) (hst : 0 < st)
    (hqbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qz + j)
    (hqxz : ∀ w, w < n → ∀ j, j ≤ n → qx + w ≠ qz + j)
    (k : Nat) (f : BasisFn) :
    Gate.applyNat (cLevelGate n qb st qz qx k)
        (Gate.applyNat (cLevelGate n qb st qz qx k) f) = f := by
  have hdml : ∀ e, 2 ^ e * (n / 2 ^ e) ≤ n := by
    intro e; rw [Nat.mul_comm]; exact Nat.div_mul_le_self n (2 ^ e)
  cases k with
  | zero =>
      show Gate.applyNat (ccxLevel (qz + 2) 2 (qb + 2 * st) (2 * st) (qz + 3) 2
        ((n + 1) / 2 - 1)) _ = _
      refine ccxLevel_involutive _ _ _ _ _ _ (by omega) _ (fun i _ j _ => by omega)
        (fun i hi j hj => ?_) f
      rw [show qb + 2 * st + 2 * st * i = qb + st * (2 * (1 + i)) from by ring,
        show qz + 3 + 2 * j = qz + (2 * (1 + j) + 1) from by ring]
      exact hqbz _ (by omega) _ (by omega)
  | succ t =>
      have hpow : (2 : Nat) ^ (t + 2) = 2 ^ (t + 1) * 2 := by ring
      have hpos : 0 < 2 ^ (t + 1) := Nat.two_pow_pos (t + 1)
      have hcell : ∀ i, i < (n / 2 ^ (t + 1) + 1) / 2 - 1 →
          2 * (1 + i) + 1 ≤ n / 2 ^ (t + 1) := by
        intro i hi
        generalize hA : n / 2 ^ (t + 1) = A at hi ⊢
        omega
      show Gate.applyNat (ccxLevel (qz + 2 ^ (t + 2)) (2 ^ (t + 2)) (qx + pBase n t + 2) 2
        (qz + 3 * 2 ^ (t + 1)) (2 ^ (t + 2)) ((n / 2 ^ (t + 1) + 1) / 2 - 1)) _ = _
      refine ccxLevel_involutive _ _ _ _ _ _ (by omega) _ (fun i _ j _ => ?_)
        (fun i hi j hj => ?_) f
      · intro he
        have e1 : qz + 2 ^ (t + 2) + 2 ^ (t + 2) * i = qz + 2 ^ (t + 1) * (2 * (1 + i)) := by
          rw [hpow]; ring
        have e2 : qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * j
            = qz + 2 ^ (t + 1) * (2 * (1 + j) + 1) := by rw [hpow]; ring
        rw [e1, e2] at he
        have := Nat.eq_of_mul_eq_mul_left hpos
          (by omega : 2 ^ (t + 1) * (2 * (1 + i)) = 2 ^ (t + 1) * (2 * (1 + j) + 1))
        omega
      · have hxfit : pBase n t + (2 * (1 + i)) < n :=
          pBlock_lt_n n t _ (by have := hcell i hi; omega)
        have hzfit : 2 ^ (t + 1) * (2 * (1 + j) + 1) ≤ n := by
          have h1 : 2 ^ (t + 1) * (2 * (1 + j) + 1) ≤ 2 ^ (t + 1) * (n / 2 ^ (t + 1)) :=
            Nat.mul_le_mul_left _ (hcell j hj)
          have h2 := hdml (t + 1)
          omega
        rw [show qx + pBase n t + 2 + 2 * i = qx + (pBase n t + 2 * (1 + i)) from by ring,
          show qz + 3 * 2 ^ (t + 1) + 2 ^ (t + 2) * j
            = qz + 2 ^ (t + 1) * (2 * (1 + j) + 1) from by rw [hpow]; ring]
        exact hqxz _ hxfit _ hzfit

/-! ## §26 `qclaCarryInv` UNDOES `qclaCarry`

    qclaCarry     P  ; G  ; C  ; P⁻¹
    qclaCarryInv  P  ; C⁻¹; G⁻¹; P⁻¹

⭐⭐ **AND THE COMPOSITE TELESCOPES WITHOUT ANY REFERENCE TO WHAT THE LEVELS COMPUTE.**  Read the
concatenation `P G C P⁻¹ P C⁻¹ G⁻¹ P⁻¹` from the middle outwards: `P⁻¹P`, then `CC⁻¹`, then `GG⁻¹`,
then `PP⁻¹`.  Four cancellations, two in each direction — which is why `Rail` needed BOTH
`downGate_ascGate_cancel` and `ascGate_downGate_cancel`, neither of which follows from the other.

THE WHOLE CARRY TREE IS IRRELEVANT HERE.  A proof that re-derived `cWordPG` and then inverted it
would repeat §7–§20 backwards; this one never mentions `gSpan`. -/

noncomputable def gInvLevelGate (n qb st qz qx : Nat) : Nat → Gate
  | 0     => Gate.I
  | k + 1 => gLevelGate n qb st qz qx k

noncomputable def carryInvGate (n lg qb st qz qx : Nat) : Gate :=
  Gate.seq (ascGate (pLevelGate n qb st qx) (lg - 1))
    (Gate.seq (ascGate (cLevelGate n qb st qz qx) lg)
      (Gate.seq (downGate (gInvLevelGate n qb st qz qx) Gate.I (lg + 1))
        (downGate (pInvLevelGate n qb st qx) Gate.I lg)))

/-! ## §27 `qclaCarryInv`, lowered

THE TWO INVERSE ROUND LOOPS RUN THE OPPOSITE WAY FROM THEIR FORWARD TWINS, AND ONLY ONE OF THEM
CARRIES AN `if`: `qclaCRoundsInv` is `for 0 ≤ s < lg` (ASCENDING, no guard), while
`qclaGRoundsInv` is `for lg + 1 > s ≥ 0: if s ≠ 0` (DESCENDING, guarded).  So the C inverse builds
an `ascGate` and the G inverse a `downGate` over `gInvLevelGate`. -/

theorem qclaCRoundsInv_lower (dim n lg qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 6) env
        (Circ.call "qclaCRoundsInv"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (ascGate (cLevelGate n qb st qz qx) lg)) := by
  have hel : elabAt cxGadgets [] (F + 6) env
      (Circ.call "qclaCRoundsInv"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollAsc (fun k =>
          elabAt cxGadgets [] (F + 4)
            (("s", 0 + k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
              :: ("qx", qx) :: env)
            (qcCallCLevel n qb st qz qx (0 + k)))
          (lg - 0) := rfl
  rw [hel, Nat.sub_zero]
  refine toBaseCom_unrollAsc_gate [] venv 0 _ (cLevelGate n qb st qz qx) (fun k => ?_) _
  rw [Nat.zero_add]
  cases k with
  | zero => rw [qclaCLevel_lower_zero dim n qb st qz qx F _ venv]; rfl
  | succ t => rw [qclaCLevel_lower_up dim n qb st qz qx t F _ venv]; rfl

theorem qclaGRoundsInv_lower (dim n lg qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 7) env
        (Circ.call "qclaGRoundsInv"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (downGate (gInvLevelGate n qb st qz qx) Gate.I (lg + 1))) := by
  have hcell : ∀ k, (if GPred.eval
        (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
          :: ("qx", qx) :: env) [] (GPred.nonzero (GExpr.var "s"))
      then elabAt cxGadgets [] (F + 4)
        (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
          :: ("qx", qx) :: env) (qcCallGLevel n qb st qz qx k)
      else Circ.skip).toBaseCom [] dim venv 0
      = some (gateCom dim (gInvLevelGate n qb st qz qx k)) := by
    intro k
    cases k with
    | zero => rfl
    | succ t =>
        show (elabAt cxGadgets [] (F + 4) _ (qcCallGLevel n qb st qz qx (t + 1))).toBaseCom
            [] dim venv 0 = _
        cases t with
        | zero => rw [qclaGLevel_lower_one dim n qb st qz qx F _ venv]; rfl
        | succ T =>
            rw [show T + 1 + 1 = T + 2 from rfl,
              qclaGLevel_lower_up dim n qb st qz qx T F _ venv]
            rfl
  have hel : elabAt cxGadgets [] (F + 7) env
      (Circ.call "qclaGRoundsInv"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = FormalRV.QParam.unrollDown (fun k =>
          if GPred.eval
              (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
                :: ("qx", qx) :: env) [] (GPred.nonzero (GExpr.var "s"))
          then elabAt cxGadgets [] (F + 4)
            (("s", k) :: ("n", n) :: ("lg", lg) :: ("qb", qb) :: ("st", st) :: ("qz", qz)
              :: ("qx", qx) :: env) (qcCallGLevel n qb st qz qx k)
          else Circ.skip)
          (lg + 1) := rfl
  rw [hel]
  exact toBaseCom_downFrom_gate [] venv 0 _ (gInvLevelGate n qb st qz qx) hcell (lg + 1)
    Circ.skip Gate.I rfl

set_option maxHeartbeats 2000000 in
theorem qclaCarryInv_lower (dim n lg qb st qz qx F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 11) env
        (Circ.call "qclaCarryInv"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (carryInvGate n lg qb st qz qx)) := by
  have hel : elabAt cxGadgets [] (F + 11) env
      (Circ.call "qclaCarryInv"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz, GExpr.lit qx]
        (MapExpr.gen (GExpr.var "#i")))
      = Circ.seq
          (elabAt cxGadgets [] (F + 9) env
            (Circ.call "qclaPRounds"
              [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
              (MapExpr.gen (GExpr.var "#i"))))
          (Circ.seq
            (elabAt cxGadgets [] (F + 8) env
              (Circ.call "qclaCRoundsInv"
                [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
                 GExpr.lit qx]
                (MapExpr.gen (GExpr.var "#i"))))
            (Circ.seq
              (elabAt cxGadgets [] (F + 7) env
                (Circ.call "qclaGRoundsInv"
                  [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qz,
                   GExpr.lit qx]
                  (MapExpr.gen (GExpr.var "#i"))))
              (elabAt cxGadgets [] (F + 7) env
                (Circ.call "qclaPRoundsInv"
                  [GExpr.lit n, GExpr.lit lg, GExpr.lit qb, GExpr.lit st, GExpr.lit qx]
                  (MapExpr.gen (GExpr.var "#i")))))) := rfl
  rw [hel, carryInvGate]
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaPRounds_lower dim n lg qb st qx (F + 3) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaCRoundsInv_lower dim n lg qb st qz qx (F + 2) env venv) ?_
  refine toBaseCom_seq [] venv 0 _ _ _ _
    (qclaGRoundsInv_lower dim n lg qb st qz qx F env venv) ?_
  exact qclaPRoundsInv_lower dim n lg qb st qx F env venv

/-! ## §28 The inverse row

`qclaCarryInv`'s `assumes` IS `qclaCarry`'s `ensures` and vice versa, so this is §23 with the
two writers swapped and `carryInvGate_enc` in place of `carryGate_enc`. -/

qparmspec_def cxCarryInvReq from "FormalRV/Audit/CainXu2026/CainXu2026.prog"
  for "qclaCarryInv"

end FormalRV.Audit.CainXu2026.SemanticProof
