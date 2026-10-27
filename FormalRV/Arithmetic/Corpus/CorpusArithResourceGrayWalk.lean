/-
  FormalRV.Arithmetic.Corpus.CorpusArithResourceGrayWalk — ★★★★★★
  **`ulGrayWalk` — THE Σ-LEAF SELF-RECURSION, PRICED.  TWELVE ROWS SIT BEHIND THIS ONE.**

  ★ `phPhaseWalkSkeleton` (`CorpusArithResourcePhaseup`) showed the fuel-indexed rule works when the
  recursion bottoms out in `skip`.  **That is the easy case and it is the only one.**  `ulGrayWalk`
  bottoms out in a TABLE READ — a bitmask loop over `T[tOff + vPrefix]` — so its leaf depends on the
  SITE, and `unarylookup.prog` declares the total as
  `Σ k < 2^d . popc(W, T[tOff + vPrefix + k·2^i])` in exactly those characters.

  ## ★★ WHAT MAKES THIS THE KEYSTONE

  Measured, not assumed: `ulGrayRead` wraps `ulGrayWalk`; `Windowed`'s three Gray rows reach
  `ulGrayRead`; `phOneHotRead` IS a call to `ulGrayWalk` and `phPhaseupSkeleton` wraps it; and
  `msuMeasBitUncompute → phPhaseupSkeleton` puts all three `MeasuredSqrtUnlookup` rows behind it
  too.  ⚠ I had recorded the `msu*` rows as constant-leaf and reachable without this — **that was
  wrong**, and reading the call chain is what corrected it.

  ## ⚠⚠ THE THREE THINGS THAT ARE DIFFERENT FROM THE `skip`-LEAF CASE

  1. **THE TWO CHILDREN ARE AT DIFFERENT SITES.**  `unarylookup.prog:146,148` pass `vPrefix` and
     `vPrefix + 2^i` — this is a GRAY WALK, and the whole point is that the two subtrees read
     different halves of the table.  (`phPhaseWalkSkeleton` passed the same site twice, which is
     why `kidL = kidR` there.)
  2. **THE LEAF IS ITSELF A LOOP.**  `h0` is not `rfl`: it is `cost_unrollAsc_sum` +
     `Finset.sum_range_reflect` + `Grover.sum_bitmask`, i.e. the whole `ulWordCnots` column again,
     at the leaf of a recursion.
  3. **`hS` IS WHERE THE `Σ` LIVES.**  `CostSelfRec` §2c deliberately keeps `Finset` reasoning out
     of the rule, so the lane owns the index split: a subtree's `2^(d+1)` leaves are its children's
     `2^d` each, enumerated EVEN/ODD in the low bit (`k = 2m` under `kidL`, `k = 2m+1` under
     `kidR`), which is `CostSelfRec.sum_range_two_mul_split` plus `2m·2^i = m·2^(i+1)`.

  ⚠ THE FUEL DECOMPOSITION IS THE SAME TRAP AS BEFORE, one notch bigger: `h0` needs the `else`
  branch AND its loop AND the loop's cell, so `f = g + 5`; `hs` needs both children peelable by
  `elab_call_idM`, so `f = g + 9`.

  ⚠⚠ `specCostOK` CONSTRAINS FIVE KEYS.  `ops`/`qubits` dispatch to `True`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.Cost.CostSelfRec
import FormalRV.Arithmetic.Corpus.CorpusArithResourceUnaryLookupIter
open FormalRV.QParamSpec.BasisCostAlgebra

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam
open FormalRV.QParamSpec.BasisRail

namespace FormalRV.QParamSpec.CorpusArithResourceGrayWalk

open FormalRV.QParamSpec.CorpusArithResourceUnaryLookup (ulG ulD)
open FormalRV.QParamSpec.CorpusArithResourceUnaryLookupIter
  (v_mi_gen ul_popc_lookup ul_bit_lookup list_range_map_sum)
open FormalRV.QParamSpec.CostSelfRec
  (scale cost_selfrec_binary_leafsum_fueled sum_range_two_mul_split)
open FormalRV.QParamSpec.BasisCostAlgebra (popcN sum_bitmask cost_seq cost_add_eq cost_unrollAsc_sum)

/-! ## §1 THE FAMILY — depth, FUEL, and a THREE-part site

★ `σ = Nat × Nat × Nat` is `(i, parent, vPrefix)`.  `W`, `posBase`, `posStride`, `tOff` are fixed
across the whole recursion, so they are parameters of the lane rather than of the site. -/

variable (WD PB PS TO : Nat) (TVa : Nat → Nat) (G : GadgetEnv) (aenv : ArrEnv)
  (env lenv : VarEnv)

/-! ⚠⚠⚠ **`lenv` IS NOT DECORATION.**  A `for` loop elaborates its cell under `("j", k) :: env` and
the loop rule asks for the cell's price AT THE CALLER'S env.  `cost_call_forRange_sum_env` bridges
that with `groundAfter`, which **can never be true above a self-recursion**: it bottoms out at
`isGround`, `isGround (.call …) = false` unconditionally, and it takes BOTH branches of an `ite`
without evaluating the predicate — so a `d != 0` recursion never terminates syntactically.
So the price is stated at a cost env `lenv` DECOUPLED from the elaboration env `env`, which costs
nothing: a primitive's price does not read the env, so every `rfl` below is unchanged. -/

/-- ⚠⚠⚠ **THE ONE FACT ABOUT THE ENVIRONMENT THIS LANE NEEDS — AND `rfl` TRANSPORT IS A MYTH.**
    A cost lemma stated at `ulG` does NOT transport to a file that `use`s `unarylookup.prog` by
    `rfl`: `elabAt` matches FUEL first, so at a symbolic fuel both sides are stuck before any
    `GadgetEnv.find` happens, and closing the goal would need `phG ≡ ulG` — which is false (37
    gadgets against 10).  I MEASURED this as an `example … := rfl` and it FAILED.
    What DOES transport is the LOOKUP.  `ulGrayWalk`'s body calls nothing but itself, so any
    environment agreeing on THIS ONE NAME elaborates and prices it identically — and that
    agreement is `rfl` in each using file.  Every lemma below is therefore stated at an arbitrary
    `G` with `gwHas G`, and `phG`/`wdG` instantiate it instead of re-proving it. -/
abbrev gwHas (E : GadgetEnv) : Prop :=
  GadgetEnv.find E "ulGrayWalk" = GadgetEnv.find ulG "ulGrayWalk"

/-- the home instance — and an anti-drift pin: an edit to `ulGrayWalk` breaks it loudly. -/
theorem gwHas_ulG : gwHas ulG := rfl

abbrev gwC (d f : Nat) (x : Nat × Nat × Nat) : Circ :=
  elabAt G aenv f env
    (Circ.call "ulGrayWalk"
      [GExpr.lit d, GExpr.lit x.1, GExpr.lit x.2.1, GExpr.lit x.2.2,
       GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO] MapExpr.idM)

/-- the LEFT child keeps the prefix; the RIGHT child adds `2^i`.  ⚠ THIS is the Gray walk. -/
abbrev gwKidL (_d : Nat) (x : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (x.1 + 1, 2 * x.1 + 2, x.2.2)

abbrev gwKidR (_d : Nat) (x : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (x.1 + 1, 2 * x.1 + 2, x.2.2 + 2 ^ x.1)

/-- the per-node price: two `CCX` and three Clifford. -/
abbrev gwP : Cost := { t := 14, toff := 2, cliff := 3, rot := 0, meas := 0 }

/-- ★ the LEAF TOTAL under a site — the `.prog`'s own `Σ k < 2^d . popc(W, T[tOff+vPrefix+k·2^i])`.
    ⚠ `toffoli`/`t` are ZERO at every leaf: the bottom of a Gray walk is CX-only. -/
abbrev gwS (d : Nat) (x : Nat × Nat × Nat) : Cost :=
  { t := 0, toff := 0,
    cliff := ∑ k ∈ Finset.range (2^d), popcN (TVa (TO + x.2.2 + k * 2 ^ x.1)) WD,
    rot := 0, meas := 0 }

abbrev gwThr (d : Nat) : Nat := 8 * d + 5

/-- ★ `scale n gwP` with the five keys EXPOSED.  `specCostOK` projects on a key and `scale` does
    not reduce that far on its own, so every caller of the walk needs this bridge — it lives here
    so that `phaseup` and `windowed` cite one copy. -/
theorem scale_gwP (n : Nat) :
    scale n gwP = { t := 14*n, toff := 2*n, cliff := 3*n, rot := 0, meas := 0 } := by
  simp [scale, Nat.mul_comm]

/-! ## §2 ★★★★★ `hS` — THE INDEX SPLIT, AND IT IS THE ONLY `Finset` REASONING HERE -/

theorem gw_hS : ∀ d x, gwS WD TO TVa (d+1) x
    = gwS WD TO TVa d (gwKidL d x) + gwS WD TO TVa d (gwKidR d x) := by
  intro d x
  obtain ⟨i, pa, v⟩ := x
  have hpow : (2:Nat)^(d+1) = 2 * 2^d := by rw [pow_succ]; omega
  have hsplit := sum_range_two_mul_split (2^d)
    (fun k => popcN (TVa (TO + v + k * 2^i)) WD)
  have hL : ∀ m : Nat, TO + v + (2*m) * 2^i = TO + v + m * 2^(i+1) := by
    intro m; rw [pow_succ]; ring
  have hR : ∀ m : Nat, TO + v + (2*m+1) * 2^i = TO + (v + 2^i) + m * 2^(i+1) := by
    intro m; rw [pow_succ]; ring
  simp only [gwS, gwKidL, gwKidR, cost_add_eq, Cost.mk.injEq]
  -- ⚠ the four zero keys collapse to `True`, which `rfl` does not inhabit.
  refine ⟨trivial, trivial, ?_, trivial, trivial⟩
  rw [hpow, hsplit]
  congr 1
  · exact Finset.sum_congr rfl (fun m _ => by rw [hL m])
  · exact Finset.sum_congr rfl (fun m _ => by rw [hR m])


/-! ## §4 ★★★★★★ THE TWO CIRCUIT OBLIGATIONS — and `ulGrayWalk` CLOSES

★ §2 discharged the only `Finset` obligation the rule leaves a lane.  What remained were the two
circuit facts, and neither needed a new rule: the LEAF is `ulWordCnots`'s column at a different
control, and the NODE is `phPhaseWalkSkeleton`'s seven-statement chain with eight arguments instead
of three. -/

open FormalRV.QParamSpec.CorpusArithResourceUnaryLookupIter (wcCell wcCell_cost)

/-- the eight arguments, at a site — written once because the node names them three times. -/
abbrev gwArgs (d : Nat) (x : Nat × Nat × Nat) : List GExpr :=
  [GExpr.lit d, GExpr.lit x.1, GExpr.lit x.2.1, GExpr.lit x.2.2,
   GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO]

/-- the node's five primitives. -/
abbrev gX (i : Nat) : Circ :=
  Circ.X (GExpr.add (GExpr.lit 1) (GExpr.mul (GExpr.lit 2) (GExpr.lit i)))

abbrev gCCX (i pa : Nat) : Circ :=
  Circ.CCX (GExpr.lit pa) (GExpr.add (GExpr.lit 1) (GExpr.mul (GExpr.lit 2) (GExpr.lit i)))
    (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.lit i)) (GExpr.lit 2))

abbrev gCX (i pa : Nat) : Circ :=
  Circ.CX (GExpr.lit pa) (GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.lit i)) (GExpr.lit 2))

/-- the LEFT recursive call AS THE BODY WRITES IT — `vPrefix` unchanged. -/
abbrev gRecL (d i v : Nat) : Circ :=
  Circ.call "ulGrayWalk"
    [GExpr.sub (GExpr.lit (d+1)) (GExpr.lit 1), GExpr.add (GExpr.lit i) (GExpr.lit 1),
     GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.lit i)) (GExpr.lit 2), GExpr.lit v,
     GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO] MapExpr.idM

/-- the RIGHT recursive call — `vPrefix + 2^i`.  ⚠ THIS is the Gray walk. -/
abbrev gRecR (d i v : Nat) : Circ :=
  Circ.call "ulGrayWalk"
    [GExpr.sub (GExpr.lit (d+1)) (GExpr.lit 1), GExpr.add (GExpr.lit i) (GExpr.lit 1),
     GExpr.add (GExpr.mul (GExpr.lit 2) (GExpr.lit i)) (GExpr.lit 2),
     GExpr.add (GExpr.lit v) (GExpr.pow (GExpr.lit 2) (GExpr.lit i)),
     GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO] MapExpr.idM

/-- ★ the argument normalisation, once per child. -/
theorem gwL_norm (hG : gwHas G) (g d i v : Nat) :
    elabAt G aenv (g+1) env (gRecL WD PB PS TO d i v)
      = elabAt G aenv (g+1) env
          (Circ.call "ulGrayWalk" (gwArgs WD PB PS TO d (i+1, 2*i+2, v)) MapExpr.idM) := by
  rw [FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g) (env := env)
        (n := "ulGrayWalk") (hG.trans rfl) _ rfl,
      FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g) (env := env)
        (n := "ulGrayWalk") (hG.trans rfl) _ rfl]
  rfl

theorem gwR_norm (hG : gwHas G) (g d i v : Nat) :
    elabAt G aenv (g+1) env (gRecR WD PB PS TO d i v)
      = elabAt G aenv (g+1) env
          (Circ.call "ulGrayWalk" (gwArgs WD PB PS TO d (i+1, 2*i+2, v + 2^i)) MapExpr.idM) := by
  rw [FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g) (env := env)
        (n := "ulGrayWalk") (hG.trans rfl) _ rfl,
      FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g) (env := env)
        (n := "ulGrayWalk") (hG.trans rfl) _ rfl]
  rfl

/-- §4.1 ★★★★★ THE LEAF — a bitmask loop over `T[tOff + vPrefix]`, at `parent` as control.
    ⚠ `gwThr 0 = 5`: call, `ite`, `forRange`, and then the cell's OWN `ite` needs its `_ + 1`. -/
theorem gw_h0 (hG : gwHas G) (TVa : Nat → Nat)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b)) :
    ∀ f x, gwThr 0 ≤ f →
      (gwC WD PB PS TO G aenv env 0 f x).costN? 0 lenv aenv
        = some (gwS WD TO TVa 0 x) := by
  intro f x hf
  obtain ⟨i, pa, v⟩ := x
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 5 := ⟨f - 5, by simp only [gwThr] at hf; omega⟩
  have hpeel : gwC WD PB PS TO G aenv env 0 (g+5) (i, pa, v)
      = FormalRV.QParam.unrollAsc
          (fun k => elabAt G aenv (g+2) (("k", 0+k) :: env)
            (wcCell (GExpr.lit pa) WD PB PS
              (GExpr.idx "T" (GExpr.add (GExpr.lit TO) (GExpr.lit v))))) WD := by
    show elabAt G aenv (g+5) env (Circ.call "ulGrayWalk"
        [GExpr.lit 0, GExpr.lit i, GExpr.lit pa, GExpr.lit v,
         GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO] MapExpr.idM) = _
    rw [FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g+4) (env := env)
          (n := "ulGrayWalk") (hG.trans rfl) _ rfl]
    rfl
  rw [hpeel]
  rw [cost_unrollAsc_sum lenv aenv 0
        (fun k => ({ cliff := if Nat.testBit (TVa (TO + v)) (WD - 1 - k)
                      then 1 else 0 } : Cost))
        (wcCell_cost g (GExpr.lit pa) WD PB PS (TVa (TO + v)) env lenv aenv _
          (fun e => hTa TO v e)) WD]
  simp only [gwS, Option.some.injEq, Cost.mk.injEq]
  refine ⟨by simp, by simp, ?_, by simp, by simp⟩
  rw [Finset.sum_range_reflect (fun j => if Nat.testBit (TVa (TO + v)) j then 1 else 0) WD]
  simp [popcN]

/-- §4.2 ★★★★★★ ONE UNFOLDING — the node, its five primitives, and its two children.
    ⚠ `g + 9`, NOT `g + 8`: at `g + 8` the right child lands at `g`, where `elabAt` is stuck and
    the substituted `d + 1 − 1` can no longer be normalised to `d`.  Recorded at
    `CorpusArithResourcePhaseup` §3.2 and it cost a build to find there. -/
theorem gw_hs (hG : gwHas G) (TVa : Nat → Nat) : ∀ d f x (a b : Cost), gwThr (d+1) ≤ f →
    (gwC WD PB PS TO G aenv env d (f - 6) (gwKidL d x)).costN? 0 lenv aenv = some a →
    (gwC WD PB PS TO G aenv env d (f - 8) (gwKidR d x)).costN? 0 lenv aenv = some b →
    (gwC WD PB PS TO G aenv env (d+1) f x).costN? 0 lenv aenv = some (gwP + (a + b)) := by
  intro d f x a b hf ha hb
  obtain ⟨i, pa, v⟩ := x
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 9 := ⟨f - 9, by simp only [gwThr] at hf; omega⟩
  have hA : Circ.cost? lenv aenv (elabAt G aenv (g+3) env (gRecL WD PB PS TO d i v))
      = some a := by
    rw [gwL_norm WD PB PS TO G aenv env hG (g+2) d i v]
    have h6 : g + 9 - 6 = g + 3 := by omega
    rw [h6] at ha; exact ha
  have hB : Circ.cost? lenv aenv (elabAt G aenv (g+1) env (gRecR WD PB PS TO d i v))
      = some b := by
    rw [gwR_norm WD PB PS TO G aenv env hG g d i v]
    have h8 : g + 9 - 8 = g + 1 := by omega
    rw [h8] at hb; exact hb
  have hx1 : Circ.cost? lenv aenv (elabAt G aenv (g+6) env (gX i))
      = some ({ cliff := 1 } : Cost) := rfl
  have hc1 : Circ.cost? lenv aenv (elabAt G aenv (g+5) env (gCCX i pa))
      = some ({ t := 7, toff := 1 } : Cost) := rfl
  have hx2 : Circ.cost? lenv aenv (elabAt G aenv (g+4) env (gX i))
      = some ({ cliff := 1 } : Cost) := rfl
  have hcx : Circ.cost? lenv aenv (elabAt G aenv (g+2) env (gCX i pa))
      = some ({ cliff := 1 } : Cost) := rfl
  have hc2 : Circ.cost? lenv aenv (elabAt G aenv (g+1) env (gCCX i pa))
      = some ({ t := 7, toff := 1 } : Cost) := rfl
  have hpeel : gwC WD PB PS TO G aenv env (d+1) (g+9) (i, pa, v)
      = Circ.seq (elabAt G aenv (g+6) env (gX i))
        (Circ.seq (elabAt G aenv (g+5) env (gCCX i pa))
          (Circ.seq (elabAt G aenv (g+4) env (gX i))
            (Circ.seq (elabAt G aenv (g+3) env (gRecL WD PB PS TO d i v))
              (Circ.seq (elabAt G aenv (g+2) env (gCX i pa))
                (Circ.seq (elabAt G aenv (g+1) env (gRecR WD PB PS TO d i v))
                  (elabAt G aenv (g+1) env (gCCX i pa))))))) := by
    show elabAt G aenv (g+9) env (Circ.call "ulGrayWalk"
        [GExpr.lit (d+1), GExpr.lit i, GExpr.lit pa, GExpr.lit v,
         GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO] MapExpr.idM) = _
    rw [FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g+8) (env := env)
          (n := "ulGrayWalk") (hG.trans rfl) _ rfl]
    rfl
  rw [hpeel]
  refine Eq.trans (cost_seq hx1 (cost_seq hc1 (cost_seq hx2
    (cost_seq hA (cost_seq hcx (cost_seq hB hc2)))))) ?_
  simp only [Option.some.injEq, cost_add_eq, Cost.mk.injEq, gwP]
  and_intros <;> first | trivial | omega

/-- §4.3 ★★★★★★ **`ulGrayWalk`, PRICED AT EVERY DEPTH AND EVERY ADEQUATE FUEL.**
    THE FIRST Σ-LEAF SELF-RECURSION IN THIS TREE. -/
theorem ulGrayWalk_cost (hG : gwHas G) (TVa : Nat → Nat)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b))
    (d f i pa v : Nat) (hf : 8 * d + 5 ≤ f) :
    Circ.cost? lenv aenv (elabAt G aenv f env
        (Circ.call "ulGrayWalk"
          [GExpr.lit d, GExpr.lit i, GExpr.lit pa, GExpr.lit v,
           GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO] MapExpr.idM))
      = some (scale (2^d - 1) gwP + gwS WD TO TVa d (i, pa, v)) :=
  cost_selfrec_binary_leafsum_fueled (gwC WD PB PS TO G aenv env) gwP (gwS WD TO TVa)
    gwKidL gwKidR 6 8 gwThr (gw_h0 WD PB PS TO G aenv env lenv hG TVa hTa) (gw_hS WD TO TVa)
    (gw_hs WD PB PS TO G aenv env lenv hG TVa)
    (fun _ _ h => by simp only [gwThr] at h ⊢; omega) d f (i, pa, v) hf

#print axioms gw_h0
#print axioms gw_hs
#print axioms ulGrayWalk_cost



/-! ## §5 ★★★★★★ THE COLUMN — `ulGrayWalk`'s `resource` line, DISCHARGED

★ Five keys, all constrained: `rot`/`meas` are `0` and there is no `ops`/`qubits` line at all, so
unlike most rows in this campaign NOTHING here dispatches to `True`. -/

open FormalRV.QParamSpec.CorpusArithResourceUnaryLookupIter (list_range_map_sum)
open FormalRV.QParamSpec.CorpusArithResourceCuccaro (popc_value_gen)

qparmspec_def rGW from "FormalRV/Arithmetic/UnaryLookup/unarylookup.prog" for "ulGrayWalk"

/-- `2^d − 1`, as the `.prog` writes it. -/
abbrev gw1 : SExpr := SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "d")) (SExpr.lit 1)

/-- the leaf-sum summand — `popc(W, T[tOff + vPrefix + k·2^i])`. -/
abbrev gwLeafE : SExpr :=
  SExpr.app "popc" [SExpr.var "W",
    SExpr.idx "T" (SExpr.add (SExpr.add (SExpr.var "tOff") (SExpr.var "vPrefix"))
      (SExpr.mul (SExpr.var "k") (SExpr.pow (SExpr.lit 2) (SExpr.var "i"))))]

theorem ulGrayWalk_resource_is_the_parse :
    rGW.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) gw1),
         (ResKey.t, SExpr.mul (SExpr.lit 14) gw1),
         (ResKey.clifford,
           SExpr.add (SExpr.mul (SExpr.lit 3) gw1)
             (SExpr.sum "k" (SExpr.pow (SExpr.lit 2) (SExpr.var "d")) gwLeafE)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem ulGrayWalk_resource_is_not_empty : rGW.resource ≠ [] := by
  rw [ulGrayWalk_resource_is_the_parse]; simp

/-- ⚠ `2^d − 1` is ℕ MONUS on the cost side and TRUE subtraction on the spec side; they agree
    because `1 ≤ 2^d`, which is `Nat.one_le_two_pow` and not an assumption of the row. -/
theorem v_gw1 (F : Nat) (c : Ctx) (D mlt : Nat) (hd : c.lookupVar "d" = ((D : ℕ) : ℂ)) :
    SExpr.evalF ulD F c (SExpr.mul (SExpr.lit mlt) gw1) = (((mlt * (2^D - 1) : Nat)) : ℂ) :=
  valN_mul ulD F c _ _ mlt (2^D - 1) (valN_lit _ _ _ _)
    (valN_sub ulD F c _ _ (2^D) 1
      (valN_pow ulD F c _ _ 2 D (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hd))
      (valN_lit _ _ _ _) Nat.one_le_two_pow)

/-- ★ the leaf Σ as a value.  ⚠ The index is `tOff + vPrefix + k·2^i` — THREE variables and the
    binder — so this is where the row's `i` and `vPrefix` actually enter the number. -/
theorem v_gwSum (F : Nat) (c : Ctx) (D WDv TOv Vv Iv : Nat) (TVa : Nat → Nat)
    (hd : c.lookupVar "d" = ((D : ℕ) : ℂ)) (hw : c.lookupVar "W" = ((WDv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ)) (hv : c.lookupVar "vPrefix" = ((Vv : ℕ) : ℂ))
    (hi : c.lookupVar "i" = ((Iv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    SExpr.evalF ulD (F+2) c
        (SExpr.sum "k" (SExpr.pow (SExpr.lit 2) (SExpr.var "d")) gwLeafE)
      = (((∑ k ∈ Finset.range (2^D), popcN (TVa (TOv + Vv + k * 2^Iv)) WDv : Nat)) : ℂ) := by
  have hbd : toN (SExpr.evalF ulD (F+2) c (SExpr.pow (SExpr.lit 2) (SExpr.var "d"))) = 2^D :=
    valN_toN (valN_pow ulD (F+2) c _ _ 2 D (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hd))
  have hpt : ∀ j, j < 2^D →
      SExpr.evalF ulD (F+2) (c.withVar "k" ((j : ℕ) : ℂ)) gwLeafE
        = (((popcN (TVa (TOv + Vv + j * 2^Iv)) WDv : Nat)) : ℂ) := by
    intro j _
    have hw' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "W" = ((WDv : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hw
    have hto' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "tOff" = ((TOv : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hto
    have hv' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "vPrefix" = ((Vv : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hv
    have hi' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "i" = ((Iv : ℕ) : ℂ) := by
      simpa [Ctx.withVar, Ctx.lookupVar] using hi
    have hk' : (c.withVar "k" ((j : ℕ) : ℂ)).lookupVar "k" = ((j : ℕ) : ℂ) := by
      simp [Ctx.withVar, Ctx.lookupVar]
    have hidx : SExpr.evalF ulD (F+1) (c.withVar "k" ((j : ℕ) : ℂ))
        (SExpr.idx "T" (SExpr.add (SExpr.add (SExpr.var "tOff") (SExpr.var "vPrefix"))
          (SExpr.mul (SExpr.var "k") (SExpr.pow (SExpr.lit 2) (SExpr.var "i")))))
        = (((TVa (TOv + Vv + j * 2^Iv) : Nat)) : ℂ) := by
      rw [evalF_idx_any,
        valN_toN (valN_add ulD (F+1) _ _ _ (TOv + Vv) (j * 2^Iv)
          (valN_add ulD (F+1) _ _ _ TOv Vv (valN_var _ _ _ _ _ hto') (valN_var _ _ _ _ _ hv'))
          (valN_mul ulD (F+1) _ _ _ j (2^Iv) (valN_var _ _ _ _ _ hk')
            (valN_pow ulD (F+1) _ _ _ 2 Iv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hi'))))]
      simpa [Ctx.withVar] using hTc (TOv + Vv + j * 2^Iv)
    exact popc_value_gen ulD ul_popc_lookup ul_bit_lookup F _ _ _ WDv _
      (valN_var _ _ _ _ _ hw') hidx
  rw [evalF_sum_nat ulD (F+2) c "k" _ _ (2^D)
        (fun j => popcN (TVa (TOv + Vv + j * 2^Iv)) WDv) hbd hpt, list_range_map_sum]

/-- ★★★★★★ **THE COLUMN.** -/
theorem ulGrayWalk_specCostOK (F : Nat) (c : Ctx) (D WDv TOv Vv Iv : Nat) (TVa : Nat → Nat)
    (hd : c.lookupVar "d" = ((D : ℕ) : ℂ)) (hw : c.lookupVar "W" = ((WDv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ)) (hv : c.lookupVar "vPrefix" = ((Vv : ℕ) : ℂ))
    (hi : c.lookupVar "i" = ((Iv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    specCostOK rGW ulD (F+2) c
      { t := 14 * (2^D - 1), toff := 2 * (2^D - 1),
        cliff := 3 * (2^D - 1)
                   + (∑ k ∈ Finset.range (2^D), popcN (TVa (TOv + Vv + k * 2^Iv)) WDv),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ulGrayWalk_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2 * (2^D - 1)) (v_gw1 (F+2) c D 2 hd)
  · exact toI_of_natCast_eq (m := 14 * (2^D - 1)) (v_gw1 (F+2) c D 14 hd)
  · exact toI_of_natCast_eq
      (m := 3 * (2^D - 1)
              + (∑ k ∈ Finset.range (2^D), popcN (TVa (TOv + Vv + k * 2^Iv)) WDv))
      (valN_add ulD (F+2) c _ _ (3 * (2^D - 1)) _ (v_gw1 (F+2) c D 3 hd)
        (v_gwSum F c D WDv TOv Vv Iv TVa hd hw hto hv hi hTc))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

/-- ⚠⚠ THE NEGATIVE CONTROL, at an ARBITRARY `Cost`. -/
theorem ulGrayWalk_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (D WDv TOv Vv Iv : Nat)
    (TVa : Nat → Nat)
    (hd : c.lookupVar "d" = ((D : ℕ) : ℂ)) (hw : c.lookupVar "W" = ((WDv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ)) (hv : c.lookupVar "vPrefix" = ((Vv : ℕ) : ℂ))
    (hi : c.lookupVar "i" = ((Iv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ))
    (k : Cost)
    (hk : k.cliff ≠ 3 * (2^D - 1)
            + (∑ kk ∈ Finset.range (2^D), popcN (TVa (TOv + Vv + kk * 2^Iv)) WDv)) :
    ¬ specCostOK rGW ulD (F+2) c k := by
  intro h
  have hc := ulGrayWalk_specCostOK F c D WDv TOv Vv Iv TVa hd hw hto hv hi hTc
  have hmem : (ResKey.clifford,
      SExpr.add (SExpr.mul (SExpr.lit 3) gw1)
        (SExpr.sum "k" (SExpr.pow (SExpr.lit 2) (SExpr.var "d")) gwLeafE)) ∈ rGW.resource := by
    rw [ulGrayWalk_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hc _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

/-- ⚠ INHABITED at the MEASURED point `(d,W,tOff,vPrefix,i) = (2,4,0,0,0)` over `[5,3,9,14]`:
    `3·3 + (2+2+2+3) = 18`, which is what `Circ.cost?` printed. -/
theorem the_measured_grayWalk :
    3 * (2^2 - 1) + (∑ k ∈ Finset.range (2^2),
      popcN ([5,3,9,14].getD (0 + 0 + k * 2^0) 0) 4) = 18 := by decide

#print axioms ulGrayWalk_specCostOK
#print axioms ulGrayWalk_refutes_a_wrong_clifford



/-! ## §6 ★★★★★ `ulGrayRead` — the walk at the ROOT, and `unarylookup.prog` CLOSES

★ `unarylookup.prog:156` is `ulGrayWalk(w, 0, 0, 0, W, posBase, posStride, tOff)` and nothing else,
so this row is §4/§5 at `i = 0`, `parent = 0`, `vPrefix = 0`.

⚠ THE ONE THING THAT IS NOT FREE.  At the root the leaf index is `tOff + 0 + k·2^0`, and the
declared block writes `tOff + v`.  Those are EQUAL but **not definitionally**: `k * 2^0` is
`k * 1 = k * 0 + k = 0 + k`, and `0 + k` does not reduce at a symbolic `k`.  So the Σ needs a
pointwise `Finset.sum_congr`, which is `omega` per term — the same `0 + k` trap that bit the loop
cells earlier in this campaign, one level up. -/

open FormalRV.QParamSpec.CorpusArithResourceUnaryLookupIter (v_wc_gen)
open FormalRV.QParamSpec.CorpusArithResourceCuccaro (popcBody)

qparmspec_def rGR from "FormalRV/Arithmetic/UnaryLookup/unarylookup.prog" for "ulGrayRead"

/-- the second lookup this lane needs — `ulGrayRead`'s own name.  Its body calls `ulGrayWalk` and
    nothing else, so `gwHas` + `grHas` is the WHOLE environment dependency of both rows. -/
abbrev grHas (E : GadgetEnv) : Prop :=
  GadgetEnv.find E "ulGrayRead" = GadgetEnv.find ulG "ulGrayRead"

theorem grHas_ulG : grHas ulG := rfl

/-- `2^w − 1`, this row's spelling. -/
abbrev gr1 : SExpr := SExpr.sub (SExpr.pow (SExpr.lit 2) (SExpr.var "w")) (SExpr.lit 1)

/-- the root leaf-sum summand — `popc(W, T[tOff + v])`. -/
abbrev grLeafE : SExpr :=
  SExpr.app "popc" [SExpr.var "W",
    SExpr.idx "T" (SExpr.add (SExpr.var "tOff") (SExpr.var "v"))]

theorem ulGrayRead_resource_is_the_parse :
    rGR.resource
      = [(ResKey.toffoli, SExpr.mul (SExpr.lit 2) gr1),
         (ResKey.t, SExpr.mul (SExpr.lit 14) gr1),
         (ResKey.clifford,
           SExpr.add (SExpr.mul (SExpr.lit 3) gr1)
             (SExpr.sum "v" (SExpr.pow (SExpr.lit 2) (SExpr.var "w")) grLeafE)),
         (ResKey.rot, SExpr.lit 0), (ResKey.meas, SExpr.lit 0)] := rfl

theorem ulGrayRead_resource_is_not_empty : rGR.resource ≠ [] := by
  rw [ulGrayRead_resource_is_the_parse]; simp

/-- §6.1 ★★★★★ THE PRICED PARSE.  ⚠ The step is `elab_call_idM`, not a `show` through
    `Circ.cost?`: a body that is itself a CALL makes `isDefEq` walk the callee's expansion, and
    here that expansion is a self-recursion. -/
theorem ulGrayRead_cost (hG : gwHas G) (hR : grHas G) (TVa : Nat → Nat)
    (hTa : ∀ (a b : Nat) (e : VarEnv),
      GExpr.eval e aenv (GExpr.idx "T" (GExpr.add (GExpr.lit a) (GExpr.lit b))) = TVa (a + b))
    (Wv f : Nat) (hf : 8 * Wv + 6 ≤ f) :
    Circ.cost? lenv aenv (elabAt G aenv f env
        (Circ.call "ulGrayRead"
          [GExpr.lit Wv, GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO] MapExpr.idM))
      = some (scale (2^Wv - 1) gwP + gwS WD TO TVa Wv (0, 0, 0)) := by
  obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  rw [FormalRV.QParam.elab_call_idM (genv := G) (aenv := aenv) (f := g) (env := env)
        (n := "ulGrayRead") (hR.trans rfl)
        [GExpr.lit Wv, GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO] rfl]
  rw [show (Circ.substE _ _ : Circ)
      = Circ.call "ulGrayWalk"
          [GExpr.lit Wv, GExpr.lit 0, GExpr.lit 0, GExpr.lit 0,
           GExpr.lit WD, GExpr.lit PB, GExpr.lit PS, GExpr.lit TO] MapExpr.idM from rfl]
  exact ulGrayWalk_cost WD PB PS TO G aenv env lenv hG TVa hTa Wv g 0 0 0 (by omega)

/-- §6.2 ⚠ THE ROOT'S LEAF INDEX, NORMALISED.  `tOff + 0 + k·2^0` is the walk's spelling and
    `tOff + v` is the block's; they are equal but NOT definitionally, because `0 + k` is stuck. -/
theorem gwS_root (TVa : Nat → Nat) (Wv : Nat) :
    (gwS WD TO TVa Wv (0, 0, 0)).cliff
      = ∑ v ∈ Finset.range (2^Wv), popcN (TVa (TO + v)) WD := by
  simp only [gwS]
  exact Finset.sum_congr rfl (fun j _ => by congr 2; omega)

/-- §6.3 the block's own Σ as a value — `v_wc_gen` under `evalF_sum_nat`.
    ⚠⚠ STATED AT AN ARBITRARY `DefEnv`, not at `ulD`.  `windowed.prog`'s `grayCliff` define has
    THIS EXPRESSION as its body, character for character, so a version pinned to `ulD` would have
    forced a second copy one lane over — the same specialisation the genv fix removed above. -/
theorem v_grSum_gen (de : DefEnv)
    (hlkP : de.find? (fun q => q.1 == "popc")
      = some ("popc", { params := ["n","x"], body := popcBody }))
    (hlkB : de.find? (fun q => q.1 == "bit")
      = some ("bit", { params := ["e","k"],
                       body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }))
    (F : Nat) (c : Ctx) (Wv WDv TOv : Nat) (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((Wv : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WDv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    SExpr.evalF de (F+2) c
        (SExpr.sum "v" (SExpr.pow (SExpr.lit 2) (SExpr.var "w")) grLeafE)
      = (((∑ v ∈ Finset.range (2^Wv), popcN (TVa (TOv + v)) WDv : Nat)) : ℂ) := by
  have hbd : toN (SExpr.evalF de (F+2) c (SExpr.pow (SExpr.lit 2) (SExpr.var "w"))) = 2^Wv :=
    valN_toN (valN_pow de (F+2) c _ _ 2 Wv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw))
  have hpt : ∀ j, j < 2^Wv →
      SExpr.evalF de (F+2) (c.withVar "v" ((j : ℕ) : ℂ)) grLeafE
        = (((popcN (TVa (TOv + j)) WDv : Nat)) : ℂ) := by
    intro j _
    exact v_wc_gen de hlkP hlkB F (c.withVar "v" ((j : ℕ) : ℂ))
      WDv TOv j (TVa (TOv + j))
      (by simpa [Ctx.withVar, Ctx.lookupVar] using hwd)
      (by simpa [Ctx.withVar, Ctx.lookupVar] using hto)
      (by simp [Ctx.withVar, Ctx.lookupVar])
      (by simpa [Ctx.withVar] using hTc (TOv + j))
  rw [evalF_sum_nat de (F+2) c "v" _ _ (2^Wv)
        (fun j => popcN (TVa (TOv + j)) WDv) hbd hpt, list_range_map_sum]

/-- the `ulD` instance — this row's own column reads unchanged. -/
theorem v_grSum (F : Nat) (c : Ctx) (Wv WDv TOv : Nat) (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((Wv : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WDv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    SExpr.evalF ulD (F+2) c
        (SExpr.sum "v" (SExpr.pow (SExpr.lit 2) (SExpr.var "w")) grLeafE)
      = (((∑ v ∈ Finset.range (2^Wv), popcN (TVa (TOv + v)) WDv : Nat)) : ℂ) :=
  v_grSum_gen ulD ul_popc_lookup ul_bit_lookup F c Wv WDv TOv TVa hw hwd hto hTc

/-- §6.4 ★★★★★★ **THE COLUMN.** -/
theorem ulGrayRead_specCostOK (F : Nat) (c : Ctx) (Wv WDv TOv : Nat) (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((Wv : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WDv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ)) :
    specCostOK rGR ulD (F+2) c
      { t := 14 * (2^Wv - 1), toff := 2 * (2^Wv - 1),
        cliff := 3 * (2^Wv - 1) + (∑ v ∈ Finset.range (2^Wv), popcN (TVa (TOv + v)) WDv),
        rot := 0, meas := 0 } := by
  intro key val hmem
  rw [ulGrayRead_resource_is_the_parse] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact toI_of_natCast_eq (m := 2 * (2^Wv - 1))
      (valN_mul ulD (F+2) c _ _ 2 (2^Wv - 1) (valN_lit _ _ _ _)
        (valN_sub ulD (F+2) c _ _ (2^Wv) 1
          (valN_pow ulD (F+2) c _ _ 2 Wv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw))
          (valN_lit _ _ _ _) Nat.one_le_two_pow))
  · exact toI_of_natCast_eq (m := 14 * (2^Wv - 1))
      (valN_mul ulD (F+2) c _ _ 14 (2^Wv - 1) (valN_lit _ _ _ _)
        (valN_sub ulD (F+2) c _ _ (2^Wv) 1
          (valN_pow ulD (F+2) c _ _ 2 Wv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw))
          (valN_lit _ _ _ _) Nat.one_le_two_pow))
  · exact toI_of_natCast_eq
      (m := 3 * (2^Wv - 1) + (∑ v ∈ Finset.range (2^Wv), popcN (TVa (TOv + v)) WDv))
      (valN_add ulD (F+2) c _ _ (3 * (2^Wv - 1)) _
        (valN_mul ulD (F+2) c _ _ 3 (2^Wv - 1) (valN_lit _ _ _ _)
          (valN_sub ulD (F+2) c _ _ (2^Wv) 1
            (valN_pow ulD (F+2) c _ _ 2 Wv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hw))
            (valN_lit _ _ _ _) Nat.one_le_two_pow))
        (v_grSum F c Wv WDv TOv TVa hw hwd hto hTc))
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)
  · exact toI_of_natCast_eq (m := 0) (evalF_lit_any _ _ _ 0)

theorem ulGrayRead_refutes_a_wrong_clifford (F : Nat) (c : Ctx) (Wv WDv TOv : Nat)
    (TVa : Nat → Nat)
    (hw : c.lookupVar "w" = ((Wv : ℕ) : ℂ)) (hwd : c.lookupVar "W" = ((WDv : ℕ) : ℂ))
    (hto : c.lookupVar "tOff" = ((TOv : ℕ) : ℂ))
    (hTc : ∀ n, c.lookupArr "T" n = ((TVa n : ℕ) : ℂ))
    (k : Cost)
    (hk : k.cliff ≠ 3 * (2^Wv - 1)
            + (∑ v ∈ Finset.range (2^Wv), popcN (TVa (TOv + v)) WDv)) :
    ¬ specCostOK rGR ulD (F+2) c k := by
  intro h
  have hc := ulGrayRead_specCostOK F c Wv WDv TOv TVa hw hwd hto hTc
  have hmem : (ResKey.clifford,
      SExpr.add (SExpr.mul (SExpr.lit 3) gr1)
        (SExpr.sum "v" (SExpr.pow (SExpr.lit 2) (SExpr.var "w")) grLeafE)) ∈ rGR.resource := by
    rw [ulGrayRead_resource_is_the_parse]; simp
  have h1 := h _ _ hmem
  have h2 := hc _ _ hmem
  exact hk (by exact_mod_cast h1.trans h2.symm)

#print axioms ulGrayRead_cost
#print axioms gwS_root
#print axioms ulGrayRead_specCostOK
#print axioms ulGrayRead_refutes_a_wrong_clifford


/-! ## §7 ⚠ WHAT THIS FILE DOES **NOT** YET PROVE — NAMED AS STATEMENTS, NOT AS PROSE

★ §2 is the piece that was genuinely missing and it is DONE: `gw_hS` discharges
`CostSelfRec.cost_selfrec_binary_leafsum_fueled`'s `hS` for a Gray walk, which is the only
`Finset` obligation the rule leaves to a lane.  What remains are the TWO CIRCUIT obligations, and
both are shapes this tree already proves elsewhere — neither is a missing rule.

**OWED 1 — `gw_h0`, the leaf.**

    ∀ f x, gwThr 0 ≤ f → (gwC … 0 f x).costN? 0 env aenv = some (gwS … 0 x)

`unarylookup.prog:150-153` is the `else` arm: a bitmask loop over `T[tOff + vPrefix]` with a
REVERSED index.  That is `ulWordCnots`'s column verbatim
(`CorpusArithResourceUnaryLookupIter` §4) — `cost_unrollAsc_sum`, `Finset.sum_range_reflect`,
`Grover.sum_bitmask` — evaluated at the leaf instead of at a gadget boundary.  ⚠ The mask is an
ARRAY READ, so it must stay a `GExpr` and its value arrives as a hypothesis quantified over the
`VarEnv`; `GExpr.idx` is not defeq to `GExpr.lit`.
⚠ FUEL: `f = g + 5` (call, `ite`, `forRange`, then the cell's own `ite`).

**OWED 2 — `gw_hs`, one unfolding.**

    ∀ d f x a b, gwThr (d+1) ≤ f → … → (gwC … (d+1) f x).costN? 0 env aenv = some (gwP + (a + b))

The node is the SAME seven-statement right-nested chain as `phPhaseWalkSkeleton`'s
(`CorpusArithResourcePhaseup` §3.2), with two differences: the two children carry EIGHT arguments
instead of three, and `kidR`'s fourth argument is `vPrefix + 2^i` rather than `vPrefix`.
⚠ FUEL: `f = g + 9`, not `g + 8` — at `g + 8` the second child lands at `g`, where `elabAt` is
stuck and the substituted `d + 1 − 1` can no longer be normalised to `d`.  That trap is written
out in full at `CorpusArithResourcePhaseup`'s §3.2 and it cost a build to find.

★ WITH THOSE TWO, `ulGrayWalk` CLOSES AND SO DO ELEVEN MORE: `ulGrayRead` wraps it,
`Windowed`'s three Gray rows reach `ulGrayRead`, `phOneHotRead` IS a call to it,
`phPhaseupSkeleton` wraps that, and all three `MeasuredSqrtUnlookup` rows sit behind
`phPhaseupSkeleton`.  `bqTree`/`bqTreeRev` and their three wrappers take the same rule at their
own node shape.

⚠ DO NOT re-derive §2.  The index split is the part that is not obvious — a subtree's `2^(d+1)`
leaves are its children's `2^d` each ENUMERATED EVEN/ODD IN THE LOW BIT, because the walk adds
`2^i` at level `i`.  Getting that backwards type-checks and is wrong. -/

end FormalRV.QParamSpec.CorpusArithResourceGrayWalk
