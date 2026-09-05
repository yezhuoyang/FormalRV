import FormalRV.Audit.GidneyEkera2021.Semantic.UnlookPhaseup
import FormalRV.Audit.GidneyEkera2021.Semantic.PowerProductRelease
import FormalRV.Audit.Gidney2025.Semantic.LookupPPRow
import FormalRV.QParamSpec.CallFrameTwoWindow
import FormalRV.QParamSpec.SpecTripleMeasFrame
import FormalRV.Verifier.ProofGate

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 8000

/-!
# `ChainUnlookup` — `ge2021Unlookup`'s row, from its FIVE callee rows

★★★★★★ the first link in the tree whose statement list MIXES a unitary prefix with a measuring
tail.  `60_GE2021.prog`'s

    gadget ge2021Unlookup[q: dim, c: cb + W + (2^(w//2) - w//2 - 1) + (2^(w - w//2) - …)]
                         (W, posBase, posStride, segLen, segStride,
                          w, addrBase, ppLow, ppHigh, tOff, cb):
      powerProduct((w//2), addrBase, ppLow)                      @ id()   -- UNITARY
      powerProduct((w - w//2), addrBase + (w//2), ppHigh)        @ id()   -- UNITARY
      ge2021UnlookPhaseup(…)                                     @ id()   -- MEASURES
      powerProductRelease((w//2), addrBase, ppLow, cb + W)       @ id()   -- MEASURES
      powerProductRelease((w - w//2), addrBase + (w//2), ppHigh, …) @ id()  -- MEASURES

and the block proved here is that file's own `spec ge2021Unlookup:`, read off disk by
`qparmspec_def geUnlookupReq` — never a hand-built `SpecBlock`.

## The shape of the link

§1  the parse, pinned field by field (`unl_assumes` / `unl_ensures` / `unl_binders`, all `rfl`).
§2  `halfLo` / `halfHi` are `define`s, so `2^halfLo(w)` is a VALUE and not a free name.
§3  the two unitary/release actions are **window-local**: `ppWin` (address band ∪ power-product
    band) is what they READ, `ppOut` (the power-product band alone) is what they WRITE.  The frame
    half is already on the shelf (`FixesOn_ppAct` below `ppBase`, `Frames_ppAct` at and above
    `ppBase + 2^k`); only the congruence half is new, and it is one induction through the same four
    combinators the `FixesOn_*` family uses.
§4  `meets_ofRW` — `MxStep`'s CELL half from a callee row and two windows.  ⚠ not a second path:
    `ofCallRW_is_a_meets_ofRW_instance` re-proves the shipped `CellStep.ofCallRW` from it and pins
    the two with `rfl`.
§5  one `powerProduct` call, from `powerProduct_correct`.  ★ its row is opened by
    `specTriple_meets_mx` at record width **0** — `MxLC dim base 0 C F` IS `ppWhole_basis`
    (`bandMix_zero`), so a unitary callee needs no `IsPairChannel` derivation.
§6  one `powerProductRelease` call, from `ppr_correct`, at its own record band.
§7  the MEASURING phase-up call, from `ge2021UnlookPhaseup_correct`.  ★ the READ window here is
    EMPTY (`phAct_at` makes the congruence unconditional); the WRITE window is the position band,
    and it is the ROW that says the caller's `|0⟩_q[posWire(…,i)]` is met.
§8  the caller's own cells (`unlCells`), the composite command, and the five-step chain:
    `MxStep.pureSeq` twice for the unitary prefix, then `MxStep.seq` twice across the three
    ADJACENT record bands `[cb, cb+W)`, `[cb+W, cb+W+r₁)`, `[cb+W+r₁, cb+W+r₁+r₂)`.
§9  the row: `ge2021Unlookup_from_chain`, through `specTriple_of_mxStep`.

## ⚠ THE ONE HYPOTHESIS THE ARTIFACT DOES NOT STATE

`hkL : 0 < w / 2`.  `spec powerProduct`'s own `requires` opens with `0 < k`, and this caller's
`requires` says only `0 < w`: at `w = 1` the LOW half is EMPTY and the callee's precondition is not
entailed.  The gap is in `60_GE2021.prog`, not in the proof, and it is carried explicitly here
rather than hidden — exactly as `ppr_correct` carries `hcbd`, the record-band bound its own block
never states.  (`powerProductRelease` is fine at `k = 0`: `relAct_clears_pp_at_every_k` was written
for that.)

No `sorry`, no `axiom`, no `native_decide`, no hand-built `SpecBlock`.
-/

namespace FormalRV.Audit.GidneyEkera2021.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CallFrame
open FormalRV.QParamSpec.SeqBasisWriter (cellsInd_eq_one_iff basisOf_eq_foldl)
open FormalRV.QParamSpec.MeasFrame
open FormalRV.QParamSpec.BasisMeasChain (MxLC Frames Frames_fixes Frames_mono)
open FormalRV.Framework
open FormalRV.Framework.BaseCom (c_eval)

/-! ## §1 THE PARSE, PINNED -/

qparmspec_def geUnlookupReq from "FormalRV/Audit/GidneyEkera2021/60_GE2021.prog"
  for "ge2021Unlookup"

/-- ⚠ ANTI-DRIFT: `specTriple` reads a MISSING `ensures` as **False**. -/
theorem geUnlookupReq_is_a_full_triple :
    (geUnlookupReq.assumes.isSome && geUnlookupReq.ensures.isSome) = true := rfl

theorem geUnlookupReq_names_its_unit : geUnlookupReq.unit = "ge2021Unlookup" := rfl

def unlAddrBand : Band := .range .q (.var "addrBase") ((SExpr.var "addrBase").add (.var "w"))
def unlLowBand : Band :=
  .range .q (.var "ppLow")
    ((SExpr.var "ppLow").add ((SExpr.lit 2).pow (.app "halfLo" [.var "w"])))
def unlHighBand : Band :=
  .range .q (.var "ppHigh")
    ((SExpr.var "ppHigh").add ((SExpr.lit 2).pow (.app "halfHi" [.var "w"])))

/-- the `assumes` value on the position wire: `bit(T[tOff + a], i)`. -/
def unlBitE : SExpr := .app "bit" [.idx "T" ((SExpr.var "tOff").add (.var "a")), .var "i"]

def unlPre : Writer :=
  (((Writer.ketE (.var "a") unlAddrBand).tensor (Writer.ketE unlBitE uppBandP)).tensor
      (Writer.ketConst false unlLowBand)).tensor (Writer.ketConst false unlHighBand)

def unlPost : Writer :=
  (((Writer.ketE (.var "a") unlAddrBand).tensor (Writer.ketConst false uppBandP)).tensor
      (Writer.ketConst false unlLowBand)).tensor (Writer.ketConst false unlHighBand)

theorem unl_binders : geUnlookupReq.binders
    = [("a", some ((SExpr.lit 2).pow (SExpr.var "w"))), ("i", some (SExpr.var "W"))] := rfl

theorem unl_assumes : geUnlookupReq.assumes = some { ket := .w unlPre } := rfl
theorem unl_ensures : geUnlookupReq.ensures = some { ket := .w unlPost } := rfl
theorem unl_qWidth : geUnlookupReq.qWidth = some (SExpr.var "dim") := rfl

/-! ## §2 `halfLo` / `halfHi` ARE `define`s, NOT FREE NAMES -/

theorem halfLo_lookup : geDefs.find? (fun p => p.1 == "halfLo")
    = some ("halfLo", { params := ["w"], body := (SExpr.var "w").fdiv (SExpr.lit 2) }) := rfl

theorem halfHi_lookup : geDefs.find? (fun p => p.1 == "halfHi")
    = some ("halfHi", { params := ["w"], body := (SExpr.var "w").sub ((SExpr.var "w").fdiv (SExpr.lit 2)) }) := rfl

theorem halfLo_value (F : Nat) (c : Ctx) (wv : Nat) (hw : c.lookupVar "w" = (wv : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "halfLo" [SExpr.var "w"]) = ((wv / 2 : Nat) : ℂ) := by
  have hunf : SExpr.evalF geDefs (F + 1) c (SExpr.app "halfLo" [SExpr.var "w"])
      = SExpr.evalF geDefs F
          { c with vars := [("w", SExpr.evalF geDefs F c (.var "w"))] ++ c.vars }
          ((SExpr.var "w").fdiv (SExpr.lit 2)) := by
    conv_lhs => rw [SExpr.evalF]
    rw [halfLo_lookup]
    rfl
  rw [hunf, valN_var geDefs F c "w" wv hw]
  exact valN_fdiv geDefs F _ _ _ wv 2 (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) (by omega)

theorem halfHi_value (F : Nat) (c : Ctx) (wv : Nat) (hw : c.lookupVar "w" = (wv : ℂ)) :
    SExpr.evalF geDefs (F + 1) c (SExpr.app "halfHi" [SExpr.var "w"])
      = ((wv - wv / 2 : Nat) : ℂ) := by
  have hunf : SExpr.evalF geDefs (F + 1) c (SExpr.app "halfHi" [SExpr.var "w"])
      = SExpr.evalF geDefs F
          { c with vars := [("w", SExpr.evalF geDefs F c (.var "w"))] ++ c.vars }
          ((SExpr.var "w").sub ((SExpr.var "w").fdiv (SExpr.lit 2))) := by
    conv_lhs => rw [SExpr.evalF]
    rw [halfHi_lookup]
    rfl
  rw [hunf, valN_var geDefs F c "w" wv hw]
  exact valN_sub geDefs F _ _ _ wv (wv / 2) (valN_var _ _ _ _ _ rfl)
    (valN_fdiv geDefs F _ _ _ wv 2 (valN_var _ _ _ _ _ rfl) (valN_lit _ _ _ _) (by omega))
    (Nat.div_le_self wv 2)


/-! ## §3 THE TWO UNITARY/RELEASE CALLEE ACTIONS ARE WINDOW-LOCAL

`meets_ofRW` (§5) needs, per callee, a READ window `W` (what the action may look at) and a WRITE
window `V ⊆ W` (what it may change).  For `ge2021UnlookPhaseup` both halves are free (`phAct_at`
makes the congruence unconditional).  For `powerProduct` and `powerProductRelease` the frame half is
already on the shelf — `FixesOn_ppAct` below `ppBase`, `Frames_ppAct` at and above `ppBase + 2^k` —
and only the CONGRUENCE half is new; it is one induction through the same four combinators the
`FixesOn_*` family uses. -/

open FormalRV.Audit.Gidney2025.LookupPP (ppAct relAct FixesOn_ppAct FixesOn_relAct Frames_ppAct)
open FormalRV.Audit.Gidney2025.PPRelease (actFold relInnerAct relUndoAct relUndoAll
  Frames_actFold Frames_update_false Frames_relUndoAll)

/-- the leaf: a single `update` whose TARGET is in the window and whose VALUE reads only the
window.  Both halves of `WindowLocal` at once. -/
theorem WindowLocal_write (W : Nat → Prop) (t : Nat) (ht : W t) (val : BasisFn → Bool)
    (hval : ∀ f f' : BasisFn, (∀ q, W q → f q = f' q) → val f = val f') :
    WindowLocal W (fun g => update g t (val g)) := by
  refine ⟨fun f f' hff q hq => ?_, fun f q hq => ?_⟩
  · show update f t (val f) q = update f' t (val f') q
    by_cases he : q = t
    · subst he; rw [update_eq, update_eq]; exact hval f f' hff
    · rw [update_neq _ _ _ _ he, update_neq _ _ _ _ he]; exact hff q hq
  · show update f t (val f) q = f q
    exact update_neq _ _ _ _ (fun h => hq (h ▸ ht))

/-- composition, at one window — `WindowLocalRW.comp` read at `V := W`. -/
theorem WindowLocal_comp {W : Nat → Prop} {π1 π2 : BasisFn → BasisFn}
    (h1 : WindowLocal W π1) (h2 : WindowLocal W π2) :
    WindowLocal W (fun f => π2 (π1 f)) :=
  WindowLocalRW.comp (W := W) (V := W) h1 h2

theorem WindowLocal_id (W : Nat → Prop) : WindowLocal W (fun f => f) :=
  ⟨fun _ _ hff _ hq => hff _ hq, fun _ _ _ => rfl⟩

theorem WindowLocal_actFold (W : Nat → Prop) (act : Nat → BasisFn → BasisFn) :
    ∀ m, (∀ i, i < m → WindowLocal W (act i)) → WindowLocal W (actFold act m) := by
  intro m
  induction m with
  | zero => intro _; exact WindowLocal_id W
  | succ m ih =>
      intro h
      exact WindowLocal_comp (π1 := actFold act m) (π2 := act m)
        (ih (fun i hi => h i (by omega))) (h m (by omega))

theorem WindowLocal_foldl (W : Nat → Prop) (act : Nat → BasisFn → BasisFn) :
    ∀ m, (∀ i, i < m → WindowLocal W (act i)) →
      WindowLocal W (fun g => (List.range m).foldl (fun h i => act i h) g) := by
  intro m
  induction m with
  | zero => intro _; exact WindowLocal_id W
  | succ m ih =>
      intro h
      have hstep : (fun g => (List.range (m + 1)).foldl (fun h i => act i h) g)
          = (fun g => act m ((List.range m).foldl (fun h i => act i h) g)) := by
        funext g
        rw [List.range_succ, List.foldl_append]
        rfl
      rw [hstep]
      exact WindowLocal_comp
        (π1 := fun g => (List.range m).foldl (fun h i => act i h) g) (π2 := act m)
        (ih (fun i hi => h i (by omega))) (h m (by omega))

/-! ### §3a the two windows of a `powerProduct` / `powerProductRelease` call -/

/-- the READ window of both gadgets: the address band and the power-product band. -/
def ppWin (addrBase ppBase k : Nat) : Nat → Prop :=
  fun q => (∃ j, j < k ∧ q = addrBase + j) ∨ (∃ S, S < 2 ^ k ∧ q = ppBase + S)

/-- the WRITE window: the power-product band alone.  ⚠ THIS IS THE WHOLE POINT OF THE TWO-WINDOW
RULE — the address band is READ (every `CX`/`CCX` control) and never written, so the caller's
`ensures |a⟩_q[addrBase, addrBase+w)` RIDES the call instead of having to be a member of the
callee's own `ensures`, which is silent about it. -/
def ppOut (ppBase k : Nat) : Nat → Prop := fun q => ∃ S, S < 2 ^ k ∧ q = ppBase + S

theorem ppOut_sub_ppWin (addrBase ppBase k : Nat) :
    ∀ q, ppOut ppBase k q → ppWin addrBase ppBase k q := fun _ h => Or.inr h

theorem ppWin_addr (addrBase ppBase k j : Nat) (hj : j < k) :
    ppWin addrBase ppBase k (addrBase + j) := Or.inl ⟨j, hj, rfl⟩

theorem ppWin_pp (addrBase ppBase k S : Nat) (hS : S < 2 ^ k) :
    ppWin addrBase ppBase k (ppBase + S) := Or.inr ⟨S, hS, rfl⟩

/-- ★★ **`powerProduct`'s BASIS ACTION IS LOCAL TO ITS TWO BANDS.**  One induction, through the
same four combinators `FixesOn_ppAct` uses. -/
theorem WindowLocal_ppAct (k addrBase ppBase : Nat) (hk : 0 < k) :
    WindowLocal (ppWin addrBase ppBase k) (ppAct k addrBase ppBase) := by
  have h1k : (1 : Nat) < 2 ^ k := by
    have : (2 : Nat) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hpb0 : ppWin addrBase ppBase k ppBase := by
    have := ppWin_pp addrBase ppBase k 0 (by omega); simpa using this
  have hab0 : ppWin addrBase ppBase k addrBase := by
    have := ppWin_addr addrBase ppBase k 0 (by omega); simpa using this
  have hpre : WindowLocal (ppWin addrBase ppBase k)
      (FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefixAct addrBase ppBase) := by
    show WindowLocal _ (fun g => update (update g ppBase (!g ppBase)) (ppBase + 1)
      (xor ((update g ppBase (!g ppBase)) (ppBase + 1))
        ((update g ppBase (!g ppBase)) addrBase)))
    refine WindowLocal_comp (π1 := fun g => update g ppBase (!g ppBase))
      (π2 := fun h => update h (ppBase + 1) (xor (h (ppBase + 1)) (h addrBase)))
      (WindowLocal_write _ ppBase hpb0 _ (fun f f' hff => by rw [hff ppBase hpb0]))
      (WindowLocal_write _ (ppBase + 1) (ppWin_pp addrBase ppBase k 1 (by omega)) _
        (fun f f' hff => by
          rw [hff (ppBase + 1) (ppWin_pp addrBase ppBase k 1 (by omega)), hff addrBase hab0]))
  have houter : ∀ t, t < k - 1 → WindowLocal (ppWin addrBase ppBase k)
      (FormalRV.Audit.GidneyEkera2021.SemanticProof.ppOuterAct addrBase ppBase t) := by
    intro t ht
    have hik : 1 + t < k := by omega
    have hup : (2 : Nat) ^ (1 + t) + 2 ^ (1 + t) = 2 ^ (1 + t + 1) := by rw [pow_succ]; omega
    have hle : (2 : Nat) ^ (1 + t + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have h1 : (1 : Nat) ≤ 2 ^ (1 + t) := Nat.one_le_two_pow
    show WindowLocal _ (fun g => (List.range (2 ^ (1 + t) - 1)).foldl
      (fun h s => FormalRV.Audit.GidneyEkera2021.SemanticProof.ppInnerAct addrBase ppBase
        (1 + t) s h)
      (update g (ppBase + 2 ^ (1 + t)) (xor (g (ppBase + 2 ^ (1 + t))) (g (addrBase + (1 + t))))))
    refine WindowLocal_comp
      (π1 := fun g => update g (ppBase + 2 ^ (1 + t))
        (xor (g (ppBase + 2 ^ (1 + t))) (g (addrBase + (1 + t)))))
      (π2 := fun h => (List.range (2 ^ (1 + t) - 1)).foldl
        (fun h s => FormalRV.Audit.GidneyEkera2021.SemanticProof.ppInnerAct addrBase ppBase
          (1 + t) s h) h)
      (WindowLocal_write _ _ (ppWin_pp addrBase ppBase k (2 ^ (1 + t)) (by omega)) _
        (fun f f' hff => by
          rw [hff _ (ppWin_pp addrBase ppBase k (2 ^ (1 + t)) (by omega)),
            hff _ (ppWin_addr addrBase ppBase k (1 + t) hik)])) ?_
    refine WindowLocal_foldl _ _ _ (fun s hs => ?_)
    show WindowLocal _ (fun g => update g (ppBase + (1 + s) + 2 ^ (1 + t))
      (xor (g (ppBase + (1 + s) + 2 ^ (1 + t)))
        (g (ppBase + (1 + s)) && g (addrBase + (1 + t)))))
    have hmem : ppWin addrBase ppBase k (ppBase + (1 + s) + 2 ^ (1 + t)) := by
      have := ppWin_pp addrBase ppBase k ((1 + s) + 2 ^ (1 + t)) (by omega)
      rwa [show ppBase + ((1 + s) + 2 ^ (1 + t)) = ppBase + (1 + s) + 2 ^ (1 + t) from by omega]
        at this
    exact WindowLocal_write _ _ hmem _ (fun f f' hff => by
      rw [hff _ hmem, hff _ (ppWin_pp addrBase ppBase k (1 + s) (by omega)),
        hff _ (ppWin_addr addrBase ppBase k (1 + t) hik)])
  show WindowLocal _ (fun f => FormalRV.Audit.GidneyEkera2021.SemanticProof.ppFold
    addrBase ppBase (k - 1) (FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefixAct
      addrBase ppBase f))
  exact WindowLocal_comp
    (π1 := FormalRV.Audit.GidneyEkera2021.SemanticProof.ppPrefixAct addrBase ppBase)
    (π2 := fun g => FormalRV.Audit.GidneyEkera2021.SemanticProof.ppFold addrBase ppBase (k - 1) g)
    hpre (WindowLocal_foldl _ _ (k - 1) houter)

/-- ★★ **AND SO IS THE RELEASE'S.**  Its measured phase writes CONSTANT `|0⟩`s, so only the two
trailing undo loops read anything. -/
theorem WindowLocal_relAct (k addrBase ppBase : Nat) (hk : 0 < k) :
    WindowLocal (ppWin addrBase ppBase k) (relAct k addrBase ppBase) := by
  have h1k : (1 : Nat) < 2 ^ k := by
    have : (2 : Nat) ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hmeas : WindowLocal (ppWin addrBase ppBase k) (actFold (relInnerAct ppBase k) k) := by
    refine WindowLocal_actFold _ _ k (fun i hi => ?_)
    show WindowLocal _ (actFold (fun s f => update f (ppBase + (1 + s) + 2 ^ (k - 1 - i)) false)
      (2 ^ (k - 1 - i) - 1))
    refine WindowLocal_actFold _ _ _ (fun s hs => ?_)
    have hdbl : (2 : Nat) ^ (k - 1 - i) + 2 ^ (k - 1 - i) ≤ 2 ^ k := by
      have : (2 : Nat) ^ (k - 1 - i) * 2 ≤ 2 ^ k := by
        rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hmem : ppWin addrBase ppBase k (ppBase + (1 + s) + 2 ^ (k - 1 - i)) := by
      have := ppWin_pp addrBase ppBase k ((1 + s) + 2 ^ (k - 1 - i)) (by omega)
      rwa [show ppBase + ((1 + s) + 2 ^ (k - 1 - i)) = ppBase + (1 + s) + 2 ^ (k - 1 - i)
        from by omega] at this
    exact WindowLocal_write _ _ hmem (fun _ => false) (fun _ _ _ => rfl)
  have hundo : WindowLocal (ppWin addrBase ppBase k) (relUndoAll k addrBase ppBase) := by
    show WindowLocal _ (fun f => update (actFold (relUndoAct addrBase ppBase) k f) ppBase
      (!(actFold (relUndoAct addrBase ppBase) k f ppBase)))
    have hpb : ppWin addrBase ppBase k ppBase := by
      have := ppWin_pp addrBase ppBase k 0 (by omega); simpa using this
    refine WindowLocal_comp (π1 := actFold (relUndoAct addrBase ppBase) k)
      (π2 := fun h => update h ppBase (!h ppBase)) ?_
      (WindowLocal_write _ ppBase hpb _ (fun f f' hff => by rw [hff ppBase hpb]))
    refine WindowLocal_actFold _ _ k (fun i hi => ?_)
    show WindowLocal _ (fun f => update f (ppBase + 2 ^ i)
      (xor (f (ppBase + 2 ^ i)) (f (addrBase + i))))
    have h2i : (2 : Nat) ^ i < 2 ^ k := Nat.pow_lt_pow_right (by omega) hi
    exact WindowLocal_write _ _ (ppWin_pp addrBase ppBase k (2 ^ i) h2i) _
      (fun f f' hff => by
        rw [hff _ (ppWin_pp addrBase ppBase k (2 ^ i) h2i),
          hff _ (ppWin_addr addrBase ppBase k i hi)])
  show WindowLocal _ (fun f => relUndoAll k addrBase ppBase
    (actFold (relInnerAct ppBase k) k f))
  exact WindowLocal_comp (π1 := actFold (relInnerAct ppBase k) k)
    (π2 := relUndoAll k addrBase ppBase) hmeas hundo

/-! ### §3b the FRAME half at the SMALLER window — the address band rides -/

theorem Frames_relAct (k addrBase ppBase : Nat) (haddr : addrBase + k ≤ ppBase) :
    Frames (ppBase + 2 ^ k) (relAct k addrBase ppBase) := by
  refine FormalRV.QParamSpec.BasisMeasChain.Frames_comp _
    (actFold (relInnerAct ppBase k) k) (relUndoAll k addrBase ppBase) ?_
    (Frames_relUndoAll k addrBase ppBase haddr)
  refine Frames_actFold k (fun i hi => Frames_actFold (2 ^ (k - 1 - i) - 1)
    (fun s hs => Frames_update_false (ppBase + 2 ^ k) _ ?_))
  have h1 : (2 : Nat) ^ (k - 1 - i) + 2 ^ (k - 1 - i) ≤ 2 ^ k := by
    have : (2 : Nat) ^ (k - 1 - i) * 2 ≤ 2 ^ k := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

/-- `powerProduct` leaves every wire OFF its power-product band alone.  Below `ppBase` this is
`FixesOn_ppAct`; at and above `ppBase + 2^k` it is `Frames_ppAct`. -/
theorem ppAct_off (k addrBase ppBase : Nat) (hk : 0 < k) (hsep : addrBase + k ≤ ppBase)
    (f : BasisFn) (q : Nat) (h : ¬ ppOut ppBase k q) :
    ppAct k addrBase ppBase f q = f q := by
  rcases Nat.lt_or_ge q ppBase with hlt | hge
  · exact FixesOn_ppAct k addrBase ppBase f q hlt
  · refine Frames_fixes (Frames_ppAct k addrBase ppBase hk hsep) f q ?_
    by_contra hc
    exact h ⟨q - ppBase, by omega, by omega⟩

theorem relAct_off (k addrBase ppBase : Nat) (hsep : addrBase + k ≤ ppBase)
    (f : BasisFn) (q : Nat) (h : ¬ ppOut ppBase k q) :
    relAct k addrBase ppBase f q = f q := by
  rcases Nat.lt_or_ge q ppBase with hlt | hge
  · exact FixesOn_relAct k addrBase ppBase f q hlt
  · refine Frames_fixes (Frames_relAct k addrBase ppBase hsep) f q ?_
    by_contra hc
    exact h ⟨q - ppBase, by omega, by omega⟩


/-! ## §4 THE CELL HALF OF AN `MxStep`, FROM A CALLEE ROW AND TWO WINDOWS

`MxStep`'s cell half (`SpecTripleMeasFrame.lean` §4) is a statement about BASIS FUNCTIONS —
`∀ f meeting L, ∀ p ∈ M, F f p.1 = p.2` — while `CellStep.ofCallRW` delivers a DENSITY statement.
The rail has no arrow from a callee row to the FUNCTION-level half, so here it is.

⚠ **IT IS NOT A SECOND PATH.**  It is exactly `CellStep.ofCallRW`'s `hmeet`, and §4a re-proves the
shipped `CellStep.ofCallRW` FROM it with a statement copied character for character, then pins the
two with `rfl` (`ofCallRW_is_a_meets_ofRW_instance`). -/

theorem meets_ofRW (π : BasisFn → BasisFn) (W V : Nat → Prop)
    (hcongr : ∀ f f' : BasisFn, (∀ q, W q → f q = f' q) → ∀ q, V q → π f q = π f' q)
    (hframe : ∀ (f : BasisFn) (q : Nat), ¬ V q → π f q = f q)
    (L M Lpre : List (Nat × Bool)) (g0 : BasisFn)
    (hW : ∀ q, W q → ∃ p ∈ Lpre, p.1 = q)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hpostV : ∀ p ∈ M, V p.1 → π g0 p.1 = p.2)
    (hpostF : ∀ p ∈ M, ¬ V p.1 → p ∈ L) :
    ∀ f : BasisFn, (∀ p ∈ L, f p.1 = p.2) → ∀ p ∈ M, π f p.1 = p.2 := by
  intro f hf p hp
  have hagree : ∀ q, W q → f q = g0 q := by
    intro q hq
    obtain ⟨r, hr, hrq⟩ := hW q hq
    rw [← hrq, hf r (hpre r hr), hg0 r hr]
  by_cases hv : V p.1
  · rw [hcongr f g0 hagree p.1 hv]; exact hpostV p hp hv
  · rw [hframe f p.1 hv]; exact hf p (hpostF p hp hv)

/-! ### §4a ⚠ THE ANTI-DUPLICATION PIN — the shipped rule IS this one plus the density argument -/

theorem ofCallRW_via_meets {dim : Nat} (C : BaseCom dim) (π : BasisFn → BasisFn)
    (hpair : IsPairChannel dim C π) (W V : Nat → Prop)
    (hcongr : ∀ f f' : BasisFn, (∀ q, W q → f q = f' q) → ∀ q, V q → π f q = π f' q)
    (hframe : ∀ (f : BasisFn) (q : Nat), ¬ V q → π f q = f q)
    (L M Lpre : List (Nat × Bool)) (g0 : BasisFn)
    (hLdim : ∀ p ∈ L, p.1 < dim) (hMdim : ∀ p ∈ M, p.1 < dim)
    (hW : ∀ q, W q → ∃ p ∈ Lpre, p.1 = q)
    (hpre : ∀ p ∈ Lpre, p ∈ L)
    (hg0 : ∀ p ∈ Lpre, g0 p.1 = p.2)
    (hpostV : ∀ p ∈ M, V p.1 → π g0 p.1 = p.2)
    (hpostF : ∀ p ∈ M, ¬ V p.1 → p ∈ L) :
    CellStep dim C L M :=
  CellStep.ofMeet C π hpair L M hLdim hMdim (fun f hf =>
    (cellsInd_eq_one_iff M (π f)).mpr
      (meets_ofRW π W V hcongr hframe L M Lpre g0 hW hpre hg0 hpostV hpostF f
        ((cellsInd_eq_one_iff L f).mp hf)))

/-- ★★ **THE SHIPPED TWO-WINDOW CALL RULE IS THIS FILE'S `meets_ofRW` PLUS `CellStep.ofMeet`** —
the same proposition, so no second path was introduced. -/
theorem ofCallRW_is_a_meets_ofRW_instance :
    @FormalRV.QParamSpec.CallFrame.CellStep.ofCallRW
      = @FormalRV.Audit.GidneyEkera2021.SemanticProof.ofCallRW_via_meets := rfl

/-! ## §5 ONE `powerProduct` CALL, CONSUMED FROM `powerProduct_correct`

The callee's row lives over its OWN `Ctx` and its OWN two binders `a < 2^k`, `S < 2^k`; the caller
supplies the instance `a := av` (the address bits its own `assumes` names on `[addrBase,
addrBase+k)`) and reads the answer at each selector `S`.

⚠ **THE ROW IS OPENED WITH `specTriple_meets_mx` AT `k = 0`, NOT WITH `specTriple_meets`.**  A
`MxLC dim base 0 C F` unfolds to `c_eval C (pureOf f) = bandMix dim base 0 (F f) = pureOf (F f)`
(`bandMix_zero`), which is EXACTLY `ppWhole_basis` — so the unitary callee needs no
`IsPairChannel` derivation at all, and the two side conditions of `specTriple_meets_mx` about the
record band are vacuous at width `0`. -/

noncomputable def ppCtxOf (dim addrBase ppBase k : Nat) : Ctx :=
  { vars := [("k", ((k : Nat) : ℂ)), ("addrBase", ((addrBase : Nat) : ℂ)),
             ("ppBase", ((ppBase : Nat) : ℂ)), ("dim", ((dim : Nat) : ℂ))] }

/-- the callee's own command, the one `pp_lower` says the parsed body elaborates to. -/
theorem pp_row_at (F : Nat) (dim addrBase ppBase k : Nat)
    (hk : 0 < k) (hsep : addrBase + k ≤ ppBase) (hdim : ppBase + 2 ^ k ≤ dim) :
    specTriple gePPReq geDefs (F + 2) (ppCtxOf dim addrBase ppBase k) dim
      (FormalRV.Audit.Gidney2025.LookupPP.ppCom dim addrBase ppBase k) := by
  have hlow := pp_lower dim addrBase ppBase k 0
    [("k", k), ("addrBase", addrBase), ("ppBase", ppBase)]
    rfl rfl (fun _ => rfl) (fun _ => rfl) rfl
  refine powerProduct_correct F (ppCtxOf dim addrBase ppBase k) dim addrBase ppBase k 0
    [("k", k), ("addrBase", addrBase), ("ppBase", ppBase)]
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl (fun _ => rfl) (fun _ => rfl) rfl
    hk hsep hdim _ hlow
  · exact fun y z => valN_var _ _ _ _ _ rfl
  · exact fun y z => valN_add _ _ _ _ _ addrBase k (valN_var _ _ _ _ _ rfl)
      (valN_var _ _ _ _ _ rfl)
  · exact fun y z => valN_var _ _ _ _ _ rfl
  · exact fun y z => valN_add _ _ _ _ _ ppBase (2 ^ k) (valN_var _ _ _ _ _ rfl)
      (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))
  · exact fun y z => valN_var _ _ _ _ _ rfl
  · exact fun i j => valN_var _ _ _ _ _ rfl
  · exact fun i j => valN_var _ _ _ _ _ rfl
  · exact fun i j => valN_toN (valN_var _ _ _ _ _ rfl)
  · exact fun i j => valN_toN (valN_var _ _ _ _ _ rfl)
  · exact fun y => valN_toN (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))
  · exact valN_toN (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))

/-- ★ the pure ledger, read as a `MxLC` of width `0` — `bandMix_zero`. -/
theorem pp_MxLC_zero (dim addrBase ppBase k : Nat)
    (hk : 0 < k) (hsep : addrBase + k ≤ ppBase) (hdim : ppBase + 2 ^ k ≤ dim) :
    MxLC dim 0 0 (FormalRV.Audit.Gidney2025.LookupPP.ppCom dim addrBase ppBase k)
      (FormalRV.Audit.Gidney2025.LookupPP.ppAct k addrBase ppBase) :=
  fun f _ => ppWhole_basis dim addrBase ppBase k hk hsep hdim f

/-- ★★★★★★ **THE `powerProduct` LINK.**  Under the caller's precondition `L` — which must fix the
callee's WHOLE footprint, its address band and its (clean) power-product band — every cell of the
caller's post `M` is met after the call: the ones on the power-product band because the callee's ROW
says so, the ones off it because they RIDE (`hMF`, `ppAct_off`). -/
theorem pp_call_cells (F : Nat) (dim addrBase ppBase k av : Nat)
    (hk : 0 < k) (hsep : addrBase + k ≤ ppBase) (hdim : ppBase + 2 ^ k ≤ dim)
    (hav : av < 2 ^ k)
    (L M : List (Nat × Bool))
    (hLaddr : ∀ j, j < k → (addrBase + j, Nat.testBit av j) ∈ L)
    (hLpp : ∀ S, S < 2 ^ k → (ppBase + S, false) ∈ L)
    (hMV : ∀ p ∈ M, ∀ S, S < 2 ^ k → p.1 = ppBase + S → p.2 = ppUpto av S k)
    (hMF : ∀ p ∈ M, ¬ ppOut ppBase k p.1 → p ∈ L) :
    ∀ f : BasisFn, (∀ p ∈ L, f p.1 = p.2) →
      ∀ p ∈ M, FormalRV.Audit.Gidney2025.LookupPP.ppAct k addrBase ppBase f p.1 = p.2 := by
  have hmeets := specTriple_meets_mx (B := gePPReq) (de := geDefs) (fuel := F + 2)
    (c := ppCtxOf dim addrBase ppBase k) (dim := dim)
    (C := FormalRV.Audit.Gidney2025.LookupPP.ppCom dim addrBase ppBase k)
    (F := FormalRV.Audit.Gidney2025.LookupPP.ppAct k addrBase ppBase) 0 0
    pp_assumes rfl rfl pp_ensures rfl rfl
    (pp_MxLC_zero dim addrBase ppBase k hk hsep hdim)
    (pp_row_at F dim addrBase ppBase k hk hsep hdim)
  rw [pp_binders] at hmeets
  have hbound : toN (SExpr.evalF geDefs (F + 2) (ppCtxOf dim addrBase ppBase k)
      ((SExpr.lit 2).pow (SExpr.var "k"))) = 2 ^ k :=
    valN_toN (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))
  -- ★ THE ROW, AT SELECTOR `S`: the callee's canonical input lands on `ppUpto av S k`.
  have key : ∀ S : Nat, S < 2 ^ k →
      ∀ f : BasisFn, (∀ p ∈ L, f p.1 = p.2) →
        FormalRV.Audit.Gidney2025.LookupPP.ppAct k addrBase ppBase f (ppBase + S)
          = ppUpto av S k := by
    intro S hS
    set cx : Ctx := ((ppCtxOf dim addrBase ppBase k).withVar "a" ((av : Nat) : ℂ)).withVar
      "S" ((S : Nat) : ℂ) with hcx
    have hbound2 : toN (SExpr.evalF geDefs (F + 2)
        ((ppCtxOf dim addrBase ppBase k).withVar "a" ((av : Nat) : ℂ))
        ((SExpr.lit 2).pow (SExpr.var "k"))) = 2 ^ k :=
      valN_toN (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))
    have hrow := hmeets av (by rw [hbound]; exact hav) S (by rw [hbound2]; exact hS)
    -- the two bands of the callee's `assumes`, and the one wire of its `ensures`
    have hwA : Band.wires geDefs (F + 2) cx ppAddrBand = strideWires addrBase 1 k := by
      rw [ppAddrBand, wires_range_q geDefs (F + 2) cx _ _ addrBase (addrBase + k)
        (valN_var _ _ _ _ _ rfl)
        (valN_add _ _ _ _ _ addrBase k (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))]
      congr 1; omega
    have hwP : Band.wires geDefs (F + 2) cx ppPpBand = strideWires ppBase 1 (2 ^ k) := by
      rw [ppPpBand, wires_range_q geDefs (F + 2) cx _ _ ppBase (ppBase + 2 ^ k)
        (valN_var _ _ _ _ _ rfl)
        (valN_add _ _ _ _ _ ppBase (2 ^ k) (valN_var _ _ _ _ _ rfl)
          (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)))]
      congr 1; omega
    have hxa : toN (SExpr.evalF geDefs (F + 2) cx (SExpr.var "a")) = av :=
      valN_toN (valN_var _ _ _ _ _ rfl)
    have honeW : Band.wires geDefs (F + 2) cx
        (Band.one Space.q ((SExpr.var "ppBase").add (.var "S"))) = [ppBase + S] :=
      wires_one_q geDefs (F + 2) cx _ (ppBase + S)
        (valN_add _ _ _ _ _ ppBase S (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))
    -- the callee's pre cells: the address band, and the clean power-product band
    have hprecells : ∀ p ∈ writerCells geDefs (F + 2) cx
        (.tensor (.ketE (.var "a") ppAddrBand) (.ketConst false ppPpBand)),
        (∃ j, j < k ∧ p = (addrBase + 1 * j, Nat.testBit av j)) ∨
        (∃ S', S' < 2 ^ k ∧ p = (ppBase + 1 * S', false)) := by
      intro p hp
      rcases (cells_tensor geDefs (F + 2) cx _ _ p).mp hp with h1 | h2
      · exact Or.inl ((cells_ketE_stride geDefs (F + 2) cx (.var "a") ppAddrBand
          addrBase 1 k av hwA hxa p).mp h1)
      · exact Or.inr ((cells_ketConst_stride geDefs (F + 2) cx false ppPpBand
          ppBase 1 (2 ^ k) hwP p).mp h2)
    have hpreW : ∀ q, ppWin addrBase ppBase k q →
        ∃ p ∈ writerCells geDefs (F + 2) cx
          (.tensor (.ketE (.var "a") ppAddrBand) (.ketConst false ppPpBand)), p.1 = q := by
      rintro q (⟨j, hj, rfl⟩ | ⟨S', hS', rfl⟩)
      · exact ⟨(addrBase + 1 * j, Nat.testBit av j),
          (cells_tensor geDefs (F + 2) cx _ _ _).mpr (Or.inl
            ((cells_ketE_stride geDefs (F + 2) cx (.var "a") ppAddrBand addrBase 1 k av hwA hxa _
              ).mpr ⟨j, hj, rfl⟩)), by simp⟩
      · exact ⟨(ppBase + 1 * S', false),
          (cells_tensor geDefs (F + 2) cx _ _ _).mpr (Or.inr
            ((cells_ketConst_stride geDefs (F + 2) cx false ppPpBand ppBase 1 (2 ^ k) hwP _
              ).mpr ⟨S', hS', rfl⟩)), by simp⟩
    have hpreL : ∀ p ∈ writerCells geDefs (F + 2) cx
        (.tensor (.ketE (.var "a") ppAddrBand) (.ketConst false ppPpBand)), p ∈ L := by
      intro p hp
      rcases hprecells p hp with ⟨j, hj, rfl⟩ | ⟨S', hS', rfl⟩
      · rw [show addrBase + 1 * j = addrBase + j from by omega]; exact hLaddr j hj
      · rw [show ppBase + 1 * S' = ppBase + S' from by omega]; exact hLpp S' hS'
    have hcons : Consistent (writerCells geDefs (F + 2) cx
        (.tensor (.ketE (.var "a") ppAddrBand) (.ketConst false ppPpBand))) := by
      intro p hp q hq hpq
      rcases hprecells p hp with ⟨j, hj, rfl⟩ | ⟨S1, hS1, rfl⟩ <;>
        rcases hprecells q hq with ⟨j', hj', rfl⟩ | ⟨S2, hS2, rfl⟩ <;>
        dsimp only at hpq
      · have : j = j' := by omega
        rw [this]
      · exact absurd hpq (by omega)
      · exact absurd hpq (by omega)
      · rfl
    have hg0 := basisOf_meets geDefs (F + 2) cx
      (.tensor (.ketE (.var "a") ppAddrBand) (.ketConst false ppPpBand)) rfl hcons
      (fun _ => false)
    have hval : toN (SExpr.evalF geDefs (F + 2) cx
        (SExpr.app "ppSpec" [.var "k", .var "a", .var "S"])) = ppProd av S k :=
      valN_toN (ge_ppSpec_value F cx k av S (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl)
        (valN_var _ _ _ _ _ rfl))
    have hpostcells : writerCells geDefs (F + 2) cx
        (.ketE (SExpr.app "ppSpec" [.var "k", .var "a", .var "S"])
          (.one .q ((SExpr.var "ppBase").add (.var "S"))))
        = [(ppBase + S, Nat.testBit (ppProd av S k) 0)] :=
      cellsEq_ketE_one geDefs (F + 2) cx _ _ (ppBase + S) (ppProd av S k) honeW hval
    have hdimcells : ∀ p ∈ writerCells geDefs (F + 2) cx
        (.ketE (SExpr.app "ppSpec" [.var "k", .var "a", .var "S"])
          (.one .q ((SExpr.var "ppBase").add (.var "S")))), p.1 < dim := by
      rw [hpostcells]
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only
      omega
    have hres := hrow hdimcells (fun p _ i hi => absurd hi (by omega))
      (fun i hi => absurd hi (by omega))
      (ppBase + S, Nat.testBit (ppProd av S k) 0) (by rw [hpostcells]; simp)
    -- ★ the transport: the caller's `f` agrees with the callee's canonical `g0` on the READ
    --   window, so the value the ROW computed at `g0` is the value at `f`.
    refine fun f hf => meets_ofRW
      (FormalRV.Audit.Gidney2025.LookupPP.ppAct k addrBase ppBase)
      (ppWin addrBase ppBase k) (ppOut ppBase k)
      (fun u u' h q hq => (WindowLocal_ppAct k addrBase ppBase hk).1 u u' h q
        (ppOut_sub_ppWin addrBase ppBase k q hq))
      (fun u q hq => ppAct_off k addrBase ppBase hk hsep u q hq)
      L [(ppBase + S, ppUpto av S k)]
      (writerCells geDefs (F + 2) cx
        (.tensor (.ketE (.var "a") ppAddrBand) (.ketConst false ppPpBand)))
      (basisOf geDefs (F + 2) cx
        (.tensor (.ketE (.var "a") ppAddrBand) (.ketConst false ppPpBand)) (fun _ => false))
      hpreW hpreL hg0 ?_ ?_ f hf (ppBase + S, ppUpto av S k)
      (by simp)
    · intro p hp _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only
      rw [hres, testBit_ppProd]
    · intro p hp hno
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      exact absurd ⟨S, hS, rfl⟩ hno
  intro f hf p hp
  by_cases hv : ppOut ppBase k p.1
  · obtain ⟨S, hS, hq⟩ := hv
    rw [hq, key S hS f hf]
    exact (hMV p hp S hS hq).symm
  · rw [ppAct_off k addrBase ppBase hk hsep f p.1 hv]
    exact hf p (hMF p hp hv)


/-! ## §6 ONE `powerProductRelease` CALL, CONSUMED FROM `ppr_correct`

The second measuring callee.  It is opened with the SAME arrow as the phase-up loop —
`specTriple_meets_mx`, at the release's own record band `[cbc, cbc + 2^k - k - 1)` — and its two
windows are the same pair as `powerProduct`'s, because the two gadgets touch the same two bands. -/

noncomputable def pprCtxOf (dim addrBase ppBase cbc k : Nat) : Ctx :=
  { vars := [("k", ((k : Nat) : ℂ)), ("addrBase", ((addrBase : Nat) : ℂ)),
             ("ppBase", ((ppBase : Nat) : ℂ)), ("cb", ((cbc : Nat) : ℂ)),
             ("dim", ((dim : Nat) : ℂ))] }

/-- the release's ledger, at the width the artifact declares. -/
theorem ppr_MxLC (dim addrBase ppBase cbc k : Nat)
    (hsep : addrBase + k ≤ ppBase) (hdim : ppBase + 2 ^ k ≤ dim)
    (hcb : ppBase + 2 ^ k ≤ cbc) (hcbd : cbc + (2 ^ k - k - 1) ≤ dim) :
    MxLC dim cbc (2 ^ k - k - 1)
      (FormalRV.Audit.Gidney2025.PPRelease.ppReleaseCom dim k addrBase ppBase cbc
        FormalRV.Audit.Gidney2025.PPRelease.lamCZ)
      (relAct k addrBase ppBase) := by
  have h := FormalRV.Audit.Gidney2025.PPRelease.MxLC_ppRelease dim k addrBase ppBase cbc
    FormalRV.Audit.Gidney2025.PPRelease.lamCZ hdim hsep hcb hcbd
  rw [FormalRV.Audit.Gidney2025.PPRelease.relBandWidth k] at h
  exact h

/-- ★★★★★★ **THE `powerProductRelease` LINK.**  The power-product band comes back to `|0⟩` because
the callee's ROW says so; every other cell RIDES. -/
theorem ppr_call_cells (F : Nat) (dim addrBase ppBase cbc k av : Nat)
    (hk : 0 < k) (hsep : addrBase + k ≤ ppBase) (hdim : ppBase + 2 ^ k ≤ dim)
    (hcb : ppBase + 2 ^ k ≤ cbc) (hcbd : cbc + (2 ^ k - k - 1) ≤ dim)
    (hav : av < 2 ^ k)
    (L M : List (Nat × Bool))
    (hLaddr : ∀ j, j < k → (addrBase + j, Nat.testBit av j) ∈ L)
    (hLpp : ∀ S, S < 2 ^ k → (ppBase + S, ppUpto av S k) ∈ L)
    (hMV : ∀ p ∈ M, ∀ S, S < 2 ^ k → p.1 = ppBase + S → p.2 = false)
    (hMF : ∀ p ∈ M, ¬ ppOut ppBase k p.1 → p ∈ L) :
    ∀ f : BasisFn, (∀ p ∈ L, f p.1 = p.2) →
      ∀ p ∈ M, relAct k addrBase ppBase f p.1 = p.2 := by
  have hmeets := specTriple_meets_mx (B := gePPRelReq) (de := geDefs) (fuel := F + 2)
    (c := pprCtxOf dim addrBase ppBase cbc k) (dim := dim)
    (C := FormalRV.Audit.Gidney2025.PPRelease.ppReleaseCom dim k addrBase ppBase cbc
      FormalRV.Audit.Gidney2025.PPRelease.lamCZ)
    (F := relAct k addrBase ppBase) cbc (2 ^ k - k - 1)
    ppr_assumes rfl rfl ppr_ensures rfl rfl
    (ppr_MxLC dim addrBase ppBase cbc k hsep hdim hcb hcbd)
    (ppr_correct F (pprCtxOf dim addrBase ppBase cbc k) dim k addrBase ppBase cbc
      rfl rfl rfl hsep hdim hcb hcbd)
  rw [ppr_binders] at hmeets
  have hbound : toN (SExpr.evalF geDefs (F + 2) (pprCtxOf dim addrBase ppBase cbc k)
      ((SExpr.lit 2).pow (SExpr.var "k"))) = 2 ^ k :=
    valN_toN (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl))
  set cx : Ctx := (pprCtxOf dim addrBase ppBase cbc k).withVar "a" ((av : Nat) : ℂ) with hcx
  have hrow := hmeets av (by rw [hbound]; exact hav)
  -- the two bands
  have hwA : Band.wires geDefs (F + 2) cx pprAddrBand = strideWires addrBase 1 k := by
    rw [pprAddrBand, wires_range_q geDefs (F + 2) cx _ _ addrBase (addrBase + k)
      (valN_var _ _ _ _ _ rfl)
      (valN_add _ _ _ _ _ addrBase k (valN_var _ _ _ _ _ rfl) (valN_var _ _ _ _ _ rfl))]
    congr 1; omega
  have hwP : Band.wires geDefs (F + 2) cx pprPPBand = strideWires ppBase 1 (2 ^ k) := by
    rw [pprPPBand, wires_range_q geDefs (F + 2) cx _ _ ppBase (ppBase + 2 ^ k)
      (valN_var _ _ _ _ _ rfl)
      (valN_add _ _ _ _ _ ppBase (2 ^ k) (valN_var _ _ _ _ _ rfl)
        (valN_pow _ _ _ _ _ 2 k (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)))]
    congr 1; omega
  have hxa : toN (SExpr.evalF geDefs (F + 2) cx (SExpr.var "a")) = av :=
    valN_toN (valN_var _ _ _ _ _ rfl)
  have hword : toN (SExpr.evalF geDefs (F + 2) cx pprWordE) = ppWordN av k :=
    valN_toN (ppr_word_value F cx k av rfl rfl)
  -- the callee's PRE cells, decoded
  have hprecells : ∀ p ∈ writerCells geDefs (F + 2) cx pprPre,
      (∃ j, j < k ∧ p = (addrBase + 1 * j, Nat.testBit av j)) ∨
      (∃ S, S < 2 ^ k ∧ p = (ppBase + 1 * S, Nat.testBit (ppWordN av k) S)) := by
    intro p hp
    rcases (cells_tensor geDefs (F + 2) cx _ _ p).mp hp with h1 | h2
    · exact Or.inl ((cells_ketE_stride geDefs (F + 2) cx (.var "a") pprAddrBand
        addrBase 1 k av hwA hxa p).mp h1)
    · exact Or.inr ((cells_ketE_stride geDefs (F + 2) cx pprWordE pprPPBand
        ppBase 1 (2 ^ k) (ppWordN av k) hwP hword p).mp h2)
  have hpreW : ∀ q, ppWin addrBase ppBase k q →
      ∃ p ∈ writerCells geDefs (F + 2) cx pprPre, p.1 = q := by
    rintro q (⟨j, hj, rfl⟩ | ⟨S, hS, rfl⟩)
    · exact ⟨(addrBase + 1 * j, Nat.testBit av j),
        (cells_tensor geDefs (F + 2) cx _ _ _).mpr (Or.inl
          ((cells_ketE_stride geDefs (F + 2) cx (.var "a") pprAddrBand addrBase 1 k av hwA hxa _
            ).mpr ⟨j, hj, rfl⟩)), by simp⟩
    · exact ⟨(ppBase + 1 * S, Nat.testBit (ppWordN av k) S),
        (cells_tensor geDefs (F + 2) cx _ _ _).mpr (Or.inr
          ((cells_ketE_stride geDefs (F + 2) cx pprWordE pprPPBand ppBase 1 (2 ^ k)
            (ppWordN av k) hwP hword _).mpr ⟨S, hS, rfl⟩)), by simp⟩
  have hpreL : ∀ p ∈ writerCells geDefs (F + 2) cx pprPre, p ∈ L := by
    intro p hp
    rcases hprecells p hp with ⟨j, hj, rfl⟩ | ⟨S, hS, rfl⟩
    · rw [show addrBase + 1 * j = addrBase + j from by omega]; exact hLaddr j hj
    · rw [show ppBase + 1 * S = ppBase + S from by omega, testBit_ppWordN av k S hS]
      exact hLpp S hS
  have hcons : Consistent (writerCells geDefs (F + 2) cx pprPre) := by
    intro p hp q hq hpq
    rcases hprecells p hp with ⟨j, hj, rfl⟩ | ⟨S1, hS1, rfl⟩ <;>
      rcases hprecells q hq with ⟨j', hj', rfl⟩ | ⟨S2, hS2, rfl⟩ <;>
      dsimp only at hpq
    · have : j = j' := by omega
      rw [this]
    · exact absurd hpq (by omega)
    · exact absurd hpq (by omega)
    · have : S1 = S2 := by omega
      rw [this]
  have hg0 := basisOf_meets geDefs (F + 2) cx pprPre rfl hcons (fun _ => false)
  -- the callee's POST cells, decoded
  have hpostcells : ∀ p ∈ writerCells geDefs (F + 2) cx pprPost,
      (∃ j, j < k ∧ p = (addrBase + 1 * j, Nat.testBit av j)) ∨
      (∃ S, S < 2 ^ k ∧ p = (ppBase + 1 * S, false)) := by
    intro p hp
    rcases (cells_tensor geDefs (F + 2) cx _ _ p).mp hp with h1 | h2
    · exact Or.inl ((cells_ketE_stride geDefs (F + 2) cx (.var "a") pprAddrBand
        addrBase 1 k av hwA hxa p).mp h1)
    · exact Or.inr ((cells_ketConst_stride geDefs (F + 2) cx false pprPPBand
        ppBase 1 (2 ^ k) hwP p).mp h2)
  have hppost : ∀ S, S < 2 ^ k → (ppBase + 1 * S, false) ∈ writerCells geDefs (F + 2) cx pprPost :=
    fun S hS => (cells_tensor geDefs (F + 2) cx _ _ _).mpr (Or.inr
      ((cells_ketConst_stride geDefs (F + 2) cx false pprPPBand ppBase 1 (2 ^ k) hwP _
        ).mpr ⟨S, hS, rfl⟩))
  -- the three side conditions of `specTriple_meets_mx`
  have hA : ∀ p ∈ writerCells geDefs (F + 2) cx pprPost, p.1 < dim := by
    intro p hp
    rcases hpostcells p hp with ⟨j, hj, rfl⟩ | ⟨S, hS, rfl⟩ <;> dsimp only <;> omega
  have hB : ∀ p ∈ writerCells geDefs (F + 2) cx pprPost, ∀ i, i < 2 ^ k - k - 1 →
      p.1 ≠ cbc + i := by
    intro p hp i _
    rcases hpostcells p hp with ⟨j, hj, rfl⟩ | ⟨S, hS, rfl⟩ <;> dsimp only <;> omega
  have hbasis : basisOf geDefs (F + 2) cx pprPre (fun _ => false)
      = writeBits (strideWires ppBase 1 (2 ^ k)) (ppWordN av k)
          (writeBits (strideWires addrBase 1 k) av (fun _ => false)) := by
    show writeBits (Band.wires geDefs (F + 2) cx pprPPBand)
        (toN (SExpr.evalF geDefs (F + 2) cx pprWordE))
        (writeBits (Band.wires geDefs (F + 2) cx pprAddrBand)
          (toN (SExpr.evalF geDefs (F + 2) cx (SExpr.var "a"))) (fun _ => false)) = _
    rw [hwA, hwP, hxa, hword]
  have hC : ∀ i, i < 2 ^ k - k - 1 →
      basisOf geDefs (F + 2) cx pprPre (fun _ => false) (cbc + i) = false := by
    intro i _
    rw [hbasis, writeBits_stride_off ppBase 1 (ppWordN av k) (2 ^ k) _ _ (fun t _ => by omega),
      writeBits_stride_off addrBase 1 av k _ _ (fun t _ => by omega)]
  have hres := hrow hA hB hC
  -- ★ the transport
  refine meets_ofRW (relAct k addrBase ppBase)
    (ppWin addrBase ppBase k) (ppOut ppBase k)
    (fun u u' h q hq => (WindowLocal_relAct k addrBase ppBase hk).1 u u' h q
      (ppOut_sub_ppWin addrBase ppBase k q hq))
    (fun u q hq => relAct_off k addrBase ppBase hsep u q hq)
    L M (writerCells geDefs (F + 2) cx pprPre)
    (basisOf geDefs (F + 2) cx pprPre (fun _ => false))
    hpreW hpreL hg0 ?_ hMF
  intro p hp hv
  obtain ⟨S, hS, hq⟩ := hv
  rw [hq, hMV p hp S hS hq]
  have := hres (ppBase + 1 * S, false) (hppost S hS)
  rw [show ppBase + 1 * S = ppBase + S from by omega] at this
  exact this


/-! ## §7 THE MEASURING PHASE-UP CALL, CONSUMED FROM `ge2021UnlookPhaseup_correct`

★★★★★★ THE STATEMENT `SpecTripleCallFrame.lean` CANNOT TOUCH.  Three of the callee's five
statements MEASURE, so no `IsPairChannel` rule can open its row; `specTriple_meets_mx` opens it
through the callee's own `MxLC_phLoop` ledger instead.

★ The READ window here is EMPTY: `phAct` writes `false` on every position wire whatever the input
is (`phAct_at`), so the congruence half of `WindowLocalRW` is unconditional and the caller needs no
agreement with the callee's canonical state.  The WRITE window is the position band, and it is the
ROW — not `phAct_at` — that says the caller's `|0⟩_q[posWire(…, i)]` is met.

⚠ The callee's three value binders are instantiated at `b = u = v = 0`, and that is not a weakening:
the only cell of the caller's post INSIDE the write window is the position wire, the row's claim
about it is `|0⟩` at every instance, and the empty read window makes the transport to the caller's
actual state unconditional.  The caller's `ppLow` / `ppHigh` cells are OUTSIDE the write window and
RIDE (`hMF`). -/

noncomputable def uppCtxOf (Wv pb ps sl ss kL kH pl ph : Nat) : Ctx :=
  { vars := [("W", ((Wv : Nat) : ℂ)), ("posBase", ((pb : Nat) : ℂ)),
             ("posStride", ((ps : Nat) : ℂ)), ("segLen", ((sl : Nat) : ℂ)),
             ("segStride", ((ss : Nat) : ℂ)), ("kL", ((kL : Nat) : ℂ)),
             ("kH", ((kH : Nat) : ℂ)), ("ppLow", ((pl : Nat) : ℂ)),
             ("ppHigh", ((ph : Nat) : ℂ))] }

/-- the WRITE window of the phase-up loop: the position band it clears. -/
def posOut (pb ps sl ss Wv : Nat) : Nat → Prop :=
  fun q => ∃ m, m < Wv ∧ q = posOf pb ps sl ss m

theorem upp_call_cells (F : Nat) (dim Wv pb ps sl ss kL kH pl ph cbc : Nat)
    (msk : Nat → Nat → Nat → Bool)
    (hslpos : 0 < sl)
    (hposcb : ∀ m, m < Wv → posOf pb ps sl ss m < cbc)
    (hposL : ∀ m, m < Wv → ∀ S, S < 2 ^ kL → posOf pb ps sl ss m ≠ pl + S)
    (hposH : ∀ m, m < Wv → ∀ S, S < 2 ^ kH → posOf pb ps sl ss m ≠ ph + S)
    (hsep : pl + 2 ^ kL ≤ ph) (hdim : ph + 2 ^ kH ≤ dim) (hcb : ph + 2 ^ kH ≤ cbc)
    (hcbd : cbc + Wv ≤ dim)
    (iv : Nat) (hiv : iv < Wv)
    (L M : List (Nat × Bool))
    (hMV : ∀ p ∈ M, posOut pb ps sl ss Wv p.1 → p = (posOf pb ps sl ss iv, false))
    (hMF : ∀ p ∈ M, ¬ posOut pb ps sl ss Wv p.1 → p ∈ L) :
    ∀ f : BasisFn, (∀ p ∈ L, f p.1 = p.2) →
      ∀ p ∈ M, phAct (posOf pb ps sl ss) Wv f p.1 = p.2 := by
  have hp2L : (0 : Nat) < 2 ^ kL := Nat.two_pow_pos kL
  have hp2H : (0 : Nat) < 2 ^ kH := Nat.two_pow_pos kH
  have hposd : ∀ m, m < Wv → posOf pb ps sl ss m < dim := fun m hm => by
    have := hposcb m hm; omega
  have hlo : ∀ j, j < 2 ^ kL → pl + j < dim := fun j hj => by omega
  have hhi : ∀ j, j < 2 ^ kH → ph + j < dim := fun j hj => by omega
  have hnexy : ∀ j, j < 2 ^ kL → ∀ t, t < 2 ^ kH → pl + j ≠ ph + t := fun j hj t ht => by omega
  have hmeets := specTriple_meets_mx (B := geUppReq) (de := geDefs) (fuel := F + 2)
    (c := uppCtxOf Wv pb ps sl ss kL kH pl ph) (dim := dim)
    (C := phLoop dim msk (posOf pb ps sl ss) pl ph (2 ^ kL) (2 ^ kH) cbc Wv)
    (F := phAct (posOf pb ps sl ss) Wv) cbc Wv
    upp_assumes rfl rfl upp_ensures rfl rfl
    (MxLC_phLoop dim msk (posOf pb ps sl ss) pl ph (2 ^ kL) (2 ^ kH) cbc Wv
      hposcb hposd hcbd hlo hhi hnexy)
    (ge2021UnlookPhaseup_correct F (uppCtxOf Wv pb ps sl ss kL kH pl ph) dim
      Wv pb ps sl ss kL kH pl ph cbc msk hslpos hposcb hposL hposH hsep hdim hcb hcbd
      rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  rw [upp_binders] at hmeets
  set c4 : Ctx := (((((uppCtxOf Wv pb ps sl ss kL kH pl ph).withVar "b" ((0 : Nat) : ℂ)).withVar
    "u" ((0 : Nat) : ℂ)).withVar "v" ((0 : Nat) : ℂ)).withVar "i" ((iv : Nat) : ℂ)) with hc4
  have hb2 : (0 : Nat) < toN (SExpr.evalF geDefs (F + 2)
      (uppCtxOf Wv pb ps sl ss kL kH pl ph) (SExpr.lit 2)) := by
    rw [valN_toN (valN_lit geDefs (F + 2) _ 2)]; omega
  have hu2 : (0 : Nat) < toN (SExpr.evalF geDefs (F + 2)
      ((uppCtxOf Wv pb ps sl ss kL kH pl ph).withVar "b" ((0 : Nat) : ℂ))
      ((SExpr.lit 2).pow ((SExpr.lit 2).pow (.var "kL")))) := by
    rw [valN_toN (valN_pow _ _ _ _ _ 2 (2 ^ kL) (valN_lit _ _ _ _)
      (valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)))]
    exact Nat.two_pow_pos _
  have hv2 : (0 : Nat) < toN (SExpr.evalF geDefs (F + 2)
      (((uppCtxOf Wv pb ps sl ss kL kH pl ph).withVar "b" ((0 : Nat) : ℂ)).withVar
        "u" ((0 : Nat) : ℂ))
      ((SExpr.lit 2).pow ((SExpr.lit 2).pow (.var "kH")))) := by
    rw [valN_toN (valN_pow _ _ _ _ _ 2 (2 ^ kH) (valN_lit _ _ _ _)
      (valN_pow _ _ _ _ _ 2 kH (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)))]
    exact Nat.two_pow_pos _
  have hi2 : iv < toN (SExpr.evalF geDefs (F + 2)
      ((((uppCtxOf Wv pb ps sl ss kL kH pl ph).withVar "b" ((0 : Nat) : ℂ)).withVar
        "u" ((0 : Nat) : ℂ)).withVar "v" ((0 : Nat) : ℂ)) (SExpr.var "W")) := by
    rw [valN_toN (valN_var geDefs (F + 2) _ "W" Wv rfl)]; exact hiv
  have hrow := hmeets 0 hb2 0 hu2 0 hv2 iv hi2
  -- the callee's `ensures` cells, decoded (position wire, then the two `pp` bands)
  have hposv : SExpr.evalF geDefs (F + 2) c4 uppPosE = ((posOf pb ps sl ss iv : Nat) : ℂ) :=
    posWire_value (F + 1) c4 pb ps sl ss iv hslpos rfl rfl rfl rfl rfl
  set posw : Nat := posOf pb ps sl ss iv with hposw
  have hwP : Band.wires geDefs (F + 2) c4 uppBandP = [posw] :=
    wires_one_q geDefs (F + 2) c4 uppPosE posw hposv
  have hwL : Band.wires geDefs (F + 2) c4 uppBandL = strideWires pl 1 (2 ^ kL) := by
    rw [uppBandL, wires_range_q geDefs (F + 2) c4 _ _ pl (pl + 2 ^ kL)
      (valN_var _ _ _ _ _ rfl)
      (valN_add _ _ _ _ _ pl (2 ^ kL) (valN_var _ _ _ _ _ rfl)
        (valN_pow _ _ _ _ _ 2 kL (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)))]
    congr 1; omega
  have hwH : Band.wires geDefs (F + 2) c4 uppBandH = strideWires ph 1 (2 ^ kH) := by
    rw [uppBandH, wires_range_q geDefs (F + 2) c4 _ _ ph (ph + 2 ^ kH)
      (valN_var _ _ _ _ _ rfl)
      (valN_add _ _ _ _ _ ph (2 ^ kH) (valN_var _ _ _ _ _ rfl)
        (valN_pow _ _ _ _ _ 2 kH (valN_lit _ _ _ _) (valN_var _ _ _ _ _ rfl)))]
    congr 1; omega
  have hxu : toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "u")) = 0 :=
    valN_toN (valN_var _ _ _ _ _ rfl)
  have hxv : toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "v")) = 0 :=
    valN_toN (valN_var _ _ _ _ _ rfl)
  have hxb : toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "b")) = 0 :=
    valN_toN (valN_var _ _ _ _ _ rfl)
  have hcells : ∀ p ∈ writerCells geDefs (F + 2) c4 uppPost,
      p = (posw, false) ∨ (∃ i, i < 2 ^ kL ∧ p = (pl + 1 * i, Nat.testBit 0 i))
        ∨ (∃ i, i < 2 ^ kH ∧ p = (ph + 1 * i, Nat.testBit 0 i)) := by
    intro p hp
    simp only [uppPost] at hp
    rcases (cells_tensor geDefs (F + 2) c4 _ _ p).mp hp with hp1 | hpH
    · rcases (cells_tensor geDefs (F + 2) c4 _ _ p).mp hp1 with hpP | hpL
      · exact Or.inl ((cells_ketConst_one geDefs (F + 2) c4 false uppBandP posw hwP p).mp hpP)
      · exact Or.inr (Or.inl ((cells_ketE_stride geDefs (F + 2) c4 (.var "u") uppBandL
          pl 1 (2 ^ kL) 0 hwL hxu p).mp hpL))
    · exact Or.inr (Or.inr ((cells_ketE_stride geDefs (F + 2) c4 (.var "v") uppBandH
        ph 1 (2 ^ kH) 0 hwH hxv p).mp hpH))
  have hposmem : (posw, false) ∈ writerCells geDefs (F + 2) c4 uppPost := by
    simp only [uppPost]
    exact (cells_tensor geDefs (F + 2) c4 _ _ _).mpr (Or.inl
      ((cells_tensor geDefs (F + 2) c4 _ _ _).mpr (Or.inl
        ((cells_ketConst_one geDefs (F + 2) c4 false uppBandP posw hwP _).mpr rfl))))
  have hposcb2 : posw < cbc := hposcb iv hiv
  have hA : ∀ p ∈ writerCells geDefs (F + 2) c4 uppPost, p.1 < dim := by
    intro p hp
    rcases hcells p hp with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> dsimp only <;> omega
  have hB : ∀ p ∈ writerCells geDefs (F + 2) c4 uppPost, ∀ i, i < Wv → p.1 ≠ cbc + i := by
    intro p hp i _
    rcases hcells p hp with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> dsimp only <;> omega
  have hbasis : basisOf geDefs (F + 2) c4 uppPre (fun _ => false)
      = uppEnc posw pl ph kL kH 0 0 0 := by
    show writeBits (Band.wires geDefs (F + 2) c4 uppBandH)
        (toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "v")))
        (writeBits (Band.wires geDefs (F + 2) c4 uppBandL)
          (toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "u")))
          (writeBits (Band.wires geDefs (F + 2) c4 uppBandP)
            (toN (SExpr.evalF geDefs (F + 2) c4 (SExpr.var "b"))) (fun _ => false))) = _
    rw [hwP, hwL, hwH, hxb, hxu, hxv, uppEnc]
  have hC : ∀ i, i < Wv → basisOf geDefs (F + 2) c4 uppPre (fun _ => false) (cbc + i) = false := by
    intro m _
    rw [hbasis]
    exact uppEnc_off posw pl ph kL kH 0 0 0 (cbc + m)
      (fun S hS => by omega) (fun S hS => by omega) (by omega)
  have hres := hrow hA hB hC
  -- ★ the transport: the position band's congruence is unconditional, so the READ window is EMPTY
  refine meets_ofRW (phAct (posOf pb ps sl ss) Wv) (fun _ => False) (posOut pb ps sl ss Wv)
    ?_ ?_ L M [] (basisOf geDefs (F + 2) c4 uppPre (fun _ => false))
    (fun q hq => absurd hq (fun h => h)) (fun p hp => absurd hp (List.not_mem_nil))
    (fun p hp => absurd hp (List.not_mem_nil)) ?_ hMF
  · rintro u u' _ q ⟨m, hm, rfl⟩
    rw [phAct_at (posOf pb ps sl ss) Wv u m hm, phAct_at (posOf pb ps sl ss) Wv u' m hm]
  · intro u q hq
    exact phAct_off (posOf pb ps sl ss) Wv u q (fun m hm he => hq ⟨m, hm, he⟩)
  · intro p hp hv
    rw [hMV p hp hv]
    exact hres (posw, false) hposmem


/-! ## §8 THE CALLER'S OWN CELLS, AND THE FIVE-STEP CHAIN -/

/-- a contiguous band of cells, value given per offset. -/
def bandCells (base n : Nat) (val : Nat → Bool) : List (Nat × Bool) :=
  (List.range n).map (fun j => (base + j, val j))

theorem mem_bandCells {base n : Nat} {val : Nat → Bool} {p : Nat × Bool} :
    p ∈ bandCells base n val ↔ ∃ j, j < n ∧ p = (base + j, val j) := by
  simp only [bandCells, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

/-- the shape of every state the caller passes through: an address band, one position wire, and the
two power-product bands. -/
def unlCells (ab wv av posw : Nat) (pbit : Bool) (pl nL ph nH : Nat)
    (vL vH : Nat → Bool) : List (Nat × Bool) :=
  bandCells ab wv (Nat.testBit av)
    ++ ((posw, pbit) :: (bandCells pl nL vL ++ bandCells ph nH vH))

theorem mem_unlCells {ab wv av posw : Nat} {pbit : Bool} {pl nL ph nH : Nat}
    {vL vH : Nat → Bool} {p : Nat × Bool} :
    p ∈ unlCells ab wv av posw pbit pl nL ph nH vL vH ↔
      (∃ j, j < wv ∧ p = (ab + j, Nat.testBit av j)) ∨ p = (posw, pbit)
      ∨ (∃ S, S < nL ∧ p = (pl + S, vL S)) ∨ (∃ S, S < nH ∧ p = (ph + S, vH S)) := by
  simp only [unlCells, List.mem_append, List.mem_cons, mem_bandCells]

/-! ### §8a the composite command and its composite basis action -/

noncomputable def unlCom (dim Wv pb ps sl ss wv ab pl ph cbv : Nat)
    (msk : Nat → Nat → Nat → Bool) : BaseCom dim :=
  Com.useq (FormalRV.Audit.Gidney2025.LookupPP.ppCom dim ab pl (wv / 2))
    (Com.useq (FormalRV.Audit.Gidney2025.LookupPP.ppCom dim (ab + wv / 2) ph (wv - wv / 2))
      (Com.useq (phLoop dim msk (posOf pb ps sl ss) pl ph (2 ^ (wv / 2)) (2 ^ (wv - wv / 2)) cbv Wv)
        (Com.useq
          (FormalRV.Audit.Gidney2025.PPRelease.ppReleaseCom dim (wv / 2) ab pl (cbv + Wv)
            FormalRV.Audit.Gidney2025.PPRelease.lamCZ)
          (FormalRV.Audit.Gidney2025.PPRelease.ppReleaseCom dim (wv - wv / 2) (ab + wv / 2) ph
            (cbv + Wv + (2 ^ (wv / 2) - wv / 2 - 1))
            FormalRV.Audit.Gidney2025.PPRelease.lamCZ))))

noncomputable def unlAct (Wv pb ps sl ss wv ab pl ph : Nat) : BasisFn → BasisFn :=
  fun f => relAct (wv - wv / 2) (ab + wv / 2) ph
    (relAct (wv / 2) ab pl
      (phAct (posOf pb ps sl ss) Wv
        (ppAct (wv - wv / 2) (ab + wv / 2) ph (ppAct (wv / 2) ab pl f))))


/-! ### §8b ★★★★★★ THE FIVE-STEP CHAIN

Two `MxStep.pureSeq`s for the unitary prefix, then two `MxStep.seq`s across the three ADJACENT
record bands `[cb, cb+W)`, `[cb+W, cb+W+r₁)`, `[cb+W+r₁, cb+W+r₁+r₂)`.

⚠ **THE ONE EXTRA HYPOTHESIS IS `0 < w/2`.**  `spec powerProduct`'s `requires` opens with `0 < k`,
and the caller's `requires` says only `0 < w` — at `w = 1` the LOW half is empty and the callee's
own precondition is not entailed.  The gap is in the artifact, not in the proof; it is carried here
explicitly rather than hidden. -/

theorem unl_mxStep (F : Nat) (dim Wv pb ps sl ss wv ab pl ph cbv : Nat)
    (msk : Nat → Nat → Nat → Bool)
    (hslpos : 0 < sl) (hw0 : 0 < wv) (hkL : 0 < wv / 2)
    (hposcb : ∀ m, m < Wv → posOf pb ps sl ss m < cbv)
    (hposL : ∀ m, m < Wv → ∀ S, S < 2 ^ (wv / 2) → posOf pb ps sl ss m ≠ pl + S)
    (hposH : ∀ m, m < Wv → ∀ S, S < 2 ^ (wv - wv / 2) → posOf pb ps sl ss m ≠ ph + S)
    (hposA : ∀ m, m < Wv → ∀ j, j < wv → posOf pb ps sl ss m ≠ ab + j)
    (hab : ab + wv ≤ pl) (hlohi : pl + 2 ^ (wv / 2) ≤ ph)
    (hdimH : ph + 2 ^ (wv - wv / 2) ≤ dim) (hcb : ph + 2 ^ (wv - wv / 2) ≤ cbv)
    (hband : cbv + Wv + (2 ^ (wv / 2) - wv / 2 - 1)
        + (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) ≤ dim)
    (av : Nat) (hav : av < 2 ^ wv) (pbit : Bool) (iv : Nat) (hiv : iv < Wv) :
    MxStep dim cbv
      (Wv + ((2 ^ (wv / 2) - wv / 2 - 1) + (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1)))
      (unlCom dim Wv pb ps sl ss wv ab pl ph cbv msk)
      (unlAct Wv pb ps sl ss wv ab pl ph)
      (unlCells ab wv av (posOf pb ps sl ss iv) pbit pl (2 ^ (wv / 2)) ph (2 ^ (wv - wv / 2))
        (fun _ => false) (fun _ => false))
      (unlCells ab wv av (posOf pb ps sl ss iv) false pl (2 ^ (wv / 2)) ph (2 ^ (wv - wv / 2))
        (fun _ => false) (fun _ => false)) := by
  set kL : Nat := wv / 2 with hkLdef
  set kH : Nat := wv - wv / 2 with hkHdef
  have hsum : kL + kH = wv := by rw [hkLdef, hkHdef]; omega
  have hkH : 0 < kH := by rw [hkHdef]; omega
  have hnL : (0 : Nat) < 2 ^ kL := Nat.two_pow_pos kL
  have hnH : (0 : Nat) < 2 ^ kH := Nat.two_pow_pos kH
  have hs1 : ab + kL ≤ pl := by omega
  have hs2 : ab + kL + kH ≤ ph := by omega
  have hd1 : pl + 2 ^ kL ≤ dim := by omega
  have hd2 : ph + 2 ^ kH ≤ dim := by omega
  have hposw : posOf pb ps sl ss iv < cbv := hposcb iv hiv
  set posw : Nat := posOf pb ps sl ss iv with hposwdef
  set aLo : Nat := av % 2 ^ kL with haLodef
  set aHi : Nat := av / 2 ^ kL with haHidef
  have haLo : aLo < 2 ^ kL := Nat.mod_lt _ hnL
  have haHi : aHi < 2 ^ kH := by
    rw [haHidef, Nat.div_lt_iff_lt_mul hnL, ← pow_add]
    rw [show kH + kL = wv from by omega]
    exact hav
  have hbLo : ∀ j, j < kL → Nat.testBit aLo j = Nat.testBit av j := by
    intro j hj
    rw [haLodef, Nat.testBit_mod_two_pow]
    simp [hj]
  have hbHi : ∀ j, Nat.testBit aHi j = Nat.testBit av (kL + j) := by
    intro j
    rw [haHidef, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  -- the five actions frame the record register
  have hF1 : Frames cbv (ppAct kL ab pl) :=
    Frames_mono (Frames_ppAct kL ab pl hkL hs1) (by omega)
  have hF2 : Frames cbv (ppAct kH (ab + kL) ph) :=
    Frames_mono (Frames_ppAct kH (ab + kL) ph hkH hs2) (by omega)
  have hF3 : Frames cbv (phAct (posOf pb ps sl ss) Wv) := by
    show Frames cbv (actFold (fun i f => update f (posOf pb ps sl ss i) false) Wv)
    exact Frames_actFold Wv (fun i hi => Frames_update_false cbv _ (hposcb i hi))
  have hF4 : Frames cbv (relAct kL ab pl) :=
    Frames_mono (Frames_relAct kL ab pl hs1) (by omega)
  have hF5 : Frames cbv (relAct kH (ab + kL) ph) :=
    Frames_mono (Frames_relAct kH (ab + kL) ph hs2) (by omega)
  -- ★ STAGE 1 — `powerProduct` on the LOW half
  have h1 := pp_call_cells F dim ab pl kL aLo hkL hs1 hd1 haLo
    (unlCells ab wv av posw pbit pl (2 ^ kL) ph (2 ^ kH) (fun _ => false) (fun _ => false))
    (unlCells ab wv av posw pbit pl (2 ^ kL) ph (2 ^ kH) (fun S => ppUpto aLo S kL)
      (fun _ => false))
    (fun j hj => mem_unlCells.mpr (Or.inl ⟨j, by omega, by rw [hbLo j hj]⟩))
    (fun S hS => mem_unlCells.mpr (Or.inr (Or.inr (Or.inl ⟨S, hS, rfl⟩))))
    (by
      intro p hp S hS hq
      rcases mem_unlCells.mp hp with ⟨j, hj, rfl⟩ | rfl | ⟨S', hS', rfl⟩ | ⟨S', hS', rfl⟩ <;>
        dsimp only at hq
      · omega
      · exact absurd hq (hposL iv hiv S hS)
      · have : S' = S := by omega
        rw [this]
      · omega)
    (by
      intro p hp hno
      rcases mem_unlCells.mp hp with ⟨j, hj, rfl⟩ | rfl | ⟨S', hS', rfl⟩ | ⟨S', hS', rfl⟩
      · exact mem_unlCells.mpr (Or.inl ⟨j, hj, rfl⟩)
      · exact mem_unlCells.mpr (Or.inr (Or.inl rfl))
      · exact absurd ⟨S', hS', rfl⟩ hno
      · exact mem_unlCells.mpr (Or.inr (Or.inr (Or.inr ⟨S', hS', rfl⟩))))
  -- ★ STAGE 2 — `powerProduct` on the HIGH half
  have h2 := pp_call_cells F dim (ab + kL) ph kH aHi hkH hs2 hd2 haHi
    (unlCells ab wv av posw pbit pl (2 ^ kL) ph (2 ^ kH) (fun S => ppUpto aLo S kL)
      (fun _ => false))
    (unlCells ab wv av posw pbit pl (2 ^ kL) ph (2 ^ kH) (fun S => ppUpto aLo S kL)
      (fun S => ppUpto aHi S kH))
    (fun j hj => mem_unlCells.mpr (Or.inl ⟨kL + j, by omega, by rw [hbHi j]; congr 1; omega⟩))
    (fun S hS => mem_unlCells.mpr (Or.inr (Or.inr (Or.inr ⟨S, hS, rfl⟩))))
    (by
      intro p hp S hS hq
      rcases mem_unlCells.mp hp with ⟨j, hj, rfl⟩ | rfl | ⟨S', hS', rfl⟩ | ⟨S', hS', rfl⟩ <;>
        dsimp only at hq
      · omega
      · exact absurd hq (hposH iv hiv S hS)
      · omega
      · have : S' = S := by omega
        rw [this])
    (by
      intro p hp hno
      rcases mem_unlCells.mp hp with ⟨j, hj, rfl⟩ | rfl | ⟨S', hS', rfl⟩ | ⟨S', hS', rfl⟩
      · exact mem_unlCells.mpr (Or.inl ⟨j, hj, rfl⟩)
      · exact mem_unlCells.mpr (Or.inr (Or.inl rfl))
      · exact mem_unlCells.mpr (Or.inr (Or.inr (Or.inl ⟨S', hS', rfl⟩)))
      · exact absurd ⟨S', hS', rfl⟩ hno)
  -- ★ STAGE 3 — the MEASURING phase-up loop
  have h3 := upp_call_cells F dim Wv pb ps sl ss kL kH pl ph cbv msk hslpos hposcb
    hposL hposH hlohi hdimH hcb (by omega) iv hiv
    (unlCells ab wv av posw pbit pl (2 ^ kL) ph (2 ^ kH) (fun S => ppUpto aLo S kL)
      (fun S => ppUpto aHi S kH))
    (unlCells ab wv av posw false pl (2 ^ kL) ph (2 ^ kH) (fun S => ppUpto aLo S kL)
      (fun S => ppUpto aHi S kH))
    (by
      intro p hp hv
      obtain ⟨m, hm, hq⟩ := hv
      rcases mem_unlCells.mp hp with ⟨j, hj, rfl⟩ | rfl | ⟨S', hS', rfl⟩ | ⟨S', hS', rfl⟩ <;>
        dsimp only at hq
      · exact absurd hq.symm (hposA m hm j hj)
      · rfl
      · exact absurd hq.symm (hposL m hm S' hS')
      · exact absurd hq.symm (hposH m hm S' hS'))
    (by
      intro p hp hno
      rcases mem_unlCells.mp hp with ⟨j, hj, rfl⟩ | rfl | ⟨S', hS', rfl⟩ | ⟨S', hS', rfl⟩
      · exact mem_unlCells.mpr (Or.inl ⟨j, hj, rfl⟩)
      · exact absurd ⟨iv, hiv, rfl⟩ hno
      · exact mem_unlCells.mpr (Or.inr (Or.inr (Or.inl ⟨S', hS', rfl⟩)))
      · exact mem_unlCells.mpr (Or.inr (Or.inr (Or.inr ⟨S', hS', rfl⟩))))
  -- ★ STAGE 4 — the LOW release
  have h4 := ppr_call_cells F dim ab pl (cbv + Wv) kL aLo hkL hs1 hd1 (by omega) (by omega) haLo
    (unlCells ab wv av posw false pl (2 ^ kL) ph (2 ^ kH) (fun S => ppUpto aLo S kL)
      (fun S => ppUpto aHi S kH))
    (unlCells ab wv av posw false pl (2 ^ kL) ph (2 ^ kH) (fun _ => false)
      (fun S => ppUpto aHi S kH))
    (fun j hj => mem_unlCells.mpr (Or.inl ⟨j, by omega, by rw [hbLo j hj]⟩))
    (fun S hS => mem_unlCells.mpr (Or.inr (Or.inr (Or.inl ⟨S, hS, rfl⟩))))
    (by
      intro p hp S hS hq
      rcases mem_unlCells.mp hp with ⟨j, hj, rfl⟩ | rfl | ⟨S', hS', rfl⟩ | ⟨S', hS', rfl⟩ <;>
        dsimp only at hq
      · omega
      · exact absurd hq (hposL iv hiv S hS)
      · rfl
      · omega)
    (by
      intro p hp hno
      rcases mem_unlCells.mp hp with ⟨j, hj, rfl⟩ | rfl | ⟨S', hS', rfl⟩ | ⟨S', hS', rfl⟩
      · exact mem_unlCells.mpr (Or.inl ⟨j, hj, rfl⟩)
      · exact mem_unlCells.mpr (Or.inr (Or.inl rfl))
      · exact absurd ⟨S', hS', rfl⟩ hno
      · exact mem_unlCells.mpr (Or.inr (Or.inr (Or.inr ⟨S', hS', rfl⟩))))
  -- ★ STAGE 5 — the HIGH release
  have h5 := ppr_call_cells F dim (ab + kL) ph (cbv + Wv + (2 ^ kL - kL - 1)) kH aHi hkH hs2 hd2
    (by omega) (by omega) haHi
    (unlCells ab wv av posw false pl (2 ^ kL) ph (2 ^ kH) (fun _ => false)
      (fun S => ppUpto aHi S kH))
    (unlCells ab wv av posw false pl (2 ^ kL) ph (2 ^ kH) (fun _ => false) (fun _ => false))
    (fun j hj => mem_unlCells.mpr (Or.inl ⟨kL + j, by omega, by rw [hbHi j]; congr 1; omega⟩))
    (fun S hS => mem_unlCells.mpr (Or.inr (Or.inr (Or.inr ⟨S, hS, rfl⟩))))
    (by
      intro p hp S hS hq
      rcases mem_unlCells.mp hp with ⟨j, hj, rfl⟩ | rfl | ⟨S', hS', rfl⟩ | ⟨S', hS', rfl⟩ <;>
        dsimp only at hq
      · omega
      · exact absurd hq (hposH iv hiv S hS)
      · omega
      · rfl)
    (by
      intro p hp hno
      rcases mem_unlCells.mp hp with ⟨j, hj, rfl⟩ | rfl | ⟨S', hS', rfl⟩ | ⟨S', hS', rfl⟩
      · exact mem_unlCells.mpr (Or.inl ⟨j, hj, rfl⟩)
      · exact mem_unlCells.mpr (Or.inr (Or.inl rfl))
      · exact mem_unlCells.mpr (Or.inr (Or.inr (Or.inl ⟨S', hS', rfl⟩)))
      · exact absurd ⟨S', hS', rfl⟩ hno)
  -- ★ the two MEASURING joins, then the two PURE prefixes
  have m4 : MxStep dim (cbv + Wv) (2 ^ kL - kL - 1)
      (FormalRV.Audit.Gidney2025.PPRelease.ppReleaseCom dim kL ab pl (cbv + Wv)
        FormalRV.Audit.Gidney2025.PPRelease.lamCZ) (relAct kL ab pl) _ _ :=
    ⟨ppr_MxLC dim ab pl (cbv + Wv) kL hs1 hd1 (by omega) (by omega), h4⟩
  have m5 : MxStep dim (cbv + Wv + (2 ^ kL - kL - 1)) (2 ^ kH - kH - 1)
      (FormalRV.Audit.Gidney2025.PPRelease.ppReleaseCom dim kH (ab + kL) ph
        (cbv + Wv + (2 ^ kL - kL - 1)) FormalRV.Audit.Gidney2025.PPRelease.lamCZ)
      (relAct kH (ab + kL) ph) _ _ :=
    ⟨ppr_MxLC dim (ab + kL) ph (cbv + Wv + (2 ^ kL - kL - 1)) kH hs2 hd2 (by omega) (by omega), h5⟩
  have m3 : MxStep dim cbv Wv
      (phLoop dim msk (posOf pb ps sl ss) pl ph (2 ^ kL) (2 ^ kH) cbv Wv)
      (phAct (posOf pb ps sl ss) Wv) _ _ :=
    ⟨MxLC_phLoop dim msk (posOf pb ps sl ss) pl ph (2 ^ kL) (2 ^ kH) cbv Wv hposcb
      (fun m hm => by have := hposcb m hm; omega) (by omega)
      (fun j hj => by omega) (fun j hj => by omega) (fun j hj t ht => by omega), h3⟩
  have m45 := MxStep.seq cbv (cbv + Wv) (2 ^ kL - kL - 1) (2 ^ kH - kH - 1)
    ((2 ^ kL - kL - 1) + (2 ^ kH - kH - 1)) _ _ _ _ _ _ _ (by omega) rfl hF4 hF5 m4 m5
  have m345 := MxStep.seq cbv cbv Wv ((2 ^ kL - kL - 1) + (2 ^ kH - kH - 1))
    (Wv + ((2 ^ kL - kL - 1) + (2 ^ kH - kH - 1))) _ _ _ _ _ _ _ (le_refl cbv) rfl hF3
    (FormalRV.QParamSpec.BasisMeasChain.Frames_comp cbv _ _ hF4 hF5) m3 m45
  have m2345 := MxStep.pureSeq cbv cbv (Wv + ((2 ^ kL - kL - 1) + (2 ^ kH - kH - 1)))
    (FormalRV.Audit.Gidney2025.LookupPP.ppCom dim (ab + kL) ph kH) _
    (ppAct kH (ab + kL) ph) _ _ _ _ (le_refl cbv) hF2
    (fun f => ppWhole_basis dim (ab + kL) ph kH hkH hs2 hd2 f) h2 m345
  exact MxStep.pureSeq cbv cbv (Wv + ((2 ^ kL - kL - 1) + (2 ^ kH - kH - 1)))
    (FormalRV.Audit.Gidney2025.LookupPP.ppCom dim ab pl kL) _
    (ppAct kL ab pl) _ _ _ _ (le_refl cbv) hF1
    (fun f => ppWhole_basis dim ab pl kL hkL hs1 hd1 f) h1 m2345


/-! ## §9 ★★★★★★ THE ROW — `spec ge2021Unlookup`, FROM THE FIVE CALLEE ROWS

Every hypothesis below except `hkL` is a conjunct of the block's own parsed `requires`
(`geUnlookupReq.requires`, printed in §1's `#print`), read off the artifact and restated over the
naturals the `Ctx` pins.  `hkL : 0 < w / 2` is the ONE thing the artifact does not say and
`powerProduct`'s own `requires` does. -/

theorem ge2021Unlookup_from_chain (F : Nat) (c : Ctx) (dim : Nat)
    (Wv pb ps sl ss wv ab pl ph cbv : Nat) (msk : Nat → Nat → Nat → Bool)
    (hslpos : 0 < sl) (hw0 : 0 < wv)
    (hposL : ∀ m, m < Wv → ∀ S, S < 2 ^ (wv / 2) → posOf pb ps sl ss m ≠ pl + S)
    (hposH : ∀ m, m < Wv → ∀ S, S < 2 ^ (wv - wv / 2) → posOf pb ps sl ss m ≠ ph + S)
    (hposA : ∀ m, m < Wv → ∀ j, j < wv → posOf pb ps sl ss m ≠ ab + j)
    (hab : ab + wv ≤ pl) (hlohi : pl + 2 ^ (wv / 2) ≤ ph)
    (hdimH : ph + 2 ^ (wv - wv / 2) ≤ dim) (hcb : ph + 2 ^ (wv - wv / 2) ≤ cbv)
    (hposcb : ∀ m, m < Wv → posOf pb ps sl ss m < cbv)
    (hband : cbv + Wv + (2 ^ (wv / 2) - wv / 2 - 1)
        + (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1) ≤ dim)
    (hkL : 0 < wv / 2)
    (hWc : c.lookupVar "W" = ((Wv : Nat) : ℂ))
    (hpbc : c.lookupVar "posBase" = ((pb : Nat) : ℂ))
    (hpsc : c.lookupVar "posStride" = ((ps : Nat) : ℂ))
    (hslc : c.lookupVar "segLen" = ((sl : Nat) : ℂ))
    (hssc : c.lookupVar "segStride" = ((ss : Nat) : ℂ))
    (hwc : c.lookupVar "w" = ((wv : Nat) : ℂ))
    (habc : c.lookupVar "addrBase" = ((ab : Nat) : ℂ))
    (hplc : c.lookupVar "ppLow" = ((pl : Nat) : ℂ))
    (hphc : c.lookupVar "ppHigh" = ((ph : Nat) : ℂ)) :
    specTriple geUnlookupReq geDefs (F + 2) c dim
      (unlCom dim Wv pb ps sl ss wv ab pl ph cbv msk) := by
  have hnL : (0 : Nat) < 2 ^ (wv / 2) := Nat.two_pow_pos _
  have hnH : (0 : Nat) < 2 ^ (wv - wv / 2) := Nat.two_pow_pos _
  refine specTriple_of_mxStep geUnlookupReq geDefs (F + 2) c dim _ unlPre unlPost cbv
    (Wv + ((2 ^ (wv / 2) - wv / 2 - 1) + (2 ^ (wv - wv / 2) - (wv - wv / 2) - 1)))
    (unlAct Wv pb ps sl ss wv ab pl ph) unl_assumes unl_ensures rfl rfl ?_
  rw [unl_binders]
  intro av hav0 iv hiv0
  set cc : Ctx := (c.withVar "a" ((av : Nat) : ℂ)).withVar "i" ((iv : Nat) : ℂ) with hcc
  -- the parameters, read in the extended context
  have hWcc : cc.lookupVar "W" = ((Wv : Nat) : ℂ) := by rw [hcc, ← hWc]; rfl
  have hpbcc : cc.lookupVar "posBase" = ((pb : Nat) : ℂ) := by rw [hcc, ← hpbc]; rfl
  have hpscc : cc.lookupVar "posStride" = ((ps : Nat) : ℂ) := by rw [hcc, ← hpsc]; rfl
  have hslcc : cc.lookupVar "segLen" = ((sl : Nat) : ℂ) := by rw [hcc, ← hslc]; rfl
  have hsscc : cc.lookupVar "segStride" = ((ss : Nat) : ℂ) := by rw [hcc, ← hssc]; rfl
  have hwcc : cc.lookupVar "w" = ((wv : Nat) : ℂ) := by rw [hcc, ← hwc]; rfl
  have habcc : cc.lookupVar "addrBase" = ((ab : Nat) : ℂ) := by rw [hcc, ← habc]; rfl
  have hplcc : cc.lookupVar "ppLow" = ((pl : Nat) : ℂ) := by rw [hcc, ← hplc]; rfl
  have hphcc : cc.lookupVar "ppHigh" = ((ph : Nat) : ℂ) := by rw [hcc, ← hphc]; rfl
  have hicc : cc.lookupVar "i" = ((iv : Nat) : ℂ) := by rw [hcc]; rfl
  have hacc : cc.lookupVar "a" = ((av : Nat) : ℂ) := by rw [hcc]; rfl
  -- the two binder bounds, decoded
  have hav : av < 2 ^ wv := by
    have h : toN (SExpr.evalF geDefs (F + 2) c ((SExpr.lit 2).pow (SExpr.var "w"))) = 2 ^ wv :=
      valN_toN (valN_pow _ _ _ _ _ 2 wv (valN_lit _ _ _ _) (valN_var _ _ _ _ _ hwc))
    rwa [h] at hav0
  have hiv : iv < Wv := by
    have h : toN (SExpr.evalF geDefs (F + 2) (c.withVar "a" ((av : Nat) : ℂ))
        (SExpr.var "W")) = Wv :=
      valN_toN (valN_var geDefs (F + 2) _ "W" Wv (by rw [← hWc]; rfl))
    rwa [h] at hiv0
  -- the four bands
  have hwAddr : Band.wires geDefs (F + 2) cc unlAddrBand = strideWires ab 1 wv := by
    rw [unlAddrBand, wires_range_q geDefs (F + 2) cc _ _ ab (ab + wv)
      (valN_var _ _ _ _ _ habcc)
      (valN_add _ _ _ _ _ ab wv (valN_var _ _ _ _ _ habcc) (valN_var _ _ _ _ _ hwcc))]
    congr 1; omega
  have hwLow : Band.wires geDefs (F + 2) cc unlLowBand = strideWires pl 1 (2 ^ (wv / 2)) := by
    rw [unlLowBand, wires_range_q geDefs (F + 2) cc _ _ pl (pl + 2 ^ (wv / 2))
      (valN_var _ _ _ _ _ hplcc)
      (valN_add _ _ _ _ _ pl (2 ^ (wv / 2)) (valN_var _ _ _ _ _ hplcc)
        (valN_pow _ _ _ _ _ 2 (wv / 2) (valN_lit _ _ _ _) (halfLo_value (F + 1) cc wv hwcc)))]
    congr 1; omega
  have hwHigh : Band.wires geDefs (F + 2) cc unlHighBand
      = strideWires ph 1 (2 ^ (wv - wv / 2)) := by
    rw [unlHighBand, wires_range_q geDefs (F + 2) cc _ _ ph (ph + 2 ^ (wv - wv / 2))
      (valN_var _ _ _ _ _ hphcc)
      (valN_add _ _ _ _ _ ph (2 ^ (wv - wv / 2)) (valN_var _ _ _ _ _ hphcc)
        (valN_pow _ _ _ _ _ 2 (wv - wv / 2) (valN_lit _ _ _ _)
          (halfHi_value (F + 1) cc wv hwcc)))]
    congr 1; omega
  have hposv : SExpr.evalF geDefs (F + 2) cc uppPosE = ((posOf pb ps sl ss iv : Nat) : ℂ) :=
    posWire_value (F + 1) cc pb ps sl ss iv hslpos hpbcc hpscc hslcc hsscc hicc
  have hwPos : Band.wires geDefs (F + 2) cc uppBandP = [posOf pb ps sl ss iv] :=
    wires_one_q geDefs (F + 2) cc uppPosE _ hposv
  have hxa : toN (SExpr.evalF geDefs (F + 2) cc (SExpr.var "a")) = av :=
    valN_toN (valN_var _ _ _ _ _ hacc)
  set bv : Nat := toN (SExpr.evalF geDefs (F + 2) cc unlBitE) with hbvdef
  -- ★ the parsed PRE cells, decoded
  have hprecells : ∀ p ∈ writerCells geDefs (F + 2) cc unlPre,
      (∃ j, j < wv ∧ p = (ab + 1 * j, Nat.testBit av j))
      ∨ p = (posOf pb ps sl ss iv, Nat.testBit bv 0)
      ∨ (∃ S, S < 2 ^ (wv / 2) ∧ p = (pl + 1 * S, false))
      ∨ (∃ S, S < 2 ^ (wv - wv / 2) ∧ p = (ph + 1 * S, false)) := by
    intro p hp
    simp only [unlPre] at hp
    rcases (cells_tensor geDefs (F + 2) cc _ _ p).mp hp with hp1 | hpH
    · rcases (cells_tensor geDefs (F + 2) cc _ _ p).mp hp1 with hp2 | hpL
      · rcases (cells_tensor geDefs (F + 2) cc _ _ p).mp hp2 with hpA | hpP
        · exact Or.inl ((cells_ketE_stride geDefs (F + 2) cc (.var "a") unlAddrBand
            ab 1 wv av hwAddr hxa p).mp hpA)
        · exact Or.inr (Or.inl ((cells_ketE_one geDefs (F + 2) cc unlBitE uppBandP
            (posOf pb ps sl ss iv) bv hwPos rfl p).mp hpP))
      · exact Or.inr (Or.inr (Or.inl ((cells_ketConst_stride geDefs (F + 2) cc false unlLowBand
          pl 1 (2 ^ (wv / 2)) hwLow p).mp hpL)))
    · exact Or.inr (Or.inr (Or.inr ((cells_ketConst_stride geDefs (F + 2) cc false unlHighBand
        ph 1 (2 ^ (wv - wv / 2)) hwHigh p).mp hpH)))
  -- …and the same four families are IN it
  have hpreA : ∀ j, j < wv →
      (ab + 1 * j, Nat.testBit av j) ∈ writerCells geDefs (F + 2) cc unlPre := by
    intro j hj
    simp only [unlPre]
    exact (cells_tensor geDefs (F + 2) cc _ _ _).mpr (Or.inl
      ((cells_tensor geDefs (F + 2) cc _ _ _).mpr (Or.inl
        ((cells_tensor geDefs (F + 2) cc _ _ _).mpr (Or.inl
          ((cells_ketE_stride geDefs (F + 2) cc (.var "a") unlAddrBand ab 1 wv av hwAddr hxa _
            ).mpr ⟨j, hj, rfl⟩))))))
  have hpreP : (posOf pb ps sl ss iv, Nat.testBit bv 0)
      ∈ writerCells geDefs (F + 2) cc unlPre := by
    simp only [unlPre]
    exact (cells_tensor geDefs (F + 2) cc _ _ _).mpr (Or.inl
      ((cells_tensor geDefs (F + 2) cc _ _ _).mpr (Or.inl
        ((cells_tensor geDefs (F + 2) cc _ _ _).mpr (Or.inr
          ((cells_ketE_one geDefs (F + 2) cc unlBitE uppBandP (posOf pb ps sl ss iv) bv
            hwPos rfl _).mpr rfl))))))
  have hpreL : ∀ S, S < 2 ^ (wv / 2) →
      (pl + 1 * S, false) ∈ writerCells geDefs (F + 2) cc unlPre := by
    intro S hS
    simp only [unlPre]
    exact (cells_tensor geDefs (F + 2) cc _ _ _).mpr (Or.inl
      ((cells_tensor geDefs (F + 2) cc _ _ _).mpr (Or.inr
        ((cells_ketConst_stride geDefs (F + 2) cc false unlLowBand pl 1 (2 ^ (wv / 2)) hwLow _
          ).mpr ⟨S, hS, rfl⟩))))
  have hpreH : ∀ S, S < 2 ^ (wv - wv / 2) →
      (ph + 1 * S, false) ∈ writerCells geDefs (F + 2) cc unlPre := by
    intro S hS
    simp only [unlPre]
    exact (cells_tensor geDefs (F + 2) cc _ _ _).mpr (Or.inr
      ((cells_ketConst_stride geDefs (F + 2) cc false unlHighBand ph 1 (2 ^ (wv - wv / 2))
        hwHigh _).mpr ⟨S, hS, rfl⟩))
  -- ★ the parsed POST cells, decoded
  have hpostcells : ∀ p ∈ writerCells geDefs (F + 2) cc unlPost,
      (∃ j, j < wv ∧ p = (ab + 1 * j, Nat.testBit av j))
      ∨ p = (posOf pb ps sl ss iv, false)
      ∨ (∃ S, S < 2 ^ (wv / 2) ∧ p = (pl + 1 * S, false))
      ∨ (∃ S, S < 2 ^ (wv - wv / 2) ∧ p = (ph + 1 * S, false)) := by
    intro p hp
    simp only [unlPost] at hp
    rcases (cells_tensor geDefs (F + 2) cc _ _ p).mp hp with hp1 | hpH
    · rcases (cells_tensor geDefs (F + 2) cc _ _ p).mp hp1 with hp2 | hpL
      · rcases (cells_tensor geDefs (F + 2) cc _ _ p).mp hp2 with hpA | hpP
        · exact Or.inl ((cells_ketE_stride geDefs (F + 2) cc (.var "a") unlAddrBand
            ab 1 wv av hwAddr hxa p).mp hpA)
        · exact Or.inr (Or.inl ((cells_ketConst_one geDefs (F + 2) cc false uppBandP
            (posOf pb ps sl ss iv) hwPos p).mp hpP))
      · exact Or.inr (Or.inr (Or.inl ((cells_ketConst_stride geDefs (F + 2) cc false unlLowBand
          pl 1 (2 ^ (wv / 2)) hwLow p).mp hpL)))
    · exact Or.inr (Or.inr (Or.inr ((cells_ketConst_stride geDefs (F + 2) cc false unlHighBand
        ph 1 (2 ^ (wv - wv / 2)) hwHigh p).mp hpH)))
  have hposcb2 : posOf pb ps sl ss iv < cbv := hposcb iv hiv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- every `ensures` wire is in range
    intro p hp
    rcases hpostcells p hp with ⟨j, hj, rfl⟩ | rfl | ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩ <;>
      dsimp only <;> omega
  · -- …and OFF the whole record band
    intro p hp i _
    rcases hpostcells p hp with ⟨j, hj, rfl⟩ | rfl | ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩ <;>
      dsimp only <;> omega
  · -- the `assumes` is consistent
    intro p hp q hq hpq
    rcases hprecells p hp with ⟨j, hj, rfl⟩ | rfl | ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩ <;>
      rcases hprecells q hq with ⟨j', hj', rfl⟩ | rfl | ⟨S', hS', rfl⟩ | ⟨S', hS', rfl⟩ <;>
      dsimp only at hpq
    · have : j = j' := by omega
      rw [this]
    · exact absurd hpq (by have := hposA iv hiv j hj; omega)
    · exact absurd hpq (by omega)
    · exact absurd hpq (by omega)
    · exact absurd hpq (by have := hposA iv hiv j' hj'; omega)
    · rfl
    · exact absurd hpq (by have := hposL iv hiv S' hS'; omega)
    · exact absurd hpq (by have := hposH iv hiv S' hS'; omega)
    · exact absurd hpq (by omega)
    · exact absurd hpq (by have := hposL iv hiv S hS; omega)
    · rfl
    · exact absurd hpq (by omega)
    · exact absurd hpq (by omega)
    · exact absurd hpq (by have := hposH iv hiv S hS; omega)
    · exact absurd hpq (by omega)
    · rfl
  · -- the `assumes` starts the whole record band clean
    intro i _
    rw [basisOf_eq_foldl geDefs (F + 2) cc unlPre rfl (fun _ => false)]
    refine foldl_setAt_notMem _ _ _ (fun q hq => ?_)
    rcases hprecells q hq with ⟨j, hj, rfl⟩ | rfl | ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩ <;>
      dsimp only <;> omega
  · -- ★★★★★★ THE CHAIN
    refine MxStep.weakenPost _ (MxStep.strengthenPre _
      (unl_mxStep F dim Wv pb ps sl ss wv ab pl ph cbv msk hslpos hw0 hkL hposcb hposL hposH
        hposA hab hlohi hdimH hcb hband av hav (Nat.testBit bv 0) iv hiv) ?_) ?_
    · intro p hp
      rcases mem_unlCells.mp hp with ⟨j, hj, rfl⟩ | rfl | ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
      · have := hpreA j hj
        rwa [show ab + 1 * j = ab + j from by omega] at this
      · exact hpreP
      · have := hpreL S hS
        rwa [show pl + 1 * S = pl + S from by omega] at this
      · have := hpreH S hS
        rwa [show ph + 1 * S = ph + S from by omega] at this
    · intro p hp
      rcases hpostcells p hp with ⟨j, hj, rfl⟩ | rfl | ⟨S, hS, rfl⟩ | ⟨S, hS, rfl⟩
      · exact mem_unlCells.mpr (Or.inl ⟨j, hj, by rw [show ab + 1 * j = ab + j from by omega]⟩)
      · exact mem_unlCells.mpr (Or.inr (Or.inl rfl))
      · exact mem_unlCells.mpr (Or.inr (Or.inr (Or.inl
          ⟨S, hS, by rw [show pl + 1 * S = pl + S from by omega]⟩)))
      · exact mem_unlCells.mpr (Or.inr (Or.inr (Or.inr
          ⟨S, hS, by rw [show ph + 1 * S = ph + S from by omega]⟩)))

/-! ## §10 THE GATE -/

#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.geUnlookupReq_is_a_full_triple
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.geUnlookupReq_names_its_unit
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.unl_binders
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.unl_assumes
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.unl_ensures
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.unl_qWidth
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.halfLo_lookup
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.halfHi_lookup
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.halfLo_value
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.halfHi_value
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_write
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_comp
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_id
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_actFold
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_foldl
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppOut_sub_ppWin
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppWin_addr
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppWin_pp
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_ppAct
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.WindowLocal_relAct
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.Frames_relAct
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppAct_off
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.relAct_off
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.meets_ofRW
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ofCallRW_via_meets
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ofCallRW_is_a_meets_ofRW_instance
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_row_at
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_MxLC_zero
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.pp_call_cells
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_MxLC
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ppr_call_cells
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.upp_call_cells
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.mem_bandCells
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.mem_unlCells
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.unl_mxStep
#verify_clean FormalRV.Audit.GidneyEkera2021.SemanticProof.ge2021Unlookup_from_chain

end FormalRV.Audit.GidneyEkera2021.SemanticProof
