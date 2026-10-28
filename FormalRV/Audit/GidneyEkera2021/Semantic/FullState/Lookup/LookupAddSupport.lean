import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.QromRow

/-!
# What the three rows of `gLaRunwayAt` need

This module supplies the pieces the lookup-add composition consumes: the `gRunwayAdd` row as a pair
action (`rwa_rowAction`), the unlookup's `requires` from its geometry and packed table law (`unl_req`),
and frames for the maps that run while the lookup's records wait to be forgotten
(`bandFrame_setRegN_on`, `bandFrame_setRegN_dep`, `bandFrame_setRegSN0`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `gLaRunwayAt`: what its three rows need

The runway add's row as a pair action, the unlookup's `requires` from its geometry and table law,
and frames for the maps that run while the lookup's records wait to be forgotten. -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.QParamSpec.DefCongr (holds_defEnv_congr)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geDefs tripOff)
open FormalRV.Audit.GidneyEkera2021.HoarePhaseTablePacking (phaseWordN)
open GEWordContract
open Matrix

section LASupport

/-- the `gRunwayAdd` row's action, read from the row alone -/
theorem rwa_rowAction (F dim bits gSep L rb ob : Nat) (c : Ctx)
    (hc : Binds c (rwaBinds dim bits gSep L rb ob)) (G : RwaGeom dim bits gSep L rb ob)
    (C : BaseCom dim) (hrow : Block newRWA newDefs (F + 10) c dim C) :
    PairAction C (fun z ↦ rwClearN ((bits + gSep - 1) / gSep) L ob z)
      (fun z ↦ word dim (rwSumNO ((bits + gSep - 1) / gSep) L rb ob
        (rwClearN ((bits + gSep - 1) / gSep) L ob z))) :=
  pairAction_of_blockR newRWA newDefs (F + 10) dim c C rwP _
    (fun z ↦ rwClearN ((bits + gSep - 1) / gSep) L ob z) _ rwa_binders rwa_assumes rwa_ensures
    (hc.get "dim" dim)
    (fun g _ z ↦ rwP_value (F + 5) _ (rwLk_of _ (hc.word (by simp) g z)) (wordVar c g z) G.hg)
    (fun g _ ↦ fullKet_out1 newDefs (F + 10) dim c rwQ _ (hc.get "dim" dim) g (fun z ↦
      rwQ_value F _ (rwLk_of _ (hc.word (by simp) g z)) (wordVar c g z) G.hg))
    (fun g _ ↦ fullKet_wires newDefs (F + 10) dim _ rwQ (hc.get "dim" dim))
    (fun g ↦ rwa_req (F + 7) _ (hc.amp g) G) hrow

/-- the unlookup's requires, from its geometry and its packed table law -/
theorem unl_req (F : Nat) (c : Ctx) {dim W pb ps sl ss w ab pl ph tv cb : Nat}
    {T tb : Nat → Nat} (hc : Binds c (unlBinds dim W pb ps sl ss w ab pl ph tv cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ))
    (harr : ∀ j, c.lookupArr "Tbar" j = ((tb j : Nat) : ℂ))
    (G : UNLGeom dim W pb ps sl ss w (w / 2) (w - w / 2) ab pl ph cb)
    (hT : UNLTable W (w / 2) (w - w / 2) tv T tb) :
    SProp'.holds newDefs (F + 4) c newUNL.requires := by
  have ⟨hW, hk, hkL, hkH, hsl, hps, hinj, hlo, hhi, hadr, hdim, hal, hlh, hhd, hhc, hcb, hcbd⟩ := G
  have v := fun (c' : Ctx) (s : String) (x : Nat) (hs : c'.lookupVar s = (x : ℂ)) (fu : Nat) ↦
    valN_var newDefs fu c' s x hs
  have hW' : toN (SExpr.evalF newDefs (F + 4) c (.var "W")) = W :=
    valN_toN (v _ _ _ (hc.get "W" W) _)
  have pw : ∀ (c' : Ctx) (m : String) (i : Nat),
      Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      c'.lookupVar m = (i : ℂ) →
      SExpr.evalF newDefs (F + 4) c' (.app "posWire" [.var "posBase", .var "posStride",
        .var "segLen", .var "segStride", .var m]) = (posWireN pb ps sl ss i : ℂ) := by
    intro c' m i hc' hm
    exact posWire_valueN (F + 3) c' _ _ _ _ _ pb ps sl ss i hsl
      (v _ _ _ (hc'.get "posBase" pb) _) (v _ _ _ (hc'.get "posStride" ps) _)
      (v _ _ _ (hc'.get "segLen" sl) _) (v _ _ _ (hc'.get "segStride" ss) _) (v _ _ _ hm _)
  have hb : ∀ (c' : Ctx) (s : String), Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      s ∉ ["dim", "W", "posBase", "posStride", "segLen", "segStride", "w", "addrBase", "ppLow",
        "ppHigh", "tOff", "cb"] → ∀ x : ℂ, Binds (c'.withVar s x)
          (unlBinds dim W pb ps sl ss w ab pl ph tv cb) := by
    intro c' s hc' hs x
    exact hc'.bind s (fun p hp he ↦ hs (by rw [← he]; exact List.mem_map_of_mem hp)) x
  have pL : ∀ (c' : Ctx), Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      SExpr.evalF newDefs (F + 4) c' ((SExpr.lit 2).pow (.app "halfLo" [.var "w"])) =
        ((2 ^ (w / 2) : Nat) : ℂ) := fun c' hc' ↦
    valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (halfLo_new (F + 3) c' (hc'.get "w" w))
  have pH : ∀ (c' : Ctx), Binds c' (unlBinds dim W pb ps sl ss w ab pl ph tv cb) →
      SExpr.evalF newDefs (F + 4) c' ((SExpr.lit 2).pow (.app "halfHi" [.var "w"])) =
        ((2 ^ (w - w / 2) : Nat) : ℂ) := fun c' hc' ↦
    valN_pow _ _ _ _ _ 2 _ (evalF_lit_any _ _ _ _) (halfHi_new (F + 3) c' (hc'.get "w" w))
  refine ⟨holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "W" W) _) hW,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "w" w) _) (by omega),
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "segLen" sl) _) hsl,
    holds_lt _ _ _ _ _ _ _ (evalF_lit_any _ _ _ _) (v _ _ _ (hc.get "posStride" ps) _) hps,
    ?_, ?_, ?_, ?_, ?_,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "addrBase" ab) _)
      (v _ _ _ (hc.get "w" w) _)) (v _ _ _ (hc.get "ppLow" pl) _) hal,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppLow" pl) _) (pL c hc))
      (v _ _ _ (hc.get "ppHigh" ph) _) hlh,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppHigh" ph) _) (pH c hc))
      (v _ _ _ (hc.get "dim" dim) _) hhd,
    holds_le _ _ _ _ _ _ _ (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hc.get "ppHigh" ph) _) (pH c hc))
      (v _ _ _ (hc.get "cb" cb) _) hhc, ?_,
    holds_le _ _ _ _ _ _ _ (unlHI_value (F + 3) c hc) (v _ _ _ (hc.get "dim" dim) _) hcbd, ?_⟩
  · intro i hi j hj hij
    rw [hW'] at hi
    have hcm := hb _ "u" hc (by decide) (i : ℂ)
    rw [valN_toN (v _ _ _ (hcm.get "W" W) _)] at hj
    have hcn := hb _ "v" hcm (by decide) (j : ℂ)
    have hm : ((c.withVar "u" (i : ℂ)).withVar "v" (j : ℂ)).lookupVar "u" = (i : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    have hn : ((c.withVar "u" (i : ℂ)).withVar "v" (j : ℂ)).lookupVar "v" = (j : ℂ) := lookupVar_withVar_shadows _ _ _
    exact holds_ne _ _ _ _ _ _ _ (pw _ "u" i hcn hm) (pw _ "v" j hcn hn)
      (hinj i j hi hj (ne_of_holds _ _ _ _ _ _ _ (v _ _ _ hm _) (v _ _ _ hn _) hij))
  · intro m hm S hS
    rw [hW'] at hm
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    rw [valN_toN (pL _ hcm)] at hS
    have hcS := hb _ "S" hcm (by decide) (S : ℂ)
    have hmv : ((c.withVar "u" (m : ℂ)).withVar "S" (S : ℂ)).lookupVar "u" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    exact holds_ne _ _ _ _ _ _ _ (pw _ "u" m hcS hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcS.get "ppLow" pl) _) (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))
      (hlo m hm S hS)
  · intro m hm S hS
    rw [hW'] at hm
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    rw [valN_toN (pH _ hcm)] at hS
    have hcS := hb _ "S" hcm (by decide) (S : ℂ)
    have hmv : ((c.withVar "u" (m : ℂ)).withVar "S" (S : ℂ)).lookupVar "u" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    exact holds_ne _ _ _ _ _ _ _ (pw _ "u" m hcS hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcS.get "ppHigh" ph) _) (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))
      (hhi m hm S hS)
  · intro m hm j hj
    rw [hW'] at hm
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    rw [valN_toN (v _ _ _ (hcm.get "w" w) _)] at hj
    have hcj := hb _ "j" hcm (by decide) (j : ℂ)
    have hmv : ((c.withVar "u" (m : ℂ)).withVar "j" (j : ℂ)).lookupVar "u" = (m : ℂ) :=
      lk_ne _ (by decide) (lookupVar_withVar_shadows _ _ _)
    exact holds_ne _ _ _ _ _ _ _ (pw _ "u" m hcj hmv)
      (evalF_add_nat _ _ _ _ _ _ _ (v _ _ _ (hcj.get "addrBase" ab) _) (v _ _ _ (lookupVar_withVar_shadows _ _ _) _))
      (hadr m hm j hj)
  · intro m hm
    rw [hW'] at hm
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    exact holds_lt _ _ _ _ _ _ _ (pw _ "u" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "dim" dim) _) (hdim m hm)
  · intro m hm
    rw [hW'] at hm
    have hcm := hb _ "u" hc (by decide) (m : ℂ)
    exact holds_lt _ _ _ _ _ _ _ (pw _ "u" m hcm (lookupVar_withVar_shadows _ _ _))
      (v _ _ _ (hcm.get "cb" cb) _) (hcb m hm)
  · exact tbar_encode F c (hc.get "W" W) (readsAt_var (hc.get "w" w) (by decide) (by decide))
      (readsAt_var (hc.get "tOff" tv) (by decide) (by decide)) harrT harr hT

theorem maskN_congr {m ta ts : Nat} {b b' : Nat → Nat} (h : ∀ k, k < m → b k = b' k) :
    maskN m ta ts b = maskN m ta ts b' := by
  unfold maskN
  congr 1
  exact List.map_congr_left (fun k hk ↦ by rw [h k (List.mem_range.mp hk)])

theorem posGetN_congr {pb ps sl ss x y n : Nat}
    (h : ∀ i, i < n → x.testBit (posWireN pb ps sl ss i) = y.testBit (posWireN pb ps sl ss i)) :
    posGetN pb ps sl ss x n = posGetN pb ps sl ss y n := by
  unfold posGetN
  exact maskN_congr (fun k hk ↦ by unfold bitN; rw [h k hk])

/-- a register written after a framed map, with a value read outside the band -/
theorem bandFrame_setRegN_on {f : Nat → Nat} {lo hi : Nat} (hf : BandFrame f lo hi)
    (b n : Nat) (v : Nat → Nat) (hb : b + n ≤ lo ∨ hi ≤ b)
    (hv : ∀ x y, (∀ q, (q < lo ∨ hi ≤ q) → x.testBit q = y.testBit q) → v x = v y) :
    BandFrame (fun x ↦ setRegN (f x) b n (v x)) lo hi := by
  refine ⟨fun x w h1 h2 ↦ ?_, fun x y hxy q hq ↦ ?_⟩
  · show (setRegN (f x) b n (v x)).testBit w = x.testBit w
    rw [testBit_setRegN_out (by omega), hf.1 x w h1 h2]
  · show (setRegN (f x) b n (v x)).testBit q = (setRegN (f y) b n (v y)).testBit q
    rw [testBit_setRegN, testBit_setRegN, hv x y hxy]
    split_ifs
    · rfl
    · exact hf.2 x y hxy q hq

theorem bandFrame_setRegN_dep (b n lo hi : Nat) (v : Nat → Nat) (hb : b + n ≤ lo ∨ hi ≤ b)
    (hv : ∀ x y, (∀ q, (q < lo ∨ hi ≤ q) → x.testBit q = y.testBit q) → v x = v y) :
    BandFrame (fun x ↦ setRegN x b n (v x)) lo hi :=
  bandFrame_setRegN_on (f := id) ⟨fun _ _ _ _ ↦ rfl, fun _ _ hxy q hq ↦ hxy q hq⟩ b n v hb hv

theorem bandFrame_setRegSN0 (b s n lo hi : Nat) (hs : 0 < s)
    (h : ∀ i, i < n → b + s * i < lo ∨ hi ≤ b + s * i) :
    BandFrame (fun x ↦ setRegSN x b s n 0) lo hi := by
  refine ⟨fun x w h1 h2 ↦ setRegSN_off hs (fun i hi he ↦ by have := h i hi; omega),
    fun x y hxy q hq ↦ ?_⟩
  show (setRegSN x b s n 0).testBit q = (setRegSN y b s n 0).testBit q
  by_cases hq' : ∃ i, i < n ∧ q = b + s * i
  · obtain ⟨i, hi, rfl⟩ := hq'
    rw [setRegSN_at hs hi, setRegSN_at hs hi]
  · push_neg at hq'
    rw [setRegSN_off hs hq', setRegSN_off hs hq', hxy q hq]

theorem gapRest_split2 {dim a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ dim) :
    (restWires dim (gapWires dim a c)).Perm
      (restWires dim (gapWires dim b c) ++ restWires dim (gapWires dim a b)) := by
  have hb : b ≤ dim := by omega
  have n2 := List.nodup_append.mpr ⟨gapRest_nodup dim b c, gapRest_nodup dim a b,
    fun x hx y hy hxy ↦ by
      rw [mem_gapRest hc] at hx
      rw [mem_gapRest hb] at hy
      omega⟩
  rw [List.perm_ext_iff_of_nodup (gapRest_nodup dim a c) n2]
  intro x
  rw [List.mem_append, mem_gapRest hc, mem_gapRest hc, mem_gapRest hb]
  omega

#verify_clean rwa_rowAction
#verify_clean unl_req
#verify_clean bandFrame_setRegSN0

end LASupport

end GEFullStatePilot
