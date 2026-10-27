import FormalRV.Audit.Jacinto2026.Semantic.Composition.LookupAddLower

/-!
# One lookup addition of a multiplication window, on Jacinto's layout

A lookup addition of `jcMultiplyAdd` reads the exponent window `[eB, eB + E)` and the source
window `[sB, sB + Du]` and adds into the target `[yB, yB + jL)`; its scratch is the carries, the
unary register and the ladders from `cB` and the looked-up register `[tB, tB + W)`, and its records
follow from `cb` inside the window's band `[rb, rb + nR)` (`JcWin`).  On that layout the three
gadgets' wires meet `LookupAdd.LAGeom` (`jcWin_geom`), and the unlookup's address (the low `E` bits
in one-hot form, the source window on `[sB, sB + Du]`) reads the lookup's entry (`jc_addr`,
`jc_hent`).  So the lowered `jcLookupAdd` is a measuring relabelling that adds the entry at the
address into the target (`jc_window_mix`).
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FormalRV.Audit.Jacinto2026.Driver

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.Audit.Shared.UnaryQROM
open FormalRV.Audit.Shared.MeasAdder (Layout Sep OffRegs)
open FormalRV.Audit.Shared.LookupAdd (LAGeom UnlOff TYOff LAClean laRecs laOut la_mix la_xcov)
open FormalRV.Examples.Lookup.SegCohGeneric (XCov)
open FormalRV.QParamSpec.Hoare (MixAct)

/-! ## The address -/

theorem jcAw_lt {eB E sB Du i : Nat} (hes : eB + E ≤ sB) (hi : i < E + Du) :
    eB ≤ jcAw eB E sB i ∧ jcAw eB E sB i < sB + Du ∧
      (jcAw eB E sB i < eB + E ∨ sB ≤ jcAw eB E sB i) := by
  unfold jcAw
  split <;> omega

/-- the unlookup's address, the low `E` bits one-hot and the source window, is the lookup's -/
theorem jc_addr (eB E sB Du cB : Nat) (hsc : sB + Du + 1 ≤ cB) (F : Nat → Bool) :
    uAddr eB F E + 2 ^ E * splitAddr (sB + ·) Du (sB + Du) (hotLab eB E cB F) =
      splitAddr (jcAw eB E sB) (E + Du) (sB + Du) F := by
  have hlo : addrOf (jcAw eB E sB) F E = uAddr eB F E :=
    addrOf_wire_congr _ E (fun i hi ↦ by unfold jcAw; rw [if_pos hi])
  have hhi : addrOf (fun i ↦ jcAw eB E sB (E + i)) F Du = addrOf (sB + ·) F Du :=
    addrOf_wire_congr _ Du (fun i hi ↦ by unfold jcAw; rw [if_neg (by omega), Nat.add_sub_cancel_left])
  have hhot : addrOf (sB + ·) (hotLab eB E cB F) Du = addrOf (sB + ·) F Du :=
    addrOf_congr (sB + ·) Du (fun i hi ↦ oneLab_off (by beta_reduce; omega))
  have hm : hotLab eB E cB F (sB + Du) = F (sB + Du) := oneLab_off (by omega)
  unfold splitAddr
  rw [addrOf_add, hlo, hhi, hhot, hm, pow_add]
  split <;> ring

/-- ★ the unlookup's entry bit is the looked-up entry's -/
theorem jc_hent (v : Nat → Nat) (W eB E sB Du cB : Nat) (hsc : sB + Du + 1 ≤ cB) :
    ∀ F i, i < W → unlBit eB E cB (sB + ·) (sB + Du) Du v i F =
      (v (splitAddr (jcAw eB E sB) (E + Du) (sB + Du) F)).testBit i := by
  intro F i _
  unfold unlBit unlMask
  rw [← jc_addr eB E sB Du cB hsc F]

/-! ## The layout -/

/-- One lookup addition's wires: exponent window, source window, target, scratch, records. -/
structure JcWin (dim eB E sB Du yB cB tB W jL cb rb nR : Nat) : Prop where
  es : eB + E ≤ sB
  ey : eB + E ≤ yB
  sy : sB + Du + 1 ≤ yB ∨ yB + jL ≤ sB
  sc : sB + Du + 1 ≤ cB
  yc : yB + jL ≤ cB
  ct : cB + (jL - 1) ≤ tB
  ua : cB + 2 ^ E + Du ≤ tB
  la : cB + (E + Du) ≤ tB
  tr : tB + W ≤ rb
  rc : rb ≤ cb
  band : cb + (2 ^ (E + Du + 1) - 2) + (jL - 1) + W + (2 ^ (Du + 1) - 2) + (2 ^ E - 1) ≤ rb + nR
  fit : rb + nR < dim
  hW : 2 ≤ W
  hWj : W < jL

variable {dim eB E sB Du yB cB tB W jL cb rb nR : Nat}

set_option hygiene false in
/-- the facts of a window layout, for `omega` (it names the layout's `E` and `Du`) -/
macro "win_facts" w:term : tactic => `(tactic| (
  have := ($w).es; have := ($w).ey; have := ($w).sy; have := ($w).sc; have := ($w).yc
  have := ($w).ct; have := ($w).ua; have := ($w).la; have := ($w).tr; have := ($w).rc
  have := ($w).band; have := ($w).fit; have := ($w).hW; have := ($w).hWj
  have : 2 ^ (E + Du + 1) = 2 * 2 ^ (E + Du) := by rw [pow_succ]; ring
  have : 1 ≤ 2 ^ (E + Du) := Nat.one_le_two_pow
  have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
  have : 2 ≤ 2 ^ (Du + 1) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (Du + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- `omega` after beta-reducing the wire maps -/
macro "bomega" : tactic => `(tactic| first | omega | (beta_reduce at *; omega))

/-- ★★ **The three gadgets' wires on a window layout** -/
theorem jcWin_geom (Wn : JcWin dim eB E sB Du yB cB tB W jL cb rb nR) :
    LAGeom (dim := dim) W tB yB cB jL (cb + 2 ^ (E + Du + 1) - 2) (jcAw eB E sB) cB (sB + Du)
      (E + Du) cbRec cb (cb + 2 ^ (E + Du + 1) - 2 + jL - 1) eB E cB (sB + ·) (cB + 2 ^ E) (sB + Du)
      Du (levelRec (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du)
      (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W + 2 ^ (Du + 1) - 2) := by
  win_facts Wn
  -- the records, by band
  have hL : ∀ w ∈ splitRecs cbRec (E + Du) cb, cb ≤ w ∧ w < cb + (2 ^ (E + Du + 1) - 2) := by
    intro w hw
    rw [splitRecs_cbRec, FormalRV.Examples.Lookup.SegCohSpecSide.mem_bandOf] at hw
    exact hw
  have hS := levelRec_split (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du 0
  have hSw : ∀ w ∈ sweepRecs Du (levelRec (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du),
      cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W ≤ w ∧
        w < cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W + 2 ^ (Du + 1) - 2 := hS.2
  have hDe : ∀ w ∈ deinitRecs E (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W + 2 ^ (Du + 1) - 2) E,
      cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W + 2 ^ (Du + 1) - 2 ≤ w ∧
        w + 1 < cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W + 2 ^ (Du + 1) - 2 + 2 ^ E :=
    fun w hw ↦ mem_deinitRecs_band hw
  have hSn := hS.1
  rw [splitRecs, List.nodup_append] at hSn
  obtain ⟨hS1, hS2, hS12⟩ := hSn
  have hSa : ∀ w ∈ recsOf (flatRecOf Du (levelRec (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du)) Du
      (2 ^ Du) 0, cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W ≤ w ∧
        w < cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W + 2 ^ (Du + 1) - 2 :=
    fun w hw ↦ hSw w (List.mem_append_left _ hw)
  have hSb : ∀ w ∈ recsOf (flatRecOf Du (levelRec (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du)) Du
      0 (0 + 2 ^ Du - 1), cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W ≤ w ∧
        w < cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W + 2 ^ (Du + 1) - 2 :=
    fun w hw ↦ hSw w (List.mem_append_right _ hw)
  have haw := fun i (hi : i < E + Du) ↦ jcAw_lt (sB := sB) (Du := Du) Wn.es hi
  -- the lookup's two halves
  have hQ : ∀ base c, (∀ w ∈ recsOf cbRec (E + Du) base c, cb ≤ w ∧
      w < cb + (2 ^ (E + Du + 1) - 2)) →
      QGeom (dim := dim) (jcAw eB E sB) cB cbRec (wordTgt W tB) (E + Du) (sB + Du) base c := by
    intro base c hr
    refine ⟨by bomega, fun h ↦ by unfold wordTgt at h; omega, by bomega,
      fun i hi ↦ by have := haw i hi; omega, fun i hi ↦ by have := haw i hi; omega,
      fun i hi ↦ by bomega, fun i j hi hj ↦ by have := haw i hi; omega,
      fun i hi h ↦ by have := haw i hi; unfold wordTgt at h; omega,
      fun i hi h ↦ by unfold wordTgt at h; omega, recsOf_cbRec_nodup _ _ _,
      fun w hw ↦ by have := hr w hw; omega, fun w hw ↦ by have := hr w hw; omega,
      fun w hw h ↦ by have := hr w hw; unfold wordTgt at h; omega,
      fun w hw i hi ↦ by have := hr w hw; have := haw i hi; omega,
      fun w hw i hi ↦ by have := hr w hw; bomega⟩
  -- the unlookup's sweep halves
  have hU : ∀ base c, (recsOf (flatRecOf Du (levelRec (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du))
      Du base c).Nodup →
      (∀ w ∈ recsOf (flatRecOf Du (levelRec (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du)) Du base c,
        cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W ≤ w ∧
          w < cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W + 2 ^ (Du + 1) - 2) →
      QGeom (dim := dim) (sB + ·) (cB + 2 ^ E)
        (flatRecOf Du (levelRec (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du))
        (phaseTgt W (cb + 2 ^ (E + Du + 1) - 2 + jL - 1) cB (2 ^ E)) Du (sB + Du) base c := by
    intro base c hn hr
    refine ⟨by bomega, fun h ↦ by unfold phaseTgt at h; omega, by bomega,
      fun i hi ↦ by bomega, fun i hi ↦ by bomega, fun i hi ↦ by bomega, fun i j hi hj ↦ by bomega,
      fun i hi h ↦ by unfold phaseTgt at h; omega, fun i hi h ↦ by unfold phaseTgt at h; omega, hn,
      fun w hw ↦ by have := hr w hw; omega, fun w hw ↦ by have := hr w hw; omega,
      fun w hw h ↦ by have := hr w hw; unfold phaseTgt at h; omega,
      fun w hw i hi ↦ by have := hr w hw; omega,
      fun w hw i hi ↦ by have := hr w hw; bomega⟩
  -- a record wire of the window, seen by the unlookup
  have hOff : ∀ w, cb ≤ w → w < cb + 2 ^ (E + Du + 1) - 2 + jL - 1 →
      UnlOff (dim := dim) W tB (cb + 2 ^ (E + Du + 1) - 2 + jL - 1) eB E cB (sB + ·) (cB + 2 ^ E)
        (sB + Du) Du (levelRec (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du)
        (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W + 2 ^ (Du + 1) - 2) w := by
    intro w h1 h2
    refine ⟨by bomega, ⟨by bomega, by bomega, fun i hi ↦ by bomega, by bomega⟩,
      ⟨by bomega, fun j hj ↦ by bomega, fun h ↦ by have := hSw w h; omega,
        fun h ↦ by have := hDe w h; bomega⟩, by bomega, fun i hi ↦ ⟨by bomega, by bomega⟩⟩
  refine ⟨by bomega, hQ (2 ^ (E + Du)) cb (fun w hw ↦ ?_), hQ 0 (cb + 2 ^ (E + Du) - 1)
    (fun w hw ↦ ?_), fun w hw hw' ↦ ?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ hOff _ (by bomega) (by bomega),
    fun q hq ↦ ⟨by bomega, by bomega⟩, fun j hj ↦ ⟨by bomega, by bomega⟩,
    fun w hw ↦ by have := hSw w hw; exact ⟨by bomega, by bomega⟩,
    fun w hw ↦ by have := hDe w hw; exact ⟨by bomega, by bomega⟩,
    fun i hi ↦ ⟨by bomega, by bomega⟩, fun i hi ↦ ⟨by bomega, by bomega⟩,
    fun i hi ↦ ⟨by bomega, by bomega⟩, ⟨by bomega, by bomega⟩⟩
  · have := mem_recsOf_cbRec.mp hw; omega
  · have := mem_recsOf_cbRec.mp hw; omega
  · have h1 := mem_recsOf_cbRec.mp hw
    have h2 := mem_recsOf_cbRec.mp hw'
    omega
  · exact ⟨⟨by bomega, by bomega, by bomega⟩, by bomega, by bomega, by bomega, by bomega, by bomega,
      by bomega, by bomega, by bomega, by bomega⟩
  · refine ⟨⟨by bomega, by bomega, by bomega, by bomega, by bomega, by bomega⟩, hU _ _ hS1 hSa,
      hU _ _ hS2 hSb, fun w hw hw' ↦ hS12 w hw w hw' rfl, by bomega, fun i hi ↦ by bomega,
      fun w hw ↦ ?_, fun j hj ↦ by bomega, fun i hi ↦ by bomega, by bomega⟩
    have := hSw w hw
    exact ⟨by bomega, by bomega, by bomega⟩
  · refine ⟨fun i hi ↦ by bomega, fun i hi j hj h ↦ by bomega, by bomega,
      fun i hi ↦ ⟨by bomega, by bomega, fun j hj ↦ by bomega, by bomega⟩,
      fun i hi ↦ ⟨by bomega, fun j hj ↦ by bomega, fun h ↦ by have := hSw _ h; omega,
        fun h ↦ by have := hDe _ h; bomega⟩,
      fun j hj ↦ ⟨by bomega, by bomega, fun i hi ↦ by bomega, by bomega⟩,
      fun j hj ↦ ⟨by bomega, fun i hi ↦ by bomega, fun h ↦ by have := hSw _ h; omega,
        fun h ↦ by have := hDe _ h; bomega⟩⟩
  · intro w hw
    have := hL w hw
    exact ⟨⟨by bomega, by bomega, by bomega⟩, fun k hk ↦ by bomega⟩
  · intro w hw
    have := hL w hw
    exact hOff w (by bomega) (by bomega)

/-- ★★ **One lookup addition of a window, as lowered**, is a measuring relabelling: on clean labels
it adds the entry at the address into the target -/
theorem jc_window_mix (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (tOff : Nat)
    (Wn : JcWin dim eB E sB Du yB cB tB W jL cb rb nR) :
    MixAct (jcLaCom aenv dim W tB E eB cB jL (E + Du) Du sB yB tOff cb)
      (LAClean W tB cB jL (cb + 2 ^ (E + Du + 1) - 2) cB (E + Du) cbRec cb
        (cb + 2 ^ (E + Du + 1) - 2 + jL - 1) E cB (cB + 2 ^ E) Du
        (levelRec (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du)
        (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W + 2 ^ (Du + 1) - 2))
      (laRecs W jL (cb + 2 ^ (E + Du + 1) - 2) (E + Du) cbRec cb (cb + 2 ^ (E + Du + 1) - 2 + jL - 1)
        E Du (levelRec (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du)
        (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W + 2 ^ (Du + 1) - 2))
      (laOut (jcEntry aenv tOff) W yB jL (jcAw eB E sB) (sB + Du) (E + Du)) :=
  (la_mix (jcWin_geom Wn) (jc_hent _ W eB E sB Du cB Wn.sc)).congr
    (fun ρ ↦ jcLa_eval aenv dim W tB E eB cB jL (E + Du) Du sB yB tOff cb ρ)

/-- ★ the window does not see an `X` on a wire between the scratch and its records -/
theorem jcWin_xcov (aenv : FormalRV.Shor.Program.GateLang.ArrEnv) (tOff : Nat)
    (Wn : JcWin dim eB E sB Du yB cB tB W jL cb rb nR) {w : Nat} (h1 : tB + W ≤ w) (h2 : w < cb) :
    XCov dim w (jcLaCom aenv dim W tB E eB cB jL (E + Du) Du sB yB tOff cb) := by
  win_facts Wn
  have hX := la_xcov (v := jcEntry aenv tOff) (jcWin_geom Wn) (w := w) (by omega)
    ⟨fun h ↦ by unfold wordTgt at h; omega, by omega, fun h ↦ by
      rw [splitRecs_cbRec, FormalRV.Examples.Lookup.SegCohSpecSide.mem_bandOf] at h; omega,
      fun i hi ↦ ⟨by have := jcAw_lt (sB := sB) (Du := Du) Wn.es hi; omega, by omega⟩⟩
    ⟨⟨by omega, by omega, by omega⟩, fun k hk ↦ by omega⟩
    ⟨by omega, ⟨by omega, by omega, fun i hi ↦ by beta_reduce; omega, by omega⟩,
      ⟨by omega, fun j hj ↦ by omega, fun h ↦ by
        have := (levelRec_split (cb + 2 ^ (E + Du + 1) - 2 + jL - 1 + W) Du 0).2 w h; omega,
        fun h ↦ by have := mem_deinitRecs_band h; omega⟩, by omega,
      fun i hi ↦ ⟨by omega, by omega⟩⟩
  intro ρ
  rw [jcLa_eval, jcLa_eval]
  exact hX ρ

#verify_clean jc_window_mix
#verify_clean jcWin_xcov
#verify_clean jc_addr
#verify_clean jc_hent
#verify_clean jcWin_geom

end FormalRV.Audit.Jacinto2026.Driver
