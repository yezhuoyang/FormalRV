import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneLabels
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Body.OnePrimeRestPair

/-!
# The lanes' master label at a prime's rest

After a trip's first loop, lane `k` runs the five later calls of `gOnePrime` for prime
`i = k*Lp + t` on its own registers (`gRestL`). They are Gidney2025's calls at the lane rest
valuation `vr k t`: the program's valuation with lane `k`'s dlog, residue, helper, address and
product bases, the prime index `i`, the rest records at the slot `sl k t` and the third loop's
records at `rb3 + i*rs` (`recTop` the end of that band).

Through a whole prime loop the master label is `mlab` over one spectator word `spE z e`: the
accumulator holds `e` on rail 1 of its first `f + 1` cells, and the lanes' dlog area, the buffer
and the lanes' rest blocks, and both record bands are clean. At lane `k`'s rest the one-prime
label at `vr k t` read over the master label's own bits is the master label again, with the
accumulator word it names (`oneLab_mlab`): the rest's input label is the master label
(`rIn_mlab`), and its output label is the master label with the accumulator moved
(`rOut_mlab`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.HoareLoop1Coherent
open FormalRV.Audit.Gidney2025.OnePrimeFramed
open FormalRV.QParamSpec.BasisRail
open HoareDlogTables (Tables)
open HoareLoop1LookupContract (recordStride)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)

/-- the lanes' rest layout: lane `k`'s residue and helper bases, the trip count, lane `k`'s rest
record slot at trip `t`, and the base of the third loop's records -/
structure RestLay where
  re : Nat → Nat
  hb : Nat → Nat
  Lp : Nat
  sl : Nat → Nat → Nat
  rb3 : Nat

namespace LaneSys

variable (L : LaneSys) (R : RestLay)

/-- the rest of prime `k*Lp + t` on lane `k` -/
def vr (k t : Nat) : String → Nat :=
  Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update (Symbolic.Env.update
    (Symbolic.Env.update (Symbolic.Env.update L.v "dlogBase" (L.dl k)) "resBase" (R.re k)) "helpBase" (R.hb k))
    "addrBase" (L.ad k)) "ppBase" (L.pp k)) "i" (k * R.Lp + t)) "cb" (R.sl k t))
    "recBase" R.rb3) "recTop" (R.rb3 + (k * R.Lp + t + 1) * rs L.v)

theorem vr_ne (k t : Nat) (s : String)
    (h : s ∉ ["dlogBase", "resBase", "helpBase", "addrBase", "ppBase", "i", "cb", "recBase",
      "recTop"]) : L.vr R k t s = L.v s := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only [vr, Symbolic.Env.update, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
    ite_eq_right h7, ite_eq_right h8, ite_eq_right h9]

@[simp] theorem vr_dlog (k t : Nat) : L.vr R k t "dlogBase" = L.dl k := by simp [vr, Symbolic.Env.update]
@[simp] theorem vr_res (k t : Nat) : L.vr R k t "resBase" = R.re k := by simp [vr, Symbolic.Env.update]
@[simp] theorem vr_help (k t : Nat) : L.vr R k t "helpBase" = R.hb k := by simp [vr, Symbolic.Env.update]
@[simp] theorem vr_addr (k t : Nat) : L.vr R k t "addrBase" = L.ad k := by simp [vr, Symbolic.Env.update]
@[simp] theorem vr_pp (k t : Nat) : L.vr R k t "ppBase" = L.pp k := by simp [vr, Symbolic.Env.update]
@[simp] theorem vr_i (k t : Nat) : L.vr R k t "i" = k * R.Lp + t := by simp [vr, Symbolic.Env.update]
@[simp] theorem vr_cb (k t : Nat) : L.vr R k t "cb" = R.sl k t := by simp [vr, Symbolic.Env.update]
@[simp] theorem vr_recBase (k t : Nat) : L.vr R k t "recBase" = R.rb3 := by simp [vr, Symbolic.Env.update]
@[simp] theorem vr_recTop (k t : Nat) :
    L.vr R k t "recTop" = R.rb3 + (k * R.Lp + t + 1) * rs L.v := by simp [vr, Symbolic.Env.update]

theorem rs_vr (k t : Nat) : rs (L.vr R k t) = rs L.v := by
  unfold rs; simp (disch := decide) only [vr_ne]

theorem pW_vr (k t : Nat) : pW (L.vr R k t) = pW L.v := by
  unfold pW l2W Gidney2025.HoareLoop3Coherent.spanN Gidney2025.HoareUnloop3RecordSource.fourthWidth u3W recordStride
  simp (disch := decide) only [vr_ne]

theorem rb_vr (k t : Nat) : rb (L.vr R k t) = R.rb3 + (k * R.Lp + t) * rs L.v := by
  unfold rb; rw [rs_vr, vr_recBase, vr_i]

/-- the prime loop's spectator word: the accumulator holds `e` on rail 1 of its first `f + 1`
cells; the lanes' dlog area, the buffer and the lanes' rest blocks, and both record bands are
clean; `z` elsewhere -/
def spE (z e : Nat) (q : Nat) : Bool :=
  if L.v "accBase" ≤ q ∧ q < L.v "accBase" + 3 * (L.v "f" + 2) then
    (if (q - L.v "accBase") % 3 = 1 ∧ (q - L.v "accBase") / 3 < L.v "f" + 1 then
      e.testBit ((q - L.v "accBase") / 3) else false)
  else if (L.v "dlogBase" ≤ q ∧ q < L.v "accBase") ∨
      (L.v "accBase" + 3 * (L.v "f" + 2) ≤ q ∧ q < L.v "top") ∨
      (L.v "cb" ≤ q ∧ q < L.v "cb" + L.v "P" * pW L.v) ∨
      (L.v "recBase" ≤ q ∧ q < L.v "recTop") then false
  else z.testBit q

end LaneSys

/-- the facts a trip's rests read: the one-prime facts at every lane's rest valuation, and where
the lanes' wires lie -/
structure RestGeo (L : LaneSys) (R : RestLay) (t : Nat) : Prop where
  num : ∀ k < L.K, OPNum (L.vr R k t)
  dl_in : ∀ k < L.K, L.v "dlogBase" ≤ L.dl k ∧ L.dl k + 3 * (L.v "D" + 2) ≤ L.v "accBase"
  re_in : ∀ k < L.K, L.v "accBase" + 3 * (L.v "f" + 2) ≤ R.re k
  sl_in : ∀ k < L.K, L.v "recBase" ≤ R.sl k t
  rb3_in : L.v "recBase" ≤ R.rb3 ∧ R.rb3 + L.v "P" * rs L.v ≤ L.v "recTop"
  sl_lt : ∀ k' k, k' < k → k < L.K → R.sl k' t + pW L.v ≤ R.sl k t
  Lp_pos : 0 < R.Lp
  own_at : ∀ q k', L.own q = some k' →
    (L.dl k' ≤ q ∧ q < L.dl k' + 3 * L.v "D") ∨
      (L.v "accBase" + 3 * (L.v "f" + 2) ≤ q ∧ q < L.v "top") ∨
      (L.v "cb" ≤ q ∧ q < L.v "cb" + L.v "P" * pW L.v)
  pad_none : ∀ k < L.K, ∀ q, L.dl k + 3 * L.v "D" ≤ q → q < L.dl k + 3 * (L.v "D" + 2) →
    L.own q = none
  acc_none : ∀ q, L.v "accBase" ≤ q → q < L.v "accBase" + 3 * (L.v "f" + 2) → L.own q = none
  exp_acc : L.v "expBase" + L.v "m" ≤ L.v "accBase"
  acc_top : L.v "accBase" + 3 * (L.v "f" + 2) ≤ L.v "top"
  top_cb : L.v "top" ≤ L.v "cb"
  cb_rec : L.v "cb" + L.v "P" * pW L.v ≤ L.v "recBase"
  recTop_dim : L.v "recTop" ≤ L.v "dim"

section Reads

variable (L : LaneSys) (LG : LaneGeo L) (tanf : Nat → Nat)

/-- the master label on the exponent register -/
theorem mlab_exp (sp : Nat → Bool) (x0 : Nat → Nat) (y : Nat) (jv : Nat → Nat) (q : Nat)
    (h : L.Exp q) : L.mlab tanf sp x0 y jv none q = y.testBit (q - L.v "expBase") := by
  unfold LaneSys.Exp at h
  unfold LaneSys.mlab; rw [ite_eq_left h]

/-- the master label on wires of no lane, off the exponent register -/
theorem mlab_none (sp : Nat → Bool) (x0 : Nat → Nat) (y : Nat) (jv : Nat → Nat) (q : Nat)
    (he : ¬ L.Exp q) (ho : L.own q = none) : L.mlab tanf sp x0 y jv none q = sp q := by
  unfold LaneSys.Exp at he
  unfold LaneSys.mlab; rw [ite_eq_right he, ho]

include LG in
/-- the master label on lane `k`'s dlog wires -/
theorem mlab_dlog (sp : Nat → Bool) (x0 : Nat → Nat) (y : Nat) (jv : Nat → Nat) (k q : Nat)
    (hk : k < L.K) (h : L.dl k ≤ q ∧ q < L.dl k + 3 * L.v "D") :
    L.mlab tanf sp x0 y jv none q =
      (if (q - L.dl k) % 3 = 1 then (dl (L.vk k) tanf (jv k) (x0 k) y).testBit ((q - L.dl k) / 3)
       else false) := by
  have hr : L.Reg k q := Or.inl h
  have he := LG.exp_off k q hk hr
  have ho : L.own q = some k := (LG.own_some q k).mpr ⟨hk, hr⟩
  unfold LaneSys.Exp at he
  unfold LaneSys.mlab LaneSys.laneLab lab
  rw [ite_eq_right he, ho]
  simp only [L.vk_exp, L.vk_m, L.vk_dlog, L.vk_D]
  rw [ite_eq_right he, ite_eq_left h]

include LG in
/-- the master label on a lane's wires off its dlog rails: clean -/
theorem mlab_lane_clean (sp : Nat → Bool) (x0 : Nat → Nat) (y : Nat) (jv : Nat → Nat) (k q : Nat)
    (ho : L.own q = some k) (hd : ¬ (L.dl k ≤ q ∧ q < L.dl k + 3 * L.v "D")) :
    L.mlab tanf sp x0 y jv none q = false := by
  obtain ⟨hk, hr⟩ := (LG.own_some q k).mp ho
  have he := LG.exp_off k q hk hr
  unfold LaneSys.Exp at he
  unfold LaneSys.mlab LaneSys.laneLab lab
  rw [ite_eq_right he, ho]
  simp only [L.vk_exp, L.vk_m, L.vk_dlog, L.vk_D, L.vk_addr, L.vk_pp, L.vk_cb, L.vk_w1,
    L.vk_W1, L.stride_vk]
  rw [ite_eq_right he, ite_eq_right hd]
  unfold LaneSys.Reg at hr
  rcases hr with h | h | h | h
  · exact absurd h hd
  · rw [ite_eq_left h]
  · by_cases h' : L.ad k ≤ q ∧ q < L.ad k + L.v "w1"
    · rw [ite_eq_left h']
    · rw [ite_eq_right h', ite_eq_left h]
  · by_cases h' : L.ad k ≤ q ∧ q < L.ad k + L.v "w1"
    · rw [ite_eq_left h']
    · by_cases h'' : L.pp k ≤ q ∧ q < L.pp k + 2 ^ L.v "w1"
      · rw [ite_eq_right h', ite_eq_left h'']
      · rw [ite_eq_right h', ite_eq_right h'', ite_eq_left h]

end Reads

section Glue

variable (L : LaneSys) (LG : LaneGeo L) (R : RestLay) (t : Nat) (RG : RestGeo L R t)
  (tanf : Nat → Nat)

include LG in
/-- off the accumulator band, the master label does not read the accumulator word -/
theorem mlab_acc_off (z e e' : Nat) (x0 : Nat → Nat) (y : Nat) (jv : Nat → Nat) (q : Nat)
    (h1 : ¬ (L.v "accBase" ≤ q ∧ q < L.v "accBase" + 3 * (L.v "f" + 2))) :
    L.mlab tanf (L.spE z e) x0 y jv none q = L.mlab tanf (L.spE z e') x0 y jv none q := by
  unfold LaneSys.mlab
  split_ifs with hx
  · rfl
  · cases ho : L.own q with
    | none => unfold LaneSys.spE; rw [ite_eq_right h1, ite_eq_right h1]
    | some k' =>
      simp only [LaneSys.laneLab]
      exact lab_on L tanf k' _ _ (x0 k') y (jv k') q (Or.inl ((LG.own_some q k').mp ho).2)

include LG RG in
/-- the master label is clean on a wire past `top` that no lane owns and that lies in a record
band -/
theorem mlab_rec_clean (z e : Nat) (x0 : Nat → Nat) (y : Nat) (jv : Nat → Nat) (q : Nat)
    (h : L.v "recBase" ≤ q ∧ q < L.v "recTop") :
    L.mlab tanf (L.spE z e) x0 y jv none q = false := by
  have := RG.top_cb; have := RG.cb_rec
  have := RG.exp_acc; have := RG.acc_top
  have ho : L.own q = none := by
    cases hq : L.own q with
    | none => rfl
    | some k' =>
      exfalso
      obtain ⟨hk', -⟩ := (LG.own_some q k').mp hq
      have := RG.dl_in k' hk'
      rcases RG.own_at q k' hq with h' | h' | h' <;> omega
  have he : ¬ L.Exp q := by
    unfold LaneSys.Exp; omega
  rw [mlab_none L tanf _ x0 y jv q he ho]
  unfold LaneSys.spE
  rw [ite_eq_right (by omega), ite_eq_left (Or.inr (Or.inr (Or.inr h)))]

include LG RG in
/-- at lane `k`'s rest, the one-prime label at `vr k t` read over the master label's own bits,
holding lane `k`'s dlog word and an accumulator word `e'`, is the master label with the
accumulator word `e'` -/
theorem oneLab_mlab (k : Nat) (hk : k < L.K) (z y e e' d : Nat) (x0 : Nat → Nat) (jv : Nat → Nat)
    (hd : dl (L.vk k) tanf (jv k) (x0 k) y = d) (hdD : d < 2 ^ L.v "D") (q : Nat)
    (hq : q < L.v "dim") :
    oneLab (L.vr R k t) []
        (bitWord (L.mlab tanf (L.spE z e) x0 y jv none) (L.v "dim")) y d e' 0 0 q =
      L.mlab tanf (L.spE z e') x0 y jv none q := by
  have N := RG.num k hk
  have g := N.geo
  have g1 := g.exp_dlog; have g2 := g.dlog_acc; have g3 := g.acc_res; have g4 := g.res_help
  have g5 := g.help_addr; have g6 := g.addr_top; have g7 := g.top_dim; have g8 := g.recs_fit
  have g9 := g.i_lt
  simp only [L.vr_dlog, L.vr_res, L.vr_help, L.vr_addr, L.vr_i, L.vr_cb, L.vr_recBase,
    L.pW_vr] at g1 g2 g3 g4 g5 g6 g7 g8 g9
  simp (disch := decide) only [L.vr_ne] at g1 g2 g3 g4 g5 g6 g7 g8 g9
  have hdl := RG.dl_in k hk; have hre := RG.re_in k hk; have hsl := RG.sl_in k hk
  have hrb := RG.rb3_in; have := RG.top_cb; have := RG.cb_rec; have := RG.recTop_dim
  have := RG.exp_acc; have := RG.acc_top
  have hrs : (k * R.Lp + t + 1) * rs L.v ≤ L.v "P" * rs L.v := Nat.mul_le_mul_right _ g9
  -- a wire of the lanes' rest area: clean
  have harea (h : L.v "accBase" + 3 * (L.v "f" + 2) ≤ q ∧ q < L.v "top") :
      L.mlab tanf (L.spE z e') x0 y jv none q = false := by
    have he : ¬ L.Exp q := by unfold LaneSys.Exp; omega
    cases ho : L.own q with
    | none =>
      rw [mlab_none L tanf _ x0 y jv q he ho]
      unfold LaneSys.spE
      rw [ite_eq_right (show ¬ (L.v "accBase" ≤ q ∧ q < L.v "accBase" + 3 * (L.v "f" + 2)) by omega),
        ite_eq_left (Or.inr (Or.inl h))]
    | some k' =>
      obtain ⟨hk', -⟩ := (LG.own_some q k').mp ho
      have := RG.dl_in k' hk'
      exact mlab_lane_clean L LG tanf _ x0 y jv k' q ho (by omega)
  unfold oneLab
  rw [ite_eq_right List.not_mem_nil]
  simp only [L.vr_dlog, L.vr_res, L.vr_help, L.vr_i, L.vr_cb, L.vr_recTop, L.pW_vr, L.rb_vr]
  simp (disch := decide) only [L.vr_ne]
  by_cases h1 : L.v "expBase" ≤ q ∧ q < L.v "expBase" + L.v "m"
  · -- the exponent
    rw [ite_eq_left h1]; exact (mlab_exp L tanf _ x0 y jv q h1).symm
  rw [ite_eq_right h1]
  by_cases h2 : L.dl k ≤ q ∧ q < L.dl k + 3 * (L.v "D" + 2)
  · -- lane `k`'s dlog band
    rw [ite_eq_left h2]
    by_cases hq3 : q < L.dl k + 3 * L.v "D"
    · rw [mlab_dlog L LG tanf _ x0 y jv k q hk ⟨h2.1, hq3⟩, hd]
    · have ho := RG.pad_none k hk q (by omega) h2.2
      have he : ¬ L.Exp q := by unfold LaneSys.Exp; omega
      rw [mlab_none L tanf _ x0 y jv q he ho]
      unfold LaneSys.spE
      rw [ite_eq_right (show ¬ (L.v "accBase" ≤ q ∧ q < L.v "accBase" + 3 * (L.v "f" + 2)) by omega),
        ite_eq_left (Or.inl ⟨by omega, by omega⟩)]
      split_ifs
      · exact Nat.testBit_lt_two_pow
          (lt_of_lt_of_le hdD (Nat.pow_le_pow_right (by norm_num) (by omega)))
      · rfl
  rw [ite_eq_right h2]
  by_cases h3 : L.v "accBase" ≤ q ∧ q < L.v "accBase" + 3 * (L.v "f" + 2)
  · -- the accumulator
    rw [ite_eq_left h3]
    have ho := RG.acc_none q h3.1 h3.2
    have he : ¬ L.Exp q := by unfold LaneSys.Exp; omega
    rw [mlab_none L tanf _ x0 y jv q he ho]
    unfold LaneSys.spE; rw [ite_eq_left h3]
  rw [ite_eq_right h3]
  by_cases h4 : R.re k ≤ q ∧ q < R.hb k
  · -- lane `k`'s residue band
    rw [ite_eq_left h4, harea ⟨by omega, by omega⟩]; split_ifs <;> simp
  rw [ite_eq_right h4]
  by_cases h5 : R.hb k ≤ q ∧ q < L.v "top"
  · rw [ite_eq_left h5]; exact (harea ⟨by omega, by omega⟩).symm
  rw [ite_eq_right h5]
  by_cases h6 : R.sl k t ≤ q ∧ q < R.sl k t + (L.v "P" - (k * R.Lp + t)) * pW L.v
  · rw [ite_eq_left h6]
    exact (mlab_rec_clean L LG R t RG tanf z e' x0 y jv q ⟨by omega, by omega⟩).symm
  rw [ite_eq_right h6]
  by_cases h7 : R.rb3 + (k * R.Lp + t) * rs L.v ≤ q ∧ q < R.rb3 + (k * R.Lp + t + 1) * rs L.v
  · rw [ite_eq_left h7]
    exact (mlab_rec_clean L LG R t RG tanf z e' x0 y jv q ⟨by omega, by omega⟩).symm
  rw [ite_eq_right h7]
  -- elsewhere: the label's own bit
  rw [testBit_bitWord _ _ _ hq]
  exact mlab_acc_off L LG tanf z e e' x0 y jv q h3

include LG RG in
/-- the master label's words at a rest: its exponent word and its accumulator word -/
theorem words_mlab (k : Nat) (hk : k < L.K) (z y e : Nat) (x0 : Nat → Nat) (jv : Nat → Nat)
    (hy : y < 2 ^ L.v "m") (he : e < 2 ^ (L.v "f" + 1)) :
    wordsP (L.vr R k t) (L.mlab tanf (L.spE z e) x0 y jv none) = (y, e) := by
  have := RG.exp_acc; have := RG.acc_top
  unfold wordsP
  simp (disch := decide) only [L.vr_ne]
  have hY : ∀ c < L.v "m", L.mlab tanf (L.spE z e) x0 y jv none (L.v "expBase" + c) =
      y.testBit c := fun c hc ↦ by
    rw [mlab_exp L tanf _ x0 y jv _ (show L.v "expBase" ≤ L.v "expBase" + c ∧
      L.v "expBase" + c < L.v "expBase" + L.v "m" by omega)]
    congr 1; omega
  have hE : ∀ c < L.v "f" + 1,
      L.mlab tanf (L.spE z e) x0 y jv none (L.v "accBase" + 1 + 3 * c) = e.testBit c :=
    fun c hc ↦ by
    have h3 : L.v "accBase" ≤ L.v "accBase" + 1 + 3 * c ∧
        L.v "accBase" + 1 + 3 * c < L.v "accBase" + 3 * (L.v "f" + 2) := by omega
    have hx : ¬ L.Exp (L.v "accBase" + 1 + 3 * c) := by unfold LaneSys.Exp; omega
    rw [mlab_none L tanf _ x0 y jv _ hx (RG.acc_none _ h3.1 h3.2)]
    unfold LaneSys.spE
    rw [ite_eq_left h3, ite_eq_left (show (L.v "accBase" + 1 + 3 * c - L.v "accBase") % 3 = 1 ∧
      (L.v "accBase" + 1 + 3 * c - L.v "accBase") / 3 < L.v "f" + 1 by omega)]
    congr 1; omega
  rw [FormalRV.QParamSpec.Hoare.bitWord_congr _ (fun c ↦ y.testBit c) _ hY,
    FormalRV.QParamSpec.Hoare.bitWord_congr _ (fun c ↦ e.testBit c) _ hE,
    Gidney2025.HoareUnloop3StepCells.bitWord_testBit_mod, Gidney2025.HoareUnloop3StepCells.bitWord_testBit_mod,
    Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt he]

include LG RG in
/-- the rest's input label at a master label is the master label, when lane `k` holds the first
loop's output word -/
theorem rIn_mlab (TB : Tables) (aenv : ArrEnv) (k : Nat) (hk : k < L.K)
    (hp : 2 ≤ TB.pr (k * R.Lp + t)) (z y e : Nat) (x0 : Nat → Nat) (jv : Nat → Nat)
    (hy : y < 2 ^ L.v "m") (he : e < 2 ^ (L.v "f" + 1))
    (hd : dl (L.vk k) tanf (jv k) (x0 k) y = D1 (L.vr R k t) aenv (dAf TB (L.vr R k t)) y)
    (hdD : D1 (L.vr R k t) aenv (dAf TB (L.vr R k t)) y < 2 ^ L.v "D") (q : Nat)
    (hq : q < L.v "dim") :
    rIn TB (L.vr R k t) aenv
        (bitWord (L.mlab tanf (L.spE z e) x0 y jv none) (L.v "dim"),
          wordsP (L.vr R k t) (L.mlab tanf (L.spE z e) x0 y jv none)) q =
      L.mlab tanf (L.spE z e) x0 y jv none q := by
  rw [words_mlab L LG R t RG tanf k hk z y e x0 jv hy he,
    rIn_eq TB (L.vr R k t) (RG.num k hk) (by rw [L.vr_i]; exact hp) aenv]
  exact oneLab_mlab L LG R t RG tanf k hk z y e e _ x0 jv hd hdD q hq

include LG RG in
/-- the rest's output label at a master label is the master label with the accumulator word
moved by the prime's contributions, when lane `k` holds the next prime's dlog word -/
theorem rOut_mlab (TB : Tables) (k : Nat) (hk : k < L.K) (z y e : Nat) (x0 : Nat → Nat)
    (jv : Nat → Nat) (hd : dl (L.vk k) tanf (jv k) (x0 k) y = dAf1 TB (L.vr R k t) y) (q : Nat)
    (hq : q < L.v "dim") :
    outLabel TB (L.vr R k t) (bitWord (L.mlab tanf (L.spE z e) x0 y jv none) (L.v "dim"), (y, e)) q =
      L.mlab tanf (L.spE z ((e + accSum TB (L.vr R k t)
        (TB.gr (k * R.Lp + t) ^ dAf1 TB (L.vr R k t) y % TB.pr (k * R.Lp + t)) (L.v "W4")) %
          L.v "trunc")) x0 y jv none q := by
  unfold outLabel
  simp only [L.vr_i]
  simp (disch := decide) only [L.vr_ne]
  exact oneLab_mlab L LG R t RG tanf k hk z y e _ _ x0 jv hd
    (by unfold dAf1; exact Nat.mod_lt _ (Nat.two_pow_pos _)) q hq

end Glue

#verify_clean oneLab_mlab
#verify_clean rIn_mlab
#verify_clean rOut_mlab

end FormalRV.Audit.Gidney2025Fixed.Lanes
