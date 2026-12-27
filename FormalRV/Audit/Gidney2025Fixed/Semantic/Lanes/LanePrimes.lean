import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneTrips
import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneValues

/-!
# The lane program's prime loop

`gPrimesL` runs `Lp` trips and a tail. Trip `t` is the window-major first loop of primes
`k*Lp + t` for every lane `k`, then the lanes' rests; the tail clears every lane but the last.
Every trip has its own lane system on the shared registers (`LaneTrips.trip`): lane `k` reads
its tables at `tO t k` and writes prime `k*Lp + t`'s loop-1 records at that prime's place in the
record band. Entering trip `t`, lane `k` holds the dlog word the previous prime of its lane left
(`x0In`), the accumulator holds every earlier trip's contributions (`eIn`), and every earlier
trip's records are forgotten (`Bin`); a trip moves the master family from its input label to the
next trip's (`trip_step`), and the trips compose (`lane_trips_inv`).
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
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open HoareLoop1LookupContract (recordStride)
open HoareLoop1CopyContract (width)
open HoareLoop3Coherent (BrInv)
open HoareDlogTables (Tables)
open HoareDlogValues (dAtN dPrevN)
open HoareDlogTelescoping (weightedWindows)
open AnfFold (anfFoldN)

/-! ### Labels and region facts shared by every trip -/

section Shared

variable (L : LaneSys) (LG : LaneGeo L) (tanf : Nat → Nat)

include LG in
/-- the master label reads the lanes' input dlog words only at the lanes -/
theorem mlab_x0_congr (sp : Nat → Bool) (x0 x0' : Nat → Nat) (y : Nat) (jv : Nat → Nat)
    (cp : Option Nat) (h : ∀ k, k < L.K → x0 k = x0' k) :
    L.mlab tanf sp x0 y jv cp = L.mlab tanf sp x0' y jv cp := by
  funext q
  unfold LaneSys.mlab
  split_ifs
  · rfl
  · rcases ho : L.own q with _ | k
    · rfl
    · have hk := ((LG.own_some q k).mp ho).1
      simp only [LaneSys.laneLab, h k hk]

/-- the dlog word reads only the window width, the dlog width, the table offset and the
exponent width -/
theorem dl_congr (v v' : String → Nat) (h1 : v "w1" = v' "w1") (h2 : v "D" = v' "D")
    (h3 : v "tOff" = v' "tOff") (h4 : v "m" = v' "m") (tanf : Nat → Nat) :
    ∀ n x0 y, dl v tanf n x0 y = dl v' tanf n x0 y
  | 0, _, _ => rfl
  | n + 1, x0, y => by
    show (dl v tanf n x0 y + tv v tanf n y) % 2 ^ v "D" =
      (dl v' tanf n x0 y + tv v' tanf n y) % 2 ^ v' "D"
    have ht : tv v tanf n y = tv v' tanf n y := by
      unfold tv slice width; rw [h1, h2, h3, h4]
    rw [dl_congr v v' h1 h2 h3 h4 tanf n x0 y, ht, h2]

include LG in
/-- the master label reads each lane's input word and window count only through its dlog word -/
theorem mlab_dl_congr (sp : Nat → Bool) (x0 x0' : Nat → Nat) (y : Nat) (jv jv' : Nat → Nat)
    (h : ∀ k, k < L.K → dl (L.vk k) tanf (jv k) (x0 k) y = dl (L.vk k) tanf (jv' k) (x0' k) y) :
    L.mlab tanf sp x0 y jv none = L.mlab tanf sp x0' y jv' none := by
  funext q
  unfold LaneSys.mlab
  split_ifs
  · rfl
  · rcases ho : L.own q with _ | k
    · rfl
    · have hk := ((LG.own_some q k).mp ho).1
      simp only [LaneSys.laneLab]
      unfold lab
      rw [h k hk]

variable (R : RestLay) (t : Nat) (RG : RestGeo L R t)

include RG in
/-- a prime band of another prime, at an earlier slot, is off a lane's one-prime region -/
theorem oR_off' (k' t' k : Nat) (hk' : k' < L.K) (hk : k < L.K)
    (hsl : R.sl k' t' + pW L.v ≤ R.sl k t) (hne : k' * R.Lp + t' ≠ k * R.Lp + t)
    (hgeo' : OPGeo (L.vr R k' t')) (x : Nat) (hx : x ∈ oR (L.vr R k' t')) :
    ¬ RegP (L.vr R k t) x := by
  have g := (RG.num k hk).geo
  have b' := one_prime_band _ hgeo'
  have a1 := g.exp_dlog; have a2 := g.dlog_acc; have a3 := g.acc_res; have a4 := g.res_help
  have a5 := g.help_addr; have a6 := g.addr_top; have a7 := g.top_cb; have a8 := g.recs_fit
  have a9 := hgeo'.recs_fit; have a10 := hgeo'.top_cb
  simp only [L.vr_dlog, L.vr_res, L.vr_help, L.vr_addr, L.vr_i, L.vr_cb, L.vr_recBase,
    L.pW_vr] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b'
  simp (disch := decide) only [L.vr_ne] at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 b'
  have := RG.top_cb; have := RG.cb_rec; have := RG.rb3_in
  have := RG.exp_acc; have := RG.acc_top
  have hrs : ∀ i i' : Nat, i < i' → (i + 1) * rs L.v ≤ i' * rs L.v :=
    fun i i' h ↦ Nat.mul_le_mul_right _ h
  have hsucc : ∀ i : Nat, (i + 1) * rs L.v = i * rs L.v + rs L.v := fun i ↦ Nat.succ_mul _ _
  have h1 := hsucc (k' * R.Lp + t'); have h2 := hsucc (k * R.Lp + t)
  unfold oR at hx
  have hb := of_decide_eq_true (List.mem_filter.mp hx).2
  simp only [L.vr_cb, L.pW_vr, L.rb_vr, L.rs_vr] at hb
  unfold RegP
  simp only [L.vr_dlog, L.vr_res, L.vr_help, L.vr_i, L.vr_cb, L.vr_recTop, L.pW_vr, L.rb_vr]
  simp (disch := decide) only [L.vr_ne]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := hrs _ _ hlt; rcases hb with h | h <;> omega
  · have := hrs _ _ hlt; rcases hb with h | h <;> omega

end Shared

#verify_clean mlab_x0_congr
#verify_clean dl_congr
#verify_clean mlab_dl_congr
#verify_clean oR_off'

/-! ### The trips -/

/-- the prime loop's lane systems: one per trip on the shared registers, and the tail's -/
structure LaneTrips where
  base : LaneSys
  tO : Nat → Nat → Nat
  own : Nat → Nat → Option Nat
  tOt : Nat → Nat
  rct : Nat → Nat
  ownt : Nat → Option Nat

namespace LaneTrips

variable (PT : LaneTrips) (R : RestLay)

/-- trip `t`'s lane system: lane `k` reads its tables at `tO t k` and writes prime
`k*Lp + t`'s loop-1 records at that prime's place in the record band -/
def rcAt (t k : Nat) : Nat := PT.base.v "cb" + (k * R.Lp + t) * pW PT.base.v

def trip (t : Nat) : LaneSys where
  v := PT.base.v
  K := PT.base.K
  dl := PT.base.dl
  ad := PT.base.ad
  pp := PT.base.pp
  tO := PT.tO t
  rc := PT.rcAt R t
  own := PT.own t

@[simp] theorem trip_v (t : Nat) : (PT.trip R t).v = PT.base.v := rfl
@[simp] theorem trip_K (t : Nat) : (PT.trip R t).K = PT.base.K := rfl
@[simp] theorem trip_dl (t : Nat) : (PT.trip R t).dl = PT.base.dl := rfl
@[simp] theorem trip_ad (t : Nat) : (PT.trip R t).ad = PT.base.ad := rfl
@[simp] theorem trip_pp (t : Nat) : (PT.trip R t).pp = PT.base.pp := rfl

/-- the tail's lane system -/
def tail : LaneSys where
  v := PT.base.v
  K := PT.base.K
  dl := PT.base.dl
  ad := PT.base.ad
  pp := PT.base.pp
  tO := PT.tOt
  rc := PT.rct
  own := PT.ownt

@[simp] theorem tail_v : PT.tail.v = PT.base.v := rfl
@[simp] theorem tail_K : PT.tail.K = PT.base.K := rfl

/-- the lane system entering trip `n`: the trip's, or the tail's after the last trip -/
def sys (n : Nat) : LaneSys := if n < R.Lp then PT.trip R n else PT.tail

variable (TB : Tables)

/-- lane `k`'s dlog word entering trip `t`: a fresh register, or the word its previous prime
left -/
noncomputable def x0In (t y k : Nat) : Nat := if t = 0 then 0 else dAf1 TB (PT.base.vr R k (t - 1)) y

/-- the accumulator word entering trip `t` -/
noncomputable def eIn (y s : Nat) : Nat → Nat
  | 0 => s
  | t + 1 => (PT.trip R t).accN R t TB y PT.base.K (LaneTrips.eIn y s t)

theorem eIn_lt (y s : Nat) (hs : s < PT.base.v "trunc") :
    ∀ t, PT.eIn R TB y s t < PT.base.v "trunc"
  | 0 => hs
  | t + 1 => (PT.trip R t).accN_lt R t TB y _ (eIn_lt y s hs t) PT.base.K

/-- the records forgotten entering trip `t` -/
def Bin : Nat → List Nat
  | 0 => []
  | t + 1 => (PT.trip R t).restB R t
      (LaneTrips.Bin t ++ (PT.trip R t).lrecs (PT.base.v "W1") 0) PT.base.K

/-- trip `t`: its first loop, then its lanes' rests -/
noncomputable def tripRest (buf : Nat) (aenv : ArrEnv) (tb : Nat → Nat) (t : Nat) :
    BaseCom (PT.base.v "dim") :=
  .useq ((PT.trip R t).tripCmd buf aenv (PT.base.v "W1"))
    ((PT.trip R t).restCmds R t TB aenv tb PT.base.K)

/-- the first `n` trips -/
noncomputable def trips (buf : Nat) (aenv : ArrEnv) (tb : Nat → Nat) (n : Nat) :
    BaseCom (PT.base.v "dim") :=
  (List.range n).foldl (fun C t ↦ .useq C (PT.tripRest R TB buf aenv tb t)) .cskip

theorem trips_succ (buf : Nat) (aenv : ArrEnv) (tb : Nat → Nat) (n : Nat)
    (ρ : DensityMat (PT.base.v "dim")) :
    c_eval (PT.trips R TB buf aenv tb (n + 1)) ρ =
      c_eval (PT.tripRest R TB buf aenv tb n) (c_eval (PT.trips R TB buf aenv tb n) ρ) := by
  simp only [trips, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    c_eval_useq]

/-- trip `t`'s loop-1 records: each lane's prime's loop-1 band -/
theorem mem_lrecs (t : Nat) (LG : LaneGeo (PT.trip R t)) (q : Nat) :
    q ∈ (PT.trip R t).lrecs (PT.base.v "W1") 0 ↔ ∃ k < PT.base.K,
      PT.base.v "cb" + (k * R.Lp + t) * pW PT.base.v ≤ q ∧
      q < PT.base.v "cb" + (k * R.Lp + t) * pW PT.base.v + PT.base.v "W1" * recordStride PT.base.v := by
  unfold LaneSys.lrecs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨k, hk, hq⟩
    have hk' := List.mem_range.mp hk
    have G := LG.geo k hk'
    rw [show jvAt (PT.base.v "W1") 0 k = PT.base.v "W1" by simp [jvAt],
      mem_allRecs _ G] at hq
    simp only [LaneSys.vk_cb, LaneSys.stride_vk, LaneSys.vk_W1] at hq
    exact ⟨k, hk', hq⟩
  · rintro ⟨k, hk, hq⟩
    have G := LG.geo k hk
    refine ⟨k, List.mem_range.mpr hk, ?_⟩
    rw [show jvAt (PT.base.v "W1") 0 k = PT.base.v "W1" by simp [jvAt], mem_allRecs _ G]
    simp only [LaneSys.vk_cb, LaneSys.stride_vk, LaneSys.vk_W1]
    exact hq

/-- the records forgotten entering trip `n`: earlier trips' loop-1 records and prime bands -/
theorem mem_Bin (LG : ∀ t, t < R.Lp → LaneGeo (PT.trip R t)) (q : Nat) :
    ∀ n, n ≤ R.Lp → (q ∈ PT.Bin R n ↔ ∃ t < n, ∃ k < PT.base.K,
    (PT.base.v "cb" + (k * R.Lp + t) * pW PT.base.v ≤ q ∧
      q < PT.base.v "cb" + (k * R.Lp + t) * pW PT.base.v +
        PT.base.v "W1" * recordStride PT.base.v) ∨ q ∈ oR (PT.base.vr R k t))
  | 0, _ => by simp [Bin]
  | n + 1, hn => by
    rw [Bin, LaneSys.mem_restB, List.mem_append, mem_Bin LG q n (by omega),
      mem_lrecs PT R n (LG n (by omega))]
    constructor
    · rintro ((⟨t, ht, k, hk, h⟩ | ⟨k, hk, h⟩) | ⟨k, hk, h⟩)
      · exact ⟨t, by omega, k, hk, h⟩
      · exact ⟨n, by omega, k, hk, Or.inl h⟩
      · exact ⟨n, by omega, k, hk, Or.inr h⟩
    · rintro ⟨t, ht, k, hk, h⟩
      rcases Nat.lt_or_ge t n with h' | h'
      · exact Or.inl (Or.inl ⟨t, h', k, hk, h⟩)
      · have : t = n := by omega
        subst this
        rcases h with h | h
        · exact Or.inl (Or.inr ⟨k, hk, h⟩)
        · exact Or.inr ⟨k, hk, h⟩

/-! ### One trip -/

section Chain

variable (PT : LaneTrips) (R : RestLay) (TB : Tables) (aenv : ArrEnv) (tb : Nat → Nat)
  (buf fb : Nat)
  (LG : ∀ t, t < R.Lp → LaneGeo (PT.trip R t)) (LGt : LaneGeo PT.tail)
  (BG : ∀ t, t < R.Lp → BufGeo (PT.trip R t) buf fb) (BGt : BufGeo PT.tail buf fb)
  (hexp : PT.base.v "expBase" + PT.base.v "m" ≤ fb) (hfbd : fb ≤ PT.base.v "dim")
  (F : Nat) (c : Ctx) (hv : ∀ s, c.lookupVar s = (PT.base.v s : ℂ))
  (hfb : ∀ k, k < PT.base.K → PT.base.pp k + 2 ^ PT.base.v "w1" ≤ fb)
  (hfbcb : fb ≤ PT.base.v "cb")
  (hbuf : PT.base.v "accBase" + 3 * (PT.base.v "f" + 2) ≤ buf ∧ buf + PT.base.v "w1" ≤ PT.base.v "top")
  (RG : ∀ t, t < R.Lp → RestGeo (PT.trip R t) R t)
  (Cs : ∀ t, t < R.Lp → ∀ k, k < PT.base.K → RestCtx TB (PT.base.vr R k t) aenv tb)
  (htabF : ∀ k < PT.base.K, ∀ j < PT.base.v "W1", ∀ a < 2 ^ PT.base.v "w1",
    anfFoldN (arrAt aenv "Tanf") (PT.base.v "w1") (PT.base.v "D")
      (PT.tO 0 k + j * 2 ^ PT.base.v "w1") a (2 ^ PT.base.v "w1") =
        dAtN TB (PT.base.v "P") (PT.base.v "W1") (PT.base.v "w1") (k * R.Lp) j a % 2 ^ PT.base.v "D")
  (htO : ∀ t, 0 < t → t < R.Lp → ∀ k < PT.base.K,
    PT.tO t k = (k * R.Lp + t) * PT.base.v "primeStride" + PT.base.v "offL1")
  (hslT : ∀ t' t k' k, t' < t → t < R.Lp → k' < PT.base.K → k < PT.base.K →
    R.sl k' t' + pW PT.base.v ≤ R.sl k t)
  (hrct : ∀ k < PT.base.K, ∀ q, PT.rct k ≤ q →
    q < PT.rct k + PT.base.v "W1" * recordStride PT.base.v →
      PT.base.v "recBase" ≤ q ∧ q < PT.base.v "recTop")

include LG RG Cs htabF htO in
/-- every lane's dlog word after trip `n`'s first loop is its prime's next dlog word -/
theorem trip_dlog (n : Nat) (hn : n < R.Lp) (k : Nat) (hk : k < PT.base.K) (y : Nat)
    (hy : y < 2 ^ PT.base.v "m") :
    dl ((PT.trip R n).vk k) (arrAt aenv "Tanf") (PT.base.v "W1") (PT.x0In R TB n y k) y =
      dAf1 TB (PT.base.vr R k n) y := by
  have N := (RG n hn).num k hk
  have G := (LG n hn).geo k hk
  have hi : k * R.Lp + n < PT.base.v "P" := by
    have h := N.geo.i_lt
    simp only [LaneSys.vr_i] at h
    simp (disch := decide) only [LaneSys.vr_ne] at h
    exact h
  have hdA1 : dAf1 TB (PT.base.vr R k n) y = weightedWindows (PT.base.v "W1") (PT.base.v "w1") y
      (dAtN TB (PT.base.v "P") (PT.base.v "W1") (PT.base.v "w1") (k * R.Lp + n)) %
        2 ^ PT.base.v "D" := by
    unfold dAf1; simp only [LaneSys.vr_i]; simp (disch := decide) only [LaneSys.vr_ne]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · -- the first trip: a fresh register and the first-trip tables
    subst h0
    have hx : PT.x0In R TB 0 y k = 0 := by simp [x0In]
    rw [hx, hdA1, Nat.add_zero]
    have e := dl_first ((PT.trip R 0).vk k) (arrAt aenv "Tanf") G TB (PT.base.v "P") (k * R.Lp)
      (by omega) (fun j hj a ha ↦ by
        simp only [LaneSys.vk_w1, LaneSys.vk_D, LaneSys.vk_tOff, LaneSys.vk_W1] at hj ha ⊢
        exact htabF k hk j hj a ha) y (by simpa using! hy)
    simpa only [LaneSys.vk_W1, LaneSys.vk_w1, LaneSys.vk_D] using! e
  · -- a serial trip: the previous prime's word and the serial tables
    have C := Cs n hn k hk
    have hD1 := D1_value C.F1 TB (PT.base.vr R k n) aenv C.cc1 C.hv1 C.ht1 C.hT1 C.hr1 y
      (by simp (disch := decide) only [LaneSys.vr_ne]; exact hy)
    have hx : PT.x0In R TB n y k = dAf TB (PT.base.vr R k n) y := by
      unfold x0In dAf
      rw [ite_eq_right (by omega)]
      unfold dAf1
      simp only [LaneSys.vr_i]
      simp (disch := decide) only [LaneSys.vr_ne]
      congr 2
      funext j a
      unfold dPrevN
      rw [ite_eq_right (by omega)]
      congr 1; omega
    rw [hx, ← hD1]
    unfold D1
    have hW1 : (PT.base.vr R k n) "W1" = PT.base.v "W1" := by
      simp (disch := decide) only [LaneSys.vr_ne]
    rw [hW1]
    refine dl_congr _ _ ?_ ?_ ?_ ?_ _ _ _ _
    · simp only [LaneSys.vk_w1, w1v, Symbolic.Env.update]
      simp (disch := decide) only [LaneSys.vr_ne, ite_eq_right]; rfl
    · simp only [LaneSys.vk_D, w1v, Symbolic.Env.update]
      simp (disch := decide) only [LaneSys.vr_ne]; rfl
    · simp only [LaneSys.vk_tOff, w1v, Symbolic.Env.update, ite_true]
      simp only [LaneSys.vr_i]
      simp (disch := decide) only [LaneSys.vr_ne]
      exact htO n h0 hn k hk
    · simp only [LaneSys.vk_m, w1v, Symbolic.Env.update]
      simp (disch := decide) only [LaneSys.vr_ne]; rfl


/-- prime indices of two lanes at two trips differ unless lane and trip agree -/
theorem prime_ne (k' t' k t : Nat) (ht' : t' < R.Lp) (ht : t < R.Lp) (hne : t' ≠ t) :
    k' * R.Lp + t' ≠ k * R.Lp + t := by
  intro h
  rcases Nat.lt_trichotomy k' k with hk | hk | hk
  · have := Nat.mul_le_mul_right R.Lp (show k' + 1 ≤ k by omega)
    rw [Nat.succ_mul] at this; omega
  · subst hk; omega
  · have := Nat.mul_le_mul_right R.Lp (show k + 1 ≤ k' by omega)
    rw [Nat.succ_mul] at this; omega

/-- two primes' loop-1 bands are apart -/
theorem bands_apart (i' i : Nat) (hne : i' ≠ i) (q : Nat)
    (hq : PT.base.v "cb" + i' * pW PT.base.v ≤ q ∧
      q < PT.base.v "cb" + i' * pW PT.base.v + PT.base.v "W1" * recordStride PT.base.v) :
    q < PT.base.v "cb" + i * pW PT.base.v ∨
      PT.base.v "cb" + i * pW PT.base.v + PT.base.v "W1" * recordStride PT.base.v ≤ q := by
  have hw : PT.base.v "W1" * recordStride PT.base.v ≤ pW PT.base.v := by unfold pW; omega
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := Nat.mul_le_mul_right (pW PT.base.v) (show i' + 1 ≤ i by omega)
    rw [Nat.succ_mul] at this; omega
  · have := Nat.mul_le_mul_right (pW PT.base.v) (show i + 1 ≤ i' by omega)
    rw [Nat.succ_mul] at this; omega

include RG in
/-- a wire of the prime loop's loop-1 record band is off every lane's one-prime region -/
theorem loop1_off (n : Nat) (hn : n < R.Lp) (k : Nat) (hk : k < PT.base.K) (q : Nat)
    (hq : PT.base.v "cb" ≤ q ∧ q < PT.base.v "cb" + PT.base.v "P" * pW PT.base.v) :
    ¬ RegP (PT.base.vr R k n) q := by
  have RGn := RG n hn
  have g := (RGn.num k hk).geo
  have a1 := g.exp_dlog; have a2 := g.dlog_acc; have a3 := g.acc_res; have a4 := g.res_help
  have a5 := g.help_addr; have a6 := g.addr_top; have a8 := g.recs_fit
  simp only [LaneSys.vr_dlog, LaneSys.vr_res, LaneSys.vr_help, LaneSys.vr_addr, LaneSys.vr_i,
    LaneSys.vr_cb, LaneSys.vr_recBase, LaneSys.pW_vr] at a1 a2 a3 a4 a5 a6 a8
  simp (disch := decide) only [LaneSys.vr_ne] at a1 a2 a3 a4 a5 a6 a8
  have := RGn.top_cb; have := RGn.cb_rec; have := RGn.rb3_in; have := RGn.sl_in k hk
  have := RGn.exp_acc; have := RGn.acc_top
  simp only [LaneTrips.trip_v, LaneTrips.trip_dl, LaneTrips.trip_ad] at *
  unfold RegP
  simp only [LaneSys.vr_dlog, LaneSys.vr_res, LaneSys.vr_help, LaneSys.vr_i, LaneSys.vr_cb,
    LaneSys.vr_recTop, LaneSys.pW_vr, LaneSys.rb_vr]
  simp (disch := decide) only [LaneSys.vr_ne]
  omega


theorem sys_v (n : Nat) : (PT.sys R n).v = PT.base.v := by unfold LaneTrips.sys; split_ifs <;> rfl
theorem sys_K (n : Nat) : (PT.sys R n).K = PT.base.K := by unfold LaneTrips.sys; split_ifs <;> rfl
theorem sys_dl (n : Nat) : (PT.sys R n).dl = PT.base.dl := by unfold LaneTrips.sys; split_ifs <;> rfl
theorem sys_ad (n : Nat) : (PT.sys R n).ad = PT.base.ad := by unfold LaneTrips.sys; split_ifs <;> rfl
theorem sys_pp (n : Nat) : (PT.sys R n).pp = PT.base.pp := by unfold LaneTrips.sys; split_ifs <;> rfl

include LG LGt in
theorem sys_geo (n : Nat) : LaneGeo (PT.sys R n) := by
  unfold LaneTrips.sys; split_ifs with h
  · exact LG n h
  · exact LGt

include RG in
/-- trip `n`'s loop-1 bands end inside the prime loop's record band -/
theorem trip_band_end (n : Nat) (hn : n < R.Lp) (k : Nat) (hk : k < PT.base.K) :
    PT.rcAt R n k + PT.base.v "W1" * recordStride PT.base.v ≤
      PT.base.v "cb" + PT.base.v "P" * pW PT.base.v := by
  have hi : k * R.Lp + n < PT.base.v "P" := by
    have h := ((RG n hn).num k hk).geo.i_lt
    simp only [LaneSys.vr_i] at h
    simp (disch := decide) only [LaneSys.vr_ne] at h
    exact h
  have hw : PT.base.v "W1" * recordStride PT.base.v ≤ pW PT.base.v := by unfold pW; omega
  have := Nat.mul_le_mul_right (pW PT.base.v) (show k * R.Lp + n + 1 ≤ PT.base.v "P" by omega)
  rw [Nat.succ_mul] at this
  unfold LaneTrips.rcAt
  omega

include RG in
/-- trip `n`'s loop-1 bands lie in the prime loop's record band -/
theorem trip_bands (n : Nat) (hn : n < R.Lp) (k : Nat) (hk : k < PT.base.K) (q : Nat)
    (h1 : PT.rcAt R n k ≤ q) (h2 : q < PT.rcAt R n k + PT.base.v "W1" * recordStride PT.base.v) :
    PT.base.v "cb" ≤ q ∧ q < PT.base.v "cb" + PT.base.v "P" * pW PT.base.v := by
  have hi : k * R.Lp + n < PT.base.v "P" := by
    have h := ((RG n hn).num k hk).geo.i_lt
    simp only [LaneSys.vr_i] at h
    simp (disch := decide) only [LaneSys.vr_ne] at h
    exact h
  have hw : PT.base.v "W1" * recordStride PT.base.v ≤ pW PT.base.v := by unfold pW; omega
  have := Nat.mul_le_mul_right (pW PT.base.v) (show k * R.Lp + n + 1 ≤ PT.base.v "P" by omega)
  rw [Nat.succ_mul] at this
  unfold LaneTrips.rcAt at h1 h2
  omega

include LG LGt BG hexp hfbd F hv hfb hfbcb hbuf RG Cs htabF htO hslT hrct in
/-- trip `n` on the lanes' master family: every lane runs its prime's first loop and its
rest, the accumulator takes the trip's primes, the trip's records are forgotten, and the label
is the next lane system's input label -/
theorem trip_step (n : Nat) (hn : n < R.Lp) {κ : Type} (T : Finset κ) (a : κ → ℂ)
    (zf yf sf : κ → Nat)
    (hT : ∀ x ∈ T, zf x < 2 ^ PT.base.v "dim" ∧ yf x < 2 ^ PT.base.v "m" ∧
      sf x < PT.base.v "trunc")
    (ρ : DensityMat (PT.base.v "dim"))
    (I : BrInv [] (PT.Bin R n) T (fun _ ↦ a)
      (fun _ x ↦ (PT.trip R n).mlab (arrAt aenv "Tanf")
        (PT.base.spE (zf x) (PT.eIn R TB (yf x) (sf x) n)) (PT.x0In R TB n (yf x)) (yf x)
        (fun _ ↦ 0) none) ρ) :
    BrInv [] (PT.Bin R (n + 1)) T (fun _ ↦ a)
      (fun _ x ↦ (PT.sys R (n + 1)).mlab (arrAt aenv "Tanf")
        (PT.base.spE (zf x) (PT.eIn R TB (yf x) (sf x) (n + 1))) (PT.x0In R TB (n + 1) (yf x))
        (yf x) (fun _ ↦ 0) none)
      (c_eval (PT.tripRest R TB buf aenv tb n) ρ) := by
  have RGn := RG n hn
  have := RGn.top_cb; have := RGn.cb_rec; have := RGn.recTop_dim; have := RGn.rb3_in
  have := RGn.exp_acc; have := RGn.acc_top
  simp only [LaneTrips.trip_v] at *
  have hdimP : PT.base.v "cb" + PT.base.v "P" * pW PT.base.v ≤ PT.base.v "dim" := by omega
  -- the forgotten records entering the trip
  have hBin (w : Nat) (hw : w ∈ PT.Bin R n) : w < PT.base.v "dim" ∧ PT.base.v "cb" ≤ w ∧
      ∀ k < PT.base.K, (w < PT.rcAt R n k ∨
        PT.rcAt R n k + PT.base.v "W1" * recordStride PT.base.v ≤ w) := by
    obtain ⟨t', ht', k', hk', h⟩ := (PT.mem_Bin R LG w n hn.le).mp hw
    rcases h with h | h
    · have hb := trip_bands PT R RG t' (by omega) k' hk' w h.1 h.2
      refine ⟨by omega, hb.1, fun k hk ↦ ?_⟩
      unfold LaneTrips.rcAt
      exact bands_apart PT _ _ (prime_ne R k' t' k n (by omega) hn (by omega)) w h
    · have RGt := RG t' (by omega)
      have hd : w < PT.base.v "dim" := by
        unfold oR at h; exact List.mem_range.mp (List.mem_filter.mp h).1
      have hb := of_decide_eq_true (List.mem_filter.mp h).2
      simp only [LaneSys.vr_cb, LaneSys.pW_vr, LaneSys.rb_vr, LaneSys.rs_vr] at hb
      have := RGt.sl_in k' hk'
      simp only [LaneTrips.trip_v] at this
      refine ⟨hd, by omega, fun k hk ↦ Or.inr ?_⟩
      have := trip_band_end PT R RG n hn k hk
      rcases hb with h | h <;> omega
  have hfbc : ∀ k, k < (PT.trip R n).K → fb ≤ (PT.trip R n).rc k := fun k _ ↦ by
    show fb ≤ PT.rcAt R n k; unfold LaneTrips.rcAt; omega
  -- the spectator word past `dim` and on the buffer
  have hsp : ∀ x ∈ T, ∀ q, PT.base.v "dim" ≤ q →
      PT.base.spE (zf x) (PT.eIn R TB (yf x) (sf x) n) q = false := fun x hx q hq ↦ by
    unfold LaneSys.spE
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hT x hx).1
      (Nat.pow_le_pow_right (by norm_num) hq))
  have hbf : ∀ x ∈ T, ∀ i, i < PT.base.v "w1" →
      PT.base.spE (zf x) (PT.eIn R TB (yf x) (sf x) n) (buf + i) = false := fun x _ i hi ↦ by
    unfold LaneSys.spE
    rw [ite_eq_right (by omega), ite_eq_left (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  -- the trip's first loop
  have I1 := trip_stage (PT.trip R n) (LG n hn) buf fb (BG n hn) hexp hfbd F c hv aenv hfb hfbc
    (PT.Bin R n) (fun w hw ↦ by
      obtain ⟨h1, h2, h3⟩ := hBin w hw; exact ⟨h1, by omega, h3⟩)
    T a (fun x ↦ PT.base.spE (zf x) (PT.eIn R TB (yf x) (sf x) n))
    (fun x ↦ PT.x0In R TB n (yf x)) yf hsp hbf ρ I
  -- the lanes' rests
  have I2 := lane_rests (PT.trip R n) (LG n hn) R n RGn TB aenv tb (Cs n hn) []
    (PT.Bin R n ++ (PT.trip R n).lrecs (PT.base.v "W1") 0) (by simp)
    (fun x hx ↦ by
      rcases List.mem_append.mp hx with h | h
      · exact (hBin x h).1
      · obtain ⟨k, hk, hq⟩ := (PT.mem_lrecs R n (LG n hn) x).mp h
        have := trip_band_end PT R RG n hn k hk
        unfold LaneTrips.rcAt at this
        show x < PT.base.v "dim"; omega)
    (by simp) (by simp)
    (fun k hk x hx ↦ by
      rcases List.mem_append.mp hx with h | h
      · obtain ⟨t', ht', k', hk', h⟩ := (PT.mem_Bin R LG x n hn.le).mp h
        rcases h with h | h
        · exact loop1_off PT R RG n hn k hk x (trip_bands PT R RG t' (by omega) k' hk' x h.1 h.2)
        · exact oR_off' (PT.trip R n) R n RGn k' t' k hk' hk (hslT t' n k' k ht' hn hk' hk)
            (prime_ne R k' t' k n (by omega) hn (by omega)) ((RG t' (by omega)).num k' hk').geo x h
      · obtain ⟨k', hk', hq⟩ := (PT.mem_lrecs R n (LG n hn) x).mp h
        exact loop1_off PT R RG n hn k hk x (trip_bands PT R RG n hn k' hk' x hq.1 hq.2))
    (by simp) T (fun _ ↦ a) zf (fun x ↦ PT.eIn R TB (yf x) (sf x) n) yf
    (fun x ↦ PT.x0In R TB n (yf x)) (fun _ ↦ PT.base.v "W1") _ I1
    (fun x hx ↦ ⟨(hT x hx).2.1, PT.eIn_lt R TB (yf x) (sf x) (hT x hx).2.2 n,
      fun k hk ↦ trip_dlog PT R TB aenv tb LG RG Cs htabF htO n hn k hk (yf x) (hT x hx).2.1⟩)
    PT.base.K le_rfl
  have hc : c_eval (PT.tripRest R TB buf aenv tb n) ρ =
      c_eval ((PT.trip R n).restCmds R n TB aenv tb PT.base.K)
        (c_eval ((PT.trip R n).tripCmd buf aenv (PT.base.v "W1")) ρ) := rfl
  rw [hc]
  refine FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I2 (by simp) (fun _ _ _ _ ↦ rfl) (fun _ _ x hx q _ ↦ ?_)
  -- the hand-over to the next lane system
  have LGs := sys_geo PT R LG LGt (n + 1)
  refine (mlab_next (PT.trip R n) (PT.sys R (n + 1)) (LG n hn) LGs _ R n RGn (sys_v PT R _)
    (sys_K PT R _) (sys_dl PT R _) (sys_ad PT R _) (sys_pp PT R _)
    (fun k hk q h1 h2 ↦ Or.inl (trip_bands PT R RG n hn k hk q h1 h2))
    (fun k hk q h1 h2 ↦ by
      unfold LaneTrips.sys at h1 h2
      split_ifs at h1 h2 with hn1
      · exact Or.inl (trip_bands PT R RG (n + 1) hn1 k hk q h1 h2)
      · exact Or.inr (hrct k hk q h1 h2))
    (zf x) (PT.eIn R TB (yf x) (sf x) (n + 1)) (PT.x0In R TB n (yf x)) (yf x) q).trans ?_
  have hspE : (PT.sys R (n + 1)).spE = PT.base.spE := by
    unfold LaneSys.spE; rw [sys_v]
  rw [hspE]
  exact congrFun (mlab_x0_congr (PT.sys R (n + 1)) LGs _ _ _ _ _ _ _ (fun k hk ↦ by
    rw [sys_K] at hk
    exact (trip_dlog PT R TB aenv tb LG RG Cs htabF htO n hn k hk (yf x) (hT x hx).2.1).trans
      (by simp [LaneTrips.x0In]))) q


include LG LGt BG hexp hfbd F hv hfb hfbcb hbuf RG Cs htabF htO hslT hrct in
/-- the trips on the lanes' master family: entering trip `n`, every earlier trip's primes are
done -/
theorem lane_trips_inv (hLp : 0 < R.Lp) {κ : Type} (T : Finset κ) (a : κ → ℂ)
    (zf yf sf : κ → Nat)
    (hT : ∀ x ∈ T, zf x < 2 ^ PT.base.v "dim" ∧ yf x < 2 ^ PT.base.v "m" ∧
      sf x < PT.base.v "trunc")
    (ρ : DensityMat (PT.base.v "dim"))
    (I : BrInv [] [] T (fun _ ↦ a)
      (fun _ x ↦ (PT.trip R 0).mlab (arrAt aenv "Tanf") (PT.base.spE (zf x) (sf x))
        (fun _ ↦ 0) (yf x) (fun _ ↦ 0) none) ρ) :
    ∀ n, n ≤ R.Lp → BrInv [] (PT.Bin R n) T (fun _ ↦ a)
      (fun _ x ↦ (PT.sys R n).mlab (arrAt aenv "Tanf")
        (PT.base.spE (zf x) (PT.eIn R TB (yf x) (sf x) n)) (PT.x0In R TB n (yf x)) (yf x)
        (fun _ ↦ 0) none)
      (c_eval (PT.trips R TB buf aenv tb n) ρ)
  | 0, _ => by
    have hs : PT.sys R 0 = PT.trip R 0 := by unfold LaneTrips.sys; rw [ite_eq_left hLp]
    have hx : PT.x0In R TB 0 = fun _ _ ↦ 0 := by funext y k; simp [LaneTrips.x0In]
    rw [hs, hx]
    exact I
  | n + 1, hn => by
    have IH := lane_trips_inv hLp T a zf yf sf hT ρ I n (by omega)
    have hs : PT.sys R n = PT.trip R n := by unfold LaneTrips.sys; rw [ite_eq_left (by omega)]
    rw [hs] at IH
    rw [PT.trips_succ R TB buf aenv tb n ρ]
    exact trip_step PT R TB aenv tb buf fb LG LGt BG hexp hfbd F c hv hfb hfbcb hbuf RG Cs htabF
      htO hslT hrct n (by omega) T a zf yf sf hT _ IH


/-- the prime loop: the trips, then the tail -/
noncomputable def primesCmd (buf : Nat) (aenv : ArrEnv) (tb : Nat → Nat) :
    BaseCom (PT.base.v "dim") :=
  .useq (PT.trips R TB buf aenv tb R.Lp) (PT.tail.tripCmd buf aenv (PT.base.v "W1"))

/-- every lane's dlog word after the tail: clean, but the last lane's, which holds the last
prime's -/
noncomputable def x0Out (y k : Nat) : Nat :=
  if k + 1 < PT.base.K then 0 else dAf1 TB (PT.base.vr R (PT.base.K - 1) (R.Lp - 1)) y

include LG LGt BG BGt hexp hfbd F hv hfb hfbcb hbuf RG Cs htabF htO hslT hrct in
/-- the lane program's prime loop on the lanes' master family: after every trip and the
tail, the accumulator holds every prime's contributions, every lane's register but the last is
clean, the last holds the last prime's dlog word, and every record is forgotten -/
theorem lane_primes (hLp : 0 < R.Lp) (hK : 0 < PT.base.K)
    (hKP : PT.base.K * R.Lp = PT.base.v "P")
    (hfbct : ∀ k, k < PT.base.K → fb ≤ PT.rct k)
    (hrctLo : ∀ k < PT.base.K, PT.base.v "recBase" ≤ PT.rct k)
    (hrctHi : ∀ k < PT.base.K, ∀ k' < PT.base.K, ∀ t' < R.Lp,
      PT.rct k + PT.base.v "W1" * recordStride PT.base.v ≤ R.sl k' t' ∧
        PT.rct k + PT.base.v "W1" * recordStride PT.base.v ≤ R.rb3)
    (htabT : ∀ k, k + 1 < PT.base.K → ∀ j < PT.base.v "W1", ∀ a < 2 ^ PT.base.v "w1",
      anfFoldN (arrAt aenv "Tanf") (PT.base.v "w1") (PT.base.v "D")
        (PT.tOt k + j * 2 ^ PT.base.v "w1") a (2 ^ PT.base.v "w1") =
          HoareLoop1Lookup.delta TB ((k + 1) * R.Lp) (PT.base.v "W1") (PT.base.v "D")
            (PT.base.v "w1") ((k + 1) * R.Lp) j a % 2 ^ PT.base.v "D")
    (htabZ : ∀ j < PT.base.v "W1", ∀ a < 2 ^ PT.base.v "w1",
      anfFoldN (arrAt aenv "Tanf") (PT.base.v "w1") (PT.base.v "D")
        (PT.tOt (PT.base.K - 1) + j * 2 ^ PT.base.v "w1") a (2 ^ PT.base.v "w1") = 0)
    {κ : Type} (T : Finset κ) (a : κ → ℂ) (zf yf sf : κ → Nat)
    (hT : ∀ x ∈ T, zf x < 2 ^ PT.base.v "dim" ∧ yf x < 2 ^ PT.base.v "m" ∧
      sf x < PT.base.v "trunc")
    (ρ : DensityMat (PT.base.v "dim"))
    (I : BrInv [] [] T (fun _ ↦ a)
      (fun _ x ↦ (PT.trip R 0).mlab (arrAt aenv "Tanf") (PT.base.spE (zf x) (sf x))
        (fun _ ↦ 0) (yf x) (fun _ ↦ 0) none) ρ) :
    BrInv [] (PT.Bin R R.Lp ++ PT.tail.lrecs (PT.base.v "W1") 0) T (fun _ ↦ a)
      (fun _ x ↦ PT.tail.mlab (arrAt aenv "Tanf")
        (PT.base.spE (zf x) (PT.eIn R TB (yf x) (sf x) R.Lp)) (PT.x0Out R TB (yf x)) (yf x)
        (fun _ ↦ 0) none)
      (c_eval (PT.primesCmd R TB buf aenv tb) ρ) := by
  have I1 := lane_trips_inv PT R TB aenv tb buf fb LG LGt BG hexp hfbd F c hv hfb hfbcb hbuf RG
    Cs htabF htO hslT hrct hLp T a zf yf sf hT ρ I R.Lp le_rfl
  have hs : PT.sys R R.Lp = PT.tail := by unfold LaneTrips.sys; rw [ite_eq_right (by omega)]
  rw [hs] at I1
  have RG0 := RG 0 hLp
  have := RG0.top_cb; have := RG0.cb_rec; have := RG0.recTop_dim; have := RG0.rb3_in
  have := RG0.exp_acc; have := RG0.acc_top
  simp only [LaneTrips.trip_v] at *
  have hsp : ∀ x ∈ T, ∀ q, PT.base.v "dim" ≤ q →
      PT.base.spE (zf x) (PT.eIn R TB (yf x) (sf x) R.Lp) q = false := fun x hx q hq ↦ by
    unfold LaneSys.spE
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hT x hx).1
      (Nat.pow_le_pow_right (by norm_num) hq))
  have hbf : ∀ x ∈ T, ∀ i, i < PT.base.v "w1" →
      PT.base.spE (zf x) (PT.eIn R TB (yf x) (sf x) R.Lp) (buf + i) = false := fun x _ i hi ↦ by
    unfold LaneSys.spE
    rw [ite_eq_right (by omega), ite_eq_left (Or.inr (Or.inl ⟨by omega, by omega⟩))]
  have I2 := trip_stage PT.tail LGt buf fb BGt hexp hfbd F c hv aenv hfb hfbct (PT.Bin R R.Lp)
    (fun w hw ↦ by
      obtain ⟨t', ht', k', hk', h⟩ := (PT.mem_Bin R LG w R.Lp le_rfl).mp hw
      rcases h with h | h
      · have hb := trip_bands PT R RG t' ht' k' hk' w h.1 h.2
        refine ⟨(show w < PT.base.v "dim" by omega), by omega, fun k hk ↦ Or.inl ?_⟩
        have := hrctLo k hk
        show w < PT.rct k; omega
      · have RGt := RG t' ht'
        have hd : w < PT.base.v "dim" := by
          unfold oR at h; exact List.mem_range.mp (List.mem_filter.mp h).1
        have hb := of_decide_eq_true (List.mem_filter.mp h).2
        simp only [LaneSys.vr_cb, LaneSys.pW_vr, LaneSys.rb_vr, LaneSys.rs_vr] at hb
        have := RGt.sl_in k' hk'
        simp only [LaneTrips.trip_v] at this
        refine ⟨hd, by omega, fun k hk ↦ Or.inr ?_⟩
        have := hrctHi k hk k' hk' t' ht'
        show PT.rct k + PT.base.v "W1" * recordStride PT.base.v ≤ w
        rcases hb with h | h <;> omega)
    T a (fun x ↦ PT.base.spE (zf x) (PT.eIn R TB (yf x) (sf x) R.Lp))
    (fun x ↦ PT.x0In R TB R.Lp (yf x)) yf hsp hbf _ I1
  refine FormalRV.Audit.Gidney2025.HoareLoop3Coherent.brInv_congr I2 (by simp) (fun _ _ _ _ ↦ rfl) (fun _ _ x hx q _ ↦ ?_)
  refine congrFun (mlab_dl_congr PT.tail LGt _ _ _ _ _ _ _ (fun k hk ↦ ?_)) q
  have hy := (hT x hx).2.1
  have G := LGt.geo k hk
  have hk' : k < PT.base.K := hk
  have hx0 : PT.x0In R TB R.Lp (yf x) k = weightedWindows (PT.base.v "W1") (PT.base.v "w1") (yf x)
      (dAtN TB (PT.base.v "P") (PT.base.v "W1") (PT.base.v "w1") ((k + 1) * R.Lp - 1)) %
        2 ^ PT.base.v "D" := by
    unfold LaneTrips.x0In dAf1
    rw [ite_eq_right (by omega)]
    simp only [LaneSys.vr_i]
    simp (disch := decide) only [LaneSys.vr_ne]
    congr 3
    rw [Nat.succ_mul]; omega
  show dl (PT.tail.vk k) _ (PT.base.v "W1") (PT.x0In R TB R.Lp (yf x) k) (yf x) =
    dl (PT.tail.vk k) _ 0 (PT.x0Out R TB (yf x) k) (yf x)
  rw [show dl (PT.tail.vk k) (arrAt aenv "Tanf") 0 (PT.x0Out R TB (yf x) k) (yf x) =
    PT.x0Out R TB (yf x) k from rfl]
  unfold LaneTrips.x0Out
  split_ifs with hk1
  · -- a cleared lane
    rw [hx0]
    have hi : (k + 1) * R.Lp ≤ PT.base.v "P" := by
      rw [← hKP]; exact Nat.mul_le_mul_right _ (by omega)
    have := Nat.mul_le_mul_right R.Lp (show 1 ≤ k + 1 by omega)
    exact dl_tail (PT.tail.vk k) (arrAt aenv "Tanf") G TB (PT.base.v "P") ((k + 1) * R.Lp)
      (by omega) hi (fun j hj a ha ↦ by
        simp only [LaneSys.vk_w1, LaneSys.vk_D, LaneSys.vk_tOff, LaneSys.vk_W1] at hj ha ⊢
        exact htabT k hk1 j hj a ha) (yf x) (by simpa using! hy)
  · -- the last lane: the zero tables
    have hkK : k = PT.base.K - 1 := by omega
    subst hkK
    have hxlt : PT.x0In R TB R.Lp (yf x) (PT.base.K - 1) < 2 ^ PT.base.v "D" := by
      rw [hx0]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have e := dl_tables (PT.tail.vk (PT.base.K - 1)) (arrAt aenv "Tanf") G TB 0 0
      (fun j hj a ha ↦ by
        simp only [LaneSys.vk_w1, LaneSys.vk_D, LaneSys.vk_tOff, LaneSys.vk_W1] at hj ha ⊢
        refine (htabZ j hj a ha).trans ?_
        unfold HoareLoop1Lookup.delta
        simp [dAtN, dPrevN]) (yf x) _ (by simpa using! hy) (by simpa using! hxlt)
      (PT.base.v "W1") le_rfl
    simp only [LaneSys.vk_W1, LaneSys.vk_D, LaneSys.vk_w1, LaneTrips.tail_v] at e
    rw [e]
    have hws : HoareLoop1Value.windowSum TB (PT.base.v "W1") 0 (PT.base.v "W1") (PT.base.v "D")
        (PT.base.v "w1") 0 (yf x) = PT.base.v "W1" * 2 ^ PT.base.v "D" := by
      unfold HoareLoop1Value.windowSum HoareLoop1Lookup.delta
      simp [dAtN, dPrevN]
    rw [hws, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hxlt]
    unfold LaneTrips.x0In
    rw [ite_eq_right (by omega)]

end Chain

end LaneTrips

#verify_clean LaneTrips.trip_dlog
#verify_clean LaneTrips.trip_step
#verify_clean LaneTrips.lane_trips_inv
#verify_clean LaneTrips.lane_primes

end FormalRV.Audit.Gidney2025Fixed.Lanes
