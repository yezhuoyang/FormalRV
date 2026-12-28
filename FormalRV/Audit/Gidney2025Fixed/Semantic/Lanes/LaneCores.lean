import FormalRV.Audit.Gidney2025Fixed.Semantic.Lanes.LaneLabels

/-!
# One window's lane cores

With window `j`'s slice copied into every lane's address register, the lanes run Gidney2025's
window core one after another (`laneCores`). Lane `k`'s core is `window_core` at lane `k`'s
loop-1 valuation, read on the master label: the master label is lane `k`'s copied window label
over itself (`mlab_view`), the other lanes' window records are records the core does not touch,
forgotten with the caller's, and the core's output label is the master label with lane `k` one
window on (`mlab_move`). After all `K` lanes every lane is one window on, every lane's window-`j`
records forgotten (`lane_cores`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000
set_option linter.unusedSectionVars false

namespace FormalRV.Audit.Gidney2025Fixed.Lanes

open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Gidney2025
open FormalRV.Audit.Gidney2025.HoareLoop1Coherent
open HoareLoop1LookupContract (recordStride)
open HoareLoop4LawNumeric (bind_values)
open GEWordContract (forgetRest_perm)

namespace LaneSys

variable (L : LaneSys)

/-- lane `k`'s call context over the program's -/
def ck (c : Ctx) (k : Nat) : Ctx :=
  ((((c.withVar "dlogBase" (L.dl k : ℂ)).withVar "addrBase" (L.ad k : ℂ)).withVar "ppBase"
    (L.pp k : ℂ)).withVar "tOff" (L.tO k : ℂ)).withVar "cb" (L.rc k : ℂ)

theorem ck_values (c : Ctx) (hv : ∀ s, c.lookupVar s = (L.v s : ℂ)) (k : Nat) :
    ∀ s, (L.ck c k).lookupVar s = (L.vk k s : ℂ) :=
  bind_values _ _ (bind_values _ _ (bind_values _ _ (bind_values _ _
    (bind_values c L.v hv "dlogBase" (L.dl k)) "addrBase" (L.ad k)) "ppBase" (L.pp k))
    "tOff" (L.tO k)) "cb" (L.rc k)

/-- the window's lane cores, lane `0` first -/
noncomputable def laneCores (j : Nat) (aenv : ArrEnv) (n : Nat) : BaseCom (L.v "dim") :=
  (List.range n).foldl (fun C k ↦ .useq C (coreCommand (L.vk k) j aenv : BaseCom (L.v "dim")))
    .cskip

theorem laneCores_succ (j : Nat) (aenv : ArrEnv) (n : Nat) (ρ : DensityMat (L.v "dim")) :
    c_eval (L.laneCores j aenv (n + 1)) ρ =
      c_eval (coreCommand (L.vk n) j aenv : BaseCom (L.v "dim"))
        (c_eval (L.laneCores j aenv n) ρ) := by
  simp only [laneCores, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    c_eval_useq]
  rfl

end LaneSys

/-- the window counts after `n` lanes ran window `j` -/
def jvAt (j n : Nat) : Nat → Nat := fun k ↦ if k < n then j + 1 else j

/-- the lanes' window records forgotten after `n` lanes ran window `j` -/
def LaneSys.lrecs (L : LaneSys) (j n : Nat) : List Nat :=
  (List.range L.K).flatMap (fun k ↦ allRecs (L.vk k) (jvAt j n k))

section Cores

variable (L : LaneSys) (LG : LaneGeo L)

include LG in
/-- a lane's loop-1 record band lies below the register's top -/
theorem rec_dim (k : Nat) (hk : k < L.K) :
    L.rc k + L.v "W1" * recordStride L.v ≤ L.v "dim" := by
  have := (LG.geo k hk).cb_dim
  simpa [LaneSys.stride_vk] using! this

include LG in
/-- no lane owns a wire at or above the register's top -/
theorem own_high (q : Nat) (hq : L.v "dim" ≤ q) : L.own q = none := by
  match h : L.own q with
  | none => rfl
  | some k =>
    obtain ⟨hk, hr⟩ := (LG.own_some q k).mp h
    have G := LG.geo k hk
    have := G.exp_dlog; have := G.dlog_addr; have := G.addr_pp; have := G.pp_cb
    have := rec_dim L LG k hk
    have := Nat.two_pow_pos (L.v "w1")
    simp only [LaneSys.vk_exp, LaneSys.vk_m, LaneSys.vk_dlog, LaneSys.vk_D, LaneSys.vk_addr,
      LaneSys.vk_w1, LaneSys.vk_pp, LaneSys.vk_cb] at *
    unfold LaneSys.Reg at hr
    omega

include LG in
theorem mlab_high (tanf : Nat → Nat) (sp : Nat → Bool) (x0 : Nat → Nat) (y : Nat)
    (jv : Nat → Nat) (cp : Option Nat) (hsp : ∀ q, L.v "dim" ≤ q → sp q = false) :
    ∀ q, L.v "dim" ≤ q → L.mlab tanf sp x0 y jv cp q = false := by
  intro q hq
  have := LG.exp_dim
  unfold LaneSys.mlab
  rw [ite_eq_right (by omega), own_high L LG q hq]
  exact hsp q hq

include LG in
/-- a record of another lane's band is off lane `k`'s band -/
theorem other_band (k k' : Nat) (hk : k < L.K) (hk' : k' < L.K) (hne : k' ≠ k) (w : Nat)
    (hw : L.rc k' ≤ w ∧ w < L.rc k' + L.v "W1" * recordStride L.v) :
    w < L.rc k ∨ L.rc k + L.v "W1" * recordStride L.v ≤ w := by
  by_contra h
  push Not at h
  have h1 := (LG.own_some w k).mpr ⟨hk, Or.inr (Or.inr (Or.inr ⟨h.1, h.2⟩))⟩
  have h2 := (LG.own_some w k').mpr ⟨hk', Or.inr (Or.inr (Or.inr hw))⟩
  rw [h1] at h2
  exact hne (Option.some.inj h2).symm

/-- the records of a list of lanes, lane `k` taken out -/
theorem flatMap_erase {α : Type} (l : List Nat) (hl : l.Nodup) (k : Nat) (hk : k ∈ l)
    (f : Nat → List α) : (l.flatMap f).Perm (f k ++ (l.erase k).flatMap f) := by
  have h := (List.perm_cons_erase hk).flatMap_right f
  simpa [List.flatMap_cons] using! h

theorem flatMap_congr_erase {α : Type} (l : List Nat) (hl : l.Nodup) (k : Nat) (f g : Nat → List α)
    (h : ∀ k' ∈ l, k' ≠ k → f k' = g k') : (l.erase k).flatMap f = (l.erase k).flatMap g := by
  refine List.flatMap_congr (fun k' hk' ↦ h k' (List.mem_of_mem_erase hk') ?_)
  exact fun e ↦ (hl.mem_erase_iff.mp (e ▸ hk')).1 rfl

variable (F : Nat) (c : Ctx) (hv : ∀ s, c.lookupVar s = (L.v s : ℂ)) (aenv : ArrEnv)
  (fb : Nat) (hfb : ∀ k, k < L.K → L.pp k + 2 ^ L.v "w1" ≤ fb)
  (hfbc : ∀ k, k < L.K → fb ≤ L.rc k)

include LG F hv hfb hfbc in
/-- one lane's core, on the master label: lane `k` moves one window, its window records
forgotten with the caller's `E` -/
theorem lane_step (j : Nat) (hj : j < L.v "W1") (k : Nat) (hk : k < L.K) (E : List Nat)
    (hE : ∀ w ∈ E, w < L.v "dim" ∧ fb ≤ w ∧
      (w < L.rc k ∨ L.rc k + L.v "W1" * recordStride L.v ≤ w))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (sp : ι → Nat → Bool) (x0 : ι → Nat → Nat)
    (y : ι → Nat) (jv : Nat → Nat) (hjv : jv k = j)
    (hsp : ∀ x ∈ S, ∀ q, L.v "dim" ≤ q → sp x q = false)
    (rho : DensityMat (L.v "dim")) (hpos : rho.PosSemidef)
    (he : forgetRest (L.v "dim") (allRecs (L.vk k) j ++ E) rho =
      forgetRest (L.v "dim") (allRecs (L.vk k) j ++ E) (superOf (L.v "dim") S a
        (fun x ↦ L.mlab (arrAt aenv "Tanf") (sp x) (x0 x) (y x) jv (some j)))) :
    (c_eval (coreCommand (L.vk k) j aenv : BaseCom (L.v "dim")) rho).PosSemidef ∧
      forgetRest (L.v "dim") (allRecs (L.vk k) (j + 1) ++ E)
          (c_eval (coreCommand (L.vk k) j aenv : BaseCom (L.v "dim")) rho) =
        forgetRest (L.v "dim") (allRecs (L.vk k) (j + 1) ++ E) (superOf (L.v "dim") S a
          (fun x ↦ L.mlab (arrAt aenv "Tanf") (sp x) (x0 x) (y x) (Function.update jv k (j + 1))
            (some j))) := by
  have G := LG.geo k hk
  have hcp : ∀ jw, (some j : Option Nat) = some jw → jw < L.v "W1" := fun jw h ↦
    (Option.some.inj h) ▸ hj
  set tanf := arrAt aenv "Tanf" with htanf
  -- the master label is lane `k`'s copied window label over itself
  have hview (x : ι) : L.mlab tanf (sp x) (x0 x) (y x) jv (some j) =
      copyAct (L.vk k) j (lab (L.vk k) tanf (L.mlab tanf (sp x) (x0 x) (y x) jv (some j))
        (x0 x k) (y x) j) := by
    have e := mlab_view L LG tanf (sp x) (x0 x) (y x) jv (some j) hcp k hk
    unfold LaneSys.laneLab at e
    rw [hjv] at e
    exact e.symm
  have he' : forgetRest (L.vk k "dim") (allRecs (L.vk k) j ++ E) rho =
      forgetRest (L.vk k "dim") (allRecs (L.vk k) j ++ E) (superOf (L.vk k "dim") S a
        (fun x ↦ copyAct (L.vk k) j (lab (L.vk k) (arrAt aenv "Tanf")
          (L.mlab tanf (sp x) (x0 x) (y x) jv (some j)) (x0 x k) (y x) j))) := by
    rw [← funext hview]; exact he
  obtain ⟨h1, h2⟩ := window_core F (L.ck c k) (L.vk k) (L.ck_values c hv k) G aenv j
    (by simpa using! hj) fb (by simpa using! hfb k hk) (by simpa using! hfbc k hk) E
    (fun w hw ↦ by simpa [LaneSys.stride_vk] using! hE w hw) S a
    (fun x ↦ L.mlab tanf (sp x) (x0 x) (y x) jv (some j)) (fun x ↦ x0 x k) y
    (fun x hx q hq ↦ mlab_high L LG tanf (sp x) (x0 x) (y x) jv (some j) (hsp x hx) q
      (by simpa using! hq))
    rho hpos he'
  refine ⟨h1, ?_⟩
  refine h2.trans ?_
  congr 2
  funext x
  have e := mlab_move L LG tanf (sp x) (x0 x) (y x) jv (some j) hcp k hk (j + 1)
  unfold LaneSys.laneLab at e
  rw [Function.update_self] at e
  exact e

theorem perm_swap3 (A B R : List Nat) : (B ++ (A ++ R)).Perm (A ++ (B ++ R)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right R

include LG in
/-- a record of the lanes' window records is in its lane's band -/
theorem lrec_band (j : Nat) (hj : j < L.v "W1") (n k' : Nat) (w : Nat)
    (hw : w ∈ allRecs (L.vk k') (jvAt j n k')) (hk' : k' < L.K) :
    L.rc k' ≤ w ∧ w < L.rc k' + L.v "W1" * recordStride L.v := by
  have G := LG.geo k' hk'
  have h := (mem_allRecs (L.vk k') G _ w).mp hw
  simp only [LaneSys.vk_cb, LaneSys.stride_vk] at h
  have hjv : jvAt j n k' ≤ L.v "W1" := by unfold jvAt; split_ifs <;> omega
  have := Nat.mul_le_mul_right (recordStride L.v) hjv
  constructor <;> omega

include LG F hv hfb hfbc in
/-- one window's lane cores: from every lane at window `j` to every lane at window `j + 1`,
each lane's window-`j` records forgotten -/
theorem lane_cores (j : Nat) (hj : j < L.v "W1") (B : List Nat)
    (hB : ∀ w ∈ B, w < L.v "dim" ∧ fb ≤ w ∧
      ∀ k, k < L.K → (w < L.rc k ∨ L.rc k + L.v "W1" * recordStride L.v ≤ w))
    {ι : Type} (S : Finset ι) (a : ι → ℂ) (sp : ι → Nat → Bool) (x0 : ι → Nat → Nat)
    (y : ι → Nat) (hsp : ∀ x ∈ S, ∀ q, L.v "dim" ≤ q → sp x q = false)
    (rho : DensityMat (L.v "dim")) (hpos : rho.PosSemidef)
    (he : forgetRest (L.v "dim") (B ++ L.lrecs j 0) rho =
      forgetRest (L.v "dim") (B ++ L.lrecs j 0) (superOf (L.v "dim") S a
        (fun x ↦ L.mlab (arrAt aenv "Tanf") (sp x) (x0 x) (y x) (jvAt j 0) (some j)))) :
    ∀ n, n ≤ L.K → (c_eval (L.laneCores j aenv n) rho).PosSemidef ∧
      forgetRest (L.v "dim") (B ++ L.lrecs j n) (c_eval (L.laneCores j aenv n) rho) =
        forgetRest (L.v "dim") (B ++ L.lrecs j n) (superOf (L.v "dim") S a
          (fun x ↦ L.mlab (arrAt aenv "Tanf") (sp x) (x0 x) (y x) (jvAt j n) (some j)))
  | 0, _ => ⟨hpos, he⟩
  | n + 1, hn => by
    obtain ⟨hp, he'⟩ := lane_cores j hj B hB S a sp x0 y hsp rho hpos he n (by omega)
    have hnr : n ∈ List.range L.K := List.mem_range.mpr (by omega)
    have hnd := List.nodup_range (n := L.K)
    set f := fun k ↦ allRecs (L.vk k) (jvAt j n k) with hf
    set g := fun k ↦ allRecs (L.vk k) (jvAt j (n + 1) k) with hg
    set R := ((List.range L.K).erase n).flatMap f with hR
    have hfn : f n = allRecs (L.vk n) j := by simp only [hf, jvAt, lt_irrefl, ite_false]
    have hgn : g n = allRecs (L.vk n) (j + 1) := by simp only [hg, jvAt, Nat.lt_succ_self, ite_true]
    have hRg : ((List.range L.K).erase n).flatMap g = R :=
      (flatMap_congr_erase _ hnd n g f (fun k' _ hne ↦ by
        simp only [hf, hg, jvAt]
        by_cases h : k' < n
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)])).trans rfl
    have hP0 : (B ++ L.lrecs j n).Perm (allRecs (L.vk n) j ++ (B ++ R)) := by
      unfold LaneSys.lrecs
      refine ((flatMap_erase _ hnd n hnr f).append_left B).trans ?_
      rw [hfn]
      exact perm_swap3 _ _ _
    have hP1 : (B ++ L.lrecs j (n + 1)).Perm (allRecs (L.vk n) (j + 1) ++ (B ++ R)) := by
      unfold LaneSys.lrecs
      refine ((flatMap_erase _ hnd n hnr g).append_left B).trans ?_
      rw [hgn, hRg]
      exact perm_swap3 _ _ _
    have hE : ∀ w ∈ B ++ R, w < L.v "dim" ∧ fb ≤ w ∧
        (w < L.rc n ∨ L.rc n + L.v "W1" * recordStride L.v ≤ w) := by
      intro w hw
      rcases List.mem_append.mp hw with h | h
      · obtain ⟨h1, h2, h3⟩ := hB w h
        exact ⟨h1, h2, h3 n (by omega)⟩
      · obtain ⟨k', hk'm, hw'⟩ := List.mem_flatMap.mp h
        have hk'K : k' < L.K := List.mem_range.mp (List.mem_of_mem_erase hk'm)
        have hne : k' ≠ n := fun e ↦ (hnd.mem_erase_iff.mp (e ▸ hk'm)).1 rfl
        have hb := lrec_band L LG j hj n k' w hw' hk'K
        have := rec_dim L LG k' hk'K
        have := hfbc k' hk'K
        exact ⟨by omega, by omega, other_band L LG n k' (by omega) hk'K hne w hb⟩
    have he0 : forgetRest (L.v "dim") (allRecs (L.vk n) j ++ (B ++ R))
        (c_eval (L.laneCores j aenv n) rho) =
        forgetRest (L.v "dim") (allRecs (L.vk n) j ++ (B ++ R)) (superOf (L.v "dim") S a
          (fun x ↦ L.mlab (arrAt aenv "Tanf") (sp x) (x0 x) (y x) (jvAt j n) (some j))) := by
      rw [← forgetRest_perm (L.v "dim") hP0, ← forgetRest_perm (L.v "dim") hP0]
      exact he'
    obtain ⟨h1, h2⟩ := lane_step L LG F c hv aenv fb hfb hfbc j hj n (by omega) (B ++ R) hE S a
      sp x0 y (jvAt j n) (by simp [jvAt]) hsp _ hp he0
    have hupd : Function.update (jvAt j n) n (j + 1) = jvAt j (n + 1) := by
      funext k
      by_cases h : k = n
      · subst h; simp [jvAt]
      · rw [Function.update_of_ne h]
        simp only [jvAt]
        by_cases h' : k < n
        · rw [ite_eq_left h', ite_eq_left (by omega)]
        · rw [ite_eq_right h', ite_eq_right (by omega)]
    rw [L.laneCores_succ]
    refine ⟨h1, ?_⟩
    refine ((forgetRest_perm (L.v "dim") hP1 _).trans h2).trans ?_
    rw [forgetRest_perm (L.v "dim") hP1, hupd]

end Cores

#verify_clean lane_step
#verify_clean lane_cores

end FormalRV.Audit.Gidney2025Fixed.Lanes
