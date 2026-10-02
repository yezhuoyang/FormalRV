import FormalRV.QParamSpecPPM.SSAReservation

/-! Check records in the circuit returned by the actual allocator, including preparation
reset records. The view only classifies explicit measurement destinations; it does not
allocate, rename, or infer a fresh destination from a resource count. -/

set_option autoImplicit false

namespace FormalRV.QParamSpecPPM.CircuitRecordSSA

open FormalRV.Shor.Program.GateLang FormalRV.QParamPPM

def site (mb : Nat) (r : GExpr) : CSite :=
  match r with
  | .add (.lit b) i => if b = mb then ⟨i, .m⟩ else ⟨r, .c⟩
  | _ => ⟨r, .c⟩

def view (mb : Nat) : Circ → QParamPPMAST
  | .measure _ r => .measP [] (site mb r)
  | .seq a b => .app (view mb a) (view mb b)
  | .ite p a b => .ite p (view mb a) (view mb b)
  | .cif _ b | .ctrl _ b | .embed _ b => view mb b
  | .forRange v lo hi b => .forRange v lo hi (view mb b)
  | .forRangeH v lo hi b => .forRangeH v lo hi (view mb b)
  | .forRangeDown v hi b => .forRangeDown v hi (view mb b)
  | _ => .nop

/-- Reserved explicit measurement destinations, including skipped branches. -/
def writes (env : VarEnv) (ae : ArrEnv) : Circ → List Nat
  | .measure _ r => [r.eval env ae]
  | .seq a b | .ite _ a b => writes env ae a ++ writes env ae b
  | .cif _ b | .ctrl _ b | .embed _ b => writes env ae b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (List.range (hi.eval env ae - lo.eval env ae)).flatMap
        (fun k ↦ writes ((v, lo.eval env ae + k) :: env) ae b)
  | .forRangeDown v hi b => (List.range (hi.eval env ae)).reverse.flatMap
      (fun k ↦ writes ((v, k) :: env) ae b)
  | _ => []

def tag (env : VarEnv) (ae : ArrEnv) (s : CSite) : Nat ⊕ Nat :=
  match s.reg with
  | .c => .inl (s.idx.eval env ae)
  | .m => .inr (s.idx.eval env ae)

def tags (mb : Nat) (env : VarEnv) (ae : ArrEnv) : Circ → List (Nat ⊕ Nat)
  | .measure _ r => [tag env ae (site mb r)]
  | .seq a b | .ite _ a b => tags mb env ae a ++ tags mb env ae b
  | .cif _ b | .ctrl _ b | .embed _ b => tags mb env ae b
  | .forRange v lo hi b | .forRangeH v lo hi b =>
      (List.range (hi.eval env ae - lo.eval env ae)).flatMap
        (fun k ↦ tags mb ((v, lo.eval env ae + k) :: env) ae b)
  | .forRangeDown v hi b => (List.range (hi.eval env ae)).reverse.flatMap
      (fun k ↦ tags mb ((v, k) :: env) ae b)
  | _ => []

def select (r : SSAReservation.Register) : Nat ⊕ Nat → Option Nat
  | .inl n => if r = .c then some n else none
  | .inr n => if r = .m then some n else none

def physical (mb : Nat) : Nat ⊕ Nat → Nat
  | .inl n => n
  | .inr n => mb + n

theorem site_value (mb : Nat) (env : VarEnv) (ae : ArrEnv) (r : GExpr) :
    physical mb (tag env ae (site mb r)) = r.eval env ae := by
  cases r <;> try rfl
  rename_i a b
  cases a <;> try rfl
  rename_i n
  by_cases h : n = mb
  · subst n; simp [site, tag, physical, nexpr_eval]
  · simp [site, h, tag, physical]

theorem tags_writes (mb : Nat) (env : VarEnv) (ae : ArrEnv) (c : Circ) :
    (tags mb env ae c).map (physical mb) = writes env ae c := by
  induction c generalizing env with
  | measure q r => simp [tags, writes, site_value]
  | seq a b iha ihb | ite p a b iha ihb => simp [tags, writes, iha, ihb]
  | cif r b ih | ctrl r b ih | embed r b ih => exact ih env
  | forRange v lo hi b ih | forRangeH v lo hi b ih | forRangeDown v hi b ih =>
    simp only [tags, writes, List.map_flatMap]
    congr 1
    funext k
    exact ih _
  | _ => rfl

private theorem filterMap_flatMap {α β γ : Type} (xs : List α) (f : α → List β)
    (g : β → Option γ) : (xs.flatMap f).filterMap g = xs.flatMap (fun x ↦ (f x).filterMap g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem view_writes (mb : Nat) (env : VarEnv) (ae : ArrEnv) (c : Circ)
    (r : SSAReservation.Register) :
    SSAReservation.writes r env ae (view mb c) = (tags mb env ae c).filterMap (select r) := by
  induction c generalizing env with
  | measure q dst =>
    cases hs : site mb dst with
    | mk idx reg =>
      cases reg <;> cases r <;>
        simp [view, tags, hs, tag, select, SSAReservation.writes, SSAReservation.destination]
  | seq a b iha ihb | ite p a b iha ihb =>
    simp [view, tags, SSAReservation.writes, iha, ihb]
  | cif q b ih | ctrl q b ih | embed q b ih => exact ih env
  | forRange v lo hi b ih | forRangeH v lo hi b ih | forRangeDown v hi b ih =>
    simp only [view, tags, SSAReservation.writes, filterMap_flatMap]
    congr 1
    funext k
    exact ih _
  | _ => simp [view, tags, SSAReservation.writes, SSAReservation.destination]

private theorem physical_nodup (mb : Nat) (xs : List (Nat ⊕ Nat))
    (hc : (xs.filterMap (select .c)).Nodup) (hm : (xs.filterMap (select .m)).Nodup)
    (hbound : ∀ n ∈ xs.filterMap (select .c), n < mb) :
    (xs.map (physical mb)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases x with
    | inl n =>
      change (n :: xs.filterMap (select .c)).Nodup at hc
      change (xs.filterMap (select .m)).Nodup at hm
      rw [List.nodup_cons] at hc
      change ∀ k ∈ n :: xs.filterMap (select .c), k < mb at hbound
      have hn : n < mb := hbound n (List.mem_cons_self ..)
      refine List.nodup_cons.mpr
        ⟨?_, ih hc.2 hm (fun k hk ↦ hbound k (List.mem_cons_of_mem n hk))⟩
      intro hn'
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hn'
      cases y with
      | inl k =>
        have hk : k = n := he
        subst k
        exact hc.1 (List.mem_filterMap.mpr ⟨.inl n, hy, rfl⟩)
      | inr k => simp only [physical] at he; omega
    | inr n =>
      change (xs.filterMap (select .c)).Nodup at hc
      change (n :: xs.filterMap (select .m)).Nodup at hm
      rw [List.nodup_cons] at hm
      change ∀ k ∈ xs.filterMap (select .c), k < mb at hbound
      refine List.nodup_cons.mpr ⟨?_, ih hc hm.2 hbound⟩
      intro hn'
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hn'
      cases y with
      | inl k =>
        have hk := hbound k (List.mem_filterMap.mpr ⟨.inl k, hy, rfl⟩)
        simp only [physical] at he; omega
      | inr k =>
        have hk : k = n := by simpa [physical] using he
        subst k
        exact hm.1 (List.mem_filterMap.mpr ⟨.inr n, hy, rfl⟩)

/-- Existing namespace SSA checks imply uniqueness of actual physical record destinations.
The public-output ceiling proves separation from the private record pool. -/
theorem distinct (mb cb : Nat) (env : VarEnv) (ae : ArrEnv) (c : Circ)
    (hm : SSAReservation.conditions .m env ae 0 (view mb c))
    (hc : SSAReservation.conditions .c env ae cb (view mb c))
    (hfit : cb + (SSAReservation.width .c (view mb c)).eval env ae ≤ mb) :
    (writes env ae c).Nodup := by
  have pm := SSAReservation.conditions_sound .m (view mb c) env ae 0 hm
  have pc := SSAReservation.conditions_sound .c (view mb c) env ae cb hc
  rw [view_writes] at pm pc
  rw [← tags_writes mb env ae c]
  exact physical_nodup mb _ pc.1 pm.1 (fun n hn ↦ (pc.2 n hn).2.trans_le hfit)

/-- Capacity is checked against the destinations of actual circuit measurements. -/
theorem bounded (mb cb capacity : Nat) (env : VarEnv) (ae : ArrEnv) (c : Circ)
    (hm : SSAReservation.conditions .m env ae 0 (view mb c))
    (hc : SSAReservation.conditions .c env ae cb (view mb c))
    (hpublic : cb + (SSAReservation.width .c (view mb c)).eval env ae ≤ mb)
    (hprivate : mb + (SSAReservation.width .m (view mb c)).eval env ae ≤ capacity) :
    ∀ r ∈ writes env ae c, r < capacity := by
  have pm := SSAReservation.conditions_sound .m (view mb c) env ae 0 hm
  have pc := SSAReservation.conditions_sound .c (view mb c) env ae cb hc
  rw [view_writes] at pm pc
  intro r hr
  rw [← tags_writes mb env ae c] at hr
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  cases t with
  | inl n =>
    have hn := (pc.2 n (List.mem_filterMap.mpr ⟨.inl n, ht, rfl⟩)).2
    change n < capacity
    omega
  | inr n =>
    have hn := (pm.2 n (List.mem_filterMap.mpr ⟨.inr n, ht, rfl⟩)).2
    change mb + n < capacity
    omega

#verify_clean site_value
#verify_clean tags_writes
#verify_clean view_writes
#verify_clean distinct
#verify_clean bounded

end FormalRV.QParamSpecPPM.CircuitRecordSSA
