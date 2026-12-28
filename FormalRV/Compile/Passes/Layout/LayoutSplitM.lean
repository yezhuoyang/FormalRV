import FormalRV.Compile.Passes.Layout.LayoutSplit
import FormalRV.Compile.Passes.Layout.LayoutBridgeM
import FormalRV.Compile.Passes.Layout.LayoutDeriveM

/-!
# S6 and S7 as functions, over a family table

`resolve` and `resolve_sound` (every result is a `Resolves fams` derivation); `collect` and `alloc`
with one protocol per surgery (`π : ProtocolM`, as `derive`), and `alloc_sound` (every result is an
`Allocates fams π ck` derivation).  The resolution steps that read no data family and allocation's
label table are those of `LayoutSplit`.
-/

set_option autoImplicit false

namespace FormalRV.Compile.Passes.LayoutM

open FormalRV.QParamPPM (CSite)
open FormalRV.QParamQEC.Syntax
open FormalRV.QEC.Parametric (IdxExpr)
open FormalRV.Shor.Program.GateLang (GPred VarEnv ArrEnv)
open FormalRV.Symbolic (NExpr Poly)
open FormalRV.Compile.Passes.Select (TUnit Quart cczPorts cczRecords VProg VLeaf Operand rvDatabase
  toffPorts toffRecords toffVLeaves toffV leavesV)
open FormalRV.Compile.Passes.QecSemantics (Env surgeryBlock)
open FormalRV.Compile.Passes.Conv (ce eval_ce)
open FormalRV.Compile.Passes.Layout
open FormalRV.Compile.Passes.Resolve (Def PDef DEntry DPEntry RExport ROperand RRead RLeaf RProg
  Live RSum RRec RState dlookup dplookup)
open FormalRV.Compile.Passes.Split
open FormalRV.Compile.Passes.Allocate
  (Interp CallInfo bandOf blockOf toTarget toFactor toSel liveFV ASum
  AState exportBandOK)
open FormalRV.Compile.PreparationExecution (arity)

/-! ## §1. Resolution -/

variable (fams : List String) (rsums : String → Option RSum) (C : IdxExpr)
  (rd : FormalRV.PPM.Prog.PKind → Bool)

def resolveBase (F : List Fact) (Δ : RState) (n : Nat) : VLeaf → ROut
  | .readout e kind dst =>
      match dplookup e Δ.ports with
      | none => none
      | some p =>
          if srcFree e && srcFree dst.idx then
            some (.leaf (.readout p kind dst Δ.next (decide (dst.reg ∈ Δ.mirror))),
              { Δ with recs := .bound dst (.leaf Δ.next) :: Δ.recs, ports := .mask e :: Δ.ports
                       next := Δ.next + 1 }, n)
          else none
  | .measure ops dst =>
      match rtarget fams Δ.ports ops with
      | none => none
      | some rops =>
          if opsFree ops && srcFree dst.idx then
            some (.leaf (.measure rops dst Δ.next (decide (dst.reg ∈ Δ.mirror))),
              { Δ with recs := .bound dst (.leaf Δ.next) :: Δ.recs, next := Δ.next + 1 }, n)
          else none
  | .frame ops =>
      match rtarget fams Δ.ports ops with
      | none => none
      | some rops => if opsFree ops then some (.leaf (.frame rops), Δ, n) else none
  | .condFrame s ops =>
      match rtarget fams Δ.ports ops with
      | none => none
      | some rops =>
          if opsFree ops && srcFree s.idx then
            if s.reg ∈ Δ.mirror then some (.leaf (.condFrame (.src s.reg s.idx) rops), Δ, n)
            else
              match dlookup F s Δ.recs with
              | none => none
              | some d => some (.leaf (.condFrame (.bits d) rops), Δ, n)
          else none
  | .prepare sp slot =>
      if srcFree slot then some (.leaf (.prepare sp slot Δ.next), Δ.afterPrep sp slot, n) else none
  | .fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =>
      if decide (c.lfam ∈ fams) && decide (t.lfam ∈ fams) &&
          opsFree [.data c, .data t, .port a₀ .z, .port a₁ .z, .port a₂ .z] &&
          [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ srcFree r.idx) &&
          (sdistinct r₀ r₁ && sdistinct r₂ r₃ && sdistinct r₄ r₅) &&
          (pdistinct a₀ a₁ && pdistinct a₀ a₂ && pdistinct a₁ a₂) &&
          decide (c.lkind = .z ∧ t.lkind = (match g with | .cx => .x | .cz => .z)) &&
          [r₀, r₁, r₂, r₃, r₄, r₅].all (fun r ↦ !Δ.mirror.contains r.reg) then
        some (.leaf (.fused g c [t]),
          { Δ with recs := [r₀, r₁, r₂, r₃, r₄, r₅].map .barrier ++ Δ.recs
                   ports := [a₀, a₁, a₂].map .mask ++ Δ.ports }, n)
      else none
  | .fusedH c t h₁ p h₂ =>
      if decide (c.lfam ∈ fams) && decide (t.lfam ∈ fams) && opsFree [.data c, .data t] &&
          (h₁.ports ++ p.ports ++ h₂.ports).all srcFree &&
          (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ srcFree r.idx) &&
          [h₁, p, h₂].all (fun h ↦
            sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) &&
          [h₁, p, h₂].all (fun h ↦
            pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) &&
          decide (c.lkind = .z ∧ t.lkind = .z) &&
          (h₁.records ++ p.records ++ h₂.records).all (fun r ↦ !Δ.mirror.contains r.reg) then
        some (.leaf (.fused .cz c [t]),
          { Δ with recs := (h₁.records ++ p.records ++ h₂.records).map .barrier ++ Δ.recs
                   ports := (h₁.ports ++ p.ports ++ h₂.ports).map .mask ++ Δ.ports }, n)
      else none
  | .fusedPair c t u p a₃ r₆ r₇ =>
      if decide (c.lfam ∈ fams) && decide (t.lfam ∈ fams) && decide (u.lfam ∈ fams) &&
          opsFree [.data c, .data t, .data u] && (p.ports ++ [a₃]).all srcFree &&
          (p.records ++ [r₆, r₇]).all (fun r ↦ srcFree r.idx) &&
          (sdistinct p.r₀ p.r₁ && sdistinct p.r₂ p.r₃ && sdistinct p.r₄ p.r₅ && sdistinct r₆ r₇) &&
          decide (c.lkind = .z ∧ t.lkind = .x ∧ u.lkind = .x) &&
          (p.records ++ [r₆, r₇]).all (fun r ↦ !Δ.mirror.contains r.reg) then
        some (.leaf (.fused .cx c [t, u]),
          { Δ with recs := (p.records ++ [r₆, r₇]).map .barrier ++ Δ.recs
                   ports := (p.ports ++ [a₃]).map .mask ++ Δ.ports }, n)
      else none
  | .ccz a b c us ns =>
      if decide (a.lfam ∈ fams) && decide (b.lfam ∈ fams) && decide (c.lfam ∈ fams) &&
          opsFree [.data a, .data b, .data c] && (cczPorts us ns).all srcFree &&
          (cczRecords us ns).all (fun r ↦ srcFree r.idx) && sdistinctAll (cczRecords us ns) &&
          decide (a.lkind = .z ∧ b.lkind = .z ∧ (c.lkind = .z ∨ c.lkind = .x)) &&
          decide (us.length = 7 ∧ ns.length = 3) &&
          (cczRecords us ns).all (fun r ↦ !Δ.mirror.contains r.reg) then
        some (.leaf (.ccz a b c),
          { Δ with recs := (cczRecords us ns).map .barrier ++ Δ.recs
                   ports := (cczPorts us ns).map .mask ++ Δ.ports }, n)
      else none
  | .hadamard q _ h =>
      if decide (q.lfam ∈ fams) && opsFree [.data q] && h.ports.all srcFree &&
          h.records.all (fun r ↦ srcFree r.idx) &&
          (sdistinct h.r₀ h.r₁ && sdistinct h.r₂ h.r₃ && sdistinct h.r₄ h.r₅) &&
          (pdistinct h.a₀ h.a₁ && pdistinct h.a₀ h.a₂ && pdistinct h.a₁ h.a₂) &&
          decide (q.lkind = .z) &&
          h.records.all (fun r ↦ !Δ.mirror.contains r.reg) then
        some (.leaf (.had q),
          { Δ with recs := h.records.map .barrier ++ Δ.recs
                   ports := h.ports.map .mask ++ Δ.ports }, n)
      else none
  | .rotate ng ops exp magic al ah cl ch =>
      match rtarget fams Δ.ports ops with
      | none => none
      | some rops =>
          if opsFree ops && srcFree exp then
            some (.leaf (.rotate ng rops exp magic al ah cl ch), Δ, n)
          else none
  | .toffoli _ _ _ _ _ _ _ _ _ => none

/-- Leaves in sequence, resolved as `resolve` resolves `leavesV`. -/
def resolveLeaves : List VLeaf → RRecF
  | [] => fun _ Δ n ↦ some (.skip, Δ, n)
  | l :: ls => resolveSeq (fun F Δ n ↦ resolveBase fams F Δ n l) (resolveLeaves ls)

/-- R-Toffoli: ppmc’s `CCX` pattern fused, resolved as its program `toffV` with the quarters'
ports of the kinds `rd` reads out read out (`Readout.toffVR`); afterwards the pattern’s records
are barriers and its ports masks. -/
def resolveToff (a b t : LFactor) (pre : Option Quart) (x₁ : Quart) (us : List TUnit)
    (ns : List Quart) (x₂ : Quart) (post : Option Quart) (F : List Fact) (Δ : RState) (n : Nat) :
    ROut :=
  if decide (a.lfam ∈ fams) && decide (b.lfam ∈ fams) && decide (t.lfam ∈ fams) &&
      opsFree [.data a, .data b, .data t] && (toffPorts pre x₁ us ns x₂ post).all srcFree &&
      (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ srcFree r.idx) &&
      sdistinctAll (toffRecords pre x₁ us ns x₂ post) &&
      decide (a.lkind = .z ∧ b.lkind = .z ∧ t.lkind = .z) &&
      decide (us.length = 7 ∧ ns.length = 3) &&
      (toffRecords pre x₁ us ns x₂ post).all (fun r ↦ !Δ.mirror.contains r.reg) then
    match resolveLeaves fams (Readout.readoutLeaves rd [] (toffVLeaves a b t pre x₁ us ns x₂ post))
        F Δ n with
    | none => none
    | some (r, Δ₁, n₁) =>
        some (r, { Δ₁ with recs := (toffRecords pre x₁ us ns x₂ post).map .barrier ++ Δ.recs,
                            ports := (toffPorts pre x₁ us ns x₂ post).map .mask ++ Δ.ports }, n₁)
  else none

def resolveLeaf (F : List Fact) (Δ : RState) (n : Nat) : VLeaf → ROut
  | .toffoli a b t pre x₁ us ns x₂ post => resolveToff fams rd a b t pre x₁ us ns x₂ post F Δ n
  | l => resolveBase fams F Δ n l

/-- **S6 as a function.** -/
def resolve : List Fact → RState → Nat → VProg → ROut
  | _, Δ, n, .skip => some (.skip, Δ, n)
  | F, Δ, n, .seq a b =>
      resolveSeq (fun F Δ n ↦ resolve F Δ n a) (fun F Δ n ↦ resolve F Δ n b) F Δ n
  | F, Δ, n, .leaf l => resolveLeaf fams rd F Δ n l
  | F, Δ, n, .guard s b => resolveGuard rsums s b (fun F Δ n ↦ resolve F Δ n b) F Δ n
  | F, Δ, n, .ite p a b =>
      resolveIte rsums C p a b (fun F Δ n ↦ resolve F Δ n a) (fun F Δ n ↦ resolve F Δ n b) F Δ n
  | F, Δ, n, .forRange v lo hi b =>
      resolveFor rsums C v lo hi b (fun F Δ n ↦ resolve F Δ n b) F Δ n
  | F, Δ, n, .forDown v hi b => resolveDown rsums C v hi b (fun F Δ n ↦ resolve F Δ n b) F Δ n
  | F, Δ, n, .call g args δ => resolveCall rsums C g args δ F Δ n

/-! ## §2. Resolution is sound -/

def RSound (v : VProg) (rf : RRecF) : Prop :=
  ∀ F Δ n r Δ' n', rf F Δ n = some (r, Δ', n') → Resolves fams rsums C F Δ v r Δ'

theorem resolveSeq_sound {a b : VProg} {ra rb : RRecF} (ha : RSound fams rsums C a ra)
    (hb : RSound fams rsums C b rb) : RSound fams rsums C (.seq a b) (resolveSeq ra rb) := by
  intro F Δ n r Δ' n' h
  unfold resolveSeq at h
  split at h
  · cases h
  · rename_i ra' Δ₁ n₁ h₁
    split at h
    · cases h
    · rename_i rb' Δ₂ n₂ h₂
      cases h
      exact .seq (ha _ _ _ _ _ _ h₁) (hb _ _ _ _ _ _ h₂)

theorem resolveBase_sound (l : VLeaf) :
    RSound fams rsums C (.leaf l) (fun F Δ n ↦ resolveBase fams F Δ n l) := by
  intro F Δ n r Δ' n' h
  cases l with
  | ccz a b c us ns =>
      simp only [resolveBase] at h
      split_ifs at h with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨haf, hbf⟩, hcf⟩, hfree⟩, hpfree⟩, hrec⟩, hdist⟩, hkind⟩, hlen⟩, hmir⟩ := hc
      cases h
      exact .ccz haf hbf hcf hfree hpfree hrec hdist hkind hlen hmir
  | fused g c t a₀ a₁ a₂ r₀ r₁ r₂ r₃ r₄ r₅ =>
      simp only [resolveBase] at h
      split_ifs at h with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨hcf, htf⟩, hfree⟩, hrec⟩, hdist⟩, hports⟩, hkind⟩, hmir⟩ := hc
      cases h
      exact .fused hcf htf hfree hrec (by simpa only [Bool.and_eq_true] using hdist)
        (by simpa only [Bool.and_eq_true] using hports) hkind hmir
  | fusedH c t h₁ p h₂ =>
      simp only [resolveBase] at h
      split_ifs at h with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcf, htf⟩, hfree⟩, hpfree⟩, hrec⟩, hdist⟩, hports⟩, hkind⟩, hmir⟩ := hc
      cases h
      exact .fusedH hcf htf hfree hpfree hrec hdist hports hkind hmir
  | fusedPair c t u p a₃ r₆ r₇ =>
      simp only [resolveBase] at h
      split_ifs at h with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hcf, htf⟩, huf⟩, hfree⟩, hpfree⟩, hrec⟩, hdist⟩, hkind⟩, hmir⟩ := hc
      cases h
      exact .fusedPair hcf htf huf hfree hpfree hrec
        (by simpa only [Bool.and_eq_true] using hdist) hkind hmir
  | hadamard q xFirst h' =>
      simp only [resolveBase] at h
      split_ifs at h with hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨⟨⟨⟨hqf, hfree⟩, hpfree⟩, hrec⟩, hdist⟩, hports⟩, hkind⟩, hmir⟩ := hc
      cases h
      exact .hadamard hqf hfree hpfree hrec (by simpa only [Bool.and_eq_true] using hdist)
        (by simpa only [Bool.and_eq_true] using hports) hkind hmir
  | readout e kind dst =>
      simp only [resolveBase] at h
      split at h
      · cases h
      · rename_i p hp
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases h
          exact .readout (by simp [rtarget, hp]) hc.1 hc.2
        · cases h
  | measure ops dst =>
      simp only [resolveBase] at h
      split at h
      · cases h
      · rename_i rops ht
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases h
          exact .measure ht hc.1 hc.2
        · cases h
  | frame ops =>
      simp only [resolveBase] at h
      split at h
      · cases h
      · rename_i rops ht
        split at h
        · rename_i hc
          cases h
          exact .frame ht hc
        · cases h
  | condFrame s ops =>
      simp only [resolveBase] at h
      split at h
      · cases h
      · rename_i rops ht
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          split at h
          · rename_i hm
            cases h
            exact .condFrameSrc ht hc.1 hc.2 hm
          · split at h
            · cases h
            · rename_i d hread
              cases h
              exact .condFrame ht hc.1 hc.2 hread
        · cases h
  | prepare sp slot =>
      simp only [resolveBase] at h
      split at h
      · rename_i hs
        cases h
        exact .prepare hs
      · cases h
  | rotate ng ops exp magic al ah cl ch =>
      simp only [resolveBase] at h
      split at h
      · cases h
      · rename_i rops ht
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases h
          exact .rotate ht hc.1 hc.2
        · cases h
  | toffoli => simp [resolveBase] at h

theorem resolveLeaves_sound : ∀ ls : List VLeaf,
    RSound fams rsums C (leavesV ls) (resolveLeaves fams ls)
  | [] => by
      intro F Δ n r Δ₂ n₂ h
      simp only [resolveLeaves, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .skip
  | l :: ls => resolveSeq_sound fams rsums C (resolveBase_sound fams rsums C l)
      (resolveLeaves_sound ls)

theorem resolveToff_sound (a b t : LFactor) (pre : Option Quart) (x₁ : Quart) (us : List TUnit)
    (ns : List Quart) (x₂ : Quart) (post : Option Quart) :
    RSound fams rsums C (.leaf (.toffoli a b t pre x₁ us ns x₂ post))
      (resolveToff fams rd a b t pre x₁ us ns x₂ post) := by
  intro F Δ n r Δ₂ n₂ h
  unfold resolveToff at h
  split_ifs at h with hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, ht⟩, hfree⟩, hpfree⟩, hrec⟩, hdist⟩, hkind⟩, hlen⟩, hmir⟩ := hc
  split at h
  · cases h
  · rename_i r₁ Δ₁ n₁ h₁
    cases h
    exact .toffoli ha hb ht hfree hpfree hrec hdist hkind hlen hmir
      (resolveLeaves_sound fams rsums C _ _ _ _ _ _ _ h₁)

theorem resolveLeaf_sound (l : VLeaf) :
    RSound fams rsums C (.leaf l) (fun F Δ n ↦ resolveLeaf fams rd F Δ n l) := by
  cases l with
  | toffoli a b t pre x₁ us ns x₂ post => exact resolveToff_sound fams rsums C rd _ _ _ _ _ _ _ _ _
  | _ => exact resolveBase_sound fams rsums C _

theorem resolveGuard_sound {s : CSite} {b : VProg} {rb : RRecF}
    (hb : RSound fams rsums C b rb) :
    RSound fams rsums C (.guard s b) (resolveGuard rsums s b rb) := by
  intro F Δ n r Δ' n' h
  unfold resolveGuard at h
  split at h
  · rename_i hs
    split at h
    · rename_i hm
      split at h
      · cases h
      · rename_i r₁ Δ₁ n₁ h₁
        cases h
        exact .guardSrc hs hm (hb _ _ _ _ _ _ h₁)
    · split at h
      · cases h
      · rename_i d hread
        split at h
        · cases h
        · rename_i r₁ Δ₁ n₁ h₁
          cases h
          exact .guard hs hread (hb _ _ _ _ _ _ h₁)
  · cases h

theorem resolveBranch_sound {p : GPred} {a b : VProg} {ra rb : RRecF}
    (ha : RSound fams rsums C a ra) (hb : RSound fams rsums C b rb) :
    RSound fams rsums C (.ite p a b) (resolveBranch rsums C p a b ra rb) := by
  intro F Δ n r Δ' n' h
  unfold resolveBranch at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨hg, hgv⟩, hev⟩, hgvF⟩, hevF⟩, hgvC⟩, hevC⟩ := hc
    split at h
    · cases h
    · rename_i r₁ Δ₁ n₁ h₁
      split at h
      · cases h
      · rename_i r₂ Δ₂ n₂ h₂
        cases h
        exact .ite (bracket p) _ _ (bracket_eval p) hg hgv hev (not_mem_of_contains hgvF)
          (not_mem_of_contains hevF) (not_mem_of_contains hgvC) (not_mem_of_contains hevC)
          (ha _ _ _ _ _ _ h₁) (hb _ _ _ _ _ _ h₂)
  · cases h

theorem resolveIte_sound {p : GPred} {a b : VProg} {ra rb : RRecF}
    (ha : RSound fams rsums C a ra) (hb : RSound fams rsums C b rb) :
    RSound fams rsums C (.ite p a b) (resolveIte rsums C p a b ra rb) := by
  intro F Δ n r Δ' n' h
  unfold resolveIte at h
  split at h
  · rename_i h1
    cases hra : ra F Δ n with
    | none => simp [hra] at h
    | some res =>
        obtain ⟨r₁, Δ₁, n₁⟩ := res
        simp only [hra, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .iteTrue (fun σ aenv ↦ by
          have := bracket_eval p σ aenv
          rw [ce_lit_eval h1] at this
          by_contra hne
          simp [hne] at this) (ha _ _ _ _ _ _ hra)
  · split at h
    · rename_i _ h0
      cases hrb : rb F Δ n with
      | none => simp [hrb] at h
      | some res =>
          obtain ⟨r₁, Δ₁, n₁⟩ := res
          simp only [hrb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .iteFalse (fun σ aenv ↦ by
            have := bracket_eval p σ aenv
            rw [ce_lit_eval h0] at this
            by_contra hne
            simp only [Bool.not_eq_false] at hne
            simp [hne] at this) (hb _ _ _ _ _ _ hrb)
    · exact resolveBranch_sound fams rsums C ha hb _ _ _ _ _ _ h

theorem finishRFor_sound {v : String} {lo hi : IdxExpr} {b : VProg} {rb : RRecF}
    (hb : RSound fams rsums C b rb) {F : List Fact} {Δ : RState} {n : Nat} {ex : List RExport}
    (hvd : v ≠ rvDatabase) (hlo : srcFree lo = true) (hhi : srcFree hi = true)
    (hvlo : v ∉ lo.freeVars []) (hvhi : v ∉ hi.freeVars []) (hvF : v ∉ factsFV F)
    (hvC : v ∉ C.freeVars []) {res : ROut}
    (hres : ∀ rb' Δb n₁, res = some (rb', Δb, n₁) →
      rb (.range v lo hi :: F) (Δ.tripX rsums b (Resolve.rfamTrip ex lo v)) n = some (rb', Δb, n₁))
    {r : RProg} {Δ' : RState} {n' : Nat}
    (h : finishRFor rsums v lo hi b Δ ex res = some (r, Δ', n')) :
    Resolves fams rsums C F Δ (.forRange v lo hi b) r Δ' := by
  unfold finishRFor at h
  split at h
  · cases h
  · rename_i rb' Δb n₁
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      cases h
      exact .forRange ex hvd hlo hhi hvlo hvhi hvF hvC (hb _ _ _ _ _ _ (hres _ _ _ rfl)) hc.1 hc.2
        (atLeastOnce lo hi) (fun h env ↦ atLeastOnce_sound h env)
    · cases h

theorem resolveFor_sound {v : String} {lo hi : IdxExpr} {b : VProg} {rb : RRecF}
    (hb : RSound fams rsums C b rb) :
    RSound fams rsums C (.forRange v lo hi b) (resolveFor rsums C v lo hi b rb) := by
  intro F Δ n r Δ' n' h
  unfold resolveFor at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hvd⟩, hvlo⟩, hvhi⟩, hvF⟩, hvC⟩ := hc
    have hsnd : ∀ (ex : List RExport) (res : ROut),
        (∀ rb' Δb n₁, res = some (rb', Δb, n₁) →
          rb (.range v lo hi :: F) (Δ.tripX rsums b (Resolve.rfamTrip ex lo v)) n =
            some (rb', Δb, n₁)) → ∀ (r : RProg) (Δ' : RState) (n' : Nat),
        finishRFor rsums v lo hi b Δ ex res = some (r, Δ', n') →
          Resolves fams rsums C F Δ (.forRange v lo hi b) r Δ' :=
      fun ex res hres r Δ' n' h' ↦
      finishRFor_sound fams rsums C hb hvd hlo hhi (not_mem_of_contains hvlo)
        (not_mem_of_contains hvhi) (not_mem_of_contains hvF) (not_mem_of_contains hvC) hres h'
    split at h
    · cases h
    · rename_i r₀ Δ₀ n₀ h₀
      have hplain : ∀ rb' Δb n₁, some (r₀, Δ₀, n₀) = some (rb', Δb, n₁) →
          rb (.range v lo hi :: F) (Δ.tripX rsums b (Resolve.rfamTrip [] lo v)) n =
            some (rb', Δb, n₁) := fun _ _ _ he ↦ by rw [h₀, he]
      simp only at h
      split at h
      · exact hsnd [] _ hplain _ _ _ h
      · split at h
        · rename_i res hr
          cases h
          exact hsnd _ _ (fun _ _ _ he ↦ he) _ _ _ hr
        · exact hsnd [] _ hplain _ _ _ h
  · cases h

theorem resolveDown_sound {v : String} {hi : IdxExpr} {b : VProg} {rb : RRecF}
    (hb : RSound fams rsums C b rb) :
    RSound fams rsums C (.forDown v hi b) (resolveDown rsums C v hi b rb) := by
  intro F Δ n r Δ' n' h
  unfold resolveDown at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hhi, hvd⟩, hk⟩, hkhi⟩, hvhi⟩, hvk⟩, hvF⟩, hkF⟩, hvC⟩, hkC⟩ := hc
    split at h
    · cases h
    · rename_i r₁ Δb n₁ h₁
      cases h
      exact .forDown hvd hk hhi (not_mem_of_contains hkhi) (not_mem_of_contains hvhi) hvk
        (not_mem_of_contains hvF) (not_mem_of_contains hkF) (not_mem_of_contains hvC)
        (not_mem_of_contains hkC) (hb _ _ _ _ _ _ h₁) (atLeastOnce (.lit 0) hi)
        (fun h env ↦ by have := atLeastOnce_sound h env; simpa using this)
  · cases h

theorem resolveCall_sound (g : String) (args : List IdxExpr) (δ : IdxExpr) :
    RSound fams rsums C (.call g args δ) (fun F Δ n ↦ resolveCall rsums C g args δ F Δ n) := by
  intro F Δ n r Δ' n' h
  simp only [resolveCall] at h
  split at h
  · cases h
  · rename_i sg hsg
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hlen, hargs⟩, hδ⟩, hmir⟩ := hc
      split at h
      · rename_i ri hri
        cases h
        unfold rselfRec at hri
        split at hri
        · rename_i ri' hrec
          split at hri
          · rename_i hok
            simp only [Option.some.injEq] at hri
            subst hri
            simp only [Bool.and_eq_true] at hok
            exact .selfCall hsg hrec hlen hargs hδ
              (fun env hF ↦ rselfRankOK_sound C hok.2 env (rankNZ_sound hok.1 env hF))
              (fun env hF ↦ rankNZ_sound hok.1 env hF) hmir
          · cases hri
        · cases hri
      · split at h
        · rename_i hr
          cases h
          exact .call hsg hlen hargs hδ (fun env _ ↦ rrankOK_sound C hr env) hmir
        · cases h
    · cases h

/-- **`resolve` is sound**: every result is a `Resolves` derivation. -/
theorem resolve_sound : ∀ v : VProg,
    RSound fams rsums C v (fun F Δ n ↦ resolve fams rsums C rd F Δ n v)
  | .skip => by
      intro F Δ n r Δ' n' h
      simp only [resolve, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact .skip
  | .seq a b => by
      simp only [resolve]
      exact resolveSeq_sound fams rsums C (resolve_sound a) (resolve_sound b)
  | .leaf l => by
      simp only [resolve]
      exact resolveLeaf_sound fams rsums C rd l
  | .guard s b => by
      simp only [resolve]
      exact resolveGuard_sound fams rsums C (resolve_sound b)
  | .ite p a b => by
      simp only [resolve]
      exact resolveIte_sound fams rsums C (resolve_sound a) (resolve_sound b)
  | .forRange v lo hi b => by
      simp only [resolve]
      exact resolveFor_sound fams rsums C (resolve_sound b)
  | .forDown v hi b => by
      simp only [resolve]
      exact resolveDown_sound fams rsums C (resolve_sound b)
  | .call g args δ => by
      simp only [resolve]
      exact resolveCall_sound fams rsums C g args δ

/-! ## §3. Allocation -/

section alloc

variable (π : ProtocolM) (ck : String → Nat) (asums : String → Option ASum)

/-- A layout without checks, recording each label's cursors: the probe that measures a loop's
pitch, and the first pass that finds a unit's interpretation. -/
def collect (base : Interp) : Table → AState → RProg → Option (AState × Table)
  | t, Γ, .skip => some (Γ, t)
  | t, Γ, .seq a b =>
      match collect base t Γ a with
      | none => none
      | some (Γ₁, t₁) => collect base t₁ Γ₁ b
  | t, Γ, .leaf (.measure ops _ l _) =>
      some (⟨Γ.cur.advance (π.at (toTarget (interpOf asums base t) ops))
        (reserveE π ck (toTarget (interpOf asums base t) ops)), Γ.blk + 1⟩,
        { t with leaf := (l, Γ.cur.selector (π.at (toTarget (interpOf asums base t) ops))) ::
        t.leaf })
  | t, Γ, .leaf (.readout _ kind _ l _) =>
      match π.base.readout kind with
      | some w => some (⟨{ Γ.cur with records := .add Γ.cur.records (.lit w) }, Γ.blk⟩,
          { t with leaf := (l, Γ.cur.readoutBand w) :: t.leaf })
      | none => none
  | t, Γ, .leaf (.frame _) => some (Γ, t)
  | t, Γ, .leaf (.condFrame _ _) => some (Γ, t)
  | t, Γ, .leaf (.fused _ c fs) =>
      match π.base.readout .z with
      | some w => some (⟨Γ.cur.fused₄M (π.at [c, ancillaFactor Γ.cur.logical .z])
        (π.at (ancillaFactor Γ.cur.logical .x :: fs))
        (reserveE π ck [c, ancillaFactor Γ.cur.logical .z])
        (reserveE π ck (ancillaFactor Γ.cur.logical .x :: fs)) w, Γ.blk + 2⟩, t)
      | none => none
  | t, Γ, .leaf (.ccz a b c) =>
      match π.base.readout .x, π.base.readout .z with
      | some wx, some wz =>
          some (⟨(cczPlanM π.at (fun t ↦ (widthE π ck t, reserveE π ck t)) a b c Γ.cur Γ.blk
            wx wz).2, Γ.blk + 9⟩, t)
      | _, _ => none
  | t, Γ, .leaf (.had q) =>
      match π.base.readout .z with
      | some w => some (⟨Γ.cur.had₅M (π.at [q.asX, ancillaFactor Γ.cur.logical .z]) (π.at [q])
        (π.at [ancillaFactor Γ.cur.logical .x, q.asX])
        (reserveE π ck [q.asX, ancillaFactor Γ.cur.logical .z]) (reserveE π ck [q])
        (reserveE π ck [ancillaFactor Γ.cur.logical .x, q.asX]) w, Γ.blk + 3⟩, t)
      | none => none
  | t, Γ, .leaf (.prepare sp _ l) =>
      some (⟨{ Γ.cur with logical := .add Γ.cur.logical (.lit (arity sp)) }, Γ.blk⟩,
        { t with prep := (l, Γ.cur.logical) :: t.prep })
  | t, Γ, .leaf (.rotate _ _ _ _ _ ah _ ch) =>
      some (⟨{ Γ.cur with phys := .add Γ.cur.phys ah, records := .add Γ.cur.records ch }, Γ.blk⟩, t)
  | t, Γ, .guard _ b => collect base t Γ b
  | t, Γ, .ite _ _ _ _ a b =>
      match collect base t Γ a with
      | none => none
      | some (Γ₁, t₁) => collect base t₁ Γ₁ b
  | t, Γ, .iteLit a => collect base t Γ a
  | t, Γ, .forRange v lo hi _ _ b =>
      match collect base t Γ b with
      | none => none
      | some (Γp, _) =>
          match boundCursors v lo hi (cCursors (Γp.cur.since Γ.cur)) with
          | none => none
          | some W =>
              match collect base t ⟨Γ.cur.shift (.sub (.var v) lo) W, Γ.blk⟩ b with
              | none => none
              | some (Γb, tb) => some (⟨Γ.cur.shift (.sub hi lo) W, Γb.blk⟩, tb)
  | t, Γ, .forDown v kv hi _ b =>
      match collect base t Γ b with
      | none => none
      | some (Γp, _) =>
          match boundCursors v (.lit 0) hi (cCursors (Γp.cur.since Γ.cur)) with
          | none => none
          | some W =>
              match collect base t ⟨Γ.cur.shift (.var kv) W, Γ.blk⟩ b with
              | none => none
              | some (Γb, tb) => some (⟨Γ.cur.shift hi W, Γb.blk⟩, tb)
  | t, Γ, .call g args δ k self =>
      match asums g with
      | none => none
      | some sg =>
          if self then
            match sg.recur with
            | some ri => some (⟨Γ.cur.plus (ri.reservation (callSubst sg.params args δ)), Γ.blk⟩, t)
            | none => none
          else
            some (⟨Γ.cur.plus (sg.finish.inst (callSubst sg.params args δ)), Γ.blk⟩,
              { t with call := (k, (Γ.cur.records, Γ.cur.logical, g)) :: t.call })

/-- **S7 as a function**: a layout against the interpretation `interpOf base t`, checking every
premise of `Allocates`.  A loop's pitch is measured by a `collect` probe from the loop's
cursors. -/
def alloc (base : Interp) (t : Table) : AState → RProg → Option (Prog × AState)
  | Γ, .skip => some (.skip, Γ)
  | Γ, .seq a b =>
      match alloc base t Γ a with
      | none => none
      | some (qa, Γ₁) =>
          match alloc base t Γ₁ b with
          | none => none
          | some (qb, Γ₂) => some (.seq qa qb, Γ₂)
  | Γ, .leaf (.measure ops dst l store) =>
      let target := toTarget (interpOf asums base t) ops
      if (interpOf asums base t).leaf l = Γ.cur.selector (π.at target) then
        some (if store then
            .seq (surgeryBlock target (Γ.cur.merged (π.at target) target Γ.blk)
              (.lit (π.at target).rounds)
                (Γ.cur.syndrome (widthE π ck target))
                (Γ.cur.parent (π.at target) (widthE π ck target)))
              (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.selector (π.at target)) 0)))
          else surgeryBlock target (Γ.cur.merged (π.at target) target Γ.blk)
            (.lit (π.at target).rounds)
              (Γ.cur.syndrome (widthE π ck target))
              (Γ.cur.parent (π.at target) (widthE π ck target)),
          ⟨Γ.cur.advance (π.at target) (reserveE π ck target), Γ.blk + 1⟩)
      else none
  | Γ, .leaf (.readout p kind dst l store) =>
      match π.base.readout kind with
      | none => none
      | some w =>
          if 0 < w ∧ (interpOf asums base t).leaf l = Γ.cur.readoutBand w then
            some (if store then
                .seq (readoutBlock (toFactor (interpOf asums base t) (.port p kind))
                  (Γ.cur.readoutBand w))
                  (.stmt (.storeSrc dst.reg dst.idx (.bits .cRec (Γ.cur.readoutBand w) 0)))
              else readoutBlock (toFactor (interpOf asums base t) (.port p kind))
                (Γ.cur.readoutBand w),
              ⟨{ Γ.cur with records := .add Γ.cur.records (.lit w) }, Γ.blk⟩)
          else none
  | Γ, .leaf (.fused _ c fs) =>
      match π.base.readout .z with
      | none => none
      | some w =>
          if 0 < w then
            some (fusedBlockM (π.at [c, ancillaFactor Γ.cur.logical .z])
              (π.at (ancillaFactor Γ.cur.logical .x :: fs)) c fs Γ.cur Γ.blk
              (widthE π ck [c, ancillaFactor Γ.cur.logical .z])
                (reserveE π ck [c, ancillaFactor Γ.cur.logical .z])
                (widthE π ck (ancillaFactor Γ.cur.logical .x :: fs))
                (reserveE π ck (ancillaFactor Γ.cur.logical .x :: fs)) w,
              ⟨Γ.cur.fused₄M (π.at [c, ancillaFactor Γ.cur.logical .z])
                (π.at (ancillaFactor Γ.cur.logical .x :: fs))
                (reserveE π ck [c, ancillaFactor Γ.cur.logical .z])
                (reserveE π ck (ancillaFactor Γ.cur.logical .x :: fs)) w, Γ.blk + 2⟩)
          else none
  | Γ, .leaf (.ccz a b c) =>
      match π.base.readout .x with
      | none => none
      | some wx =>
          match π.base.readout .z with
          | none => none
          | some wz =>
              if 0 < wx ∧ 0 < wz then
                some ((cczPlanM π.at (fun t ↦ (widthE π ck t, reserveE π ck t)) a b c Γ.cur
                    Γ.blk wx wz).1,
                  ⟨(cczPlanM π.at (fun t ↦ (widthE π ck t, reserveE π ck t)) a b c Γ.cur Γ.blk
                    wx wz).2, Γ.blk + 9⟩)
              else none
  | Γ, .leaf (.had q) =>
      match π.base.readout .z with
      | none => none
      | some w =>
          if 0 < w then
            some (hadBlockM (π.at [q.asX, ancillaFactor Γ.cur.logical .z]) (π.at [q])
              (π.at [ancillaFactor Γ.cur.logical .x, q.asX]) q Γ.cur Γ.blk
                (widthE π ck [q.asX, ancillaFactor Γ.cur.logical .z])
                (reserveE π ck [q.asX, ancillaFactor Γ.cur.logical .z])
                (widthE π ck [q]) (reserveE π ck [q])
                (widthE π ck [ancillaFactor Γ.cur.logical .x, q.asX])
                (reserveE π ck [ancillaFactor Γ.cur.logical .x, q.asX]) w,
              ⟨Γ.cur.had₅M (π.at [q.asX, ancillaFactor Γ.cur.logical .z]) (π.at [q])
                (π.at [ancillaFactor Γ.cur.logical .x, q.asX])
                (reserveE π ck [q.asX, ancillaFactor Γ.cur.logical .z]) (reserveE π ck [q])
                (reserveE π ck [ancillaFactor Γ.cur.logical .x, q.asX]) w, Γ.blk + 3⟩)
          else none
  | Γ, .leaf (.frame ops) => some (.stmt (.frame (toTarget (interpOf asums base t) ops)), Γ)
  | Γ, .leaf (.condFrame r ops) =>
      some (.stmt (.condFrame [toSel (interpOf asums base t) r]
        (toTarget (interpOf asums base t) ops)), Γ)
  | Γ, .leaf (.prepare sp _ l) =>
      if (interpOf asums base t).prep l = Γ.cur.logical then
        some (.seq (.stmt (.alloc .logical (Γ.cur.prepBand sp)))
          (.stmt (prepStmt sp (Γ.cur.prepBand sp))),
          ⟨{ Γ.cur with logical := .add Γ.cur.logical (.lit (arity sp)) }, Γ.blk⟩)
      else none
  | Γ, .leaf (.rotate ng ops exp magic al ah cl ch) =>
      some (.stmt (.ppmRot (Γ.cur.rotSpec π.base ng (toTarget (interpOf asums base t) ops) exp magic
        al ah cl ch)),
        ⟨{ Γ.cur with phys := .add Γ.cur.phys ah, records := .add Γ.cur.records ch }, Γ.blk⟩)
  | Γ, .guard r b =>
      match alloc base t Γ b with
      | none => none
      | some (q, Γ₁) => some (.guard [toSel (interpOf asums base t) r] q, Γ₁)
  | Γ, .ite g gv ev live a b =>
      if !(Γ.cur.freeVars ++ liveFV (interpOf asums base t) live).contains gv then
        match alloc base t Γ a with
        | none => none
        | some (qa, Γ₁) =>
            if !(Γ₁.cur.freeVars ++ liveFV (interpOf asums base t) live).contains ev &&
                !Γ₁.cur.freeVars.contains gv then
              match alloc base t Γ₁ b with
              | none => none
              | some (qb, Γ₂) =>
                  if !Γ₂.cur.freeVars.contains ev then
                    some (.seq (.forRange gv (.lit 0) g qa)
                      (.forRange ev (.lit 0) (.sub (.lit 1) g) qb), Γ₂)
                  else none
            else none
      else none
  | Γ, .iteLit a => alloc base t Γ a
  | Γ, .forRange v lo hi ex live b =>
      if !(Γ.cur.freeVars ++ liveFV (interpOf asums base t) live).contains v then
        match collect π ck asums (interpOf asums base t) Table.empty Γ b with
        | none => none
        | some (Γp, _) =>
            match boundCursors v lo hi (cCursors (Γp.cur.since Γ.cur)) with
            | none => none
            | some W =>
                if !W.freeVars.contains v then
                  match alloc base t ⟨Γ.cur.shift (.sub (.var v) lo) W, Γ.blk⟩ b with
                  | none => none
                  | some (qb, Γb) =>
                      if ex.all (exportBandOK (interpOf asums base t) v) &&
                          pitchOK (Γ.cur.shift (.sub (.var v) lo) W) Γb.cur
                            (cCursors (Γp.cur.since Γ.cur)) then
                        some (.forRange v lo hi qb, ⟨Γ.cur.shift (.sub hi lo) W, Γb.blk⟩)
                      else none
                else none
      else none
  | Γ, .forDown v kv hi live b =>
      if !(Γ.cur.freeVars ++ liveFV (interpOf asums base t) live).contains v &&
          !(Γ.cur.freeVars ++ liveFV (interpOf asums base t) live).contains kv then
        match collect π ck asums (interpOf asums base t) Table.empty Γ b with
        | none => none
        | some (Γp, _) =>
            match boundCursors v (.lit 0) hi (cCursors (Γp.cur.since Γ.cur)) with
            | none => none
            | some W =>
                if !W.freeVars.contains v && !W.freeVars.contains kv then
                  match alloc base t ⟨Γ.cur.shift (.var kv) W, Γ.blk⟩ b with
                  | none => none
                  | some (qb, Γb) =>
                      if pitchOK (Γ.cur.shift (.var kv) W) Γb.cur
                        (cCursors (Γp.cur.since Γ.cur)) then
                        some (.forRange kv (.lit 0) hi
                          (.forRange v (.sub (.sub hi (.lit 1)) (.var kv))
                            (.add (.sub (.sub hi (.lit 1)) (.var kv)) (.lit 1)) qb),
                          ⟨Γ.cur.shift hi W, Γb.blk⟩)
                      else none
                else none
      else none
  | Γ, .call g args δ k self =>
      match asums g with
      | none => none
      | some sg =>
          if self then
            match sg.recur with
            | some ri =>
                some (.call g (callActualsM fams args δ Γ.cur),
                  ⟨Γ.cur.plus (ri.reservation (callSubst sg.params args δ)), Γ.blk⟩)
            | none => none
          else
            if t.call.lookup k = some (Γ.cur.records, Γ.cur.logical, g) &&
                sg.famBinders.all (fun x ↦ !(Γ.cur.records.freeVars []).contains x) then
              some (.call g (callActualsM fams args δ Γ.cur),
                ⟨Γ.cur.plus (sg.finish.inst (callSubst sg.params args δ)), Γ.blk⟩)
            else none

/-- **`alloc` is sound**: every result is an `Allocates` derivation, against the interpretation it
checked. -/
theorem alloc_sound (base : Interp) (t : Table) : ∀ (r : RProg) (Γ : AState) (q : Prog)
    (Γ' : AState), alloc fams π ck asums base t Γ r = some (q, Γ') →
      Allocates fams π ck asums (interpOf asums base t) Γ r q Γ'
  | .skip, Γ, q, Γ', h => by
      simp only [alloc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .skip
  | .seq a b, Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · cases h
      · rename_i qa Γ₁ h₁
        split at h
        · cases h
        · rename_i qb Γ₂ h₂
          cases h
          exact .seq (alloc_sound base t a _ _ _ h₁) (alloc_sound base t b _ _ _ h₂)
  | .leaf (.measure ops dst l store), Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · rename_i hl
        cases h
        exact .measure _ _ (widthE_eval π ck _) (widthE_le_reserveE π ck _) hl
      · cases h
  | .leaf (.readout p kind dst l store), Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · cases h
      · rename_i w hw
        split at h
        · rename_i hc
          cases h
          exact .readout hw hc.1 hc.2
        · cases h
  | .leaf (.fused g c fs), Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · cases h
      · rename_i w hw
        split_ifs at h with hw0
        cases h
        exact .fused _ _ _ _ (widthE_eval π ck _) (widthE_eval π ck _)
          (widthE_le_reserveE π ck _) (widthE_le_reserveE π ck _) hw hw0
  | .leaf (.ccz a b c), Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · cases h
      · rename_i wx hwx
        split at h
        · cases h
        · rename_i wz hwz
          split_ifs at h with hw0
          cases h
          exact .ccz _ (fun t ↦ widthE_eval π ck t) (fun t ↦ widthE_le_reserveE π ck t)
            hwx hwz hw0.1 hw0.2
  | .leaf (.had q), Γ, q', Γ', h => by
      simp only [alloc] at h
      split at h
      · cases h
      · rename_i w hw
        split_ifs at h with hw0
        cases h
        exact .had _ _ _ _ _ _ (widthE_eval π ck _) (widthE_eval π ck _)
          (widthE_eval π ck _) (widthE_le_reserveE π ck _)
          (widthE_le_reserveE π ck _) (widthE_le_reserveE π ck _) hw hw0
  | .leaf (.frame ops), Γ, q, Γ', h => by
      simp only [alloc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .frame
  | .leaf (.condFrame r ops), Γ, q, Γ', h => by
      simp only [alloc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .condFrame
  | .leaf (.prepare sp slot l), Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · rename_i hp
        cases h
        exact .prepare hp
      · cases h
  | .leaf (.rotate ng ops exp magic al ah cl ch), Γ, q, Γ', h => by
      simp only [alloc, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .rotate
  | .guard r b, Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · cases h
      · rename_i q₁ Γ₁ h₁
        cases h
        exact .guard (alloc_sound base t b _ _ _ h₁)
  | .ite g gv ev live a b, Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · rename_i hgv
        split at h
        · cases h
        · rename_i qa Γ₁ h₁
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true] at hc
            split at h
            · cases h
            · rename_i qb Γ₂ h₂
              split at h
              · rename_i hev
                cases h
                exact .ite (not_mem_of_contains hgv) (not_mem_of_contains hc.1)
                  (alloc_sound base t a _ _ _ h₁) (alloc_sound base t b _ _ _ h₂)
                  (not_mem_of_contains hc.2) (not_mem_of_contains hev)
              · cases h
          · cases h
      · cases h
  | .iteLit a, Γ, q, Γ', h => by
      simp only [alloc] at h
      exact .iteLit (alloc_sound base t a _ _ _ h)
  | .forRange v lo hi ex live b, Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · rename_i hv
        split at h
        · cases h
        · rename_i Γp _ _
          split at h
          · cases h
          · rename_i W hW
            split at h
            · rename_i hvW
              split at h
              · cases h
              · rename_i qb Γb hb
                split at h
                · rename_i hc
                  simp only [Bool.and_eq_true, List.all_eq_true] at hc
                  cases h
                  exact .forRange W (not_mem_of_contains hv) (not_mem_of_contains hvW)
                    (alloc_sound base t b _ _ _ hb) hc.1
                    (fun env h1 h2 ↦ within_of_bound hc.2 hW h1 h2)
                · cases h
            · cases h
      · cases h
  | .forDown v kv hi live b, Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · rename_i hvk
        simp only [Bool.and_eq_true] at hvk
        split at h
        · cases h
        · rename_i Γp _ _
          split at h
          · cases h
          · rename_i W hW
            split at h
            · rename_i hWk
              simp only [Bool.and_eq_true] at hWk
              split at h
              · cases h
              · rename_i qb Γb hb
                split at h
                · rename_i hp
                  cases h
                  exact .forDown W (not_mem_of_contains hvk.1) (not_mem_of_contains hvk.2)
                    (not_mem_of_contains hWk.1) (not_mem_of_contains hWk.2)
                    (alloc_sound base t b _ _ _ hb)
                    (fun env h1 h2 ↦ within_of_bound hp hW (Nat.zero_le _) (by omega))
                · cases h
            · cases h
      · cases h
  | .call g args δ k self, Γ, q, Γ', h => by
      simp only [alloc] at h
      split at h
      · cases h
      · rename_i sg hsg
        split at h
        · rename_i hself
          subst hself
          split at h
          · rename_i ri hri
            cases h
            exact .selfCall hsg hri
          · cases h
        · rename_i hself
          simp only [Bool.not_eq_true] at hself
          subst hself
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
            cases h
            have hsite : (interpOf asums base t).call k =
                ⟨Γ.cur.records, Γ.cur.logical, bandOf sg.interp, blockOf sg.interp⟩ := by
              simp only [interpOf, hc.1, hsg]
            exact .call hsg hsite (fun x hx ↦ not_mem_of_contains (hc.2 x hx))
          · cases h

end alloc

end FormalRV.Compile.Passes.LayoutM

open FormalRV.Compile.Passes.LayoutM in
#verify_clean resolve_sound
open FormalRV.Compile.Passes.LayoutM in
#verify_clean alloc_sound
