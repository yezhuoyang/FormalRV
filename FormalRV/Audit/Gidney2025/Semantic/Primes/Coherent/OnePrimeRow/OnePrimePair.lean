import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.OnePrimeRow.OnePrimeLower2
import FormalRV.Audit.Gidney2025.Semantic.Primes.Coherent.Callees.HoareOnePrimeTools

/-!
# The framed `gOnePrime` row on a pair of members

This module states the framed `gOnePrime` row on a pair of its members (`op_pair`): polarized over its
amplitude table, the lowered body moves the pair of input labels to the pair of output labels once this
prime's records are forgotten. It first shows that the row's requirement reads no amplitude table
(`oprow_amp_free`) and that the member encoding `oEnc` is injective (`oEnc_inj`).
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

namespace FormalRV.Audit.Gidney2025.OnePrimeFramed

open HoareDlogTables (Tables)
open scoped BigOperators ComplexOrder
open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang (ArrEnv)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.QParamSpec.BasisForget (mem_restWires)
open ResourceProof (gDefs)
open HoareOnePrimeCoherent (famCol family_pair)

/-! ### A requirement reads no amplitude table -/

theorem sb_nil : ∀ e : SExpr, Subst.sb [] e = e := by
  intro e
  induction e using SExpr.recAll with
  | var s => rfl
  | app f as ih =>
      simp only [Subst.sb, Subst.sbL_eq]
      congr 1
      conv_rhs => rw [← List.map_id as]
      exact List.map_congr_left ih
  | appFun f as x ih ihx =>
      simp only [Subst.sb, Subst.sbL_eq, ihx]
      congr 1
      conv_rhs => rw [← List.map_id as]
      exact List.map_congr_left ih
  | lit _ | pi | iota => rfl
  | neg a ih | sqrt a ih | log2 a ih | exp a ih | sin a ih | cos a ih | isqrt a ih
  | ilog2 a ih | floorE a ih | idx _ a ih | amp _ a ih => simp only [Subst.sb, ih]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb
  | fdiv a b iha ihb | mod a b iha ihb | pow a b iha ihb | shr a b iha ihb
  | max a b iha ihb | min a b iha ihb | xor a b iha ihb | omega a b iha ihb
  | sum _ a b iha ihb | prod _ a b iha ihb => simp only [Subst.sb, iha, ihb]
  | bandRead _ lo hi st ihl ihh ihs => simp only [Subst.sb, ihl, ihh, ihs]
  | iteCmp _ l r a b ihl ihr iha ihb => simp only [Subst.sb, ihl, ihr, iha, ihb]

theorem sbP_nil : ∀ P : SProp', Subst.sbP [] P = P := by
  intro P
  induction P with
  | tt | ff => rfl
  | cmp op l r => simp only [Subst.sbP, sb_nil]
  | not p ih => simp only [Subst.sbP, ih]
  | and l r ihl ihr | or l r ihl ihr | imp l r ihl ihr | iff l r ihl ihr =>
      simp only [Subst.sbP, ihl, ihr]
  | allLt v bd bo ih | exLt v bd bo ih => simp only [Subst.sbP, sb_nil, ih]
  | allAmp a bo ih => simp only [Subst.sbP, ih]

theorem envOK_nil : Subst.envOK gDefs [] = true := by decide

/-- an amplitude-free requirement holds alike at every amplitude table -/
theorem holds_ampC (F : Nat) (c : Ctx) (α : ℕ → ℂ) (P : SProp')
    (hok : Subst.okP gDefs [] [] [] P = true) :
    SProp'.holds gDefs F (ampC c α) P ↔ SProp'.holds gDefs F c P := by
  have h := Subst.holds_sbP gDefs [] [] [] F (fun c1 c2 ↦ Subst.Ag [] c1 c2) envOK_nil
    (fun _ _ hi ↦ hi) (fun _ _ _ x t hx ↦ by simp at hx)
    (fun _ _ hi j _ z ↦ hi.withVar j z) P hok c (ampC c α) ⟨fun _ _ ↦ rfl, rfl, rfl⟩
  rw [sbP_nil] at h
  exact h

theorem oprow_amp_free : Subst.okP gDefs [] [] [] oprow.requires = true := by decide

/-! ### The member pair -/

/-- this prime's forgotten records -/
def oR (v : String → Nat) : List Nat :=
  (List.range (v "dim")).filter
    (fun q ↦ decide ((v "cb" ≤ q ∧ q < v "cb" + pW v) ∨ (rb v ≤ q ∧ q < rb v + rs v)))

/-- a member's amplitude index -/
def oEnc (v : String → Nat) (x : Nat × Nat × Nat) : Nat :=
  x.1 + 2 ^ v "dim" * (x.2.1 + 2 ^ v "m" * x.2.2)

theorem oEnc_inj (v : String → Nat) (p q : Nat × Nat × Nat) (hp : p ∈ OS v) (hq : q ∈ OS v)
    (h : oEnc v p = oEnc v q) : p = q := by
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  rw [mem_OS] at hp hq
  simp only [oEnc] at h hp hq
  have hd := Nat.two_pow_pos (v "dim")
  have hm := Nat.two_pow_pos (v "m")
  have e1 : p1 = q1 := by
    have := congrArg (· % 2 ^ v "dim") h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1, Nat.mod_eq_of_lt hq.1] using! this
  have e2 : p2 + 2 ^ v "m" * p3 = q2 + 2 ^ v "m" * q3 := by
    have := congrArg (· / 2 ^ v "dim") h
    simpa [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hp.1, Nat.div_eq_of_lt hq.1] using! this
  have e3 : p2 = q2 := by
    have := congrArg (· % 2 ^ v "m") e2
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.2.1, Nat.mod_eq_of_lt hq.2.1] using! this
  have e4 : p3 = q3 := by
    have := congrArg (· / 2 ^ v "m") e2
    simpa [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hp.2.1, Nat.div_eq_of_lt hq.2.1] using! this
  rw [e1, e3, e4]

section pair
variable (F : Nat) (c : Ctx) (TB : Tables) (v : String → Nat) (aenv : ArrEnv) (tb : Nat → Nat)
  (hv : ∀ s, c.lookupVar s = (v s : ℂ))
  (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
  (hb : ∀ n, c.lookupArr "Tbar" n = (tb n : ℂ)) (hT : TB.At c)
  (hr : SProp'.holds gDefs (unitFuel F v) c oprow.requires)
include hv hT hr

omit hv hT in
theorem hr_amp (α : ℕ → ℂ) : SProp'.holds gDefs (unitFuel F v) (ampC c α) oprow.requires :=
  (holds_ampC _ c α _ oprow_amp_free).mpr hr

/-- the `ensures` leaves exactly this prime's records unnamed -/
theorem out_rest (α : ℕ → ℂ) :
    restWires (v "dim") (Ket.wires gDefs (unitFuel F v) (ampC c α) (ofam oOut)) = oR v := by
  have N := unit_num F c v hv hr
  have h2 := unitFuel_two F v
  have hva : ∀ s, (ampC c α).lookupVar s = (v s : ℂ) := fun s ↦ hv s
  have hra := hr_amp F c v hr α
  have g := N.geo
  have := g.rb_top; have := g.recTop_dim
  have hb' := one_prime_band v g; have hrb := rb_ge' v g
  unfold restWires oR
  refine List.filter_congr (fun q hq ↦ ?_)
  rw [List.mem_range] at hq
  simp only [decide_eq_decide]
  constructor
  · intro hno
    by_contra hin
    apply hno
    refine ofam_wires_of _ h2 _ v hva hra oOut q ?_
    exact (oOut_mem _ (ampC c α) v hva N (0, 0, 0) (by omega) q).mpr ⟨hq, fun h ↦ hin (Or.inl h),
      fun h ↦ hin (Or.inr h)⟩
  · intro hin hm
    obtain ⟨x, hx⟩ := ofam_wires_sub _ h2 _ v hva hra oOut q hm
    have := ((oOut_mem _ (ampC c α) v hva N x (by omega) q).mp hx).2
    rcases hin with h | h
    · exact this.1 h
    · exact this.2 h

/-- the `assumes` family column -/
theorem in_col (α : ℕ → ℂ) :
    Ket.toVec gDefs (unitFuel F v) (ampC c α) (v "dim") (ofam oIn) =
      famCol (v "dim") (OS v) (oEnc v) (L0 TB v (dAf TB v)) α := by
  have N := unit_num F c v hv hr
  obtain ⟨hp, -, -⟩ := op_p _ (unitFuel_two F v) c TB v hv hT hr
  have hva : ∀ s, (ampC c α).lookupVar s = (v s : ℂ) := fun s ↦ hv s
  rw [ofam_vector _ _ v hva oIn oIn_basis]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [in_basis _ (ampC c α) TB v hva hT N x (by have := fuel_room F c v hv hr; omega)
    ((mem_OS v x).mp hx).1, ← L0_eq TB v N hp x]
  simp only [oamp, oEnc, ampC_lookup]

/-- the `ensures` family column -/
theorem out_col (α : ℕ → ℂ) :
    Ket.toVec gDefs (unitFuel F v) (ampC c α) (v "dim") (ofam oOut) =
      famCol (v "dim") (OS v) (oEnc v) (outLabel TB v) α := by
  have N := unit_num F c v hv hr
  obtain ⟨hp, -, -⟩ := op_p _ (unitFuel_two F v) c TB v hv hT hr
  have hva : ∀ s, (ampC c α).lookupVar s = (v s : ℂ) := fun s ↦ hv s
  rw [ofam_vector _ _ v hva oOut oOut_basis]
  refine Finset.sum_congr rfl (fun x hx ↦ ?_)
  rw [out_basis _ (ampC c α) TB v hva hT (by omega) N x (fuel_room F c v hv hr) ((mem_OS v x).mp hx).1
    (op_trunc_pos _ (unitFuel_two F v) c v hv hr)]
  simp only [oamp, oEnc, ampC_lookup, outLabel]

include ht hb in
/-- the framed `gOnePrime` row on a pair of its members -/
theorem op_pair (p q : Nat × Nat × Nat) (hp : p ∈ OS v) (hq : q ∈ OS v) :
    forgetRest (v "dim") (oR v) (c_eval (bodyR TB v aenv tb)
        (outerOf (v "dim") (L0 TB v (dAf TB v) p) (L0 TB v (dAf TB v) q))) =
      forgetRest (v "dim") (oR v) (outerOf (v "dim") (outLabel TB v p) (outLabel TB v q)) := by
  refine family_pair oprow gDefs (unitFuel F v) (v "dim") (ampC c) (bodyR TB v aenv tb)
    { ket := ofam oIn } { ket := ofam oOut } (oR v) oprow_assumes oprow_ensures rfl rfl (OS v)
    (oEnc v) (fun p hp q hq ↦ oEnc_inj v p q hp hq) (L0 TB v (dAf TB v)) (outLabel TB v) (in_col F c TB v hv hT hr)
    (out_col F c TB v hv hT hr) (out_rest F c TB v hv hT hr) (fun α ↦ ?_) p q hp hq
  intro ρ hρ
  rw [bodyR_eval]
  exact op_blockAt F (ampC c α) TB v aenv tb (fun s ↦ hv s) (fun n ↦ ht n) (fun n ↦ hb n) hT
    (hr_amp F c v hr α) ρ hρ

end pair

end FormalRV.Audit.Gidney2025.OnePrimeFramed
