import FormalRV.Audit.Gidney2025.Semantic.Loops.Unloop3.Coherent.Halves.HoareUnloop3ReqFacts
import FormalRV.QParamSpec.Hoare.Coherent.CoherentPairs
import FormalRV.Audit.Gidney2025.Semantic.Readout.Graph.HoareReadoutGraphSupport

/-!
# Coherent gUnloop3Step row consumed by a caller

This module consumes the coherent `gUnloop3Step` row from a caller. From the parsed row (binders, `requires`,
`assumes`, `ensures`; the row's readers `in_vector`, `out_vector`, `out_rest` are about the parsed writers
only) at a saved reading `m`: the row on the pair of any two members (`row_members`), and on the pair of any
two labels meeting the row's cells with an accumulator below the modulus (`row_clean`, with `cells` and
`canonOf`). No gadget body is read.
-/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace FormalRV.Audit.Gidney2025.HoareUnloop3Coherent

open Matrix FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.BasisTransport (superOf_eq_ket)
open FormalRV.Shor.ProgramAdapters.CircPairRail (superOf outerOf)
open FormalRV.Shor.Program.GateLang
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open ResourceProof (gDefs)
open HoareLoop4LawNumeric (bind_values)
open HoareUnloop3StepCells (Member famIdx famEnc inLabel outLabel swOf Layout bandWidth rowFuel
  inKet outKet in_vector out_vector out_rest)
open HoareUnloop3StepLowering (flag)
open ReadoutGraphSupport (Meets)
open scoped BigOperators ComplexOrder

/-! ### The row's binder context -/

/-- The step row's context at a saved reading `m` and an amplitude table `g`. -/
def rowCtx (c : Ctx) (m : Nat) (g : Nat → ℂ) : Ctx :=
  { c.withVar "m" (m : ℂ) with amps := ("α", g) :: (c.withVar "m" (m : ℂ)).amps }

theorem rowCtx_values (c : Ctx) (w : String → Nat) (hv : ∀ s, c.lookupVar s = (w s : ℂ))
    (m : Nat) (g : Nat → ℂ) : ∀ s, (rowCtx c m g).lookupVar s = (Symbolic.Env.update w "m" m s : ℂ) :=
  fun s ↦ bind_values c w hv "m" m s

theorem rowCtx_amp (c : Ctx) (m : Nat) (g : Nat → ℂ) (n : Nat) :
    (rowCtx c m g).lookupAmp "α" n = g n := by
  simp [rowCtx, Ctx.lookupAmp]

theorem rowCtx_arr (c : Ctx) (m : Nat) (g : Nat → ℂ) (nm : String) (n : Nat) :
    (rowCtx c m g).lookupArr nm n = c.lookupArr nm n := rfl

/-- The row at one saved reading and one amplitude table, from the parsed `Block`. -/
theorem blockAt_of_block (fuel : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim)
    (hB : Block ResourceProof.gU3SReq gDefs fuel c dim C) (m : Nat) (hm : m < 2) (g : Nat → ℂ)
    (hr : SProp'.holds gDefs fuel (rowCtx c m g) ResourceProof.gU3SReq.requires) :
    BlockAt ResourceProof.gU3SReq gDefs fuel (rowCtx c m g) dim C := by
  unfold Block at hB
  rw [HoareUnloop3StepCells.draft_binders] at hB
  exact hB m (by rw [valN_toN (evalF_lit_any gDefs fuel c 2)]; exact hm) g hr

/-! ### The row's value maps do not read the saved reading's name -/

section noM
variable (w : String → Nat) (m : Nat)

theorem bm_ne (s : String) (hs : s ≠ "m") : Symbolic.Env.update w "m" m s = w s := by
  simp [Symbolic.Env.update, hs]

theorem famIdx_bm : famIdx (Symbolic.Env.update w "m" m) = famIdx w := by
  simp [famIdx, Symbolic.Env.update]

theorem famEnc_bm : famEnc (Symbolic.Env.update w "m" m) = famEnc w := by
  funext p; simp [famEnc, Symbolic.Env.update]

theorem bandWidth_bm : bandWidth (Symbolic.Env.update w "m" m) = bandWidth w := by
  simp [bandWidth, Symbolic.Env.update]

theorem inLabel_bm : inLabel (Symbolic.Env.update w "m" m) = inLabel w := by
  funext a z x y acc; simp [inLabel, Symbolic.Env.update, bandWidth, flag]

theorem outLabel_bm : outLabel (Symbolic.Env.update w "m" m) = outLabel w := by
  funext a z x y o; simp [outLabel, Symbolic.Env.update, bandWidth, flag]

theorem swOf_bm (aenv : ArrEnv) : swOf (Symbolic.Env.update w "m" m) aenv = swOf w aenv := by
  funext p
  simp [swOf, HoareUnloop3StepCells.anf1, Symbolic.Env.update]

theorem layout_bm (h : Layout w) : Layout (Symbolic.Env.update w "m" m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simpa [Symbolic.Env.update, bandWidth] using! ‹_›

end noM

/-! ### The row's member labels -/

/-- A member's entry label at saved reading `m`. -/
noncomputable def inL (w : String → Nat) (m : Nat) (p : Member) : Nat → Bool :=
  inLabel w m p.1 p.2.1 p.2.2.1 p.2.2.2

/-- A member's exit label at saved reading `m`. -/
noncomputable def outL (w : String → Nat) (aenv : ArrEnv) (m : Nat) (p : Member) : Nat → Bool :=
  outLabel w m p.1 p.2.1 p.2.2.1
    (HoareModAddBackChain.result (w "ell") (w "modulus") (swOf w aenv p))

/-- A member's phase at saved reading `m`. -/
noncomputable def ph (w : String → Nat) (aenv : ArrEnv) (m : Nat) (p : Member) : ℂ :=
  (-1 : ℂ) ^ (m * bitN (swOf w aenv p) (w "ell"))

theorem ph_zero (w : String → Nat) (aenv : ArrEnv) (p : Member) : ph w aenv 0 p = 1 := by
  simp [ph]

/-- The entry family's vector at an amplitude table. -/
noncomputable def vIn (w : String → Nat) (m : Nat) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ w "dim")) (Fin 1) ℂ :=
  ∑ p ∈ famIdx w, (LinearMap.proj (famEnc w p)).smulRight (f_to_vec (w "dim") (inL w m p))

/-- The exit family's vector at an amplitude table. -/
noncomputable def vOut (w : String → Nat) (aenv : ArrEnv) (m : Nat) :
    (Nat → ℂ) →ₗ[ℂ] Matrix (Fin (2 ^ w "dim")) (Fin 1) ℂ :=
  ∑ p ∈ famIdx w, (LinearMap.proj (famEnc w p)).smulRight
    (ph w aenv m p • f_to_vec (w "dim") (outL w aenv m p))

theorem vIn_apply (w : String → Nat) (m : Nat) (g : Nat → ℂ) :
    vIn w m g = ∑ p ∈ famIdx w, g (famEnc w p) • f_to_vec (w "dim") (inL w m p) := by
  simp [vIn, LinearMap.sum_apply]

theorem vOut_apply (w : String → Nat) (aenv : ArrEnv) (m : Nat) (g : Nat → ℂ) :
    vOut w aenv m g = ∑ p ∈ famIdx w,
      (g (famEnc w p) * ph w aenv m p) • f_to_vec (w "dim") (outL w aenv m p) := by
  simp [vOut, LinearMap.sum_apply, smul_smul]

/-- The parsed row on its whole family at one amplitude table, forgetting any wires past its
record band. -/
theorem row_family (Fs : Nat) (c : Ctx) (w : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, c.lookupVar s = (w s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hL : Layout w) (hpos : 0 < w "modulus") (m : Nat) (g : Nat → ℂ) (C : BaseCom (w "dim"))
    (hBA : BlockAt ResourceProof.gU3SReq gDefs (rowFuel Fs w) (rowCtx c m g) (w "dim") C)
    (rs : List Nat) (hrs : ∀ q ∈ HoareAddNoCarryCoherent.recs (w "cb") (bandWidth w), q ∈ rs)
    (hrsd : ∀ q ∈ rs, q < w "dim") :
    forgetRest (w "dim") rs (c_eval C (vIn w m g * (vIn w m g)ᴴ)) =
      forgetRest (w "dim") rs (vOut w aenv m g * (vOut w aenv m g)ᴴ) := by
  set cc := rowCtx c m g
  have hv' := rowCtx_values c w hv m g
  have hmm : Symbolic.Env.update w "m" m "m" = m := by simp [Symbolic.Env.update]
  have hdim : Symbolic.Env.update w "m" m "dim" = w "dim" := bm_ne w m "dim" (by decide)
  have hell : 1 ≤ Symbolic.Env.update w "m" m "ell" := by
    rw [bm_ne w m "ell" (by decide)]; have := hL.ell2; omega
  have hin : Ket.toVec gDefs (rowFuel Fs w) cc (w "dim") inKet = vIn w m g := by
    have h := in_vector (rowFuel Fs w) cc (Symbolic.Env.update w "m" m) hv'
    rw [hdim, famIdx_bm, famEnc_bm, inLabel_bm, hmm] at h
    rw [h, vIn_apply]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [rowCtx_amp]; rfl
  have hout : Ket.toVec gDefs (rowFuel Fs w) cc (w "dim") outKet = vOut w aenv m g := by
    have h := out_vector Fs cc (Symbolic.Env.update w "m" m) aenv hv'
      (fun n ↦ by rw [rowCtx_arr]; exact ht n) hell
    have hrf : rowFuel Fs (Symbolic.Env.update w "m" m) = rowFuel Fs w := by
      simp [rowFuel, Symbolic.Env.update]
    rw [hrf, hdim, famIdx_bm, famEnc_bm, outLabel_bm, swOf_bm, hmm,
      bm_ne w m "ell" (by decide), bm_ne w m "modulus" (by decide)] at h
    rw [h, vOut_apply]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    rw [rowCtx_amp]; rfl
  have hrest : restWires (w "dim") (Ket.wires gDefs (rowFuel Fs w) cc outKet) =
      HoareAddNoCarryCoherent.recs (w "cb") (bandWidth w) := by
    have h := out_rest (rowFuel Fs w) cc (Symbolic.Env.update w "m" m) hv' (layout_bm w m hL)
      (by rw [bm_ne w m "modulus" (by decide)]; exact hpos)
    rwa [hdim, bandWidth_bm, bm_ne w m "cb" (by decide)] at h
  have hA : AssertionHolds gDefs (rowFuel Fs w) cc (w "dim") ResourceProof.gU3SReq.assumes
      (vIn w m g * (vIn w m g)ᴴ) := by
    rw [HoareUnloop3StepCells.draft_assumes]
    apply satisfiesKetStab_of_eq
    rw [hin]
  have hE := hBA _ hA
  rw [HoareUnloop3StepCells.draft_ensures] at hE
  change forgetRest (w "dim") (restWires (w "dim") (Ket.wires gDefs (rowFuel Fs w) cc outKet)) _ =
    forgetRest (w "dim") (restWires (w "dim") (Ket.wires gDefs (rowFuel Fs w) cc outKet))
      (Ket.toVec gDefs (rowFuel Fs w) cc (w "dim") outKet *
        (Ket.toVec gDefs (rowFuel Fs w) cc (w "dim") outKet)ᴴ) at hE
  rw [hrest, hout] at hE
  have hfit : ∀ q ∈ HoareAddNoCarryCoherent.recs (w "cb") (bandWidth w), q < w "dim" :=
    fun q hq ↦ hrsd q (hrs q hq)
  rw [← forgetRest_absorb_subset (w "dim") _ rs hrs hfit, hE,
    forgetRest_absorb_subset (w "dim") _ rs hrs hfit]

theorem famEnc_injective (w : String → Nat) (p q : Member) (hp : p ∈ famIdx w)
    (hq : q ∈ famIdx w) (he : famEnc w p = famEnc w q) : p = q := by
  simp only [famIdx, Finset.mem_product, Finset.mem_range] at hp hq
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
  unfold famEnc at he
  have e1 : p.1 = q.1 := by
    have := congrArg (· % 2 ^ w "dim") he
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp1, Nat.mod_eq_of_lt hq1] using! this
  rw [e1] at he
  have he2 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel he)
  have e2 : p.2.1 = q.2.1 := by
    have := congrArg (· % 2 ^ w "w3") he2
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp2, Nat.mod_eq_of_lt hq2] using! this
  rw [e2] at he2
  have he3 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel he2)
  have e3 : p.2.2.1 = q.2.2.1 := by
    have := congrArg (· % 2 ^ w "w3") he3
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp3, Nat.mod_eq_of_lt hq3] using! this
  rw [e3] at he3
  have e4 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) (Nat.add_left_cancel he3)
  exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 e4))

theorem vIn_single (w : String → Nat) (m : Nat) (p : Member) (hp : p ∈ famIdx w) :
    vIn w m (Pi.single (famEnc w p) 1) = f_to_vec (w "dim") (inL w m p) := by
  rw [vIn_apply, Finset.sum_eq_single p]
  · simp
  · intro q hq hne
    rw [Pi.single_apply, ite_eq_right (fun he ↦ hne (famEnc_injective w q p hq hp he)), zero_smul]
  · intro h; exact absurd hp h

theorem vOut_single (w : String → Nat) (aenv : ArrEnv) (m : Nat) (p : Member)
    (hp : p ∈ famIdx w) :
    vOut w aenv m (Pi.single (famEnc w p) 1) =
      ph w aenv m p • f_to_vec (w "dim") (outL w aenv m p) := by
  rw [vOut_apply, Finset.sum_eq_single p]
  · simp
  · intro q hq hne
    rw [Pi.single_apply, ite_eq_right (fun he ↦ hne (famEnc_injective w q p hq hp he)), zero_mul,
      zero_smul]
  · intro h; exact absurd hp h

/-- The parsed row on the pair of any two members, with its phases. -/
theorem row_members (Fs : Nat) (c : Ctx) (w : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, c.lookupVar s = (w s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hL : Layout w) (hpos : 0 < w "modulus") (m : Nat) (C : BaseCom (w "dim"))
    (hBA : ∀ g, BlockAt ResourceProof.gU3SReq gDefs (rowFuel Fs w) (rowCtx c m g) (w "dim") C)
    (rs : List Nat) (hrs : ∀ q ∈ HoareAddNoCarryCoherent.recs (w "cb") (bandWidth w), q ∈ rs)
    (hrsd : ∀ q ∈ rs, q < w "dim") (p q : Member) (hp : p ∈ famIdx w) (hq : q ∈ famIdx w) :
    forgetRest (w "dim") rs (c_eval C (outerOf (w "dim") (inL w m p) (inL w m q))) =
      forgetRest (w "dim") rs ((ph w aenv m p * star (ph w aenv m q)) •
        outerOf (w "dim") (outL w aenv m p) (outL w aenv m q)) := by
  have hc := marginal_pair_of_pure_family C rs (vIn w m) (vOut w aenv m)
    (fun g ↦ row_family Fs c w aenv hv ht hL hpos m g C (hBA g) rs hrs hrsd)
    (Pi.single (famEnc w p) 1) (Pi.single (famEnc w q) 1)
  rw [vIn_single w m p hp, vIn_single w m q hq, vOut_single w aenv m p hp,
    vOut_single w aenv m q hq] at hc
  unfold outerOf
  rw [hc, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

/-! ### Labels meeting the row's cells -/

/-- The cells a caller's label must meet for the row at saved reading `m`: the address, product
band, helper rails 0 and 2, flag and record band clear, and the saved slot reading `m`. -/
def cells (w : String → Nat) (m : Nat) : List (Nat × Bool) :=
  (List.range (2 * w "w3")).map (fun t ↦ (w "addrBase" + t, false)) ++
  (List.range (2 ^ (2 * w "w3"))).map (fun t ↦ (w "ppBase" + t, false)) ++
  (List.range (w "ell" + 1)).map (fun k ↦ (w "helpBase" + 3 * k, false)) ++
  (List.range (w "ell" + 1)).map (fun k ↦ (w "helpBase" + 2 + 3 * k, false)) ++
  [(flag w, false)] ++
  (List.range (bandWidth w)).map (fun t ↦ (w "cb" + t, false)) ++
  [(w "cb" + w "rOff", m.testBit 0)]

/-- A label's word on a strided window of `n` wires. -/
def winW (f : Nat → Bool) (base n : Nat) : Nat := bitWord (fun i ↦ f (base + 3 * i)) n

/-- A label's row member: its register word, its two windows and its accumulator. -/
noncomputable def canonOf (w : String → Nat) (f : Nat → Bool) : Member :=
  (bitWord f (w "dim"), winW f (w "dlogBase" + 3 * (w "j" * w "w3") + 1) (w "w3"),
    winW f (w "resBase" + 3 * (w "k" * w "w3") + 1) (w "w3"),
    HoareUnloop3StepCells.accW w f)

theorem canon_mem (w : String → Nat) (f : Nat → Bool)
    (hacc : HoareUnloop3StepCells.accW w f < w "modulus") : canonOf w f ∈ famIdx w := by
  simp only [famIdx, canonOf, winW, Finset.mem_product, Finset.mem_range]
  exact ⟨bitWord_lt _ _, bitWord_lt _ _, bitWord_lt _ _, hacc⟩


/-! ### The member labels, wire by wire -/

open HoareConstAddCoherent (writeBits_ite1 writeBits_ite3 writeBits_one_ite clear_ite1 clear_ite3)
open HoareLookupWriters (clearBand)

theorem clearBand_ite1 (a n : Nat) (g : Nat → Bool) (q : Nat) :
    clearBand (strideWires a 1 n) g q = if a ≤ q ∧ q < a + n then false else g q :=
  clear_ite1 a n g q

theorem clearBand_ite3 (a n : Nat) (g : Nat → Bool) (q : Nat) :
    clearBand (strideWires a 3 n) g q =
      if a ≤ q ∧ q < a + 3 * n ∧ (q - a) % 3 = 0 then false else g q :=
  clear_ite3 a n g q

theorem clearBand_one_ite (a : Nat) (g : Nat → Bool) (q : Nat) :
    clearBand [a] g q = if q = a then false else g q := by
  by_cases h : q = a
  · subst h; simp [clearBand, setAt]
  · simp [clearBand, setAt, h]

/-- The entry label on one wire, as the parsed writers write it (last writer first). -/
theorem inLabel_ite (v : String → Nat) (m z x y acc q : Nat) :
    inLabel v m z x y acc q =
      if q = v "cb" + v "rOff" then m.testBit 0
      else if v "cb" ≤ q ∧ q < v "cb" + bandWidth v then false
      else if q = flag v then false
      else if v "helpBase" + 2 ≤ q ∧ q < v "helpBase" + 2 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 2)) % 3 = 0 then false
      else if v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 1)) % 3 = 0 then acc.testBit ((q - (v "helpBase" + 1)) / 3)
      else if v "helpBase" ≤ q ∧ q < v "helpBase" + 3 * (v "ell" + 1) ∧
          (q - v "helpBase") % 3 = 0 then false
      else if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3") then false
      else if v "addrBase" ≤ q ∧ q < v "addrBase" + 2 * v "w3" then false
      else if v "resBase" + 3 * (v "k" * v "w3") + 1 ≤ q ∧
          q < v "resBase" + 3 * (v "k" * v "w3") + 1 + 3 * v "w3" ∧
          (q - (v "resBase" + 3 * (v "k" * v "w3") + 1)) % 3 = 0 then
        y.testBit ((q - (v "resBase" + 3 * (v "k" * v "w3") + 1)) / 3)
      else if v "dlogBase" + 3 * (v "j" * v "w3") + 1 ≤ q ∧
          q < v "dlogBase" + 3 * (v "j" * v "w3") + 1 + 3 * v "w3" ∧
          (q - (v "dlogBase" + 3 * (v "j" * v "w3") + 1)) % 3 = 0 then
        x.testBit ((q - (v "dlogBase" + 3 * (v "j" * v "w3") + 1)) / 3)
      else if 0 ≤ q ∧ q < 0 + v "dim" then z.testBit (q - 0) else false := by
  simp only [inLabel, writeBits_one_ite, clearBand_ite1, clearBand_ite3, clearBand_one_ite,
    writeBits_ite1, writeBits_ite3]

/-- The exit label on one wire, as the parsed writers write it (last writer first). -/
theorem outLabel_ite (v : String → Nat) (m z x y o q : Nat) :
    outLabel v m z x y o q =
      if q = v "cb" + v "rOff" then m.testBit 0
      else if q = flag v then false
      else if v "helpBase" + 2 ≤ q ∧ q < v "helpBase" + 2 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 2)) % 3 = 0 then false
      else if v "helpBase" + 1 ≤ q ∧ q < v "helpBase" + 1 + 3 * (v "ell" + 1) ∧
          (q - (v "helpBase" + 1)) % 3 = 0 then o.testBit ((q - (v "helpBase" + 1)) / 3)
      else if v "helpBase" ≤ q ∧ q < v "helpBase" + 3 * (v "ell" + 1) ∧
          (q - v "helpBase") % 3 = 0 then false
      else if v "ppBase" ≤ q ∧ q < v "ppBase" + 2 ^ (2 * v "w3") then false
      else if v "addrBase" ≤ q ∧ q < v "addrBase" + 2 * v "w3" then false
      else if v "resBase" + 3 * (v "k" * v "w3") + 1 ≤ q ∧
          q < v "resBase" + 3 * (v "k" * v "w3") + 1 + 3 * v "w3" ∧
          (q - (v "resBase" + 3 * (v "k" * v "w3") + 1)) % 3 = 0 then
        y.testBit ((q - (v "resBase" + 3 * (v "k" * v "w3") + 1)) / 3)
      else if v "dlogBase" + 3 * (v "j" * v "w3") + 1 ≤ q ∧
          q < v "dlogBase" + 3 * (v "j" * v "w3") + 1 + 3 * v "w3" ∧
          (q - (v "dlogBase" + 3 * (v "j" * v "w3") + 1)) % 3 = 0 then
        x.testBit ((q - (v "dlogBase" + 3 * (v "j" * v "w3") + 1)) / 3)
      else if v "cb" + bandWidth v ≤ q ∧
          q < v "cb" + bandWidth v + (v "dim" - (v "cb" + bandWidth v)) then
        (z >>> (v "cb" + bandWidth v)).testBit (q - (v "cb" + bandWidth v))
      else if 0 ≤ q ∧ q < 0 + v "cb" then z.testBit (q - 0) else false := by
  simp only [outLabel, writeBits_one_ite, clearBand_ite1, clearBand_ite3, clearBand_one_ite,
    writeBits_ite1, writeBits_ite3]

theorem meets_cells (w : String → Nat) (m : Nat) (f : Nat → Bool) :
    Meets (cells w m) f ↔
      (∀ t < 2 * w "w3", f (w "addrBase" + t) = false) ∧
      (∀ t < 2 ^ (2 * w "w3"), f (w "ppBase" + t) = false) ∧
      (∀ k < w "ell" + 1, f (w "helpBase" + 3 * k) = false) ∧
      (∀ k < w "ell" + 1, f (w "helpBase" + 2 + 3 * k) = false) ∧
      f (flag w) = false ∧
      (∀ t < bandWidth w, f (w "cb" + t) = false) ∧
      f (w "cb" + w "rOff") = m.testBit 0 := by
  unfold Meets cells
  simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton]
  constructor
  · intro h
    refine ⟨fun t ht ↦ h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨t, ht, rfl⟩)))))),
      fun t ht ↦ h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨t, ht, rfl⟩)))))),
      fun k hk ↦ h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, hk, rfl⟩))))),
      fun k hk ↦ h _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, hk, rfl⟩)))),
      h _ (Or.inl (Or.inl (Or.inr rfl))),
      fun t ht ↦ h _ (Or.inl (Or.inr ⟨t, ht, rfl⟩)), h _ (Or.inr rfl)⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩ p hp
    rcases hp with ((((((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | rfl) |
      ⟨t, ht, rfl⟩) | rfl)
    · exact h1 t ht
    · exact h2 t ht
    · exact h3 k hk
    · exact h4 k hk
    · exact h5
    · exact h6 t ht
    · exact h7

/-- A label meeting the row's cells is its row member's entry label on the register. -/
theorem inL_canon (w : String → Nat) (h : Layout w) (m : Nat) (f : Nat → Bool)
    (hf : Meets (cells w m) f) (q : Nat) (hq : q < w "dim") :
    inL w m (canonOf w f) q = f q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := (meets_cells w m f).mp hf
  have := h.help_addr; have := h.addr_pp; have := h.pp_top; have := h.top_cb
  have := h.slot_above; have := h.band_top; have := h.rec_dim; have := h.slot_top
  unfold inL canonOf winW
  rw [inLabel_ite]
  unfold flag at h5 ⊢
  by_cases c1 : q = w "cb" + w "rOff"
  · rw [ite_eq_left c1, c1]; exact h7.symm
  rw [ite_eq_right c1]
  by_cases c2 : w "cb" ≤ q ∧ q < w "cb" + bandWidth w
  · rw [ite_eq_left c2]
    have := h6 (q - w "cb") (by omega)
    rw [show w "cb" + (q - w "cb") = q by omega] at this; exact this.symm
  rw [ite_eq_right c2]
  by_cases c3 : q = w "helpBase" + 3 * (w "ell" + 1) + 2
  · rw [ite_eq_left c3, c3]; exact h5.symm
  rw [ite_eq_right c3]
  by_cases c4 : w "helpBase" + 2 ≤ q ∧ q < w "helpBase" + 2 + 3 * (w "ell" + 1) ∧
      (q - (w "helpBase" + 2)) % 3 = 0
  · rw [ite_eq_left c4]
    have := h4 ((q - (w "helpBase" + 2)) / 3) (by omega)
    rw [show w "helpBase" + 2 + 3 * ((q - (w "helpBase" + 2)) / 3) = q by omega] at this
    exact this.symm
  rw [ite_eq_right c4]
  by_cases c5 : w "helpBase" + 1 ≤ q ∧ q < w "helpBase" + 1 + 3 * (w "ell" + 1) ∧
      (q - (w "helpBase" + 1)) % 3 = 0
  · rw [ite_eq_left c5]
    unfold HoareUnloop3StepCells.accW
    rw [testBit_bitWord _ _ _ (by omega)]
    congr 1; omega
  rw [ite_eq_right c5]
  by_cases c6 : w "helpBase" ≤ q ∧ q < w "helpBase" + 3 * (w "ell" + 1) ∧
      (q - w "helpBase") % 3 = 0
  · rw [ite_eq_left c6]
    have := h3 ((q - w "helpBase") / 3) (by omega)
    rw [show w "helpBase" + 3 * ((q - w "helpBase") / 3) = q by omega] at this
    exact this.symm
  rw [ite_eq_right c6]
  by_cases c7 : w "ppBase" ≤ q ∧ q < w "ppBase" + 2 ^ (2 * w "w3")
  · rw [ite_eq_left c7]
    have := h2 (q - w "ppBase") (by omega)
    rw [show w "ppBase" + (q - w "ppBase") = q by omega] at this; exact this.symm
  rw [ite_eq_right c7]
  by_cases c8 : w "addrBase" ≤ q ∧ q < w "addrBase" + 2 * w "w3"
  · rw [ite_eq_left c8]
    have := h1 (q - w "addrBase") (by omega)
    rw [show w "addrBase" + (q - w "addrBase") = q by omega] at this; exact this.symm
  rw [ite_eq_right c8]
  by_cases c9 : w "resBase" + 3 * (w "k" * w "w3") + 1 ≤ q ∧
      q < w "resBase" + 3 * (w "k" * w "w3") + 1 + 3 * w "w3" ∧
      (q - (w "resBase" + 3 * (w "k" * w "w3") + 1)) % 3 = 0
  · rw [ite_eq_left c9, testBit_bitWord _ _ _ (by omega)]
    congr 1; omega
  rw [ite_eq_right c9]
  by_cases c10 : w "dlogBase" + 3 * (w "j" * w "w3") + 1 ≤ q ∧
      q < w "dlogBase" + 3 * (w "j" * w "w3") + 1 + 3 * w "w3" ∧
      (q - (w "dlogBase" + 3 * (w "j" * w "w3") + 1)) % 3 = 0
  · rw [ite_eq_left c10, testBit_bitWord _ _ _ (by omega)]
    congr 1; omega
  rw [ite_eq_right c10, ite_eq_left (by omega : 0 ≤ q ∧ q < 0 + w "dim"), Nat.sub_zero,
    testBit_bitWord _ _ _ hq]

/-- The parsed row on the pair of any two labels meeting its cells with an accumulator below
the modulus: each goes to its row member's exit label, with the member's phase. -/
theorem row_clean (Fs : Nat) (c : Ctx) (w : String → Nat) (aenv : ArrEnv)
    (hv : ∀ s, c.lookupVar s = (w s : ℂ))
    (ht : ∀ n, c.lookupArr "Tanf" n = (arrAt aenv "Tanf" n : ℂ))
    (hL : Layout w) (hpos : 0 < w "modulus") (m : Nat) (C : BaseCom (w "dim"))
    (hBA : ∀ g, BlockAt ResourceProof.gU3SReq gDefs (rowFuel Fs w) (rowCtx c m g) (w "dim") C)
    (rs : List Nat) (hrs : ∀ q ∈ HoareAddNoCarryCoherent.recs (w "cb") (bandWidth w), q ∈ rs)
    (hrsd : ∀ q ∈ rs, q < w "dim") (f g : Nat → Bool) (hf : Meets (cells w m) f)
    (hg : Meets (cells w m) g) (haf : HoareUnloop3StepCells.accW w f < w "modulus")
    (hag : HoareUnloop3StepCells.accW w g < w "modulus") :
    forgetRest (w "dim") rs (c_eval C (outerOf (w "dim") f g)) =
      forgetRest (w "dim") rs ((ph w aenv m (canonOf w f) * star (ph w aenv m (canonOf w g))) •
        outerOf (w "dim") (outL w aenv m (canonOf w f)) (outL w aenv m (canonOf w g))) := by
  have ef : f_to_vec (w "dim") f = f_to_vec (w "dim") (inL w m (canonOf w f)) :=
    f_to_vec_congr _ _ _ (fun q hq ↦ (inL_canon w hL m f hf q hq).symm)
  have eg : f_to_vec (w "dim") g = f_to_vec (w "dim") (inL w m (canonOf w g)) :=
    f_to_vec_congr _ _ _ (fun q hq ↦ (inL_canon w hL m g hg q hq).symm)
  have hm := row_members Fs c w aenv hv ht hL hpos m C hBA rs hrs hrsd _ _
    (canon_mem w f haf) (canon_mem w g hag)
  unfold outerOf at hm ⊢
  rw [ef, eg]
  exact hm

#verify_clean blockAt_of_block
#verify_clean row_family
#verify_clean famEnc_injective
#verify_clean row_members
#verify_clean inLabel_ite
#verify_clean outLabel_ite
#verify_clean meets_cells
#verify_clean inL_canon
#verify_clean row_clean

end FormalRV.Audit.Gidney2025.HoareUnloop3Coherent
