import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Core.Binder
import FormalRV.Audit.Semantic.Shared.FullState.Core.ParityRelease
import FormalRV.Audit.GidneyEkera2021.Semantic.FullState.Lookup.MaskedPhase

/-!
# The `ge2021UnlookPhaseup` loop under its measuring full-state row

This module parses the `ge2021UnlookPhaseup` gadget of `GE2021.prog` and proves its loop's action. Trip
`i` measures position wire `i` in the `X` basis into record `cb + i` and flips it back on `1`; one
`maskedPhaseParity` call follows, read from its row alone, and multiplies a word with record band `r` by
`(-1)^parityPhase(…, r, z)` (`upp_lower`, `uppOmega_flip`). When each position bit is the parity of its
trip's masked phase (`phaseBitsN`), the signs cancel and the loop clears the position wires coherently:
`upp_pair` on every admitted word pair, and `upp_margAction` with the records forgotten.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! ## `ge2021UnlookPhaseup` under its measuring full-state row

Trip `i` measures position wire `i` in the `X` basis into record `cb + i` and flips it back on
`1`; no trip applies a phase. One `maskedPhaseParity` call follows, read from its row alone: on a
word whose record band is `r` it multiplies by `(-1)^parityPhase(…, r, z)`. When each position bit
is the parity of its trip's masked phase, the signs cancel and the loop clears the position wires
coherently (`relLoopPar_pair`). -/

namespace GEFullStatePilot

open FormalRV.Framework FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.QParamSpec FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.Shor.Program.GateLang
open FormalRV.QParam (elabAt)
open FormalRV.Examples.Lookup.SegCohLowering (toBaseCom_seq_some toBaseCom_H toBaseCom_X
  toBaseCom_measure toBaseCom_cif)
open FormalRV.Audit.GidneyEkera2021.SemanticProof (geGadgets uppCell uppBody uppPos upp_defines
  posOf tripOff phAct phAct_off)
open FormalRV.Shor.ProgramAdapters.CircPairRail (outerOf)
open FormalRV.QParamSpec.Basis (mix)
open GEWordContract (relLoop0 relCell0 relLoopPar_pair recs)
open GEWordContract
open Matrix

qparmspec_def newUPP from
  "FormalRV/Audit/GidneyEkera2021/GE2021.prog"
  for "ge2021UnlookPhaseup"

/-! ### Lowering: the phase-free release loop, then the opaque `maskedPhaseParity` command -/

/-- a call's expression arguments are evaluated before its body is entered -/
theorem call_lit_bridge {n : String} {d : GadgetDef} (hfind : GadgetEnv.find geGadgets n = some d)
    (f : Nat) (aenv : ArrEnv) (env : VarEnv) (args : List GExpr) (m : MapExpr)
    (hm : m.isId = true) (hr : isRev n = false := by rfl) :
    elabAt geGadgets aenv (f + 1) env (Circ.call n args m) =
      elabAt geGadgets aenv (f + 1) env (Circ.call n
        (args.map (fun e ↦ GExpr.lit (e.eval env aenv))) MapExpr.idM) := by
  rw [FormalRV.QParam.elab_call_idM (genv := geGadgets) (aenv := aenv) (f := f) (env := env)
      (h := hfind) (args := args) (hm := hm) (hr := hr),
    FormalRV.QParam.elab_call_idM (genv := geGadgets) (aenv := aenv) (f := f) (env := env)
      (h := hfind) (args := args.map (fun e ↦ GExpr.lit (e.eval env aenv))) (hm := rfl) (hr := hr),
    List.map_map]
  rfl

theorem upp_trip_lower (dim g : Nat) (aenv : ArrEnv) (eenv venv : VarEnv)
    (pb ps sl ss cb i : Nat) :
    (elabAt geGadgets aenv (g + 9) (("i", 0 + i) :: eenv)
        (uppCell (.lit pb) (.lit ps) (.lit sl) (.lit ss) (.lit cb))).toBaseCom aenv dim venv 0
      = some (relCell0 (posOf pb ps sl ss i) (cb + i)) := by
  set env0 : VarEnv := ("i", 0 + i) :: eenv with henv0
  have hi : (GExpr.var "i").eval env0 aenv = i := by
    show (0 + i) = i
    omega
  have hpos : (uppPos (.lit pb) (.lit ss) (.lit sl) (.lit ps)).eval env0 aenv
      = posOf pb ps sl ss i := by
    show pb + ss * ((GExpr.var "i").eval env0 aenv / sl)
        + ps * ((GExpr.var "i").eval env0 aenv % sl) = _
    rw [hi, posOf]
  have hslot : (GExpr.add (.lit cb) (.var "i")).eval env0 aenv = cb + i := by
    show cb + (GExpr.var "i").eval env0 aenv = _
    rw [hi]
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_H, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_measure, FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X, hpos, hslot,
    relCell0]
  exact toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_H aenv dim venv _)
    (toBaseCom_seq_some aenv dim venv 0 _ _ _ _ (toBaseCom_measure aenv dim venv _ _)
      (toBaseCom_cif aenv dim venv _ _ _ (toBaseCom_X aenv dim venv _)))

/-- the parsed phaseup call lowers to the phase-free loop and the lowered parity call -/
theorem upp_lower (dim g : Nat) (aenv : ArrEnv) (eenv venv : VarEnv)
    (Wv pb ps sl ss kL kH pl ph tv cb : Nat) (Cq : BaseCom dim)
    (hCq : (elabAt geGadgets aenv (g + 10) eenv
      (Circ.call "maskedPhaseParity" [GExpr.lit Wv, GExpr.lit kL, GExpr.lit kH, GExpr.lit pl,
        GExpr.lit ph, GExpr.lit tv, GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 =
        some Cq) :
    (elabAt geGadgets aenv (g + 12) eenv
        (Circ.call "ge2021UnlookPhaseup"
          [GExpr.lit Wv, GExpr.lit pb, GExpr.lit ps, GExpr.lit sl, GExpr.lit ss, GExpr.lit kL,
            GExpr.lit kH, GExpr.lit pl, GExpr.lit ph, GExpr.lit tv, GExpr.lit cb]
          MapExpr.idM)).toBaseCom aenv dim venv 0
      = some (Com.useq (relLoop0 (posOf pb ps sl ss) cb Wv) Cq) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := upp_defines
  obtain ⟨dq, hq, _, _⟩ := mpp_defines
  have hsub : d.body.substE (d.params.zip
      ([GExpr.lit Wv, GExpr.lit pb, GExpr.lit ps, GExpr.lit sl, GExpr.lit ss, GExpr.lit kL,
        GExpr.lit kH, GExpr.lit pl, GExpr.lit ph, GExpr.lit tv, GExpr.lit cb].map
        (fun e ↦ GExpr.lit (e.eval eenv aenv))))
      = uppBody (.lit Wv) (.lit pb) (.lit ps) (.lit sl) (.lit ss) (.lit kL) (.lit kH)
          (.lit pl) (.lit ph) (.lit tv) (.lit cb) := by
    rw [hparams, hbody]; rfl
  rw [show g + 12 = (g + 11) + 1 from rfl,
    FormalRV.QParam.elab_call_idM (genv := geGadgets) (aenv := aenv) (f := g + 11) (env := eenv)
      (h := hfind) (args := [GExpr.lit Wv, GExpr.lit pb, GExpr.lit ps, GExpr.lit sl,
        GExpr.lit ss, GExpr.lit kL, GExpr.lit kH, GExpr.lit pl, GExpr.lit ph, GExpr.lit tv,
        GExpr.lit cb]) (hm := rfl),
    hsub, uppBody, FormalRV.QParam.elab_seq]
  refine toBaseCom_seq_some aenv dim venv 0 _ _ _ _ ?_ ?_
  · rw [FormalRV.QParam.elab_forRange]
    have hcnt : (GExpr.lit Wv).eval eenv aenv - (GExpr.lit 0).eval eenv aenv = Wv := by
      show Wv - 0 = Wv; omega
    have hlo : (GExpr.lit 0).eval eenv aenv = 0 := rfl
    rw [hcnt, hlo, relLoop0]
    exact toBaseCom_unrollAsc aenv dim venv 0 _
      (fun i ↦ relCell0 (posOf pb ps sl ss i) (cb + i))
      (fun i ↦ upp_trip_lower dim g aenv eenv venv pb ps sl ss cb i) Wv
  · rw [show g + 10 = (g + 9) + 1 from rfl,
      FormalRV.QParam.elab_call_idM (genv := geGadgets) (aenv := aenv) (f := g + 9) (env := eenv)
        (h := hq) (args := [GExpr.lit Wv, GExpr.lit kL, GExpr.lit kH, GExpr.lit pl,
          GExpr.lit ph, GExpr.lit tv, GExpr.lit cb]) (hm := rfl)]
    rw [show g + 10 = (g + 9) + 1 from rfl,
      FormalRV.QParam.elab_call_idM (genv := geGadgets) (aenv := aenv) (f := g + 9) (env := eenv)
        (h := hq) (args := [GExpr.lit Wv, GExpr.lit kL, GExpr.lit kH, GExpr.lit pl,
          GExpr.lit ph, GExpr.lit tv, GExpr.lit cb]) (hm := rfl)] at hCq
    exact hCq

/-! ### The words -/

/-- position bit `i` is the parity of trip `i`'s masked phase -/
def phaseBitsN (W kL kH pl ph tv : Nat) (tb : Nat → Nat) (z : Nat) : Nat :=
  maskN W 0 1 (fun i ↦ mpfCount kL kH pl ph (tripOff W kL tv i) tb z % 2)

def uppPreN (W pb ps sl ss kL kH pl ph tv cb : Nat) (tb : Nat → Nat) (z : Nat) : Nat :=
  posSetN pb ps sl ss (setRegN z cb W 0) W (phaseBitsN W kL kH pl ph tv tb z)

def uppQN (W pb ps sl ss z : Nat) : Nat := posSetN pb ps sl ss z W 0

structure UPPGeom (dim W pb ps sl ss kL kH pl ph cb : Nat) : Prop where
  hW : 0 < W
  hsl : 0 < sl
  hps : 0 < ps
  hinj : PosInj pb ps sl ss W
  hlo : ∀ m, m < W → ∀ S, S < 2 ^ kL → posWireN pb ps sl ss m ≠ pl + S
  hhi : ∀ m, m < W → ∀ S, S < 2 ^ kH → posWireN pb ps sl ss m ≠ ph + S
  hdim : ∀ m, m < W → posWireN pb ps sl ss m < dim
  hlh : pl + 2 ^ kL ≤ ph
  hhd : ph + 2 ^ kH ≤ dim
  hhc : ph + 2 ^ kH ≤ cb
  hcb : ∀ m, m < W → posWireN pb ps sl ss m < cb
  hcbd : cb + W ≤ dim

theorem mpfCount_congr {kL kH pl ph tOff : Nat} {tb : Nat → Nat} {x y : Nat}
    (hl : ∀ i, i < 2 ^ kL → x.testBit (pl + i) = y.testBit (pl + i))
    (hh : ∀ j, j < 2 ^ kH → x.testBit (ph + j) = y.testBit (ph + j)) :
    mpfCount kL kH pl ph tOff tb x = mpfCount kL kH pl ph tOff tb y := by
  unfold mpfCount
  refine Finset.sum_congr rfl (fun i hi ↦ Finset.sum_congr rfl (fun j hj ↦ ?_))
  unfold bitN
  rw [hl i (Finset.mem_range.mp hi), hh j (Finset.mem_range.mp hj)]

theorem bitWord_testBit {dim x : Nat} (hx : x < 2 ^ dim) : bitWord (Nat.testBit x) dim = x := by
  apply Nat.eq_of_testBit_eq; intro q
  by_cases hq : q < dim
  · rw [testBit_bitWord _ dim q hq]
  · rw [testBit_bitWord_high _ dim q (by omega),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem neg_one_pow_parity (n : Nat) : (-1 : ℂ) ^ n = if n % 2 = 1 then -1 else 1 := by
  rw [neg_one_pow_eq_pow_mod_two]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem phAct_at (pos : Nat → Nat) (f : Nat → Bool) :
    ∀ n j, j < n → phAct pos n f (pos j) = false := by
  intro n
  induction n with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    show update (phAct pos m f) (pos m) false (pos j) = false
    by_cases he : pos j = pos m
    · rw [he, update_eq]
    · have hjm : j ≠ m := fun h ↦ he (by rw [h])
      rw [update_neq _ _ _ _ he]; exact ih j (by omega)

/-- the loop's output word, its records cleared -/
def uppOutN (W pb ps sl ss cb z : Nat) : Nat := setRegN (uppQN W pb ps sl ss z) cb (cb + W - cb) 0

/-- the loop's record wires -/
abbrev uppRec (W cb : Nat) : List Nat := (List.range W).map (fun j ↦ cb + j)

/-- the phase of the parity command on a label: its own record band selects the trips -/
noncomputable def uppOmega (dim W kL kH pl ph tv cb : Nat) (tb : Nat → Nat) (a : Nat → Bool) : ℂ :=
  (-1 : ℂ) ^ parN W kL kH pl ph tv tb (getRegN (bitWord a dim) cb W) (bitWord a dim)

/-- the parity of trip `i`'s masked phase on a label -/
def uppBeta (dim W kL kH pl ph tv : Nat) (tb : Nat → Nat) (i : Nat) (a : Nat → Bool) : Bool :=
  decide (mpfCount kL kH pl ph (tripOff W kL tv i) tb (bitWord a dim) % 2 = 1)

theorem neg_one_sq_pow (m : Nat) : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- flipping record `j` moves the parity phase by trip `j`'s masked phase -/
theorem neg_one_parN_flip (W kL kH pl ph tv : Nat) (tb : Nat → Nat) (r r' z j : Nat)
    (hj : j < W) (hbits : ∀ i, i < W → i ≠ j → r'.testBit i = r.testBit i)
    (hjb : r'.testBit j = !r.testBit j) :
    (-1 : ℂ) ^ parN W kL kH pl ph tv tb r' z =
      (-1 : ℂ) ^ mpfCount kL kH pl ph (tripOff W kL tv j) tb z *
        (-1 : ℂ) ^ parN W kL kH pl ph tv tb r z := by
  unfold parN
  rw [← finset_range_sum_eq_list, ← finset_range_sum_eq_list,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj),
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hj)]
  have hrest : ∑ i ∈ (Finset.range W).erase j,
      bitN r' i * mpfCount kL kH pl ph (tripOff W kL tv i) tb z =
      ∑ i ∈ (Finset.range W).erase j,
        bitN r i * mpfCount kL kH pl ph (tripOff W kL tv i) tb z := by
    refine Finset.sum_congr rfl (fun i hi ↦ ?_)
    rw [Finset.mem_erase, Finset.mem_range] at hi
    unfold bitN
    rw [hbits i hi.2 hi.1]
  rw [hrest]
  unfold bitN
  rw [hjb]
  cases r.testBit j
  · simp only [Bool.not_false, if_true, one_mul, Bool.false_eq_true, if_false, zero_mul,
      zero_add, pow_add]
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, zero_mul, zero_add, if_true, one_mul,
      pow_add]
    rw [← mul_assoc, neg_one_sq_pow, one_mul]

/-- the parity phase moves by the sign of trip `j`'s bit when record `j` flips -/
theorem uppOmega_flip {dim W kL kH pl ph tv cb : Nat} {tb : Nat → Nat} (hcd : cb + W ≤ dim)
    (hlh : pl + 2 ^ kL ≤ ph) (hhc : ph + 2 ^ kH ≤ cb) (j : Nat) (hj : j < W) (a : Nat → Bool) :
    uppOmega dim W kL kH pl ph tv cb tb (update a (cb + j) (!a (cb + j))) =
      (if uppBeta dim W kL kH pl ph tv tb j a then -1 else 1) *
        uppOmega dim W kL kH pl ph tv cb tb a := by
  have hbw : ∀ q, q < cb → (bitWord (update a (cb + j) (!a (cb + j))) dim).testBit q =
      (bitWord a dim).testBit q := by
    intro q hq
    rw [testBit_bitWord _ dim q (by omega), testBit_bitWord _ dim q (by omega),
      update_neq _ _ _ _ (by omega)]
  have hm : ∀ i, mpfCount kL kH pl ph (tripOff W kL tv i) tb
      (bitWord (update a (cb + j) (!a (cb + j))) dim) =
      mpfCount kL kH pl ph (tripOff W kL tv i) tb (bitWord a dim) := by
    intro i
    have := Nat.two_pow_pos kH
    exact mpfCount_congr (fun S hS ↦ hbw _ (by omega)) (fun S hS ↦ hbw _ (by omega))
  have hpar : ∀ r, parN W kL kH pl ph tv tb r (bitWord (update a (cb + j) (!a (cb + j))) dim) =
      parN W kL kH pl ph tv tb r (bitWord a dim) := by
    intro r
    unfold parN
    congr 1
    apply List.map_congr_left
    intro i _
    rw [hm i]
  unfold uppOmega
  rw [hpar, neg_one_parN_flip W kL kH pl ph tv tb (getRegN (bitWord a dim) cb W) _ _ j hj
    (fun i hi hij ↦ by
      rw [testBit_getRegN, testBit_getRegN, testBit_bitWord _ dim _ (by omega),
        testBit_bitWord _ dim _ (by omega), update_neq _ _ _ _ (by omega)])
    (by rw [testBit_getRegN, testBit_getRegN, testBit_bitWord _ dim _ (by omega),
          testBit_bitWord _ dim _ (by omega), update_eq]
        simp [hj]),
    neg_one_pow_parity]
  unfold uppBeta
  by_cases hp : mpfCount kL kH pl ph (tripOff W kL tv j) tb (bitWord a dim) % 2 = 1
  · simp [hp]
  · simp [hp]

/-- no record set: no phase -/
theorem uppOmega_zero {dim W kL kH pl ph tv cb : Nat} {tb : Nat → Nat} (hcd : cb + W ≤ dim)
    (a : Nat → Bool) (ha : ∀ j, j < W → a (cb + j) = false) :
    uppOmega dim W kL kH pl ph tv cb tb a = 1 := by
  have h0 : getRegN (bitWord a dim) cb W = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_getRegN, Nat.zero_testBit]
    by_cases hi : i < W
    · rw [testBit_bitWord _ dim _ (by omega), ha i hi]; simp
    · simp [hi]
  unfold uppOmega
  rw [h0]
  have : parN W kL kH pl ph tv tb 0 (bitWord a dim) = 0 := by
    unfold parN
    rw [← finset_range_sum_eq_list]
    exact Finset.sum_eq_zero (fun i _ ↦ by simp [bitN])
  rw [this, pow_zero]

/-- the parity call on a label pair with equal records, from its row at that band -/
theorem uppQ_pair {dim W kL kH pl ph tv cb : Nat} {tb : Nat → Nat} (hcd : cb + W ≤ dim)
    (Cq : BaseCom dim)
    (hCq : ∀ r, r < 2 ^ W → PairAction Cq (fun z ↦ setRegN z cb W r)
      (fun z ↦ ((-1 : ℂ) ^ parN W kL kH pl ph tv tb r z) • word dim (setRegN z cb W r)))
    (a b : Nat → Bool) (hab : ∀ j, j < W → a (cb + j) = b (cb + j)) :
    c_eval Cq (outerOf dim a b) =
      (uppOmega dim W kL kH pl ph tv cb tb a * star (uppOmega dim W kL kH pl ph tv cb tb b)) •
        outerOf dim a b := by
  have hreg : getRegN (bitWord b dim) cb W = getRegN (bitWord a dim) cb W := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_getRegN, testBit_getRegN]
    by_cases hi : i < W
    · rw [testBit_bitWord _ dim _ (by omega), testBit_bitWord _ dim _ (by omega), hab i hi]
    · simp [hi]
  have hr : getRegN (bitWord a dim) cb W < 2 ^ W := Nat.mod_lt _ (Nat.two_pow_pos W)
  have hx : setRegN (bitWord a dim) cb W (getRegN (bitWord a dim) cb W) = bitWord a dim :=
    setRegN_eq_self (by rw [Nat.mod_eq_of_lt hr])
  have hy : setRegN (bitWord b dim) cb W (getRegN (bitWord a dim) cb W) = bitWord b dim :=
    setRegN_eq_self (by rw [Nat.mod_eq_of_lt hr, hreg])
  have h := hCq _ hr (bitWord a dim) (bitWord b dim) (bitWord_lt a dim) (bitWord_lt b dim)
  simp only [hx, hy] at h
  rw [outer_label_word, h, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  unfold uppOmega
  rw [hreg]

/-- the phaseup on every admitted word pair: each record a fair coin, the data words
uncomputed -/
theorem upp_pair {dim W pb ps sl ss kL kH pl ph tv cb : Nat} {tb : Nat → Nat}
    (G : UPPGeom dim W pb ps sl ss kL kH pl ph cb) (Cq : BaseCom dim)
    (hCq : ∀ r, r < 2 ^ W → PairAction Cq (fun z ↦ setRegN z cb W r)
      (fun z ↦ ((-1 : ℂ) ^ parN W kL kH pl ph tv tb r z) • word dim (setRegN z cb W r)))
    (z z' : Nat) (hz : z < 2 ^ dim) (hz' : z' < 2 ^ dim) :
    c_eval (Com.useq (relLoop0 (posOf pb ps sl ss) cb W) Cq)
        (word dim (uppPreN W pb ps sl ss kL kH pl ph tv cb tb z) *
          (word dim (uppPreN W pb ps sl ss kL kH pl ph tv cb tb z'))ᴴ) =
      (1 / 2 : ℂ) ^ W • mix dim (uppRec W cb)
        (word dim (uppOutN W pb ps sl ss cb z) * (word dim (uppOutN W pb ps sl ss cb z'))ᴴ) := by
  have hpo : ∀ j, posOf pb ps sl ss j = posWireN pb ps sl ss j := fun _ ↦ rfl
  have hlc : pl + 2 ^ kL ≤ cb := by have := Nat.two_pow_pos kH; have := G.hhc; have := G.hlh; omega
  have hβw : ∀ i (a : Nat → Bool) (w : Nat) (v : Bool), (∀ S, S < 2 ^ kL → w ≠ pl + S) →
      (∀ S, S < 2 ^ kH → w ≠ ph + S) →
      uppBeta dim W kL kH pl ph tv tb i (update a w v) = uppBeta dim W kL kH pl ph tv tb i a := by
    intro i a w v hl hh
    have hb : ∀ q, q ≠ w → (bitWord (update a w v) dim).testBit q = (bitWord a dim).testBit q := by
      intro q hq
      by_cases hqd : q < dim
      · rw [testBit_bitWord _ dim q hqd, testBit_bitWord _ dim q hqd, update_neq _ _ _ _ hq]
      · rw [testBit_bitWord_high _ dim q (by omega), testBit_bitWord_high _ dim q (by omega)]
    unfold uppBeta
    rw [mpfCount_congr (fun S hS ↦ hb _ (Ne.symm (hl S hS))) (fun S hS ↦ hb _ (Ne.symm (hh S hS)))]
  have hβp : ∀ i, i < W → ∀ j, j < W → ∀ a v,
      uppBeta dim W kL kH pl ph tv tb i (update a (posOf pb ps sl ss j) v) =
        uppBeta dim W kL kH pl ph tv tb i a :=
    fun i _ j hj a v ↦ hβw i a _ v (fun S hS ↦ G.hlo j hj S hS) (fun S hS ↦ G.hhi j hj S hS)
  have hβr : ∀ i, i < W → ∀ j, j < W → ∀ a v,
      uppBeta dim W kL kH pl ph tv tb i (update a (cb + j) v) =
        uppBeta dim W kL kH pl ph tv tb i a :=
    fun i _ j _ a v ↦ hβw i a _ v (fun S hS ↦ by omega) (fun S hS ↦ by have := G.hhc; omega)
  have hnotpos : ∀ q, (∀ j, j < W → q ≠ posWireN pb ps sl ss j) →
      ∀ z, (uppPreN W pb ps sl ss kL kH pl ph tv cb tb z).testBit q =
        (setRegN z cb W 0).testBit q :=
    fun q hq z ↦ testBit_posSetN_off _ _ _ _ _ _ _ q hq
  have hpp : ∀ z, (∀ S, S < 2 ^ kL →
      (uppPreN W pb ps sl ss kL kH pl ph tv cb tb z).testBit (pl + S) = z.testBit (pl + S)) ∧
      (∀ S, S < 2 ^ kH →
        (uppPreN W pb ps sl ss kL kH pl ph tv cb tb z).testBit (ph + S) = z.testBit (ph + S)) := by
    intro z
    refine ⟨fun S hS ↦ ?_, fun S hS ↦ ?_⟩
    · rw [hnotpos _ (fun j hj he ↦ G.hlo j hj S hS he.symm), testBit_setRegN, if_neg (by omega)]
    · rw [hnotpos _ (fun j hj he ↦ G.hhi j hj S hS he.symm), testBit_setRegN,
        if_neg (by have := G.hhc; omega)]
  have hfv : ∀ z, z < 2 ^ dim → ∀ i, i < W →
      (uppPreN W pb ps sl ss kL kH pl ph tv cb tb z).testBit (posOf pb ps sl ss i) =
        uppBeta dim W kL kH pl ph tv tb i
          (Nat.testBit (uppPreN W pb ps sl ss kL kH pl ph tv cb tb z)) := by
    intro z hz i hi
    have hlt : uppPreN W pb ps sl ss kL kH pl ph tv cb tb z < 2 ^ dim :=
      posSetN_lt (setRegN_lt hz G.hcbd) G.hdim
    unfold uppBeta
    rw [bitWord_testBit hlt, mpfCount_congr (hpp z).1 (hpp z).2, hpo, uppPreN,
      testBit_posSetN_at _ _ _ _ _ _ _ _ G.hinj hi, phaseBitsN]
    have h := testBit_maskN_at W 0 1 (fun i ↦ mpfCount kL kH pl ph (tripOff W kL tv i) tb z % 2)
      (by decide) (fun k ↦ Nat.mod_lt _ (by decide)) i hi
    rw [Nat.zero_add, Nat.one_mul] at h
    rw [h]
  have hfr : ∀ z i, i < W → (uppPreN W pb ps sl ss kL kH pl ph tv cb tb z).testBit (cb + i) =
      false := by
    intro z i hi
    rw [hnotpos _ (fun j hj he ↦ by have := G.hcb j hj; omega), testBit_setRegN,
      if_pos ⟨by omega, by omega⟩, Nat.zero_testBit]
  have hbits : ∀ z q, q < dim → phAct (posOf pb ps sl ss) W
      (Nat.testBit (uppPreN W pb ps sl ss kL kH pl ph tv cb tb z)) q =
      (setRegN (uppQN W pb ps sl ss z) cb (cb + W - cb) 0).testBit q := by
    intro z q _
    by_cases hq : ∃ j, j < W ∧ q = posWireN pb ps sl ss j
    · obtain ⟨j, hj, rfl⟩ := hq
      have hjc := G.hcb j hj
      rw [← hpo, phAct_at _ _ W j hj, hpo, testBit_setRegN, if_neg (by omega), uppQN,
        testBit_posSetN_at _ _ _ _ _ _ _ _ G.hinj hj, Nat.zero_testBit]
    · have hq' : ∀ j, j < W → q ≠ posWireN pb ps sl ss j := fun j hj he ↦ hq ⟨j, hj, he⟩
      rw [phAct_off _ W _ q (fun j hj he ↦ hq' j hj (by rw [he]; rfl)), hnotpos q hq' z,
        uppQN, testBit_setRegN, testBit_setRegN, show cb + W - cb = W by omega,
        testBit_posSetN_off _ _ _ _ _ _ _ q hq']
  rw [word_outer, relLoopPar_pair Cq (uppOmega dim W kL kH pl ph tv cb tb)
      (uppBeta dim W kL kH pl ph tv tb) (posOf pb ps sl ss) cb W G.hcbd
      (fun i hi ↦ by rw [hpo]; exact G.hcb i hi)
      (fun i hi j hj he ↦ by
        by_contra hne
        exact G.hinj i j hi hj hne (by rw [← hpo, ← hpo]; exact he))
      (fun a b hab ↦ uppQ_pair G.hcbd Cq hCq a b hab)
      (fun j hj a ↦ uppOmega_flip G.hcbd G.hlh G.hhc j hj a)
      (fun a ha ↦ uppOmega_zero G.hcbd a ha) hβp hβr _ _ (hfv z hz) (hfv z' hz')
      (hfr z) (hfr z')]
  congr 2
  show f_to_vec dim _ * (f_to_vec dim _)ᴴ = f_to_vec dim _ * (f_to_vec dim _)ᴴ
  rw [FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below dim _ _ (hbits z),
    FormalRV.Audit.GidneyEkera2021.HoareIQFTFamily.f_to_vec_congr_below dim _ _ (hbits z')]
  try rfl

/-- the loop on every admitted word pair, its records forgotten -/
theorem upp_margAction {dim W pb ps sl ss kL kH pl ph tv cb : Nat} {tb : Nat → Nat}
    (G : UPPGeom dim W pb ps sl ss kL kH pl ph cb) (Cq : BaseCom dim)
    (hCq : ∀ r, r < 2 ^ W → PairAction Cq (fun z ↦ setRegN z cb W r)
      (fun z ↦ ((-1 : ℂ) ^ parN W kL kH pl ph tv tb r z) • word dim (setRegN z cb W r))) :
    MargAction (Com.useq (relLoop0 (posOf pb ps sl ss) cb W) Cq)
      (uppPreN W pb ps sl ss kL kH pl ph tv cb tb)
      (restWires dim (gapWires dim cb (cb + W)))
      (fun z ↦ setRegN (uppQN W pb ps sl ss z) cb (cb + W - cb) 0) := by
  intro z z' hz hz'
  have hmix := FormalRV.QParamSpec.BasisMixedEventDistance.forgetRest_normalized_mix dim
    (uppRec W cb) (restWires dim (gapWires dim cb (cb + W)))
    (fun w hw ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have := List.mem_range.mp hj
      exact (mem_gapRest G.hcbd _).mpr ⟨by omega, by omega⟩)
    (word dim (uppOutN W pb ps sl ss cb z) * (word dim (uppOutN W pb ps sl ss cb z'))ᴴ)
  rw [uppRec, List.length_map, List.length_range] at hmix
  rw [upp_pair G Cq hCq z z' hz hz', uppRec, hmix]
  try rfl

#verify_clean upp_lower
#verify_clean upp_pair
#verify_clean upp_margAction

end GEFullStatePilot
