import FormalRV.Audit.CainXu2026.Semantic.FullState.Lookup.DecLower

/-!
# Decoded lookup: `decodedQROMSegCoh`'s row, proved

This module proves the row of Cain–Xu's decoded lookup. `dq_state` follows the lowered command stage
by stage on every superposition of the admitted words, the un-levels' records forgotten; `dq_final`
reads the output word, `dq_block` is the row of the lowered lookup at GE2021's table, and
`dq_parsedCall` is the parsed `decodedQROMSegCoh` call and its row: every parsed call elaborated at
fuel 17 or more lowers to a command that meets the row. The rows of `cxLaRunwayAt`, `cxLaAt` and the
modular exponentiation rest on it.
-/

set_option autoImplicit false

/-! ## `decodedQROMSegCoh`: the row, proved

The lowered lookup is followed stage by stage on every superposition of its admitted words
(`dq_state`): the control's flag is set, the address bits are copied, the levels move the flag to
the address's place, the table rows write the address's entry under the control, the un-levels
bring the flag back by measurement (their records forgotten), the copies are cleared and the
flag is cleared. What is left is the row's `ensures`: the entry XORed into the position wires
under the control, the flag and copy band clear, the records forgotten.

`dq_parsedCall` is the row for every parsed call, elaborated at fuel 17 or more: the call is
literal gates from that fuel on, whatever the depth (its un-level calls sit five sequences and
one loop deep and need fuel 10 themselves). -/

namespace FormalRV.Audit.CainXu2026.CxDQ

open FormalRV.Core FormalRV.Core.BaseCom
open FormalRV.QParamSpec FormalRV.QParamSpec.Meaning
open FormalRV.QParamSpec.DefCongr
open FormalRV.QParamSpec.Hoare FormalRV.QParamSpec.BasisRail
open FormalRV.QParam.GateLang FormalRV.Arithmetic
open FormalRV.QParam (elabAt)
open FormalRV.Audit.CainXu2026.SemanticProof (cxGadgets)
open FormalRV.Examples.Lookup.SegCohLowering (arrAt)
open FormalRV.Audit.Shared.WordContract FormalRV.Audit.SharedGadgets.WordContract
open FormalRV.Audit.GidneyEkera2021.FullState (newDefs)
open FormalRV.Audit.SharedGadgets.FullState (uqHI gate_afterS wordKet_congr)
open FormalRV.Audit.CainXu2026.CxFixup (pfDefs pf_agree pf_closed)
open FormalRV.QParamSpec.GenvCongr (block_defEnv_congr)
open Matrix
open scoped ComplexOrder

section State

variable {dim W pb ps sl ss d ab fB ctl cb : Nat}

/-- the row's output word is the state with the entry written and the band clear -/
theorem dq_final (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (base tOff : Nat)
    (T : Nat → Nat) (z : Nat) :
    setRegN (dqQN W pb ps sl ss ab fB ctl base tOff d T z) cb (cb + 2 ^ d - 1 - cb) 0 =
      dqSt W pb ps sl ss fB cb d 0 0 (bitN z ctl * T (tOff + base + getRegN z ab d)) z := by
  have hpsd := Nat.pow_succ 2 d
  have hpd := Nat.two_pow_pos d
  have hfc := G.hfc
  have e : cb + 2 ^ d - 1 - cb = 2 ^ d - 1 := by omega
  rw [e]
  unfold dqQN
  refine eq_dqSt G (fun i hi ↦ ?_) (fun p hp ↦ ?_) (fun m hm ↦ ?_) (fun q hq hpos ↦ ?_)
  · rw [testBit_setRegN_out (by omega),
      testBit_posXorN_off _ _ _ _ _ _ W _ (fun m hm he ↦ G.hfl m hm i (by omega) he.symm),
      testBit_setRegN_in (by omega) (by omega), Nat.zero_testBit, Nat.zero_testBit]
  · rw [testBit_setRegN_out (by omega),
      testBit_posXorN_off _ _ _ _ _ _ W _
        (fun m hm he ↦ G.hfl m hm (2 ^ d + p) (by omega) (by omega)),
      testBit_setRegN_in (by omega) (by omega), Nat.zero_testBit, Nat.zero_testBit]
  · have h1 := G.hcb m hm
    have h3 := G.pos_off hm
    rw [testBit_setRegN_out (by omega), testBit_posXorN_at _ _ _ _ _ _ W m G.hinj hm,
      testBit_setRegN_out (by omega)]
  · unfold dqPreN
    rw [testBit_setRegN, testBit_setRegN (setRegN z fB (2 ^ (d + 1) - 1) 0)]
    split_ifs
    · rfl
    · rw [testBit_posXorN_off _ _ _ _ _ _ W q hpos]

/-- **The lookup, on every superposition of its admitted words.** -/
theorem dq_state (G : DQGeom dim W pb ps sl ss d ab fB ctl cb) (base tOff : Nat)
    (T : Nat → Nat) (α : Nat → ℂ) :
    forgetRest dim (restWires dim (gapWires dim cb (cb + 2 ^ d - 1)))
        (c_eval (dqCom dim W pb ps sl ss ab fB ctl base tOff cb d T)
          (wordKet dim (dqPreN fB cb d) α * (wordKet dim (dqPreN fB cb d) α)ᴴ)) =
      wordKet dim (fun z ↦ setRegN (dqQN W pb ps sl ss ab fB ctl base tOff d T z) cb
          (cb + 2 ^ d - 1 - cb) 0) α *
        (wordKet dim (fun z ↦ setRegN (dqQN W pb ps sl ss ab fB ctl base tOff d T z) cb
          (cb + 2 ^ d - 1 - cb) 0) α)ᴴ := by
  have hpsd := Nat.pow_succ 2 d
  have hpd := Nat.two_pow_pos d
  have hfc := G.hfc
  have hcbd := G.hcbd
  have hnil : ∀ w ∈ ([] : List Nat), cb ≤ w ∧ w < cb + 2 ^ d - 1 := fun w hw ↦ by simp at hw
  have h0 : wordKet dim (dqPreN fB cb d) α =
      wordKet dim (fun z ↦ dqSt W pb ps sl ss fB cb d 0 0 0 z) α :=
    wordKet_congr (fun z _ ↦ dqSt_zero G z) α
  have hfin : (fun z ↦ setRegN (dqQN W pb ps sl ss ab fB ctl base tOff d T z) cb
      (cb + 2 ^ d - 1 - cb) 0) =
      (fun z ↦ dqSt W pb ps sl ss fB cb d 0 0
        (bitN z ctl * T (tOff + base + getRegN z ab d)) z) :=
    funext (fun z ↦ dq_final G base tOff T z)
  rw [h0, hfin]
  -- the control's flag
  have hρ0 := wordKet_posSemidef dim (fun z ↦ dqSt W pb ps sl ss fB cb d 0 0 0 z) α
  have s1 := gate_afterS (Gate.CX ctl fB) (cx_wt G) hcbd (cx_gin G) [] hnil _ hρ0 α
    (fun z ↦ dqSt W pb ps sl ss fB cb d 0 0 0 z)
    (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl 0 z) 0 0 z)
    (fun z hz ↦ dqSt_lt G _ _ _ hz) (fun z hz ↦ dqSt_lt G _ _ _ hz)
    (fun z _ ↦ cxOn_state G 0 0 z) rfl
  have hρ1 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving
    (gateCom dim (Gate.CX ctl fB)) _ hρ0
  -- the copies
  have s2 := gate_afterS (cpGate d ab (fB + 2 ^ d)) (cpGate_wt G) hcbd (cpGate_gin G) [] hnil _
    hρ1 α
    (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl 0 z) 0 0 z)
    (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl 0 z) (cvR (d - 1) z ab d) 0 z)
    (fun z hz ↦ dqSt_lt G _ _ _ hz) (fun z hz ↦ dqSt_lt G _ _ _ hz)
    (fun z _ ↦ cpGate_state G _ 0 z) s1
  have hρ2 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving
    (gateCom dim (cpGate d ab (fB + 2 ^ d))) _ hρ1
  -- the levels
  have s3 := gate_afterS (ascGate (fun j ↦ lvGate j fB (fB + 2 ^ d)) d) (lvAll_wt G) hcbd
    (lvAll_gin G) [] hnil _ hρ2 α
    (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl 0 z) (cvR (d - 1) z ab d) 0 z)
    (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl d z) (cvR (d - 1) z ab d) 0 z)
    (fun z hz ↦ dqSt_lt G _ _ _ hz) (fun z hz ↦ dqSt_lt G _ _ _ hz)
    (fun z _ ↦ lvAll_state G 0 z) s2
  have hρ3 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving
    (gateCom dim (ascGate (fun j ↦ lvGate j fB (fB + 2 ^ d)) d)) _ hρ2
  -- the table rows
  have hwr := wr_pairAction (dim := dim) (d := d) (W := W) (fB := fB) (pb := pb) (ps := ps)
    (sl := sl) (ss := ss) (base := base) (tOff := tOff) (T := T) G.hinj
    (fun m hm l hl ↦ G.hfl m hm l (by omega)) (by omega)
    (fun m hm ↦ by have := G.hcb m hm; omega)
  have s4 := (MargAction.of_pair hwr).afterS (fun _ ↦ True) (by simp)
    (fun w hw ↦ by simp at hw) (fun w hw ↦ by simp at hw) (fun _ _ _ ↦ rfl)
    (fun _ _ _ w hw ↦ by simp at hw) (fun _ _ _ ↦ rfl) (fun _ _ _ w hw ↦ by simp at hw)
    _ hρ3 α
    (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl d z) (cvR (d - 1) z ab d) 0 z)
    (fun z hz ↦ ⟨dqSt_lt G _ _ _ hz, trivial⟩) s3
  simp only [wr_state G base tOff T] at s4
  have hρ4 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving
    (wrCom dim W fB pb ps sl ss base tOff d T) _ hρ3
  -- the un-levels
  have s5 := ulAll_step G (fun z ↦ bitN z ctl * T (tOff + base + getRegN z ab d)) _ hρ4 α s4
    d le_rfl
  rw [Nat.sub_self d, Nat.pow_zero, show cb + (2 ^ d - 1) = cb + 2 ^ d - 1 by omega] at s5
  have hρ5 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving
    ((List.range d).foldl (fun acc t ↦ Com.useq acc
    (ulCom dim (d - 1 - t) fB (fB + 2 ^ d) (cb + (2 ^ t - 1) * 2 ^ (d - t)))) Com.cskip) _ hρ4
  have hB5 : ∀ w ∈ restWires dim (gapWires dim cb (cb + 2 ^ d - 1)),
      cb ≤ w ∧ w < cb + 2 ^ d - 1 := fun w hw ↦ (mem_gapRest hcbd w).mp hw
  -- the copies, cleared
  have s6 := gate_afterS (cpInvGate d ab (fB + 2 ^ d)) (cpInvGate_wt G) hcbd (cpInvGate_gin G)
    _ hB5 _ hρ5 α
    (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl 0 z) (cvR (d - 1) z ab d)
      (bitN z ctl * T (tOff + base + getRegN z ab d)) z)
    (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl 0 z) 0
      (bitN z ctl * T (tOff + base + getRegN z ab d)) z)
    (fun z hz ↦ dqSt_lt G _ _ _ hz) (fun z hz ↦ dqSt_lt G _ _ _ hz)
    (fun z _ ↦ cpInvGate_state G _ _ z) s5
  have hρ6 := FormalRV.Shor.ProgramAdapters.BaseComCPTP.c_eval_psd_preserving
    (gateCom dim (cpInvGate d ab (fB + 2 ^ d))) _ hρ5
  -- the control's flag, cleared
  have s7 := gate_afterS (Gate.CX ctl fB) (cx_wt G) hcbd (cx_gin G) _ hB5 _ hρ6 α
    (fun z ↦ dqSt W pb ps sl ss fB cb d (fvJ d ab ctl 0 z) 0
      (bitN z ctl * T (tOff + base + getRegN z ab d)) z)
    (fun z ↦ dqSt W pb ps sl ss fB cb d 0 0
      (bitN z ctl * T (tOff + base + getRegN z ab d)) z)
    (fun z hz ↦ dqSt_lt G _ _ _ hz) (fun z hz ↦ dqSt_lt G _ _ _ hz)
    (fun z _ ↦ cxOff_state G 0 _ z) s6
  exact s7

end State

/-! ### The row -/

/-- the row of the lowered lookup, at GE2021's table, whose defines the spec reads -/
theorem dq_block (F dim d W ab fB pb ps sl ss ctl base tOff cb : Nat) (T : Nat → Nat)
    (c : Ctx) (hc : Binds c (dqBinds dim d W ab fB pb ps sl ss ctl base tOff cb))
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ)) :
    Block sDQx newDefs (F + 2 * W + 2) c dim
      (dqCom dim W pb ps sl ss ab fB ctl base tOff cb d T) := by
  have hx := fun g z ↦ hc.word (by simp) g z
  by_cases hG : DQGeom dim W pb ps sl ss d ab fB ctl cb
  · exact block_of_gapState sDQx newDefs (F + 2 * W + 2) dim c _ dqPreE (.var "cb") uqHI dqQE
      (dqPreN fB cb d) (dqQN W pb ps sl ss ab fB ctl base tOff d T) cb (cb + 2 ^ d - 1)
      dq_binders dq_assumes dq_ensures (hc.get "dim" dim)
      (by have := Nat.one_le_two_pow (n := d); omega) hG.hcbd
      (fun g _ z ↦ dqPreE_value (F + 2 * W) _ (hx g z) (wordVar c g z))
      (fun g _ z ↦ dqQE_value F _ (hx g z) harrT (wordVar c g z) hG.hsl)
      (fun g _ z ↦ valN_var _ _ _ _ _ ((hx g z).get "cb" cb))
      (fun g _ z ↦ dqHI_value _ _ (hx g z))
      (fun g _ ↦ dq_state hG base tOff T g)
  · exact block_of_not_req sDQx newDefs (F + 2 * W + 2) dim c _ dq_binders
      (fun g hr ↦ hG (dq_geom (F + 2 * W + 1) _ (hc.amp g) (dq_requires ▸ hr)))

/-- **`decodedQROMSegCoh`, the parsed call and its row.** Every parsed call of the decoded
lookup, elaborated at fuel 17 or more, lowers to a command that meets the gadget's row. -/
theorem dq_parsedCall (F f dim d W ab fB pb ps sl ss ctl base tOff cb : Nat) (T : Nat → Nat)
    (c : Ctx) (hc : Binds c (dqBinds dim d W ab fB pb ps sl ss ctl base tOff cb))
    (aenv : ArrEnv) (hT : ∀ n, arrAt aenv "T" n = T n)
    (harrT : ∀ j, c.lookupArr "T" j = ((T j : Nat) : ℂ)) (eenv venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets aenv (f + 17) eenv
        (Circ.call "decodedQROMSegCoh"
          [GExpr.lit d, GExpr.lit W, GExpr.lit ab, GExpr.lit fB, GExpr.lit pb, GExpr.lit ps,
            GExpr.lit sl, GExpr.lit ss, GExpr.lit ctl, GExpr.lit base, GExpr.lit tOff,
            GExpr.lit cb] MapExpr.idM)).toBaseCom aenv dim venv 0 = some C
      ∧ Block sDQx FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs (F + 2 * W + 2) c dim C :=
  ⟨_, dq_lower f dim d W ab fB pb ps sl ss ctl base tOff cb T aenv hT eenv venv,
    (block_defEnv_congr newDefs FormalRV.Audit.CainXu2026.CxFullLeaves.cxNewDefs pfDefs pf_agree
    pf_closed (F + 2 * W + 2) sDQx
      (by delta sDQx; simp [SpecBlock.appsOf, bindersAppsOf, Assertion.appsOf, Ket.appsOf,
        Writer.appsOf, Band.appsOf, SExpr.appsOf, pfDefs])
      (by delta sDQx; simp [SProp'.appsOf, SExpr.appsOf, pfDefs]) dim _ c).mp
      (dq_block F dim d W ab fB pb ps sl ss ctl base tOff cb T c hc harrT)⟩

#verify_clean dq_final
#verify_clean dq_state
#verify_clean dq_block
#verify_clean dq_parsedCall

end FormalRV.Audit.CainXu2026.CxDQ
