import FormalRV.Arithmetic.Corpus.CorpusArithModularAdder.ModAddConst

/-!
# Gidney modular adder gadgets of `gidney_modadd.prog` bound to Lean

This module binds `FormalRV/Arithmetic/ModularAdder/gidney_modadd.prog` through `maGadgets` and
`maDefs`: its own 15 gadgets plus the 15 read through `use ../RippleCarryAdder/gidney.prog` (pinned
by `maGadgets_count`), on the stride-3 Gidney layout at width `bits + 1` with the comparison flag at
`adder_n_qubits (bits + 1) = 3*bits + 5`. It lowers the chain to `Gate` terms (`maAddConst_lower`,
`maModAddConst_lower`, `maCtrlModAddConst_lower`, ...) and proves the rows `maModAddConst` and
`maCtrlModAddConst` through `BasisRail`'s `specTriple_of_gate_transplant`, quoting the full state
equalities `modAddConstGate_state_eq` and `controlledModAddConstGate_correct` (the five-part
`modAddConst_correct` wrapper is weaker and says nothing about `target_idx bits`);
`maModAddConst_meets_its_spec` and `maCtrlModAddConst_meets_its_spec` apply them to the parsed
circuit. The multipliers `maModMultConst` and `maModMultInPlace` are lowered and related to the
library `modMultConstGate` and `modMultInPlace` only at the `applyNat` level
(`maModMultConstG_applyNat`, `maModMultInPlaceG_applyNat`), because the controlled adder is not
term-equal to its library definition. `loadConst_eq_prepareConstRead` and
`prepareMaskedP_eq_prepareMaskedConstRead` show that two `GidneySubtractFixup` definitions
duplicate this file's preparation walls `maPrepConst` and `maPrepMasked`.

The companion `CorpusArithGidney` binds `gidney.prog` itself; this file reaches those gadgets
through the `.prog`'s `use`. `prog_env` and `qparmspec_defs` read the `.prog` at elaboration time
and Lake does not track it, so after editing `gidney_modadd.prog` this file must be changed (or
rebuilt by hand), or its constants keep the old parse. The file uses no `sorry`, `axiom` or
`native_decide`.

`CorpusArithModularAdder.ModAddConst` holds the first part of this development.
-/

namespace FormalRV.QParamSpec.CorpusArithModularAdder

open FormalRV.QParamSpec.Meaning
open FormalRV.QParam.GateLang
open FormalRV.Core
open FormalRV.QParamSpec.BasisRail
open FormalRV.Arithmetic.Corpus
open FormalRV.QParamSpec.CorpusArithGidney
open FormalRV.Arithmetic

/-! ## §13 `maCtrlModAddConst` — eight statements, and the library spine matches one for one

`controlledModAddConstGate` (`FormalRV/Arithmetic/ModularAdder/Gidney/Def.lean`) is right-nested
through all eight, exactly as an eight-statement body parses, and its `target_idx bits` is this
file's `3*bits + 1`.  So the whole gadget is one `elab_call_idM` and seven `toBaseCom_seq`s.

Fuel: a body of `n` statements puts `sᵢ` at `G-1-i` down the spine, with the last two sharing.
Eight statements ⇒ `s₈` at `G-8`; `maCondAdd` needs 20, so `G = 28`. -/

def maCtrlModAddConstG (bits N cst ctl flag : Nat) : Gate :=
  Gate.seq (maCondAddG (bits+1) cst ctl)
    (Gate.seq (maCondAddG (bits+1) (2^(bits+1) - N) ctl)
      (Gate.seq (Gate.CCX ctl (3*bits + 1) flag)
        (Gate.seq (maCondAddG (bits+1) N flag)
          (Gate.seq (maCondAddG (bits+1) (2^(bits+1) - cst) ctl)
            (Gate.seq (Gate.CCX ctl (3*bits + 1) flag)
              (Gate.seq (Gate.CX ctl flag)
                (maCondAddG (bits+1) cst ctl)))))))

theorem maCtrlModAddConst_lower (dim bits N cst ctl flag : Nat)
    (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 28 env
        (Circ.call "maCtrlModAddConst"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit cst, GExpr.lit ctl, GExpr.lit flag]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maCtrlModAddConstG bits N cst ctl flag)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 27) (env := env)
        (n := "maCtrlModAddConst") rfl
        [GExpr.lit bits, GExpr.lit N, GExpr.lit cst, GExpr.lit ctl, GExpr.lit flag] rfl]
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (maCondAdd_lower dim (bits+1) cst ctl env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (maCondAdd_lower dim (bits+1) (2^(bits+1) - N) ctl env venv)
      (toBaseCom_seq [] venv 0 _ _ _ _
        (congrArg some (by simp only [Nat.zero_add]; rfl))
        (toBaseCom_seq [] venv 0 _ _ _ _
          (maCondAdd_lower dim (bits+1) N flag env venv)
          (toBaseCom_seq [] venv 0 _ _ _ _
            (maCondAdd_lower dim (bits+1) (2^(bits+1) - cst) ctl env venv)
            (toBaseCom_seq [] venv 0 _ _ _ _
              (congrArg some (by simp only [Nat.zero_add]; rfl))
              (toBaseCom_seq [] venv 0 _ _ _ _
                (congrArg some (by simp only [Nat.zero_add]; rfl))
                (maCondAdd_lower dim (bits+1) cst ctl env venv)))))))

/-- **…and its action is `controlledModAddConstGate`'S.**  Five `maCondAdd` bridges; the
two `CCX`s and the `CX` are already the library terms, since `target_idx bits = 3*bits + 1`. -/
theorem maCtrlModAddConstG_applyNat (m N cst ctl flag : Nat) (f : BasisFn) :
    Gate.applyNat (maCtrlModAddConstG (m+1) N cst ctl flag) f
      = Gate.applyNat (controlledModAddConstGate (m+1) N cst ctl flag) f := by
  show Gate.applyNat (maCondAddG (m+2) cst ctl)
        (Gate.applyNat (Gate.CX ctl flag)
          (Gate.applyNat (Gate.CCX ctl (3*(m+1) + 1) flag)
            (Gate.applyNat (maCondAddG (m+2) (2^(m+2) - cst) ctl)
              (Gate.applyNat (maCondAddG (m+2) N flag)
                (Gate.applyNat (Gate.CCX ctl (3*(m+1) + 1) flag)
                  (Gate.applyNat (maCondAddG (m+2) (2^(m+2) - N) ctl)
                    (Gate.applyNat (maCondAddG (m+2) cst ctl) f))))))) = _
  rw [maCondAddG_applyNat m cst ctl f, maCondAddG_applyNat m (2^(m+2) - N) ctl _,
      maCondAddG_applyNat m N flag _, maCondAddG_applyNat m (2^(m+2) - cst) ctl _,
      maCondAddG_applyNat m cst ctl _]
  rfl

/-- the controlled tree, WellTyped under the spec's own `requires`.
`3*bits + 5 ≤ ctl < flag < dim` is what makes every distinctness side condition fall to `omega`:
the control and the flag both sit strictly above the register, and above each other. -/
theorem maCtrlModAddConstG_wt (dim bits N cst ctl flag : Nat) (hb1 : 1 ≤ bits)
    (hctl : 3*bits + 5 ≤ ctl) (hcf : ctl < flag) (hfd : flag < dim) :
    Gate.WellTyped dim (maCtrlModAddConstG bits N cst ctl flag) := by
  have hneC : ∀ i, i < bits + 1 → ctl ≠ 3*i := fun i hi => by omega
  have hneF : ∀ i, i < bits + 1 → flag ≠ 3*i := fun i hi => by omega
  exact ⟨maCondAddG_wt dim (bits+1) cst ctl (by omega) (by omega) (by omega) hneC,
         maCondAddG_wt dim (bits+1) (2^(bits+1) - N) ctl (by omega) (by omega) (by omega) hneC,
         ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
         maCondAddG_wt dim (bits+1) N flag (by omega) (by omega) (by omega) hneF,
         maCondAddG_wt dim (bits+1) (2^(bits+1) - cst) ctl (by omega) (by omega) (by omega) hneC,
         ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
         ⟨by omega, by omega, by omega⟩,
         maCondAddG_wt dim (bits+1) cst ctl (by omega) (by omega) (by omega) hneC⟩

/-! ## §14 The controlled row's bands — its ancillas are variables, not `3*bits + 5`

`maModAddConst` names its flag by an expression (`3*bits + 5`, the internal wire);
`maCtrlModAddConst` takes `ctl` and `flag` as parameters and names them by `.var`.  Same shape,
different terms, so the band abbreviations do not carry over. -/

abbrev maCtlBand : Band := Band.one Space.q (SExpr.var "ctl")
abbrev maCtlFlagBand : Band := Band.one Space.q (SExpr.var "flag")

theorem wires_ma_ctl (de : DefEnv) (F : Nat) (c : Ctx) (ctl : Nat)
    (h : SExpr.evalF de F c (SExpr.var "ctl") = (ctl : ℂ)) :
    Band.wires de F c maCtlBand = [ctl] := wires_one_q de F c _ ctl h

theorem wires_ma_ctlflag (de : DefEnv) (F : Nat) (c : Ctx) (flag : Nat)
    (h : SExpr.evalF de F c (SExpr.var "flag") = (flag : ℂ)) :
    Band.wires de F c maCtlFlagBand = [flag] := wires_one_q de F c _ flag h

/-! ## §15 The five-band bridge — the register, a control, and a clean flag

This is where §11c pays.  The control factor is a `ketE` over a one-wire band, so it writes with
`writeBits`/`setAt`; the prior design states `controlledModAddConstGate_correct` over `update`.
`writeBits_one` (Rail:1187) turns the first into the second, and the two sides meet. -/

theorem maCtrlModAddConst_basisOf (de : DefEnv) (F : Nat) (c : Ctx)
    (bits x d ctl flag : Nat)
    (hb : SExpr.evalF de F c (SExpr.var "bits") = (bits : ℂ))
    (hx : SExpr.evalF de F c (SExpr.var "x") = (x : ℂ))
    (hd : SExpr.evalF de F c (SExpr.var "d") = (d : ℂ))
    (hctl : SExpr.evalF de F c (SExpr.var "ctl") = (ctl : ℂ))
    (hflag : SExpr.evalF de F c (SExpr.var "flag") = (flag : ℂ))
    (hge : 3*bits + 5 ≤ ctl) (hcf : ctl < flag) :
    basisOf de F c
        (Writer.tensor (Writer.tensor (Writer.tensor (Writer.tensor
          (Writer.ketConst false maReadBand)
          (Writer.ketE (.var "x") maTargetBand))
          (Writer.ketConst false maCarryBand))
          (Writer.ketE (.var "d") maCtlBand))
          (Writer.ketConst false maCtlFlagBand)) (fun _ => false)
      = update (adder_input_F (bits + 1) 0 x) ctl (Nat.testBit d 0) := by
  -- (1) the control factor, as an `update` — §11c's whole purpose
  have hreg : basisOf de F c
      (Writer.tensor (Writer.tensor (Writer.tensor
        (Writer.ketConst false maReadBand)
        (Writer.ketE (.var "x") maTargetBand))
        (Writer.ketConst false maCarryBand))
        (Writer.ketE (.var "d") maCtlBand)) (fun _ => false)
      = update (adder_input_F (bits + 1) 0 x) ctl (Nat.testBit d 0) := by
    show writeBits (Band.wires de F c maCtlBand) (toN (SExpr.evalF de F c (.var "d")))
        (basisOf de F c (Writer.tensor (Writer.tensor
          (Writer.ketConst false maReadBand)
          (Writer.ketE (.var "x") maTargetBand))
          (Writer.ketConst false maCarryBand)) (fun _ => false)) = _
    rw [wires_ma_ctl de F c ctl hctl, writeBits_one,
        maRegister_basisOf de F c bits x hb hx, valN_toN hd]
  -- (2) peel the flag — §11b again; `flag > ctl`, so the control write misses it too
  -- `subst` here would replace `flag` by `w` and then `flag` is an unknown identifier in the
  --   very next line.  `rw [hwf]` keeps both names alive.
  rw [basisOf_tensor_ketConst_of_agrees de F c _ false maCtlFlagBand _ (fun w hw => by
        rw [wires_ma_ctlflag de F c flag hflag] at hw
        have hwf : w = flag := by simpa using hw
        rw [hwf, hreg]
        show (if flag = ctl then _ else _) = false
        rw [ite_eq_right (by omega)]
        exact adder_input_F_false_above bits x flag (by omega)), hreg]

/-! ## §16 The controlled row -/

theorem maCtrlModAddConst_binders : maCtrlModAddConstReq.binders
    = [("x", some (SExpr.var "N")), ("d", some (SExpr.lit 2))] := rfl

theorem maCtrlModAddConst_assumes : maCtrlModAddConstReq.assumes
    = some { ket := .w (Writer.tensor (Writer.tensor (Writer.tensor (Writer.tensor
        (Writer.ketConst false maReadBand)
        (Writer.ketE (.var "x") maTargetBand))
        (Writer.ketConst false maCarryBand))
        (Writer.ketE (.var "d") maCtlBand))
        (Writer.ketConst false maCtlFlagBand)) } := rfl

theorem maCtrlModAddConst_ensures : maCtrlModAddConstReq.ensures
    = some { ket := .w (Writer.tensor (Writer.tensor (Writer.tensor (Writer.tensor
        (Writer.ketConst false maReadBand)
        (Writer.ketE (SExpr.iteCmp CmpOp.eq (.var "d") (.lit 1)
            (SExpr.mod (SExpr.add (.var "x") (.var "cst")) (.var "N")) (.var "x")) maTargetBand))
        (Writer.ketConst false maCarryBand))
        (Writer.ketE (.var "d") maCtlBand))
        (Writer.ketConst false maCtlFlagBand)) } := rfl

theorem maCtrlModAddConst_correct (F : Nat) (c : Ctx) (dim bits N cst ctl flag : Nat)
    (hbc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hcc : c.lookupVar "cst" = (cst : ℂ)) (hlc : c.lookupVar "ctl" = (ctl : ℂ))
    (hfc : c.lookupVar "flag" = (flag : ℂ))
    (hb1 : 1 ≤ bits) (hNpos : 0 < N) (hNle : N ≤ 2^bits)
    (hcpos : 0 < cst) (hclt : cst < N)
    (hctl : 3*bits + 5 ≤ ctl) (hcf : ctl < flag) (hfd : flag < dim) :
    specTriple maCtrlModAddConstReq maDefs F c dim
      (gateCom dim (maCtrlModAddConstG bits N cst ctl flag)) := by
  refine specTriple_of_gate_transplant maCtrlModAddConstReq maDefs F c dim
    (maCtrlModAddConstG bits N cst ctl flag) _ _
    (fun c' => update (adder_input_F (bits+1) 0 (toN (SExpr.evalF maDefs F c' (SExpr.var "x"))))
                 ctl (Nat.testBit (toN (SExpr.evalF maDefs F c' (SExpr.var "d"))) 0))
    maCtrlModAddConst_assumes maCtrlModAddConst_ensures rfl rfl
    (maCtrlModAddConstG_wt dim bits N cst ctl flag hb1 hctl hcf hfd) ?_
  rw [maCtrlModAddConst_binders]
  intro jx hjx jd hjd
  set cd := (c.withVar "x" ((jx : Nat) : ℂ)).withVar "d" ((jd : Nat) : ℂ) with hcd
  have hbx : SExpr.evalF maDefs F cd (SExpr.var "bits") = (bits : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcd]; simpa [Ctx.withVar, Ctx.lookupVar] using hbc)
  have hNx : SExpr.evalF maDefs F cd (SExpr.var "N") = (N : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcd]; simpa [Ctx.withVar, Ctx.lookupVar] using hNc)
  have hcx : SExpr.evalF maDefs F cd (SExpr.var "cst") = (cst : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcd]; simpa [Ctx.withVar, Ctx.lookupVar] using hcc)
  have hlx : SExpr.evalF maDefs F cd (SExpr.var "ctl") = (ctl : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcd]; simpa [Ctx.withVar, Ctx.lookupVar] using hlc)
  have hfx : SExpr.evalF maDefs F cd (SExpr.var "flag") = (flag : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcd]; simpa [Ctx.withVar, Ctx.lookupVar] using hfc)
  have hxx : SExpr.evalF maDefs F cd (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcd]; simp [Ctx.withVar, Ctx.lookupVar])
  have hdx : SExpr.evalF maDefs F cd (SExpr.var "d") = ((jd : Nat) : ℂ) :=
    valN_var _ _ _ _ _ (by rw [hcd]; rfl)
  have hjxN : jx < N := by
    rw [valN_toN (valN_var maDefs F c _ _ hNc)] at hjx; exact hjx
  -- `simpa using hjd` does not work: the binder bound is `toN (evalF … (lit 2))`, and `simp`
  --   has no way to reduce `toN` on a `ℂ`.  The value rule is what discharges it.
  have hjd2 : jd < 2 := by
    rw [valN_toN (evalF_lit_any maDefs F (c.withVar "x" ((jx : Nat) : ℂ)) 2)] at hjd; exact hjd
  have henc : update (adder_input_F (bits+1) 0 (toN (SExpr.evalF maDefs F cd (SExpr.var "x"))))
        ctl (Nat.testBit (toN (SExpr.evalF maDefs F cd (SExpr.var "d"))) 0)
      = update (adder_input_F (bits+1) 0 jx) ctl (Nat.testBit jd 0) := by
    rw [valN_toN hxx, valN_toN hdx]
  -- The old theorem — a full state equality parameterised by the control bit
  have hstate : Gate.applyNat (maCtrlModAddConstG bits N cst ctl flag)
        (update (adder_input_F (bits+1) 0 jx) ctl (Nat.testBit jd 0))
      = update (adder_input_F (bits+1) 0
          (if Nat.testBit jd 0 then (jx + cst) % N else jx)) ctl (Nat.testBit jd 0) := by
    obtain ⟨m, rfl⟩ : ∃ m, bits = m + 1 := ⟨bits - 1, by omega⟩
    rw [maCtrlModAddConstG_applyNat m N cst ctl flag _]
    exact controlledModAddConstGate_correct (m+1) N cst jx (Nat.testBit jd 0) ctl flag
      hb1 hNpos hNle hjxN hcpos hclt (by show 3*(m+1) + 5 ≤ ctl; omega) hcf
  -- the ensures' `if d = 1` and the state's `testBit jd 0` agree because `jd < 2`
  have hbit : Nat.testBit jd 0 = decide (jd = 1) := by
    interval_cases jd <;> rfl
  have hV : toN (SExpr.evalF maDefs F cd (SExpr.iteCmp CmpOp.eq (.var "d") (.lit 1)
        (SExpr.mod (SExpr.add (.var "x") (.var "cst")) (.var "N")) (.var "x")))
      = (if Nat.testBit jd 0 then (jx + cst) % N else jx) := by
    refine valN_toN (valN_iteCmp_eq _ _ _ _ _ _ _ jd 1 _ hdx (evalF_lit_any _ _ _ _) ?_ ?_)
    · intro h
      rw [hbit, decide_eq_true h, ite_eq_left rfl]
      exact valN_mod _ _ _ _ _ (jx + cst) N (evalF_add_nat _ _ _ _ _ jx cst hxx hcx) hNx hNpos
    · intro h
      rw [hbit, decide_eq_false h, ite_eq_right (by simp)]
      exact hxx
  refine ⟨?_, ?_⟩
  · -- (A) the five-band bridge — §15
    simp only [henc]
    exact maCtrlModAddConst_basisOf maDefs F cd bits jx jd ctl flag hbx hxx hdx hlx hfx hctl hcf
  · -- (B) the old theorem, per cell, over five bands
    intro p hp
    simp only [henc]
    simp only [writerCells, wires_ma_read maDefs F cd bits hbx,
               wires_ma_target maDefs F cd bits hbx, wires_ma_carry maDefs F cd bits hbx,
               wires_ma_ctl maDefs F cd ctl hlx, wires_ma_ctlflag maDefs F cd flag hfx,
               hV, valN_toN hdx, List.mem_append, List.mem_map] at hp
    rcases hp with (((hp | hp) | hp) | hp) | hp
    · -- Read — cleared
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 0 3 (bits+1) q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hstate]
      show (if 0 + 3*q.2 = ctl then _ else _) = false
      rw [ite_eq_right (by omega)]
      show (match (0 + 3*q.2) % 3 with
            | 0 => decide ((0+3*q.2)/3 < bits+1) && Nat.testBit 0 ((0+3*q.2)/3)
            | 1 => _ | _ => false) = false
      rw [show (0 + 3*q.2) % 3 = 0 by omega]
      simp
    · -- Target — the conditional modular sum
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 1 3 (bits+1) q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hstate]
      show (if 1 + 3*q.2 = ctl then _ else _) = _
      rw [ite_eq_right (by omega)]
      show (match (1 + 3*q.2) % 3 with
            | 0 => _
            | 1 => decide ((1+3*q.2)/3 < bits+1)
                     && Nat.testBit (if Nat.testBit jd 0 then (jx+cst)%N else jx) ((1+3*q.2)/3)
            | _ => false) = _
      rw [show (1 + 3*q.2) % 3 = 1 by omega, show (1 + 3*q.2)/3 = q.2 by omega,
          decide_eq_true hlt]
      rfl
    · -- Carry — cleared
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 2 3 (bits+1) q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, hstate]
      show (if 2 + 3*q.2 = ctl then _ else _) = false
      rw [ite_eq_right (by omega)]
      show (match (2 + 3*q.2) % 3 with | 0 => _ | 1 => _ | _ => false) = false
      rw [show (2 + 3*q.2) % 3 = 2 by omega]
      rfl
    · -- Control, returned unchanged
      obtain ⟨q, hq, rfl⟩ := hp
      have hq1 : q.1 = ctl := by
        have h := List.mem_singleton.mp (by simpa using hq); rw [h]
      have hq2 : q.2 = 0 := by
        have h := List.mem_singleton.mp (by simpa using hq); rw [h]
      refine ⟨by simp only [hq1]; omega, ?_⟩
      simp only [hq1, hq2, hstate]
      show (if ctl = ctl then _ else _) = _
      rw [ite_eq_left rfl]
    · -- Flag — the borrowed ancilla, returned clean
      obtain ⟨q, hq, rfl⟩ := hp
      have hq1 : q.1 = flag := by
        have h := List.mem_singleton.mp (by simpa using hq); rw [h]
      refine ⟨by simp only [hq1]; omega, ?_⟩
      simp only [hq1, hstate]
      show (if flag = ctl then _ else _) = false
      rw [ite_eq_right (by omega)]
      exact adder_input_F_false_above bits _ flag (by omega)

/-- **The controlled row, bound to the file.** -/
theorem maCtrlModAddConst_meets_its_spec (F : Nat) (c : Ctx) (dim bits N cst ctl flag : Nat)
    (hbc : c.lookupVar "bits" = (bits : ℂ)) (hNc : c.lookupVar "N" = (N : ℂ))
    (hcc : c.lookupVar "cst" = (cst : ℂ)) (hlc : c.lookupVar "ctl" = (ctl : ℂ))
    (hfc : c.lookupVar "flag" = (flag : ℂ))
    (hb1 : 1 ≤ bits) (hNpos : 0 < N) (hNle : N ≤ 2^bits)
    (hcpos : 0 < cst) (hclt : cst < N)
    (hctl : 3*bits + 5 ≤ ctl) (hcf : ctl < flag) (hfd : flag < dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 28 [] (Circ.call "maCtrlModAddConst"
            [GExpr.lit bits, GExpr.lit N, GExpr.lit cst, GExpr.lit ctl, GExpr.lit flag]
            MapExpr.idM)).toBaseCom [] dim [] 0 = some C) :
    specTriple maCtrlModAddConstReq maDefs F c dim C := by
  rw [maCtrlModAddConst_lower dim bits N cst ctl flag _ _] at hC
  cases hC
  exact maCtrlModAddConst_correct F c dim bits N cst ctl flag hbc hNc hcc hlc hfc
    hb1 hNpos hNle hcpos hclt hctl hcf hfd

/-- Anti-vacuity.  `bits=1, N=2, cst=1, ctl=8, flag=9, dim=10` meets every side condition —
including the tight ones, `3*1+5 = 8 ≤ ctl` and `ctl < flag < dim`. -/
theorem maCtrlModAddConst_row_is_satisfiable (F : Nat) (c : Ctx)
    (hbc : c.lookupVar "bits" = ((1 : Nat) : ℂ)) (hNc : c.lookupVar "N" = ((2 : Nat) : ℂ))
    (hcc : c.lookupVar "cst" = ((1 : Nat) : ℂ)) (hlc : c.lookupVar "ctl" = ((8 : Nat) : ℂ))
    (hfc : c.lookupVar "flag" = ((9 : Nat) : ℂ)) :
    specTriple maCtrlModAddConstReq maDefs F c 10
      (gateCom 10 (maCtrlModAddConstG 1 2 1 8 9)) :=
  maCtrlModAddConst_meets_its_spec F c 10 1 2 1 8 9 hbc hNc hcc hlc hfc
    (by omega) (by omega) (by norm_num) (by omega) (by omega) (by omega) (by omega) (by omega)
    _ (maCtrlModAddConst_lower 10 1 2 1 8 9 _ _)

/-! ## §12 `maModMultConst` — the multiplier, and the first row written after §7b

`modMultConstGate` (`FormalRV/Arithmetic/ModularAdder/Gidney/Def.lean`) is
`modMultConstGateAux … multBits`, an ascending fold of `controlledModAddConstGate` over the
multiplier register: constant `(a * 2^k) % N`, control `adder_n_qubits (bits+1) + k`, and a shared
flag at `adder_n_qubits (bits+1) + multBits` that is clean before and after every iteration.
`adder_n_qubits (bits+1) = 3*bits + 5`, which is why the `.prog` block writes the two indices as
`3*bits + 5 + k` and `3*bits + 5 + multBits`.

**The correspondence is an action bridge, not a term pin — deliberately.**  `maCtrlModAddConstG`
is not `controlledModAddConstGate` as a term (only `maCtrlModAddConstG_applyNat` relates them), so a
term-level bridge up to the library multiplier cannot exist and is not attempted (§6c of
`CorpusArithModMult` shows three such term equalities that `decide` refutes).  Here the fold is
built over the corpus gate and bridged at `applyNat`, where the difference is invisible.

The bridge is stated at `bits = m+1` because `maCtrlModAddConstG_applyNat` is — the modular adder
needs at least one bit, and at `bits = 0` the `3*bits + 1` wire the two `CCX`s touch collapses into
the band. -/

theorem adder_n_qubits_succ (bits : Nat) : adder_n_qubits (bits + 1) = 3 * bits + 5 := by
  simp only [adder_n_qubits]; omega

def maModMultConstG (bits N a multBits : Nat) : Gate :=
  ascGate (fun k => maCtrlModAddConstG bits N ((a * 2^k) % N)
                      (3*bits + 5 + k) (3*bits + 5 + multBits)) multBits

/-- The parse is the fold.  Outer 30 ⇒ call 1 + `for` 1 ⇒ cells at 28, exactly
    `maCtrlModAddConst_lower`'s pin — so one cell fuel serves every iteration.

    The cell's arguments are expressions (`(a * 2^k) % N`, `3*bits + 5 + k`) while
    `maCtrlModAddConst_lower` is stated over `GExpr.lit`s.  They agree because `elab_call_idM` maps
    every argument through `fun e => .lit (e.eval env aenv)` before substituting, with `k` bound in
    the cell's environment — the same defeq `mmStep_lower` relies on. -/
theorem maModMultConst_lower (dim bits N a multBits : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 30 env
        (Circ.call "maModMultConst"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit multBits]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maModMultConstG bits N a multBits)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 29) (env := env)
        (n := "maModMultConst") rfl
        [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit multBits] rfl]
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt maGadgets [] 28 (("k", 0+k) :: env)
            (Circ.call "maCtrlModAddConst"
              [GExpr.lit bits, GExpr.lit N,
               GExpr.mod (GExpr.mul (GExpr.lit a) (GExpr.pow (GExpr.lit 2) (GExpr.var "k")))
                 (GExpr.lit N),
               GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.lit bits)) (GExpr.lit 5))
                 (GExpr.var "k"),
               GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.lit bits)) (GExpr.lit 5))
                 (GExpr.lit multBits)]
              MapExpr.idM)) multBits).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc_gate [] venv 0 _
    (fun k => maCtrlModAddConstG bits N ((a * 2^k) % N)
                (3*bits + 5 + k) (3*bits + 5 + multBits))
    (fun k => by
      rw [Nat.zero_add]
      exact maCtrlModAddConst_lower dim bits N ((a * 2^k) % N) (3*bits + 5 + k)
        (3*bits + 5 + multBits) (("k", k) :: env) venv) multBits

/-- The induction shrinks the loop count while `multBits` — which the shared flag index closes
    over — stays fixed.  Specialising first would make the hypothesis mention a flag at `n`, i.e. a
    different wire each trip, which is exactly the bug the shared flag exists to avoid. -/
private theorem maModMultConstG_applyNat_aux (m N a multBits : Nat) :
    ∀ (n : Nat) (f : BasisFn),
      Gate.applyNat (ascGate (fun k => maCtrlModAddConstG (m+1) N ((a * 2^k) % N)
                        (3*(m+1) + 5 + k) (3*(m+1) + 5 + multBits)) n) f
        = Gate.applyNat (modMultConstGateAux (m+1) N a multBits n) f := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
      intro f
      show Gate.applyNat (maCtrlModAddConstG (m+1) N ((a * 2^n) % N)
              (3*(m+1) + 5 + n) (3*(m+1) + 5 + multBits))
            (Gate.applyNat (ascGate (fun k => maCtrlModAddConstG (m+1) N ((a * 2^k) % N)
                        (3*(m+1) + 5 + k) (3*(m+1) + 5 + multBits)) n) f) = _
      rw [ih f, maCtrlModAddConstG_applyNat m N ((a * 2^n) % N)
            (3*(m+1) + 5 + n) (3*(m+1) + 5 + multBits)]
      show _ = Gate.applyNat (controlledModAddConstGate (m+1) N ((a * 2^n) % N)
              (adder_n_qubits ((m+1) + 1) + n) (adder_n_qubits ((m+1) + 1) + multBits))
            (Gate.applyNat (modMultConstGateAux (m+1) N a multBits n) f)
      rw [adder_n_qubits_succ]

/-- **The parse of `maModMultConst` does what `modMultConstGate` does.** -/
theorem maModMultConstG_applyNat (m N a multBits : Nat) (f : BasisFn) :
    Gate.applyNat (maModMultConstG (m+1) N a multBits) f
      = Gate.applyNat (modMultConstGate (m+1) N a multBits) f := by
  exact maModMultConstG_applyNat_aux m N a multBits multBits f

/-- Anti-vacuity: the fold is not empty and not `Gate.I` at the parameters a reader would try.
    At `multBits = 0` the gate really is `Gate.I`, so a `multBits = 0` witness would prove nothing;
    this one has two trips. -/
theorem maModMultConstG_is_not_trivial (bits N a : Nat) :
    maModMultConstG bits N a 2
      = Gate.seq (Gate.seq Gate.I
          (maCtrlModAddConstG bits N (a % N) (3*bits + 5) (3*bits + 7)))
          (maCtrlModAddConstG bits N ((a * 2) % N) (3*bits + 6) (3*bits + 7)) := by
  show Gate.seq (Gate.seq Gate.I
        (maCtrlModAddConstG bits N ((a * 2^0) % N) (3*bits + 5 + 0) (3*bits + 5 + 2)))
        (maCtrlModAddConstG bits N ((a * 2^1) % N) (3*bits + 5 + 1) (3*bits + 5 + 2)) = _
  norm_num

/-! ## §13 `maMultTargetSwap`: stage 2 of the in-place multiplier

`mult_target_swap` (`FormalRV/Arithmetic/ModularAdder/Gidney/Def.lean`) exchanges each multiplier
qubit `adder_n_qubits (bits+1) + k` with the adder target qubit `target_idx k = 3*k + 1`. It is not
an instance of `register_swap`, because the target register is interleaved with the read and carry
positions of the adder.

`maMultTargetSwapG_eq` is an equality of terms. The `.prog` writes the three CNOTs inline, and they
parse to `seq (CX a b) (seq (CX b a) (CX a b))`, which is the definition of `qubit_swap`. This
differs from §12, where the fold is over `maCtrlModAddConstG`, a gate that is not equal to its
library counterpart as a term (§6c of `CorpusArithModMult`), so that §12 works at the level of
`applyNat`. -/

def maMultTargetSwapG (bits multBits : Nat) : Gate :=
  ascGate (fun k => qubit_swap (3*bits + 5 + k) (3*k + 1)) multBits

/-- **The pin.**  `ascGate`'s recursion (`| 0 => I | n+1 => seq (asc n) (gt n)`) is exactly the
    library auxiliary's, so the induction step closes once `adder_n_qubits (bits+1)` is
    rewritten to `3*bits + 5`; `target_idx` unfolds definitionally.  It is a term equality
    between the corpus gate and the library def. -/
theorem maMultTargetSwapG_eq (bits multBits : Nat) :
    maMultTargetSwapG bits multBits = mult_target_swap bits multBits := by
  -- §12b‴ does the induction; the cell fact is the only content.
  -- `3*n + 1` is written out for `target_idx n`: `rw`'s closing step runs at reducible
  --   transparency and will not unfold a plain `def`, so the folded spelling would survive.
  exact (ascGate_of_recursion (gt := fun k => qubit_swap (3*bits + 5 + k) (3*k + 1)) rfl
    (fun k => by
      -- the `show` must state the library side unfolded.  Left folded at `k+1`, the rewrite lands
      --   only on the right and the two sides never meet — the mistake that cost a build here.
      show Gate.seq (mult_target_swap_aux bits k)
            (qubit_swap (adder_n_qubits (bits + 1) + k) (3*k + 1))
          = Gate.seq (mult_target_swap_aux bits k)
            (qubit_swap (3*bits + 5 + k) (3*k + 1))
      rw [adder_n_qubits_succ]) multBits).symm

/-- Fuel: outer 5 ⇒ call 1 + `for` 1 ⇒ cells at 3, which is exactly the depth of a
    three-statement right-nested body, so every index is literalised. -/
theorem maMultTargetSwap_lower (dim bits multBits : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 5 env
        (Circ.call "maMultTargetSwap" [GExpr.lit bits, GExpr.lit multBits]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maMultTargetSwapG bits multBits)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 4) (env := env)
        (n := "maMultTargetSwap") rfl
        [GExpr.lit bits, GExpr.lit multBits] rfl]
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt maGadgets [] 3 (("k", 0+k) :: env)
            (Circ.seq
              (Circ.CX
                (GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.lit bits)) (GExpr.lit 5))
                  (GExpr.var "k"))
                (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "k")) (GExpr.lit 1)))
              (Circ.seq
                (Circ.CX
                  (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "k")) (GExpr.lit 1))
                  (GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.lit bits)) (GExpr.lit 5))
                    (GExpr.var "k")))
                (Circ.CX
                  (GExpr.add (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.lit bits)) (GExpr.lit 5))
                    (GExpr.var "k"))
                  (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "k")) (GExpr.lit 1))))))
          multBits).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc_gate [] venv 0 _
    (fun k => qubit_swap (3*bits + 5 + k) (3*k + 1))
    (fun k => by
      rw [Nat.zero_add]
      exact congrArg some (by simp only [Nat.zero_add]; rfl)) multBits

/-- The swap at `bits = 1` and two multiplier bits: the multiplier wires are 8 and 9, and the
targets 1 and 4 are not contiguous. -/
theorem maMultTargetSwapG_is_not_trivial :
    maMultTargetSwapG 1 2
      = Gate.seq (Gate.seq Gate.I (qubit_swap 8 1)) (qubit_swap 9 4) := by
  show Gate.seq (Gate.seq Gate.I (qubit_swap (3*1 + 5 + 0) (3*0 + 1)))
        (qubit_swap (3*1 + 5 + 1) (3*1 + 1)) = _
  norm_num

/-! ## §14 `maModMultInPlace` — the Gidney-layout in-place multiplier

Three stages, and this file now owns all three: multiply-accumulate by `a` (§12), swap the
multiplier and target registers (§13), multiply-accumulate by `(N - ainv) % N` — which undoes the
target because `a * ainv ≡ 1 (mod N)`.  `modMultInPlace`
(`FormalRV/Arithmetic/ModularAdder/Gidney/Def.lean`) is right-nested in exactly the order three
`.prog` statements parse.

**The second independent use of `Elab.lean` §7b, on a different layout.**  Outer 33 ⇒ call 1 +
outer seq 1 ⇒ s₁ at 31; inner seq 1 ⇒ s₂, s₃ at 30.  So the two `maModMultConst` calls land at 31
and 30 — different depths, the exact wall that blocked `mmInPlace` on the Cuccaro side — while
`maModMultConst_lower` is pinned to 30 and `maMultTargetSwap_lower` to 5.  Both lift by
`elab_ge_of_groundAfter`, whose side condition is `rfl` at symbolic `bits`, `N`, `a`, `multBits`.

The `(N - ainv) % N` argument is written `GExpr.lit ((N - ainv) % N)` in the `show` although the
parse carries the unevaluated `mod (sub (var N) (var ainv)) (var N)`: `elab_call_idM` maps every
argument through `fun e => .lit (e.eval env aenv)` before substituting, so the two agree after one
unfolding.  It is a `show`, so the kernel checks it. -/

theorem maModMultConst_lower_ge (dim bits N a multBits F : Nat) (hF : 30 ≤ F)
    (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] F env
        (Circ.call "maModMultConst" [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit multBits]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maModMultConstG bits N a multBits)) := by
  rw [FormalRV.QParam.elab_ge_of_groundAfter maGadgets [] 30 env _ rfl hF]
  exact maModMultConst_lower dim bits N a multBits env venv

theorem maMultTargetSwap_lower_ge (dim bits multBits F : Nat) (hF : 5 ≤ F)
    (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] F env
        (Circ.call "maMultTargetSwap" [GExpr.lit bits, GExpr.lit multBits]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maMultTargetSwapG bits multBits)) := by
  rw [FormalRV.QParam.elab_ge_of_groundAfter maGadgets [] 5 env _ rfl hF]
  exact maMultTargetSwap_lower dim bits multBits env venv

def maModMultInPlaceG (bits N a ainv multBits : Nat) : Gate :=
  Gate.seq (maModMultConstG bits N a multBits)
    (Gate.seq (maMultTargetSwapG bits multBits)
      (maModMultConstG bits N ((N - ainv) % N) multBits))

theorem maModMultInPlace_lower (dim bits N a ainv multBits : Nat)
    (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 33 env
        (Circ.call "maModMultInPlace"
          [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv, GExpr.lit multBits]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maModMultInPlaceG bits N a ainv multBits)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 32) (env := env)
        (n := "maModMultInPlace") rfl
        [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit ainv, GExpr.lit multBits] rfl]
  show ((FormalRV.QParam.elabAt maGadgets [] 31 env
            (Circ.call "maModMultConst"
              [GExpr.lit bits, GExpr.lit N, GExpr.lit a, GExpr.lit multBits] MapExpr.idM))
        ⨾ ((FormalRV.QParam.elabAt maGadgets [] 30 env
              (Circ.call "maMultTargetSwap" [GExpr.lit bits, GExpr.lit multBits] MapExpr.idM))
           ⨾ (FormalRV.QParam.elabAt maGadgets [] 30 env
              (Circ.call "maModMultConst"
                [GExpr.lit bits, GExpr.lit N, GExpr.lit ((N - ainv) % N), GExpr.lit multBits]
                MapExpr.idM)))).toBaseCom [] dim venv 0 = _
  exact toBaseCom_seq [] venv 0 _ _ _ _
    (maModMultConst_lower_ge dim bits N a multBits 31 (by omega) env venv)
    (toBaseCom_seq [] venv 0 _ _ _ _
      (maMultTargetSwap_lower_ge dim bits multBits 30 (by omega) env venv)
      (maModMultConst_lower dim bits N ((N - ainv) % N) multBits env venv))

/-- **The parse of `maModMultInPlace` does what `modMultInPlace` does.**  Stages 1 and 3 go
    through §12's action bridge; stage 2 through §13's term pin, which is why only two rewrites of
    the multiplier bridge appear. -/
theorem maModMultInPlaceG_applyNat (m N a ainv multBits : Nat) (f : BasisFn) :
    Gate.applyNat (maModMultInPlaceG (m+1) N a ainv multBits) f
      = Gate.applyNat (modMultInPlace (m+1) N a ainv multBits) f := by
  show Gate.applyNat (maModMultConstG (m+1) N ((N - ainv) % N) multBits)
        (Gate.applyNat (maMultTargetSwapG (m+1) multBits)
          (Gate.applyNat (maModMultConstG (m+1) N a multBits) f)) = _
  rw [maModMultConstG_applyNat, maMultTargetSwapG_eq, maModMultConstG_applyNat]
  -- the three rewrites leave the LHS entirely in library terms; what remains is unfolding the
  --   in-place gate on the right, which `rw`'s own closing step will not do — it runs at
  --   Reducible transparency, the same wall `target_idx` hit in §13.
  rfl

/-- Anti-vacuity: the composition is a real three-part tree — at `multBits = 2` its middle factor
    already moves data across the two non-contiguous bands (§13's witness), so this is not a fold of
    `Gate.I`. -/
theorem maModMultInPlaceG_middle_is_not_trivial (bits N a ainv : Nat) :
    maModMultInPlaceG bits N a ainv 2
      = Gate.seq (maModMultConstG bits N a 2)
          (Gate.seq (maMultTargetSwapG bits 2) (maModMultConstG bits N ((N - ainv) % N) 2)) := rfl

/-! ## §15 The other two swap families — `register_swap` and `reverse_register_swap`

Both are `| 0 => Gate.I | k+1 => seq (aux k) (qubit_swap …)`, i.e. `ascGate` over a different wire
map, and both cells are the library `qubit_swap` — so both pin at the term level, like §13 and
unlike §12.  Completing the family named in `Gidney/Def.lean` Ticks 14 and 20.

The one structural difference, and it decides the induction.  `register_swap`'s cell depends on
`k` alone, so a plain induction on the trip count works.  `reverse_register_swap`'s cell is
`offB + (n - 1 - k)` — it closes over `n`, the very number the induction shrinks.  So its trip count
must be generalised separately, exactly as §12's fold had to be because the shared flag closed over
`multBits`.  Specialising first would make the hypothesis mention a reversal length that changes
each step, which is a different (and false) statement. -/

def maRegSwapG (n offA offB : Nat) : Gate :=
  ascGate (fun k => qubit_swap (offA + k) (offB + k)) n

theorem maRegSwapG_eq (n offA offB : Nat) :
    maRegSwapG n offA offB = register_swap n offA offB := by
  exact (ascGate_of_recursion (gt := fun k => qubit_swap (offA + k) (offB + k))
    rfl (fun _ => rfl) n).symm

theorem maRegSwap_lower (dim n offA offB : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 5 env
        (Circ.call "maRegSwap" [GExpr.lit n, GExpr.lit offA, GExpr.lit offB]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maRegSwapG n offA offB)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 4) (env := env)
        (n := "maRegSwap") rfl
        [GExpr.lit n, GExpr.lit offA, GExpr.lit offB] rfl]
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt maGadgets [] 3 (("k", 0+k) :: env)
            (Circ.seq
              (Circ.CX (GExpr.add (GExpr.lit offA) (GExpr.var "k"))
                (GExpr.add (GExpr.lit offB) (GExpr.var "k")))
              (Circ.seq
                (Circ.CX (GExpr.add (GExpr.lit offB) (GExpr.var "k"))
                  (GExpr.add (GExpr.lit offA) (GExpr.var "k")))
                (Circ.CX (GExpr.add (GExpr.lit offA) (GExpr.var "k"))
                  (GExpr.add (GExpr.lit offB) (GExpr.var "k"))))))
          n).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc_gate [] venv 0 _
    (fun k => qubit_swap (offA + k) (offB + k))
    (fun k => by
      rw [Nat.zero_add]
      exact congrArg some (by simp only [Nat.zero_add]; rfl)) n

def maRevRegSwapG (n offA offB : Nat) : Gate :=
  ascGate (fun k => qubit_swap (offA + k) (offB + (n - 1 - k))) n

/-- The trip count is generalised away from `n`.  `n` stays fixed inside the cell — it is the
    reversal length — while `m` shrinks.  Collapsing the two would state something else. -/
private theorem maRevRegSwapG_eq_aux (n offA offB : Nat) : ∀ m,
    ascGate (fun k => qubit_swap (offA + k) (offB + (n - 1 - k))) m
      = reverse_register_swap_aux n offA offB m := fun m =>
  (ascGate_of_recursion (gt := fun k => qubit_swap (offA + k) (offB + (n - 1 - k)))
    rfl (fun _ => rfl) m).symm

theorem maRevRegSwapG_eq (n offA offB : Nat) :
    maRevRegSwapG n offA offB = reverse_register_swap n offA offB :=
  maRevRegSwapG_eq_aux n offA offB n

theorem maRevRegSwap_lower (dim n offA offB : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt maGadgets [] 5 env
        (Circ.call "maRevRegSwap" [GExpr.lit n, GExpr.lit offA, GExpr.lit offB]
          MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (maRevRegSwapG n offA offB)) := by
  rw [FormalRV.QParam.elab_call_idM (genv := maGadgets) (aenv := []) (f := 4) (env := env)
        (n := "maRevRegSwap") rfl
        [GExpr.lit n, GExpr.lit offA, GExpr.lit offB] rfl]
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt maGadgets [] 3 (("k", 0+k) :: env)
            (Circ.seq
              (Circ.CX (GExpr.add (GExpr.lit offA) (GExpr.var "k"))
                (GExpr.add (GExpr.lit offB)
                  (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k"))))
              (Circ.seq
                (Circ.CX
                  (GExpr.add (GExpr.lit offB)
                    (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k")))
                  (GExpr.add (GExpr.lit offA) (GExpr.var "k")))
                (Circ.CX (GExpr.add (GExpr.lit offA) (GExpr.var "k"))
                  (GExpr.add (GExpr.lit offB)
                    (GExpr.sub (GExpr.sub (GExpr.lit n) (GExpr.lit 1)) (GExpr.var "k")))))))
          n).toBaseCom [] dim venv 0 = _
  exact toBaseCom_unrollAsc_gate [] venv 0 _
    (fun k => qubit_swap (offA + k) (offB + (n - 1 - k)))
    (fun k => by
      rw [Nat.zero_add]
      exact congrArg some (by simp only [Nat.zero_add]; rfl)) n

/-- At `n = 2` the two families differ: `maRegSwap` pairs `(10,20),(11,21)` and `maRevRegSwap` pairs
`(10,21),(11,20)`. At `n = 1` they are equal. -/
theorem maRegSwapG_and_reverse_differ :
    maRegSwapG 2 10 20 = Gate.seq (Gate.seq Gate.I (qubit_swap 10 20)) (qubit_swap 11 21)
    ∧ maRevRegSwapG 2 10 20 = Gate.seq (Gate.seq Gate.I (qubit_swap 10 21)) (qubit_swap 11 20)
    ∧ maRegSwapG 2 10 20 ≠ maRevRegSwapG 2 10 20 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## §16 `loadConst` and `prepareMaskedP` are the preparation gates of `Gidney/Def.lean`

`GidneySubtractFixup/Def.lean` declares `loadConst` and `prepareMaskedP`;
`ModularAdder/Gidney/Def.lean` declares `prepareConstRead` and `prepareMaskedConstRead`.
They are the same two functions:

    loadConst           | 0,_ => I | k+1, d => seq (loadConst k d)           (if d.testBit k then X (read_idx k) else I)
    prepareConstRead    | 0,_ => I | k+1, c => seq (prepareConstRead k c)    (if c.testBit k then X (read_idx k) else I)

and `prepareMaskedP` is `prepareMaskedConstRead` with its arguments permuted (`flagIdx` first
instead of last).

The gadgets `maPrepConst` and `maPrepMasked` of the `.prog` therefore cover both pairs
(`prepareConstRead_eq_ascGate` and `prepareMaskedConstRead_eq_ascGate` above), and the equalities
below prove it. -/

-- A selective `open`: the two names below are used unqualified.
open FormalRV.Arithmetic.ModularAdder.GidneySubtractFixup (loadConst prepareMaskedP)

theorem loadConst_eq_prepareConstRead (d : Nat) : ∀ (n : Nat),
    loadConst n d = prepareConstRead n d := by
  intro n
  -- §12b‴ twice: both sides are `ascGate` over the same cell, so they are equal to each other.
  rw [ascGate_of_recursion (gt := fun k => if d.testBit k then Gate.X (read_idx k) else Gate.I)
        (aux := fun j => loadConst j d) rfl (fun _ => rfl) n,
      ascGate_of_recursion (gt := fun k => if d.testBit k then Gate.X (read_idx k) else Gate.I)
        (aux := fun j => prepareConstRead j d) rfl (fun _ => rfl) n]

theorem prepareMaskedP_eq_prepareMaskedConstRead (p flagIdx : Nat) : ∀ (n : Nat),
    prepareMaskedP flagIdx n p
      = prepareMaskedConstRead n p flagIdx := by
  intro n
  rw [ascGate_of_recursion
        (gt := fun k => if p.testBit k then Gate.CX flagIdx (read_idx k) else Gate.I)
        (aux := fun j => prepareMaskedP flagIdx j p) rfl (fun _ => rfl) n,
      ascGate_of_recursion
        (gt := fun k => if p.testBit k then Gate.CX flagIdx (read_idx k) else Gate.I)
        (aux := fun j => prepareMaskedConstRead j p flagIdx) rfl (fun _ => rfl) n]

/-- And therefore the `.prog`'s `maPrepConst` block already carries `loadConst`: its parse lowers
    to `ascGate (maPrepConstCellG cst) bits`, which is this circuit. -/
theorem loadConst_eq_ascGate (d n : Nat) :
    loadConst n d
      = ascGate (maPrepConstCellG d) n := by
  rw [loadConst_eq_prepareConstRead d n, prepareConstRead_eq_ascGate d n]

theorem prepareMaskedP_eq_ascGate (p flagIdx n : Nat) :
    prepareMaskedP flagIdx n p
      = ascGate (maPrepMaskedCellG p flagIdx) n := by
  rw [prepareMaskedP_eq_prepareMaskedConstRead p flagIdx n,
    prepareMaskedConstRead_eq_ascGate p flagIdx n]

/-- Anti-vacuity: the shared circuit is not `Gate.I`.  At `d = 1` (bit 0 set) it is one `X` on
    `read_idx 0 = 0`, so these equalities are not two names for the empty gate. -/
theorem loadConst_is_not_trivial :
    loadConst 1 1 = Gate.seq Gate.I (Gate.X 0)
    ∧ prepareMaskedP 7 1 1
        = Gate.seq Gate.I (Gate.CX 7 0) := ⟨rfl, rfl⟩

end FormalRV.QParamSpec.CorpusArithModularAdder
