import FormalRV.Examples.Grover.Proof.StepRows

/-!
# Grover corpus rows: the program row

This part proves the `groverProgram` row by a zero-band release calculus over `grGadgets`. `KZ` facts
such as `kz_mcz_call_C`, `kz_groverIterationsC` and `kz_groverProgC` state which wires each call
leaves zero, `grProgC_zeroAt_inputs` and its neighbours cover the bands of the `ensures`, and
`groverProgram_correct` and `groverProgram_row_closed` close the row;
`groverProgram_row_is_satisfiable` shows it met at a witness.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisZeroAt
open FormalRV.QParamSpec.BasisTransport
open FormalRV.QParamSpec.BasisAncillaFreshness

namespace FormalRV.Examples.Grover

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.QParamSpec.CorpusShor
open FormalRV.Arithmetic

/-! # §17 The program row `groverProgram` — the release calculus over `grGadgets`.

These `open`s are placed here, not in the file header, so the earlier parts are unaffected.
-/

open FormalRV.Framework.BaseUCom (proj)
open FormalRV.QParam (elabAt)
open FormalRV.QParamSpec.BasisZeroAt (ZeroAt zeroAt_conj)
open FormalRV.Examples.Grover.Spec (groverEnv)
open FormalRV.QParamSpec.BasisTransport (BasisAct)
open FormalRV.Examples.Grover.Ancilla
open Matrix

/-! ## §0 the corpus gadget definitions -/

theorem mcz_defines_C :
    ∃ d : GadgetDef, GadgetEnv.find grGadgets "mcz" = some d
      ∧ d.params = ["n", "anc"]
      ∧ d.body = Circ.ite (GPred.nonzero ((GExpr.var "n").sub (.lit 2)))
          (Circ.call "andChain" [.var "n", .var "anc"] MapExpr.idM
            ⨾ Circ.ctrl (((GExpr.var "anc").add (GExpr.var "n")).sub (.lit 3))
                (Circ.Z ((GExpr.var "n").sub (.lit 1)))
            ⨾ Circ.call "andChainRev" [.var "n", .var "anc"] MapExpr.idM)
          (Circ.CZ (.lit 0) (.lit 1)) :=
  ⟨_, rfl, rfl, rfl⟩

theorem groverOracle_defines_C :
    ∃ d : GadgetDef, GadgetEnv.find grGadgets "groverOracle" = some d
      ∧ d.params = ["n", "s", "anc"]
      ∧ d.body = (Circ.forRange "i" (.lit 0) (.var "n")
            (Circ.ite (GPred.testBit (.var "s") (.var "i")) Circ.skip (Circ.X (.var "i")))
          ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
          ⨾ Circ.forRange "i" (.lit 0) (.var "n")
              (Circ.ite (GPred.testBit (.var "s") (.var "i")) Circ.skip (Circ.X (.var "i")))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem groverDiffusion_defines_C :
    ∃ d : GadgetDef, GadgetEnv.find grGadgets "groverDiffusion" = some d
      ∧ d.params = ["n", "anc"]
      ∧ d.body = (Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
          ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
          ⨾ Circ.call "mcz" [.var "n", .var "anc"] MapExpr.idM
          ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.X (.var "i"))
          ⨾ Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))) :=
  ⟨_, rfl, rfl, rfl⟩

theorem groverIterate_defines_C :
    ∃ d : GadgetDef, GadgetEnv.find grGadgets "groverIterate" = some d
      ∧ d.params = ["n", "s", "anc"]
      ∧ d.body = (Circ.call "groverOracle" [.var "n", .var "s", .var "anc"] MapExpr.idM
          ⨾ Circ.call "groverDiffusion" [.var "n", .var "anc"] MapExpr.idM) :=
  ⟨_, rfl, rfl, rfl⟩

/-! ## §1 `KZ` from a known lowering, and `PZ` from a diagonal conjugation -/

theorem kz_of_lower {dim q : Nat} {aenv : ArrEnv} {envL : VarEnv} {off : Nat} {c : Circ}
    {C₀ : BaseCom dim} (hl : c.toBaseCom aenv dim envL off = some C₀) (h : PZ dim q C₀) :
    KZ dim q aenv envL off c := by
  intro C hC
  have hE : C₀ = C := Option.some.inj (hl.symm.trans hC)
  subst hE
  exact h

theorem pz_of_conjBy_basisAct_id {dim q : Nat} (hq : q < dim) (C : BaseCom dim)
    (M : Square dim) (hC : ConjBy C M) (φ : (Nat → Bool) → ℂ)
    (h : BasisAct dim M φ id) : PZ dim q C := by
  intro ρ hρ
  rw [hC ρ]
  exact zeroAt_conj dim q M ρ (proj_comm_of_basisAct_id dim q hq M φ h) hρ

/-- the `n = 2` arm's block: a bare `CZ(0,1)` is diagonal. -/
theorem pz_czCom {dim q : Nat} (hq : q < dim) (h1 : 1 < dim) :
    PZ dim q (czCom dim 0 1) :=
  pz_of_conjBy_basisAct_id hq _ _ (conjBy_embedU _)
    (fun g => if g 0 = true ∧ g 1 = true then (-1 : ℂ) else 1)
    (fun g => czU_act 0 1 (by omega) (by omega) (by omega) g)

/-- the AND-chain arm's block: `mczMat` is diagonal, permutation `id`. -/
theorem pz_mczFullCom {dim q m0 anc : Nat} (hq : q < dim) (hanc : m0 + 3 ≤ anc)
    (hdim : anc + m0 < dim) :
    PZ dim q (Com.useq (mczChainCom dim m0 anc)
      (Com.useq (czCom dim (anc+m0) (m0+2)) (mczRevCom dim m0 anc))) :=
  pz_of_conjBy_basisAct_id hq _ _ (mcz_conj dim m0 anc)
    (fun g => if acFold anc m0 (ccxA 0 1 anc g) (anc+m0) = true
             ∧ acFold anc m0 (ccxA 0 1 anc g) (m0+2) = true then (-1 : ℂ) else 1)
    (fun g => mcz_mat_act dim m0 anc hanc hdim g)

/-! ## §2 (a) the `mcz` call -/

theorem kz_mcz_call_C {dim q : Nat} (env envL : VarEnv) (fu : Nat) (nE ancE : GExpr)
    (hq : q < dim)
    (hn : 2 ≤ nE.eval env []) (hanc : nE.eval env [] ≤ ancE.eval env [])
    (hfit : 0 + ancE.eval env [] + (nE.eval env [] - 2 - 1) < dim) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (fu + 9) env (Circ.call "mcz" [nE, ancE] MapExpr.idM)) := by
  have hlit : elabAt grGadgets [] (fu + 9) env (Circ.call "mcz" [nE, ancE] MapExpr.idM)
      = elabAt grGadgets [] (fu + 9) env
          (Circ.call "mcz" [GExpr.lit (nE.eval env []), GExpr.lit (ancE.eval env [])]
            MapExpr.idM) := rfl
  rw [hlit]
  rcases Nat.lt_or_ge (nE.eval env []) 3 with h2 | h3
  · have hn2 : nE.eval env [] = 2 := by omega
    have hd1 : 1 < dim := by omega
    have hlow : (elabAt grGadgets [] (fu + 9) env
        (Circ.call "mcz" [GExpr.lit (nE.eval env []), GExpr.lit (ancE.eval env [])]
          MapExpr.idM)).toBaseCom [] dim envL 0 = some (czCom dim 0 1) := by
      rw [hn2]; exact mcz_lower_G_n2 dim (ancE.eval env []) (fu + 1) env envL
    exact kz_of_lower hlow (pz_czCom hq hd1)
  · obtain ⟨m0, hm0⟩ : ∃ m0, nE.eval env [] = m0 + 3 := ⟨nE.eval env [] - 3, by omega⟩
    have hancm : m0 + 3 ≤ ancE.eval env [] := by omega
    have hdimm : ancE.eval env [] + m0 < dim := by omega
    have hlow : (elabAt grGadgets [] (fu + 9) env
        (Circ.call "mcz" [GExpr.lit (nE.eval env []), GExpr.lit (ancE.eval env [])]
          MapExpr.idM)).toBaseCom [] dim envL 0
        = some (Com.useq (mczChainCom dim m0 (ancE.eval env []))
            (Com.useq (czCom dim (ancE.eval env [] + m0) (m0 + 2))
              (mczRevCom dim m0 (ancE.eval env [])))) := by
      rw [hm0]; exact mcz_lower_G dim m0 (ancE.eval env []) (fu + 1) env envL
    exact kz_of_lower hlow (pz_mczFullCom hq hancm hdimm)

/-! ## §3 The bands, over `grGadgets` -/

theorem kz_hBand_C {dim q : Nat} (env envL : VarEnv) (g : Nat) (nE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ 0 + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.H (.var "i")))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  rw [FormalRV.QParam.elab_H]
  refine kz_H [] envL 0 _ ?_
  have hh := h i (by omega)
  show q ≠ 0 + (0 + i)
  omega

theorem kz_xBand_C {dim q : Nat} (env envL : VarEnv) (g : Nat) (nE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ 0 + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (g + 2) env
        (Circ.forRange "i" (.lit 0) nE (Circ.X (.var "i")))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  rw [FormalRV.QParam.elab_X]
  refine kz_X [] envL 0 _ ?_
  have hh := h i (by omega)
  show q ≠ 0 + (0 + i)
  omega

theorem kz_xMask_C {dim q : Nat} (env envL : VarEnv) (g : Nat) (nE sE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ 0 + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (g + 3) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.ite (GPred.testBit sE (.var "i")) Circ.skip (Circ.X (.var "i"))))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  rw [FormalRV.QParam.elab_ite]
  by_cases hb : (GPred.testBit sE (GExpr.var "i")).eval
      (("i", (GExpr.lit 0).eval env [] + i) :: env) [] = true
  · rw [ite_eq_left hb, FormalRV.QParam.elab_skip]
    exact kz_skip [] envL 0
  · rw [ite_eq_right hb, FormalRV.QParam.elab_X]
    refine kz_X [] envL 0 _ ?_
    have hh := h i (by omega)
    show q ≠ 0 + (0 + i)
    omega

/-! ## §4 (b) the oracle call -/

theorem kz_groverOracle_call_C {dim q : Nat} (env envL : VarEnv) (fu : Nat)
    (nE sE ancE : GExpr) (hq : q < dim)
    (hn : 2 ≤ nE.eval env []) (hanc : nE.eval env [] ≤ ancE.eval env [])
    (hfit : 0 + ancE.eval env [] + (nE.eval env [] - 2 - 1) < dim)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ 0 + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (fu + 12) env
        (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverOracle_defines_C
  show KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 11 + 1) env
    (Circ.call "groverOracle" [nE, sE, ancE] MapExpr.idM))
  rw [FormalRV.QParam.elab_call_idM grGadgets [] (fu + 11) env hfind [nE, sE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 9 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
        (Circ.ite (GPred.testBit (.lit (sE.eval env [])) (.var "i")) Circ.skip
          (Circ.X (.var "i")))
      ⨾ Circ.call "mcz" [.lit (nE.eval env []), .lit (ancE.eval env [])] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env []))
          (Circ.ite (GPred.testBit (.lit (sE.eval env [])) (.var "i")) Circ.skip
            (Circ.X (.var "i")))))
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  exact kz_seq (kz_xMask_C env envL _ _ _ h)
    (kz_seq (kz_mcz_call_C env envL _ _ _ hq hn hanc hfit)
      (kz_xMask_C env envL _ _ _ h))

/-! ## §5 (c) the diffusion call -/

theorem kz_groverDiffusion_call_C {dim q : Nat} (env envL : VarEnv) (fu : Nat)
    (nE ancE : GExpr) (hq : q < dim)
    (hn : 2 ≤ nE.eval env []) (hanc : nE.eval env [] ≤ ancE.eval env [])
    (hfit : 0 + ancE.eval env [] + (nE.eval env [] - 2 - 1) < dim)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ 0 + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (fu + 14) env
        (Circ.call "groverDiffusion" [nE, ancE] MapExpr.idM)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverDiffusion_defines_C
  show KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 13 + 1) env
    (Circ.call "groverDiffusion" [nE, ancE] MapExpr.idM))
  rw [FormalRV.QParam.elab_call_idM grGadgets [] (fu + 13) env hfind [nE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 9 + 1 + 1 + 1 + 1) env
    (Circ.forRange "i" (.lit 0) (.lit (nE.eval env [])) (Circ.H (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env [])) (Circ.X (.var "i"))
      ⨾ Circ.call "mcz" [.lit (nE.eval env []), .lit (ancE.eval env [])] MapExpr.idM
      ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env [])) (Circ.X (.var "i"))
      ⨾ Circ.forRange "i" (.lit 0) (.lit (nE.eval env [])) (Circ.H (.var "i"))))
  rw [FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq,
    FormalRV.QParam.elab_seq]
  exact kz_seq (kz_hBand_C env envL _ _ h)
    (kz_seq (kz_xBand_C env envL _ _ h)
      (kz_seq (kz_mcz_call_C env envL _ _ _ hq hn hanc hfit)
        (kz_seq (kz_xBand_C env envL _ _ h)
          (kz_hBand_C env envL _ _ h))))

/-! ## §6 (d) one `groverIterate` call -/

theorem kz_groverIterate_call_C {dim q : Nat} (env envL : VarEnv) (fu : Nat)
    (nE sE ancE : GExpr) (hq : q < dim)
    (hn : 2 ≤ nE.eval env []) (hanc : nE.eval env [] ≤ ancE.eval env [])
    (hfit : 0 + ancE.eval env [] + (nE.eval env [] - 2 - 1) < dim)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ 0 + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (fu + 16) env
        (Circ.call "groverIterate" [nE, sE, ancE] MapExpr.idM)) := by
  obtain ⟨d, hfind, hparams, hbody⟩ := groverIterate_defines_C
  show KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 15 + 1) env
    (Circ.call "groverIterate" [nE, sE, ancE] MapExpr.idM))
  rw [FormalRV.QParam.elab_call_idM grGadgets [] (fu + 15) env hfind [nE, sE, ancE]
        (m := MapExpr.idM) rfl, hparams, hbody]
  show KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 14 + 1) env
    (Circ.call "groverOracle"
        [.lit (nE.eval env []), .lit (sE.eval env []), .lit (ancE.eval env [])] MapExpr.idM
      ⨾ Circ.call "groverDiffusion"
          [.lit (nE.eval env []), .lit (ancE.eval env [])] MapExpr.idM))
  rw [FormalRV.QParam.elab_seq]
  exact kz_seq (kz_groverOracle_call_C env envL (fu + 2) _ _ _ hq hn hanc hfit h)
    (kz_groverDiffusion_call_C env envL fu _ _ hq hn hanc hfit h)

/-! ## §7 (e) the `k` iterations -/

theorem kz_groverIterationsC {dim q : Nat} (env envL : VarEnv) (fu : Nat)
    (hq : q < dim)
    (hn : 2 ≤ (GExpr.var "n").eval env [])
    (hanc : (GExpr.var "n").eval env [] ≤ (GExpr.var "anc").eval env [])
    (hfit : 0 + (GExpr.var "anc").eval env [] + ((GExpr.var "n").eval env [] - 2 - 1) < dim)
    (h : ∀ w : Nat, w < (GExpr.var "n").eval env [] → q ≠ 0 + w)
    (hkn : ∀ x : Nat, (GExpr.var "n").eval (("r", x) :: env) []
      = (GExpr.var "n").eval env [])
    (hka : ∀ x : Nat, (GExpr.var "anc").eval (("r", x) :: env) []
      = (GExpr.var "anc").eval env []) :
    KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 17) env
      (Circ.forRange "r" (.lit 0) (.var "k")
        (Circ.call "groverIterate" [.var "n", .var "s", .var "anc"] MapExpr.idM))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i _ => ?_)
  refine kz_groverIterate_call_C _ envL fu _ _ _ hq ?_ ?_ ?_ ?_
  · rw [hkn]; exact hn
  · rw [hkn, hka]; exact hanc
  · rw [hkn, hka]; exact hfit
  · rw [hkn]; exact h

/-! ## §8 The assembler's instance — (e) at fuel 30, at `groverEnv`

`30 = 13 + 17`, and `30 + 1 + 1 = 32` is the whole program's fuel.  `hkn`/`hka` are `rfl` at
`groverEnv` because the loop binder is `"r"` and `groverEnv` binds `"n"`/`"anc"` — a binder named
`"n"` would have shadowed and this would be false. -/

theorem kz_groverIterationsC_at30 {dim q : Nat} (n k s anc rec : Nat) (envL : VarEnv)
    (hq : q < dim) (hn : 2 ≤ n) (hanc : n ≤ anc) (hfit : 0 + anc + (n - 2 - 1) < dim)
    (h : ∀ w : Nat, w < n → q ≠ 0 + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] 30 (groverEnv n k s anc rec)
        (Circ.forRange "r" (.lit 0) (.var "k")
          (Circ.call "groverIterate" [.var "n", .var "s", .var "anc"] MapExpr.idM))) :=
  kz_groverIterationsC (groverEnv n k s anc rec) envL 13 hq
    hn hanc hfit h (fun _ => rfl) (fun _ => rfl)

/-! ## §9 Anti-vacuity — the loop really lowers at a live point, so `KZ` is not empty there. -/

theorem kz_iterations_lowering_exists :
    ∃ C : BaseCom 16,
      (elabAt grGadgets [] 30 (groverEnv 4 1 3 4 8)
        (Circ.forRange "r" (.lit 0) (.var "k")
          (Circ.call "groverIterate" [.var "n", .var "s", .var "anc"] MapExpr.idM))).toBaseCom
          [] 16 (groverEnv 4 1 3 4 8) 0 = some C := ⟨_, rfl⟩

/-! ## §10 Bonus — the readout band and the whole corpus program, at fuel 32 -/

theorem kz_recordBand_C {dim q : Nat} (env envL : VarEnv) (g : Nat) (nE recE : GExpr)
    (h : ∀ w : Nat, w < nE.eval env [] → q ≠ 0 + w)
    (hr : ∀ x w : Nat, w < nE.eval env [] → q ≠ recE.eval (("i", x) :: env) [] + w) :
    KZ dim q [] envL 0
      (elabAt grGadgets [] (g + 5) env
        (Circ.forRange "i" (.lit 0) nE
          (Circ.mzInto (.var "i") (recE.add (.var "i"))))) := by
  rw [FormalRV.QParam.elab_forRange]
  refine kz_unrollAsc _ (fun i hi => ?_)
  have hh := h i (by omega)
  have hhr := hr (0 + i) i (by omega)
  rw [Circ.mzInto, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_measure,
    FormalRV.QParam.elab_cif, FormalRV.QParam.elab_X]
  refine kz_seq (kz_measure [] envL 0 _ _ ?_ ?_) (kz_cif ?_ (kz_X [] envL 0 _ ?_))
  · show q ≠ 0 + (0 + i); omega
  · show q ≠ recE.eval (("i", 0 + i) :: env) [] + (0 + i); omega
  · show q ≠ recE.eval (("i", 0 + i) :: env) [] + (0 + i); omega
  · show q ≠ 0 + (0 + i); omega

/-- the whole corpus `groverProgram` circuit — the exact term `prog_def grProgC` produces. -/
def grProgTerm : Circ :=
  Circ.forRange "i" (.lit 0) (.var "n") (Circ.H (.var "i"))
    ⨾ Circ.forRange "r" (.lit 0) (.var "k")
        (Circ.call "groverIterate" [.var "n", .var "s", .var "anc"] MapExpr.idM)
    ⨾ Circ.forRange "i" (.lit 0) (.var "n")
        (Circ.mzInto (.var "i") (((GExpr.var "rec").add (.var "n")).add (.var "i")))

theorem kz_groverProgC {dim q : Nat} (env envL : VarEnv) (fu : Nat)
    (hq : q < dim)
    (hn : 2 ≤ (GExpr.var "n").eval env [])
    (hanc : (GExpr.var "n").eval env [] ≤ (GExpr.var "anc").eval env [])
    (hfit : 0 + (GExpr.var "anc").eval env [] + ((GExpr.var "n").eval env [] - 2 - 1) < dim)
    (h : ∀ w : Nat, w < (GExpr.var "n").eval env [] → q ≠ 0 + w)
    (hr : ∀ w : Nat, w < (GExpr.var "n").eval env [] →
      q ≠ (GExpr.var "rec").eval env [] + (GExpr.var "n").eval env [] + w)
    (hkn : ∀ x : Nat, (GExpr.var "n").eval (("r", x) :: env) []
      = (GExpr.var "n").eval env [])
    (hka : ∀ x : Nat, (GExpr.var "anc").eval (("r", x) :: env) []
      = (GExpr.var "anc").eval env [])
    (hkr : ∀ x : Nat, ((GExpr.var "rec").add (GExpr.var "n")).eval (("i", x) :: env) []
      = (GExpr.var "rec").eval env [] + (GExpr.var "n").eval env []) :
    KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 19) env grProgTerm) := by
  show KZ dim q [] envL 0 (elabAt grGadgets [] (fu + 17 + 1 + 1) env grProgTerm)
  rw [grProgTerm, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
  exact kz_seq (kz_hBand_C env envL _ _ h)
    (kz_seq (kz_groverIterationsC env envL fu hq hn hanc hfit h hkn hka)
      (kz_recordBand_C env envL _ _ _ h (fun x w hw => by rw [hkr x]; exact hr w hw)))

prog_def grProgC from "FormalRV/Examples/Grover/Grover.prog"

/-- the parsed corpus program is `grProgTerm`. -/
theorem grProgC_eq : grProgC = grProgTerm := rfl

/-- the whole corpus program keeps every ancilla wire `anc + j` clean, at fuel 32. -/
theorem kz_grProgC_at32 {dim : Nat} (n k s anc rec j : Nat)
    (hn : 2 ≤ n) (hanc : n ≤ anc) (hrec : anc + (n - 2) ≤ rec) (hdim : rec + n + n ≤ dim)
    (hj : j < n - 2) :
    KZ dim (anc + j) [] (groverEnv n k s anc rec) 0
      (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC) := by
  rw [grProgC_eq]
  refine kz_groverProgC (groverEnv n k s anc rec) _ 13
    (by show anc + j < dim; omega) (by show 2 ≤ n; omega) (by show n ≤ anc; omega)
    (by show 0 + anc + (n - 2 - 1) < dim; omega) ?_ ?_ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl)
  · intro w hw
    have : w < n := hw
    show anc + j ≠ 0 + w
    omega
  · intro w hw
    have : w < n := hw
    show anc + j ≠ rec + n + w
    omega

/-- **And the column is not empty there.**  `KZ` is vacuously true whenever the lowering fails,
    so existence alone is not enough and neither is the `KZ` alone — this pairs them at a point
    where `n = 4` forces the `mcz` gadget's compile-time `if` into the **AND-chain** arm
    (`m0 = 1`, one real chain trip) and `k = 1` makes the iteration loop run. -/
theorem kz_iterations_is_not_vacuous :
    ∃ C : BaseCom 16,
      (elabAt grGadgets [] 30 (groverEnv 4 1 3 4 8)
        (Circ.forRange "r" (.lit 0) (.var "k")
          (Circ.call "groverIterate" [.var "n", .var "s", .var "anc"] MapExpr.idM))).toBaseCom
          [] 16 (groverEnv 4 1 3 4 8) 0 = some C
      ∧ PZ 16 4 C := by
  obtain ⟨C, hC⟩ := kz_iterations_lowering_exists
  refine ⟨C, hC, ?_⟩
  exact kz_groverIterationsC_at30 (dim := 16) (q := 4) 4 1 3 4 8 (groverEnv 4 1 3 4 8)
    (by omega) (by omega) (by omega) (by omega) (fun w hw => by omega) C hC

#print axioms mcz_defines_C
#print axioms groverOracle_defines_C
#print axioms groverDiffusion_defines_C
#print axioms groverIterate_defines_C
#print axioms kz_of_lower
#print axioms pz_of_conjBy_basisAct_id
#print axioms pz_czCom
#print axioms pz_mczFullCom
#print axioms kz_mcz_call_C
#print axioms kz_hBand_C
#print axioms kz_xBand_C
#print axioms kz_xMask_C
#print axioms kz_groverOracle_call_C
#print axioms kz_groverDiffusion_call_C
#print axioms kz_groverIterate_call_C
#print axioms kz_groverIterationsC
#print axioms kz_groverIterationsC_at30
#print axioms kz_iterations_lowering_exists
#print axioms kz_recordBand_C
#print axioms kz_groverProgC
#print axioms grProgC_eq
#print axioms kz_grProgC_at32
#print axioms kz_iterations_is_not_vacuous

/-! ## §11 The data band `[0, n)` — released by the readout

Not preserved: the `H` band and the iterations write these wires.  They come back to `|0⟩` because
the readout measures each one into its record slot and then `X`-corrects — the release calculus,
not a freshness argument.  Three factors welded by `cz_seq_right`: `KZ` at the slot on the prefix,
`EZ` on the readout suffix. -/

theorem grProgC_zeroAt_inputs {dim : Nat} (n k s anc rec : Nat)
    (hn : 2 ≤ n) (hanc : n ≤ anc) (hrec : anc + (n - 2) ≤ rec) (hdimW : rec + n + n ≤ dim)
    (i : Nat) (hi : i < n)
    (C : BaseCom dim)
    (hC : (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom
            [] dim (groverEnv n k s anc rec) 0 = some C) :
    ZeroAt dim i (c_eval C (pureOf dim (fun _ => false))) := by
  have hsd : rec + n + i < dim := by omega
  have hez : FormalRV.Examples.MeasAdder.Ancilla.CZc dim (0 + i) (rec + n + i) []
      (groverEnv n k s anc rec)
      (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC) := by
    rw [grProgC_eq, grProgTerm, FormalRV.QParam.elab_seq, FormalRV.QParam.elab_seq]
    refine FormalRV.Examples.MeasAdder.Ancilla.cz_seq_right
      (kz_hBand_C (groverEnv n k s anc rec) (groverEnv n k s anc rec) 29 (GExpr.var "n") ?_)
      (FormalRV.Examples.MeasAdder.Ancilla.cz_seq_right
        (kz_groverIterationsC_at30 n k s anc rec (groverEnv n k s anc rec)
          hsd hn hanc (by omega) ?_)
        (FormalRV.Examples.Grover.Readout.ez_recordBand (genv := grGadgets) []
          (groverEnv n k s anc rec) (groverEnv n k s anc rec) 25 0
          (GExpr.var "n") ((GExpr.var "rec").add (GExpr.var "n")) (rec + n)
          (fun _ => rfl)
          (FormalRV.Examples.Grover.Readout.grover_hband_is_satisfiable n anc rec hanc hrec)
          i hi))
    · intro w hw
      have hw' : w < n := hw
      show rec + n + i ≠ 0 + w
      omega
    · intro w hw
      have hw' : w < n := hw
      show rec + n + i ≠ 0 + w
      omega
  have hres := hez C hC (pureOf dim (fun _ => false))
    (FormalRV.QParamSpec.BasisZeroAt.zeroAt_pureOf dim (rec + n + i) _ hsd rfl)
  rwa [Nat.zero_add] at hres

/-! ## §12 The rest of the band `[n, rec + n)` — never touched, or uncomputed

Includes the ancilla band `[anc, anc + n - 2)`, which is written (by `andChain`) and comes back to
`|0⟩` only because `mcz` uncomputes it — that is `mcz_mat_act`'s permutation `id`, inside
`kz_groverProgC`. -/

theorem grProgC_zeroAt_above_inputs {dim : Nat} (n k s anc rec : Nat)
    (hn : 2 ≤ n) (hanc : n ≤ anc) (hrec : anc + (n - 2) ≤ rec) (hdimW : rec + n + n ≤ dim)
    (q : Nat) (hlo : n ≤ q) (hhi : q < rec + n)
    (C : BaseCom dim)
    (hC : (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom
            [] dim (groverEnv n k s anc rec) 0 = some C) :
    ZeroAt dim q (c_eval C (pureOf dim (fun _ => false))) := by
  have hqd : q < dim := by omega
  have hkz : KZ dim q [] (groverEnv n k s anc rec) 0
      (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC) := by
    rw [grProgC_eq]
    refine kz_groverProgC (groverEnv n k s anc rec) (groverEnv n k s anc rec) 13
      hqd (by show 2 ≤ n; omega) (by show n ≤ anc; omega)
      (by show 0 + anc + (n - 2 - 1) < dim; omega) ?_ ?_
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    · intro w hw
      have hw' : w < n := hw
      show q ≠ 0 + w
      omega
    · intro w hw
      have hw' : w < n := hw
      show q ≠ rec + n + w
      omega
  exact hkz C hC _ (FormalRV.QParamSpec.BasisZeroAt.zeroAt_pureOf dim q _ hqd rfl)

/-! ## §13 The whole `ensures` band `[0, rec + n)`, end to end -/

theorem grProgC_zeroAt_below_records {dim : Nat} (n k s anc rec : Nat)
    (hn : 2 ≤ n) (hanc : n ≤ anc) (hrec : anc + (n - 2) ≤ rec) (hdimW : rec + n + n ≤ dim)
    (q : Nat) (hq : q < rec + n)
    (C : BaseCom dim)
    (hC : (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom
            [] dim (groverEnv n k s anc rec) 0 = some C) :
    ZeroAt dim q (c_eval C (pureOf dim (fun _ => false))) := by
  by_cases h : q < n
  · exact grProgC_zeroAt_inputs n k s anc rec hn hanc hrec hdimW q h C hC
  · exact grProgC_zeroAt_above_inputs n k s anc rec hn hanc hrec hdimW q (by omega) hq C hC

/-! ## §14 The row -/

qparmspec_def grProgReq from "FormalRV/Examples/Grover/Grover.prog" for "groverProgram"

/-- the two parses agree — no second block was introduced. -/
theorem gp_is_grProgramReq : grProgReq = grProgramReq := rfl

theorem gp_binders : grProgReq.binders = [] := rfl

theorem gp_ensures_is_a_writer :
    grProgReq.ensures.map (fun a => (Assertion.asWriter a).isSome) = some true := rfl

/-- The obligation, reduced — as a top-level `rfl` (an inline `show` measurably fails). -/
theorem gp_obligation (de : DefEnv) (F : Nat) (c : Ctx) (dim : Nat) (C : BaseCom dim) :
    specTriple grProgReq de F c dim C
      = satisfiesWriter de F c dim
          (Writer.ketConst false (.range .q (.lit 0) ((SExpr.var "rec").add (SExpr.var "n"))))
          (c_eval C
            (Ket.toVec de F c dim
                (.w (.ketConst false
                  (.range .q (.lit 0) ((SExpr.var "rec").add (SExpr.var "n")))))
              * (Ket.toVec de F c dim
                  (.w (.ketConst false
                    (.range .q (.lit 0) ((SExpr.var "rec").add (SExpr.var "n"))))))ᴴ)) := rfl

/-- **`groverProgram` meets its corpus spec**, given the per-wire release family. -/
theorem groverProgram_correct (de : DefEnv) (F : Nat) (c : Ctx) (dim n k s anc rec : Nat)
    (hRN : SExpr.evalF de F c ((SExpr.var "rec").add (SExpr.var "n")) = ((rec + n : Nat) : ℂ))
    (C : BaseCom dim)
    (hzero : ∀ q : Nat, q < rec + n →
      ZeroAt dim q (c_eval C (pureOf dim (fun _ => false)))) :
    specTriple grProgReq de F c dim C := by
  rw [gp_obligation, toVec_ketConst_false de F c dim
        (.range .q (.lit 0) ((SExpr.var "rec").add (SExpr.var "n")))]
  refine satisfiesWriter_ketConst_of_support de F c dim _ false C _
    (outer_conjTranspose _) (fun q hq => ?_)
  rw [wires_range_zero de F c ((SExpr.var "rec").add (SExpr.var "n")) (rec + n) hRN,
      List.mem_range] at hq
  exact hzero q hq

/-- **The row, closed — no `hzero` hypothesis left.**

Every hypothesis is a conjunct of the block's own `requires`, and the circuit is the parse of
`Grover.prog`'s `groverProgram` (`grProgC`), lowered over the file's own gadget env
(`grGadgets`).  `rec + n + n ≤ dim` is the record-band bound the `requires` line was missing —
the readout writes `c[i]` at absolute wire `rec + n + i`, so without it the lowering refuses and
`specSat`'s existence conjunct is unsatisfiable.  It was added to the `.prog` text. -/
theorem groverProgram_row_closed (de : DefEnv) (F : Nat) (c : Ctx) (dim n k s anc rec : Nat)
    (hn : 2 ≤ n) (hanc : n ≤ anc) (hrec : anc + (n - 2) ≤ rec) (hdimW : rec + n + n ≤ dim)
    (hRN : SExpr.evalF de F c ((SExpr.var "rec").add (SExpr.var "n")) = ((rec + n : Nat) : ℂ))
    (C : BaseCom dim)
    (hC : (elabAt grGadgets [] 32 (groverEnv n k s anc rec) grProgC).toBaseCom
            [] dim (groverEnv n k s anc rec) 0 = some C) :
    specTriple grProgReq de F c dim C :=
  groverProgram_correct de F c dim n k s anc rec hRN C
    (fun q hq => grProgC_zeroAt_below_records n k s anc rec hn hanc hrec hdimW q hq C hC)

/-! ## §15 Anti-vacuity -/

/-- **The row is not met by refusal** — the lowering exists at a live point, and the `ensures`
    band there has twelve wires, so `padBand dim [] M = 1` is not what makes it true. -/
theorem groverProgram_row_is_satisfiable :
    ∃ C : BaseCom 16,
      (elabAt grGadgets [] 32 (groverEnv 4 1 9 4 8) grProgC).toBaseCom
          [] 16 (groverEnv 4 1 9 4 8) 0 = some C
        ∧ 0 < comOps C
        ∧ ∀ q : Nat, q < 12 → ZeroAt 16 q (c_eval C (pureOf 16 (fun _ => false))) :=
  ⟨_, rfl, by decide,
   fun q hq => grProgC_zeroAt_below_records 4 1 9 4 8 (by omega) (by omega) (by omega)
     (by omega) q hq _ rfl⟩

#print axioms grProgC_zeroAt_inputs
#print axioms grProgC_zeroAt_above_inputs
#print axioms grProgC_zeroAt_below_records
#print axioms groverProgram_correct
#print axioms groverProgram_row_closed
#print axioms groverProgram_row_is_satisfiable

end FormalRV.Examples.Grover
