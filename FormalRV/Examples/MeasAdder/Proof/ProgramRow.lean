import FormalRV.Examples.MeasAdder.Proof.AddMeasuredRow

/-!
# MeasAdder rows: the measAdder program row

This part proves row (c), the program block `measAdder`. `maProg_lower` pins the program's lowering,
`maPrefix_chan_gen` gives the measurement-free prefix at an arbitrary basis state, `MxLC_maProg` the
program's mixture ledger, and `maG0` with its readings the basis the `assumes` writes.
`measAdder_correct` and `measAdder_meets_its_spec` close the row, and
`measAdder_row_is_satisfiable` shows it met at a witness.
-/

open FormalRV.QParamSpec
open FormalRV.QParamSpec.BasisZeroAt

/-! ## P12 row (c) — `measAdder`, the program block -/

namespace FormalRV.Examples.MeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.MeasAdder.Spec
open FormalRV.Arithmetic
open Matrix

prog_def maProgC from "FormalRV/Examples/MeasAdder/MeasAdder.prog"

/-- **The program's record base is already physical.**  The surface `gidneyAddMeasured(n, 0)`
    arrives here as `cb := 3*n` — `Circ.rebaseRecArgs` substituted the program's declared `q:`
    width for the surface `0`.  ⇒ the record band is `[3n, 4n)` and `requires 4*n ≤ dim` is exactly
    what contains it. -/
theorem maProgC_body : maProgC
    = Circ.call "gidneyAddMeasured"
        [GExpr.var "n", (GExpr.lit 3).mul (GExpr.var "n")] (MapExpr.gen (GExpr.var "#i")) := rfl

theorem maProg_lower (dim J : Nat) :
    (FormalRV.QParam.elabAt maGadgets [] 24 [("n", J+2)] maProgC).toBaseCom
        [] dim [("n", J+2)] 0
      = some (Com.useq (maFwdCom dim 0 J)
          (Com.useq (maCasCom dim 0 (J+2)) (maRevComAt dim 0 J (3*(J+2))))) := by
  show (match (FormalRV.QParam.elabAt maGadgets [] 22 [("n", J+2)]
                 (Circ.call "gidneyForward" [GExpr.lit (J+2)] MapExpr.idM)).toBaseCom
                   [] dim [("n", J+2)] 0,
              (match (FormalRV.QParam.elabAt maGadgets [] 21 [("n", J+2)]
                       (Circ.call "finalCxCascade" [GExpr.lit (J+2)] MapExpr.idM)).toBaseCom
                         [] dim [("n", J+2)] 0,
                     (FormalRV.QParam.elabAt maGadgets [] 21 [("n", J+2)]
                       (Circ.call "gidneyMeasReverse"
                         [GExpr.lit (J+2), GExpr.lit (3*(J+2))] MapExpr.idM)).toBaseCom
                         [] dim [("n", J+2)] 0 with
               | some p, some q => some (Com.useq p q)
               | _, _ => none) with
        | some p, some q => some (Com.useq p q)
        | _, _ => none) = _
  rw [maFwd_lower22 dim 0 J 0 [("n", J+2)], maCas_lower21 dim 0 J 0 [("n", J+2)],
    maRev_lower21 dim 0 J (3*(J+2)) [("n", J+2)]]

/-! ### the measurement-free prefix at an arbitrary basis state -/

theorem fpAct_fold : ∀ (m : Nat) (f : BasisFn),
    (List.range (m+1)).foldl (fun g k => fpAct k g) f = vFwd m f := by
  intro m
  induction m with
  | zero => intro f; rfl
  | succ M ih =>
      intro f
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih f]
      rfl

theorem cas_fold : ∀ (m : Nat) (f : BasisFn),
    (List.range m).foldl (fun g k => cxAct (3*k) (3*k+1) g) f = vCas m f := by
  intro m
  induction m with
  | zero => intro f; rfl
  | succ M ih =>
      intro f
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih f]
      rfl

theorem maPrefix_chan_gen (dim J : Nat) (hdim : 3*J+6 ≤ dim) (f : BasisFn) :
    c_eval (Com.useq (maFwdCom dim 0 J) (maCasCom0 dim (J+2))) (pureOf dim f)
      = pureOf dim (vCas (J+2) (vLast (J+1) (vFwd J f))) := by
  have hfwd : c_eval (maFwdCom dim 0 J) (pureOf dim f)
      = pureOf dim (vLast (J+1) (vFwd J f)) := by
    have hloop := c_eval_loop_basis (dim := dim) (fpCell dim 0) fpAct (List.range (J+1))
      (fun k hk g => by
        have hkM := List.mem_range.mp hk
        cases k with
        | zero => exact fpCell_zero_basis dim (by omega) g
        | succ K => exact fpCell_succ_basis dim K (by omega) g) f
    show c_eval (glCell dim 0 (J+1)) (c_eval _ (pureOf dim _)) = _
    rw [hloop, fpAct_fold J f, glCell_basis dim (J+1) (by omega) (by omega) _]
    rfl
  show c_eval (maCasCom0 dim (J+2)) (c_eval (maFwdCom dim 0 J) (pureOf dim f)) = _
  rw [hfwd]
  have hloop2 := c_eval_loop_basis (dim := dim)
    (fun k => Com.embedU (BaseUCom.CNOT (3*k) (3*k+1)))
    (fun k g => cxAct (3*k) (3*k+1) g) (List.range (J+2))
    (fun k hk g => by
      have hkM := List.mem_range.mp hk
      exact ma_cx_chan dim (3*k) (3*k+1) (by omega) (by omega) (by omega) g)
    (vLast (J+1) (vFwd J f))
  simp only [maCasCom0]
  rw [hloop2, cas_fold (J+2) _]

theorem MxLC_maProg (dim J : Nat) (hdim : 4*(J+2) ≤ dim) :
    MxLC dim (3*(J+2)) (J+2)
      (Com.useq (maFwdCom dim 0 J)
        (Com.useq (maCasCom dim 0 (J+2)) (maRevComAt dim 0 J (3*(J+2)))))
      (vAll J) := by
  rw [maCasCom_zero, maRevComAt_zero]
  have hFr : Frames (3*(J+2)) (fun g => vCas (J+2) (vLast (J+1) (vFwd J g))) :=
    Frames_comp _ (fun g => vLast (J+1) (vFwd J g)) (vCas (J+2))
      (Frames_comp _ (vFwd J) (vLast (J+1))
        (Frames_vFwd _ J (by omega)) (Frames_vLast _ (J+1) (by omega)))
      (Frames_vCas _ (J+2) (by omega))
  intro f hf
  show c_eval (maRevCom dim J (3*(J+2)))
    (c_eval (maCasCom0 dim (J+2)) (c_eval (maFwdCom dim 0 J) (pureOf dim f))) = _
  rw [show c_eval (maCasCom0 dim (J+2)) (c_eval (maFwdCom dim 0 J) (pureOf dim f))
      = pureOf dim (vCas (J+2) (vLast (J+1) (vFwd J f))) from
    maPrefix_chan_gen dim J (by omega) f]
  rw [MxLC_maRev dim J (3*(J+2)) (by omega) (by omega) (by omega) _
    (fun i hi => by
      rw [Frames_fixes hFr f (3*(J+2)+i) (by omega)]
      exact hf i hi)]
  rfl

/-! ### the `ketConst` fold, and the basis the `assumes` writes -/

end FormalRV.Examples.MeasAdder

/-! ## P13 row (c) — the writer half, and the row -/

namespace FormalRV.Examples.MeasAdder

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.Framework.BaseCom
open FormalRV.QParamSpec.BasisRail
open FormalRV.Examples.MeasAdder.Spec
open FormalRV.Arithmetic
open Matrix

abbrev maBand (o : Nat) : Band :=
  Band.strided Space.q (SExpr.lit o) (SExpr.mul (.lit 3) (.var "n")) (SExpr.lit 3)

theorem measAdder_binders : maMeasAdderReq.binders
    = [("a", some (SExpr.pow (.lit 2) (.var "n"))),
       ("b", some (SExpr.pow (.lit 2) (.var "n")))] := rfl

theorem measAdder_assumes : maMeasAdderReq.assumes
    = some { ket := .w (((Writer.ketE (.var "a") (maBand 0)).tensor
        (Writer.ketE (.var "b") (maBand 1))).tensor
        (Writer.ketConst false (maBand 2))) } := rfl

theorem measAdder_ensures : maMeasAdderReq.ensures
    = some { ket := .w (((Writer.ketE (.var "a") (maBand 0)).tensor
        (Writer.ketE (SExpr.mod (SExpr.add (.var "a") (.var "b"))
            (SExpr.pow (.lit 2) (.var "n"))) (maBand 1))).tensor
        (Writer.ketConst false (maBand 2))) } := rfl

theorem maBand_wires (F : Nat) (c : Ctx) (N o : Nat) (ho : o < 3) (hN : 1 ≤ N)
    (hW : SExpr.evalF maDefs F c (SExpr.mul (.lit 3) (.var "n")) = ((3*N : Nat) : ℂ)) :
    Band.wires maDefs F c (maBand o) = strideWires o 3 N := by
  rw [wires_strided_q maDefs F c _ _ _ o (3*N) 3
    (evalF_lit_any _ _ _ _) hW (evalF_lit_any _ _ _ _) (by omega)]
  congr 1
  omega

/-! ### the basis the `assumes` writes -/

noncomputable def maG0 (N av bv : Nat) : BasisFn :=
  (strideWires 2 3 N).foldl (fun g w => setAt g w false)
    (writeBits (strideWires 1 3 N) bv (writeBits (strideWires 0 3 N) av (fun _ => false)))

theorem maG0_read (N av bv i : Nat) (hi : i < N) : maG0 N av bv (3*i) = Nat.testBit av i := by
  rw [maG0, foldl_setAtBit_notMem false _ _ (3*i) (by
      rw [mem_strideWires]; rintro ⟨j, _, hj⟩; omega),
    writeBits_stride_off 1 3 bv N _ (3*i) (fun j _ => by omega),
    show (3*i : Nat) = 0 + 3*i from by omega,
    writeBits_stride_at 0 3 av (by omega) N _ i hi]

theorem maG0_tgt (N av bv i : Nat) (hi : i < N) : maG0 N av bv (3*i+1) = Nat.testBit bv i := by
  rw [maG0, foldl_setAtBit_notMem false _ _ (3*i+1) (by
      rw [mem_strideWires]; rintro ⟨j, _, hj⟩; omega),
    show (3*i+1 : Nat) = 1 + 3*i from by omega,
    writeBits_stride_at 1 3 bv (by omega) N _ i hi]

theorem maG0_carry (N av bv i : Nat) : maG0 N av bv (3*i+2) = false := by
  refine foldl_setAt_false _ _ (3*i+2) ?_
  rw [writeBits_stride_off 1 3 bv N _ (3*i+2) (fun j _ => by omega),
    writeBits_stride_off 0 3 av N _ (3*i+2) (fun j _ => by omega)]

theorem maG0_high (N av bv w : Nat) (hw : 3*N ≤ w) : maG0 N av bv w = false := by
  refine foldl_setAt_false _ _ w ?_
  rw [writeBits_stride_off 1 3 bv N _ w (fun j hj => by omega),
    writeBits_stride_off 0 3 av N _ w (fun j hj => by omega)]

/-! ### The row -/

set_option maxHeartbeats 4000000 in
theorem measAdder_correct (F : Nat) (c : Ctx) (dim J : Nat)
    (hNc : c.lookupVar "n" = ((J+2 : Nat) : ℂ)) (hdim : 4*(J+2) ≤ dim) :
    specTriple maMeasAdderReq maDefs F c dim
      (Com.useq (maFwdCom dim 0 J)
        (Com.useq (maCasCom dim 0 (J+2)) (maRevComAt dim 0 J (3*(J+2))))) := by
  refine specTriple_of_basis_mixture maMeasAdderReq maDefs F c dim _ _ _
    measAdder_assumes measAdder_ensures rfl ?_
  rw [measAdder_binders]
  intro av hav bv hbv
  set cc := (c.withVar "a" ((av : Nat) : ℂ)).withVar "b" ((bv : Nat) : ℂ) with hcc
  have hln : cc.lookupVar "n" = ((J+2 : Nat) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using! hNc
  have hla : cc.lookupVar "a" = ((av : Nat) : ℂ) := by rw [hcc]; rfl
  have hlb : cc.lookupVar "b" = ((bv : Nat) : ℂ) := by rw [hcc]; rfl
  have hvn : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "n") = ((J+2 : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hln
  have hva : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "a") = ((av : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hla
  have hvb : ∀ f, SExpr.evalF maDefs f cc (SExpr.var "b") = ((bv : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hlb
  have hW : ∀ f, SExpr.evalF maDefs f cc (SExpr.mul (.lit 3) (.var "n"))
      = ((3*(J+2) : Nat) : ℂ) :=
    fun f => evalF_mul_nat _ _ _ _ _ 3 (J+2) (evalF_lit_any _ _ _ _) (hvn f)
  have hpow : ∀ f, SExpr.evalF maDefs f cc (SExpr.pow (.lit 2) (.var "n"))
      = ((2^(J+2) : Nat) : ℂ) :=
    fun f => valN_pow _ _ _ _ _ 2 (J+2) (evalF_lit_any _ _ _ _) (hvn f)
  have hsum : ∀ f, SExpr.evalF maDefs f cc
      (SExpr.mod (SExpr.add (.var "a") (.var "b")) (SExpr.pow (.lit 2) (.var "n")))
      = (((av + bv) % 2^(J+2) : Nat) : ℂ) :=
    fun f => valN_mod _ _ _ _ _ (av+bv) (2^(J+2))
      (evalF_add_nat _ _ _ _ _ av bv (hva f) (hvb f)) (hpow f) (by positivity)
  -- the two binder bounds, read back as `Nat` inequalities
  have hav2 : av < 2^(J+2) := by
    have hp : SExpr.evalF maDefs F c (SExpr.pow (.lit 2) (.var "n")) = ((2^(J+2) : Nat) : ℂ) :=
      valN_pow _ _ _ _ _ 2 (J+2) (evalF_lit_any _ _ _ _) (valN_var _ _ _ _ _ hNc)
    rwa [valN_toN hp] at hav
  have hbv2 : bv < 2^(J+2) := by
    have hp : SExpr.evalF maDefs F (c.withVar "a" ((av : Nat) : ℂ))
        (SExpr.pow (.lit 2) (.var "n")) = ((2^(J+2) : Nat) : ℂ) :=
      valN_pow _ _ _ _ _ 2 (J+2) (evalF_lit_any _ _ _ _)
        (valN_var _ _ _ _ _ (by simpa [Ctx.withVar, Ctx.lookupVar] using! hNc))
    rwa [valN_toN hp] at hbv
  have hw0 := maBand_wires F cc (J+2) 0 (by omega) (by omega) (hW F)
  have hw1 := maBand_wires F cc (J+2) 1 (by omega) (by omega) (hW F)
  have hw2 := maBand_wires F cc (J+2) 2 (by omega) (by omega) (hW F)
  have hbasis : basisOf maDefs F cc
      (((Writer.ketE (.var "a") (maBand 0)).tensor
        (Writer.ketE (.var "b") (maBand 1))).tensor
        (Writer.ketConst false (maBand 2))) (fun _ => false)
      = maG0 (J+2) av bv := by
    simp only [basisOf, hw0, hw1, hw2, valN_toN (hva F), valN_toN (hvb F), maG0]
  -- the classical content, from `MeasAdderClassical`
  obtain ⟨htgtv, hreadv, _⟩ :=
    measAdder_classical_S_holds J av bv (maG0 (J+2) av bv) hav2 hbv2
      (fun i hi => maG0_read (J+2) av bv i hi)
      (fun i hi => maG0_tgt (J+2) av bv i hi)
      (fun i _ => maG0_carry (J+2) av bv i)
  refine ⟨bandMix dim (3*(J+2)) (J+2) (vAll J (maG0 (J+2) av bv)),
    bandMix_conjT dim (3*(J+2)) (J+2) _, ?_, ?_⟩
  · refine bandMix_support dim (3*(J+2)) _ (J+2) _ ?_
    intro h hh
    refine writer_proj_support maDefs F cc dim _ rfl h ?_
    intro p hp
    simp only [writerCells, hw0, hw1, hw2, valN_toN (hva F), valN_toN (hsum F),
      List.mem_append, List.mem_map] at hp
    rcases hp with ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨q, hq, rfl⟩)
    · obtain ⟨hq2, hq1⟩ := stride_zipIdx_mem 0 3 (J+2) q hq
      refine ⟨by omega, ?_⟩
      rw [hh q.1 (by omega), hq1]
      show vAll J (maG0 (J+2) av bv) (0 + 3*q.2) = Nat.testBit av q.2
      rw [show (0 + 3*q.2 : Nat) = read_idx q.2 from by
            show (0 + 3*q.2 : Nat) = 3 * q.2; omega,
        ← gidney_read_val_testBit (J+2) (vAll J (maG0 (J+2) av bv)) q.2 hq2, hreadv]
    · obtain ⟨hq2, hq1⟩ := stride_zipIdx_mem 1 3 (J+2) q hq
      refine ⟨by omega, ?_⟩
      rw [hh q.1 (by omega), hq1]
      show vAll J (maG0 (J+2) av bv) (1 + 3*q.2) = Nat.testBit ((av+bv) % 2^(J+2)) q.2
      rw [show (1 + 3*q.2 : Nat) = target_idx q.2 from by
            show (1 + 3*q.2 : Nat) = 3 * q.2 + 1; omega,
        ← gidney_target_val_testBit (J+2) (vAll J (maG0 (J+2) av bv)) q.2 hq2, htgtv]
    · obtain ⟨hq2, hq1⟩ := stride_zipIdx_mem 2 3 (J+2) q hq
      refine ⟨by omega, ?_⟩
      rw [hh q.1 (by omega), hq1]
      show vAll J (maG0 (J+2) av bv) (2 + 3*q.2) = false
      rw [show (2 + 3*q.2 : Nat) = carry_idx q.2 from by
            show (2 + 3*q.2 : Nat) = 3 * q.2 + 2; omega]
      exact vAll_clears_carries J _ q.2 hq2
  · rw [hbasis]
    exact MxLC_maProg dim J hdim _
      (fun i _ => maG0_high (J+2) av bv (3*(J+2)+i) (by omega))

theorem measAdder_meets_its_spec (F : Nat) (c : Ctx) (dim J : Nat)
    (hNc : c.lookupVar "n" = ((J+2 : Nat) : ℂ)) (hdim : 4*(J+2) ≤ dim)
    (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt maGadgets [] 24 [("n", J+2)] maProgC).toBaseCom
              [] dim [("n", J+2)] 0 = some C) :
    specTriple maMeasAdderReq maDefs F c dim C := by
  rw [maProg_lower] at hC
  cases hC
  exact measAdder_correct F c dim J hNc hdim

/-- **Anti-vacuity**: `2 ≤ n`, `3*n ≤ dim`, `4*n ≤ dim` and `hC` discharged together at the
    smallest admitted point `n = 2`, `dim = 8`, with the circuit supplied by the corpus's own
    `prog_def` lowering. -/
theorem measAdder_row_is_satisfiable (F : Nat) :
    ∃ C : BaseCom 8,
      (FormalRV.QParam.elabAt maGadgets [] 24 [("n", 0+2)] maProgC).toBaseCom
          [] 8 [("n", 0+2)] 0 = some C
      ∧ specTriple maMeasAdderReq maDefs F { vars := [("n", ((2 : Nat) : ℂ))] } 8 C :=
  ⟨_, maProg_lower 8 0,
    measAdder_meets_its_spec F { vars := [("n", ((2 : Nat) : ℂ))] } 8 0
      rfl (by omega) _ (maProg_lower 8 0)⟩

theorem measAdder_requires_is_satisfiable (F : Nat) :
    maMeasAdderReq.pre maDefs F
      { vars := [("dim", ((8:Nat) : ℂ)), ("n", ((2:Nat) : ℂ))] } := by
  intro j _hj k _hk
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [SProp'.holds, CmpOp.rel, SExpr.evalF, Ctx.lookupVar, Ctx.withVar, toI] <;>
    norm_num

#print axioms measAdder_correct
#print axioms measAdder_meets_its_spec
#print axioms measAdder_row_is_satisfiable

end FormalRV.Examples.MeasAdder
