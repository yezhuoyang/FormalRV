/-
  FormalRV.QParamSpec.CorpusArithGidney — ★★★★★ **`FormalRV/Arithmetic/Adder/gidney.prog`,
  BOUND TO LEAN.**

  ★ The Gidney ripple-carry family sits on the STRIDE-3 layout (`read_idx`/`target_idx`/`carry_idx`,
  `RippleCarryAdderDef.lean:40,43,46`), not Cuccaro's stride-2.  `CorpusArithCuccaro` is the
  companion file; between them they are the whole `Adder/` directory.

  ★★ SAME ONE PROOF PATH, NO SECOND RAIL.  Every row here is `CorpusRail` §12c
  `specTriple_of_gate_transplant` over §10 `toBaseCom_unrollAsc`, and quotes
  `FormalRV/Arithmetic/`'s theorems rather than re-deriving them:

      gidFinalCxCascade   `gidney_final_cx_cascade_applyNat`     (PropagationReverse/ApplyNatBridge.lean:91)
                          `_target_action` / `_preserves_read`   (DecideWitnesses/FinalCXLayer.lean:75,45)
                          `_wellTyped`                           (UncomputeCascade/WellTypedBackbone.lean:128)

  ⚠⚠ **A FINDING, RECORDED BECAUSE IT SHAPES EVERY REMAINING GIDNEY ROW.**  `gidney_final_cx_cascade`
  has the UNIFORM recursion `| 0 => I | n+1 => seq (cascade n) (cell n)`, which is exactly the fold
  §10's `toBaseCom_unrollAsc` produces — so the shape bridge below is an induction whose step is
  `rfl`.  The three CASCADES of `RippleCarryAdderDef.lean` do **not**: `forward_with_propagation` is
  `| 0 => I | 1 => first | n+2 => seq (prop (n+1)) (interior (n+1))`, and that special case at `1`
  costs exactly one `Gate.I` against the uniform fold.  `gateCom dim Gate.I = Com.cskip` and
  `Com.useq Com.cskip x` is NOT `x` as a term, so those cascades need an `applyNat`-level bridge
  (where the `I` vanishes) and cannot be pinned by a `gateCom` equality alone.  That is why this
  file closes the cascade with the uniform recursion FIRST and leaves the other three to the row
  that needs them.

  ⚠⚠ REBUILD MARKER TOUCHED 2026-08-23b — `gidney.prog`'s `gidLast`/`gidLastRev` GAINED A GUARD
  and two cascades were re-shaped to the `ascGate` form.  See `Arithmetic/PROGS.md`.

  ⚠ REBUILD MARKER: a `.prog` edit does NOT invalidate this olean, and `touch` does not either
  (lake hashes content).  After editing `gidney.prog`, change THIS file or the constants below
  silently keep the OLD parse.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.QParamSpec.CorpusArithCuccaro
import FormalRV.Arithmetic.RippleCarryAdder.DecideWitnesses.FinalCXLayer
import FormalRV.Arithmetic.RippleCarryAdder.PropagationReverse.ApplyNatBridge
import FormalRV.Arithmetic.RippleCarryAdder.UncomputeCascade.WellTypedBackbone

namespace FormalRV.QParamSpec.CorpusArithGidney

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusShor
open FormalRV.BQAlgo

/-! ## §1 THE FILE, AS A PARSE -/

prog_env gidGadgets from "FormalRV/Arithmetic/Adder/gidney.prog"
qparmspec_defs gidDefs from "FormalRV/Arithmetic/Adder/gidney.prog"

qparmspec_def gidFinalCxReq from "FormalRV/Arithmetic/Adder/gidney.prog" for "gidFinalCxCascade"
qparmspec_def gidAdderReq from "FormalRV/Arithmetic/Adder/gidney.prog" for "gidAdder"

theorem gidGadgets_count : gidGadgets.length = 15 := rfl

theorem gidFinalCxReq_present :
    (gidFinalCxReq.assumes.isSome && gidFinalCxReq.ensures.isSome) = true := rfl

/-- the file declares the SAME `define bit` / `define xorN` as `50_Shor.prog`, so the generalised
    value chain serves it unchanged — no `gidDefs` copy is written. -/
theorem gid_bit_lookup : gidDefs.find? (fun p => p.1 == "bit")
    = some ("bit", { params := ["e","k"],
                     body := SExpr.mod (SExpr.shr (.var "e") (.var "k")) (.lit 2) }) := rfl

theorem gid_xorN_lookup : gidDefs.find? (fun p => p.1 == "xorN")
    = some ("xorN", { params := ["k","x","y"], body := xorNBody }) := rfl

/-! ## §2 THE STRIDE-3 BANDS

★ `wires_strided_q` is the one band reader; these are its three instances at the Gidney layout.
They take the `DefEnv` and the fuel as ARGUMENTS, so every later row quotes them rather than
re-deriving a band. -/

theorem wires_gid_read (de : DefEnv) (F : Nat) (c : Ctx) (N : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.lit 0) (SExpr.mul (SExpr.lit 3) (SExpr.var "n"))
          (SExpr.lit 3))
      = strideWires 0 3 N := by
  rw [wires_strided_q de F c _ _ _ 0 (3*N) 3 (valN_lit _ _ _ _)
        (valN_mul _ _ _ _ _ 3 N (valN_lit _ _ _ _) hn) (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

theorem wires_gid_target (de : DefEnv) (F : Nat) (c : Ctx) (N : Nat)
    (hn : SExpr.evalF de F c (SExpr.var "n") = (N : ℂ)) :
    Band.wires de F c
        (Band.strided Space.q (SExpr.lit 1)
          (SExpr.add (SExpr.mul (SExpr.lit 3) (SExpr.var "n")) (SExpr.lit 1)) (SExpr.lit 3))
      = strideWires 1 3 N := by
  rw [wires_strided_q de F c _ _ _ 1 (3*N+1) 3 (valN_lit _ _ _ _)
        (valN_add _ _ _ _ _ (3*N) 1 (valN_mul _ _ _ _ _ 3 N (valN_lit _ _ _ _) hn)
          (valN_lit _ _ _ _)) (valN_lit _ _ _ _) (by omega)]
  congr 1
  omega

/-! ## §3 THE CIRCUIT — obligation 1, over `gidGadgets`

★ The cell is a BARE `CX` at two index expressions, so its lowering is `rfl` once the `0 + k` the
unroller emits is normalised.  ⚠ `Nat.add 0 k` does not reduce at symbolic `k`; the pin must be
STATED at `0 + k`. -/

abbrev fcBody : Circ :=
  Circ.CX (GExpr.mul (GExpr.lit 3) (GExpr.var "i"))
    (GExpr.add (GExpr.mul (GExpr.lit 3) (GExpr.var "i")) (GExpr.lit 1))

theorem fcCell_lower (dim k F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+6) (("i", 0+k) :: env)
        fcBody).toBaseCom [] dim venv 0
      = some (gateCom dim (Gate.CX (read_idx k) (target_idx k))) := by
  rw [Nat.zero_add]
  show some (Com.embedU (BaseUCom.CNOT (0 + 3*k) (0 + (3*k + 1)))) = _
  simp only [Nat.zero_add]
  show _ = some (gateCom dim (Gate.CX (3*k) (3*k+1)))
  rfl

/-! ## §2b ★★★★★★ **`seq` ASSOCIATION — THE SYSTEMATIC MISMATCH BETWEEN THE LEGACY IR AND A PARSE**

⚠⚠ A `.prog` body parses RIGHT-nested (`s₁ ⨾ (s₂ ⨾ s₃)`), and the two legacy families disagree
about which way they associate:

    cuccaro_MAJ  = seq (CX c b) (seq (CX c a) (CCX a b c))            RIGHT-nested  ✓ matches
    gidney_adder_bit_step_faithful_first
                 = seq (seq (CCX …) (CX …)) (CX …)                    LEFT-nested   ✗ does not

That single fact is why `ccMAJ`/`ccAdder` pinned to their parse by `rfl` and why the Gidney bit
steps cannot: `gateCom` is a STRUCTURAL map, so a differently-associated `Gate` is a different
`BaseCom` TERM, and §12c pins a `gateCom` equality.

★ What rescues it is that `Gate.applyNat` is DEFINITIONALLY blind to the association — both sides
reduce to `applyNat c (applyNat b (applyNat a f))`.  So a row may take the RIGHT-nested gate that
matches its parse and still quote a legacy theorem stated over the LEFT-nested one.
⚠ This is NOT a licence to ignore association: it is invisible to `applyNat` and VISIBLE to
`gateCom`.  Use it only to bridge an `applyNat` fact, never to claim two circuits are the same
term. -/

theorem applyNat_seq_assoc (a b c : Gate) (f : BasisFn) :
    Gate.applyNat (Gate.seq (Gate.seq a b) c) f
      = Gate.applyNat (Gate.seq a (Gate.seq b c)) f := rfl

/-- ★★★★★ `gidney_final_cx_cascade` **IS** `CorpusRail` §12b′'s `ascGate` at the CX cell.
    ⚠ Its recursion is the UNIFORM `| 0 => I | n+1 => seq (cascade n) (cell n)`, which is exactly
    `ascGate`'s, so the step is `rfl` — contrast the three cascades of `RippleCarryAdderDef.lean`,
    whose special case at `1` breaks it.

    ★ THIS REPLACES A HAND-ROLLED INDUCTION.  The first version of this file proved
    `foldl … = gateCom …` directly, which was the THIRD copy of that induction in the tree
    (`pcFold_eq_gateCom`, `prefixFold_eq_gateCom` were the other two).  §12b′'s
    `toBaseCom_unrollAsc_gate` is now the one lemma and this is a two-line identification. -/
theorem gidney_final_cx_eq_ascGate : ∀ n : Nat,
    gidney_final_cx_cascade n = ascGate (fun k => Gate.CX (read_idx k) (target_idx k)) n := by
  intro n
  induction n with
  | zero => rfl
  | succ m ih =>
      show Gate.seq (gidney_final_cx_cascade m) _ = Gate.seq (ascGate _ m) _
      rw [ih]

/-- ★★★★★★ **THE PARSE OF `gidFinalCxCascade` IS `gidney_final_cx_cascade`.** -/
theorem gidFinalCx_lower_G (dim N F : Nat) (env venv : List (String × Nat)) :
    (FormalRV.QParam.elabAt gidGadgets [] (F+8) env
        (Circ.call "gidFinalCxCascade" [GExpr.lit N] MapExpr.idM)).toBaseCom [] dim venv 0
      = some (gateCom dim (gidney_final_cx_cascade N)) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => FormalRV.QParam.elabAt gidGadgets [] (F+6) (("i", 0+k) :: env)
            fcBody) N).toBaseCom [] dim venv 0 = _
  rw [toBaseCom_unrollAsc_gate [] venv 0 _ (fun k => Gate.CX (read_idx k) (target_idx k))
        (fun k => fcCell_lower dim k F env venv) N, ← gidney_final_cx_eq_ascGate]

theorem gidFinalCx_lower (dim N : Nat) :
    (FormalRV.QParam.elabAt gidGadgets [] 8 [("n", N)]
        (Circ.call "gidFinalCxCascade" [GExpr.var "n"] MapExpr.idM)).toBaseCom
          [] dim [("n", N)] 0
      = some (gateCom dim (gidney_final_cx_cascade N)) :=
  gidFinalCx_lower_G dim N 0 _ _

/-! ## §4 THE OBLIGATION, pinned by `rfl` -/

theorem gidFinalCx_binders : gidFinalCxReq.binders
    = [("a", some (SExpr.pow (.lit 2) (.var "n"))), ("b", some (SExpr.pow (.lit 2) (.var "n")))] :=
  rfl

theorem gidFinalCx_assumes : gidFinalCxReq.assumes
    = some { ket := .w (Writer.tensor
        (Writer.ketE (.var "a")
          (Band.strided Space.q (.lit 0) (SExpr.mul (.lit 3) (.var "n")) (.lit 3)))
        (Writer.ketE (.var "b")
          (Band.strided Space.q (.lit 1)
            (SExpr.add (SExpr.mul (.lit 3) (.var "n")) (.lit 1)) (.lit 3)))) } := rfl

theorem gidFinalCx_ensures : gidFinalCxReq.ensures
    = some { ket := .w (Writer.tensor
        (Writer.ketE (.var "a")
          (Band.strided Space.q (.lit 0) (SExpr.mul (.lit 3) (.var "n")) (.lit 3)))
        (Writer.ketE (SExpr.app "xorN" [.var "n", .var "a", .var "b"])
          (Band.strided Space.q (.lit 1)
            (SExpr.add (SExpr.mul (.lit 3) (.var "n")) (.lit 1)) (.lit 3)))) } := rfl

/-! ## §5 ★★★★★★ THE ROW — the cascade stamps the sum bit, and NO arithmetic is proved here

★ Obligation (B) is three quotes and nothing else:
    `gidney_final_cx_cascade_applyNat`   turns the `Gate` into the legacy post-state;
    `_target_action` / `_preserves_read` read that post-state per band;
    `testBit_xorNN`                      is the `define` side, already `DefEnv`-general. -/

set_option maxHeartbeats 4000000 in
theorem gidFinalCx_correct (F : Nat) (c : Ctx) (dim N : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hdim : 3*N + 2 ≤ dim) :
    specTriple gidFinalCxReq gidDefs (F + (N+1)) c dim
      (gateCom dim (gidney_final_cx_cascade N)) := by
  have hwt : Gate.WellTyped dim (gidney_final_cx_cascade N) :=
    gate_wellTyped_mono (gidney_final_cx_cascade_wellTyped N N (le_refl N))
      (by unfold adder_n_qubits; omega)
  refine specTriple_of_gate_transplant gidFinalCxReq gidDefs (F + (N+1)) c dim
    (gidney_final_cx_cascade N) _ _
    (fun c' => writeBits (strideWires 1 3 N)
        (toN (SExpr.evalF gidDefs (F + (N+1)) c' (.var "b")))
        (writeBits (strideWires 0 3 N)
          (toN (SExpr.evalF gidDefs (F + (N+1)) c' (.var "a"))) (fun _ => false)))
    gidFinalCx_assumes gidFinalCx_ensures rfl rfl hwt ?_
  rw [gidFinalCx_binders]
  intro ja hja jb hjb
  set cc := (c.withVar "a" ((ja : Nat) : ℂ)).withVar "b" ((jb : Nat) : ℂ) with hcc
  have hn : ∀ f, SExpr.evalF gidDefs f cc (SExpr.var "n") = (N : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar] using hnc)
  have ha : ∀ f, SExpr.evalF gidDefs f cc (SExpr.var "a") = ((ja : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar])
  have hb : ∀ f, SExpr.evalF gidDefs f cc (SExpr.var "b") = ((jb : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hXN : toN (SExpr.evalF gidDefs (F + (N+1)) cc
      (SExpr.app "xorN" [.var "n", .var "a", .var "b"])) = xorNN N ja jb :=
    valN_toN (xorN_value_gen gidDefs gid_xorN_lookup gid_bit_lookup ja jb N F cc _ _ _ hn ha hb)
  -- ★ the encoding, normalised ONCE.  ⚠ §12c hands the goal over with `enc` still an
  --   UNREDUCED beta-redex, so `rw` finds nothing; `simp only` beta-reduces first.
  set g := writeBits (strideWires 1 3 N) jb
            (writeBits (strideWires 0 3 N) ja (fun _ => false)) with hg
  have henc : writeBits (strideWires 1 3 N)
      (toN (SExpr.evalF gidDefs (F + (N+1)) cc (.var "b")))
      (writeBits (strideWires 0 3 N)
        (toN (SExpr.evalF gidDefs (F + (N+1)) cc (.var "a"))) (fun _ => false)) = g := by
    rw [hg, valN_toN (ha _), valN_toN (hb _)]
  -- the two bands, read off the encoding
  have hgr : ∀ j, j < N → g (read_idx j) = Nat.testBit ja j := by
    intro j hj
    show g (3*j) = _
    rw [hg, writeBits_stride_off 1 3 jb N _ (3*j) (by intro i hi; omega)]
    simpa using writeBits_stride_at 0 3 ja (by omega) N (fun _ => false) j hj
  have hgt : ∀ j, j < N → g (target_idx j) = Nat.testBit jb j := by
    intro j hj
    show g (3*j + 1) = _
    rw [hg, show 3*j + 1 = 1 + 3*j by omega]
    exact writeBits_stride_at 1 3 jb (by omega) N _ j hj
  refine ⟨?_, ?_⟩
  · -- (A) the ENCODING BRIDGE — `basisOf (.tensor l r) = basisOf r ∘ basisOf l`, so the two
    --     `writeBits` compose in exactly this order.
    simp only [basisOf, wires_gid_read gidDefs (F + (N+1)) cc N (hn _),
               wires_gid_target gidDefs (F + (N+1)) cc N (hn _), henc]
  · -- (B) the OLD THEOREM, per cell — three quotes, no arithmetic.
    intro p hp
    simp only [writerCells, wires_gid_read gidDefs (F + (N+1)) cc N (hn _),
               wires_gid_target gidDefs (F + (N+1)) cc N (hn _), hXN,
               valN_toN (ha _), List.mem_append, List.mem_map] at hp
    simp only [henc]
    rcases hp with hp | hp
    · -- the READ band — untouched by the cascade
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 0 3 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, gidney_final_cx_cascade_applyNat, Nat.zero_add]
      show gidney_final_cx_cascade_post_state N g (read_idx q.2) = _
      rw [gidney_final_cx_cascade_preserves_read N q.2 g]
      exact hgr q.2 hlt
    · -- the TARGET band — XOR'd with the read bit
      obtain ⟨q, hq, rfl⟩ := hp
      obtain ⟨hlt, hqe⟩ := stride_zipIdx_mem 1 3 N q hq
      refine ⟨by simp only [hqe]; omega, ?_⟩
      simp only [hqe, gidney_final_cx_cascade_applyNat]
      rw [show 1 + 3 * q.2 = target_idx q.2 by unfold target_idx; omega,
          gidney_final_cx_cascade_target_action N q.2 hlt g, hgt q.2 hlt, hgr q.2 hlt,
          testBit_xorNN ja jb N q.2 hlt]
      exact Bool.xor_comm _ _

theorem gidFinalCx_meets_its_spec (F : Nat) (c : Ctx) (dim N : Nat)
    (hnc : c.lookupVar "n" = (N : ℂ)) (hdim : 3*N + 2 ≤ dim) (C : BaseCom dim)
    (hC : (FormalRV.QParam.elabAt gidGadgets [] 8 [("n", N)]
            (Circ.call "gidFinalCxCascade" [GExpr.var "n"] MapExpr.idM)).toBaseCom
              [] dim [("n", N)] 0 = some C) :
    specTriple gidFinalCxReq gidDefs (F + (N+1)) c dim C := by
  rw [gidFinalCx_lower] at hC
  cases hC
  exact gidFinalCx_correct F c dim N hnc hdim

/-- ⚠⚠ ANTI-VACUITY at a real setting, `hC` from the corpus's own lowering. -/
theorem gidFinalCx_row_is_satisfiable (F : Nat) (c : Ctx)
    (hnc : c.lookupVar "n" = ((2 : Nat) : ℂ)) :
    specTriple gidFinalCxReq gidDefs (F + (2+1)) c 8
      (gateCom 8 (gidney_final_cx_cascade 2)) :=
  gidFinalCx_meets_its_spec F c 8 2 hnc (by omega) _ (gidFinalCx_lower 8 2)

end FormalRV.QParamSpec.CorpusArithGidney
