/-
  FormalRV.Audit.CainXu2026.Semantic.QclaPiece — the INTERLEAVED PIECE adder.

      gadget qclaPieceAdd[q: …](n, lg, qbase, qanc):
        qclaInPlace(n, lg, qbase + 2, qbase + 1, 2, qanc, qanc + n + 1) @ id()

  ★ One call, `st = 2`, into the paper's interleaved runway layout: `x` on the ODD offsets of the
  data block and `y` on the EVEN ones, with a single ancilla block behind it.

  ⚠⚠ THE ROW IS NOT A RELABELLING OF `qclaInPlaceStd`'s, FOR TWO REASONS, AND BOTH ARE INVISIBLE
  UNTIL THE `basisOf` IS WRITTEN OUT:

    1. THE WRITER NAMES ITS BANDS IN THE OPPOSITE ORDER.  The `.prog` lists `|x⟩` (the TARGET)
       first and `|y⟩` (the addend) second, while `qclaInPlace`'s writer lists the addend first.
       `basisOf` is a FOLD, so the two nest their `writeBits` the other way round — equal only
       because the bands are disjoint, which is a `funext`, not a `rfl`.
    2. THE TWO ANCILLA BANDS ARE MERGED.  `qclaInPlace` writes `|0⟩_q[qz, qz+n+1)` and
       `|0⟩_q[qx, qx+n)`; this block writes ONE range `q[qanc, qanc+2n+1)` covering both.  Same
       WIRE SET, same value, different `Writer`.

  ★ Nothing else costs anything: `inPlaceGate_action` applies verbatim, and every disjointness
  hypothesis comes from the block's single `qbase + 2n + 2 ≤ qanc ∨ qanc + 2n + 1 ≤ qbase`.

  No `sorry`, no `axiom`, no `native_decide`.
-/
import FormalRV.Audit.CainXu2026.Semantic.QclaCarry

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParamSpec.CorpusCarryTree
open FormalRV.QParamSpec.CorpusCcxLevel
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom
open Matrix FormalRV.BQAlgo

/-! ## §1 THE INTERLEAVED LAYOUT, AS PARSED -/

def pcXBand : Band :=
  .strided .q ((SExpr.var "qbase").add (.lit 1))
    (((SExpr.var "qbase").add ((SExpr.lit 2).mul (.var "n"))).add (.lit 1)) (.lit 2)

def pcYBand : Band :=
  .strided .q ((SExpr.var "qbase").add (.lit 2))
    (((SExpr.var "qbase").add ((SExpr.lit 2).mul (.var "n"))).add (.lit 2)) (.lit 2)

def pcAncBand : Band :=
  .range .q (.var "qanc")
    (((SExpr.var "qanc").add ((SExpr.lit 2).mul (.var "n"))).add (.lit 1))

def pcPre : Writer :=
  .tensor (.tensor (.ketE (.var "x") pcXBand) (.ketE (.var "y") pcYBand))
    (.ketConst false pcAncBand)

def pcPost : Writer :=
  .tensor (.tensor
      (.ketE (SExpr.mod ((SExpr.var "x").add (.var "y")) ((SExpr.lit 2).pow (.var "n"))) pcXBand)
      (.ketE (.var "y") pcYBand))
    (.ketConst false pcAncBand)

qparmspec_def cxPieceAddReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  for "qclaPieceAdd"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem cxPieceAddReq_is_a_full_triple :
    (cxPieceAddReq.assumes.isSome && cxPieceAddReq.ensures.isSome) = true := rfl

theorem pc_assumes : cxPieceAddReq.assumes = some { ket := .w pcPre } := rfl

theorem pc_ensures : cxPieceAddReq.ensures = some { ket := .w pcPost } := rfl

theorem pc_binders : cxPieceAddReq.binders
    = [("x", some ((SExpr.lit 2).pow (.var "n"))),
       ("y", some ((SExpr.lit 2).pow (.var "n")))] := rfl


/-! ## §2 THE ROW -/

theorem qclaPieceAdd_lower (dim n lg qbase qanc F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 23) env
        (Circ.call "qclaPieceAdd"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit qbase, GExpr.lit qanc]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim
          (inPlaceGate n lg (qbase + 2) (qbase + 1) 2 qanc (qanc + n + 1))) := by
  have hel : elabAt cxGadgets [] (F + 23) env
      (Circ.call "qclaPieceAdd"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit qbase, GExpr.lit qanc]
        (MapExpr.gen (GExpr.var "#i")))
      = elabAt cxGadgets [] (F + 22) env
          (Circ.call "qclaInPlace"
            [GExpr.lit n, GExpr.lit lg, GExpr.lit (qbase + 2), GExpr.lit (qbase + 1),
             GExpr.lit 2, GExpr.lit qanc, GExpr.lit (qanc + n + 1)]
            (MapExpr.gen (GExpr.var "#i"))) := rfl
  rw [hel]
  exact qclaInPlace_lower dim n lg (qbase + 2) (qbase + 1) 2 qanc (qanc + n + 1) F env venv

/-- ★★★★★ **THE PIECE WRITER'S FOLD IS THE ADDER'S ENCODING** — stated once, over the WIRE
LISTS, because `qclaPieceAdd` (interleaved, `st = 2`) and `qclaPieceAddC` (contiguous, `st = 1`)
name the same three bands and differ only in the strides.

⚠ TWO MISMATCHES AT ONCE, and both are in the artifact rather than in the proof:
  1. the writer lists the TARGET band first and the addend second, where the adder's writer lists
     the addend first — so the two `writeBits` nest oppositely;
  2. the writer MERGES the two ancilla bands into one range `q[qanc, qanc + 2n + 1)` where the
     adder writes `q[qz, qz + n + 1)` and `q[qx, qx + n)` separately — same WIRE SET, so the
     ancilla case splits on `t ≤ n` and routes to `cmpEnc0_qz` or `cmpEnc0_qx`. -/
theorem pieceEnc_fold_eq (n qa qb st qanc uy vx : Nat) (hst : 0 < st)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j ≤ n → qa + st * i ≠ qanc + j)
    (hbz : ∀ i, i < n → ∀ j, j ≤ n → qb + st * i ≠ qanc + j)
    (hax : ∀ i, i < n → ∀ y, y < n → qa + st * i ≠ qanc + n + 1 + y)
    (hbx : ∀ i, i < n → ∀ y, y < n → qb + st * i ≠ qanc + n + 1 + y)
    (hzx : ∀ y, y < n → ∀ j, j ≤ n → qanc + n + 1 + y ≠ qanc + j) :
    (strideWires qanc 1 (2 * n + 1)).foldl (fun h w => setAt h w false)
        (writeBits (strideWires qa st n) uy
          (writeBits (strideWires qb st n) vx (fun _ => false)))
      = cmpEnc0 n qa qb st qanc (qanc + n + 1) uy vx := by
  funext w
  by_cases hac : ∃ t, t < 2 * n + 1 ∧ w = qanc + t
  · obtain ⟨t, ht, rfl⟩ := hac
    rw [foldl_setAtBit_mem false _ _ _ (by
      simp only [strideWires, List.mem_map, List.mem_range]
      exact ⟨t, ht, by omega⟩)]
    rcases Nat.lt_or_ge t (n + 1) with ht' | ht'
    · exact (cmpEnc0_qz n qa qb st qanc (qanc + n + 1) uy vx t (by omega) hzx).symm
    · rw [show qanc + t = qanc + n + 1 + (t - (n + 1)) from by omega]
      exact (cmpEnc0_qx n qa qb st qanc (qanc + n + 1) uy vx (t - (n + 1)) (by omega)).symm
  simp only [not_exists, not_and] at hac
  have hancoff : ∀ (g : BasisFn), (strideWires qanc 1 (2 * n + 1)).foldl
      (fun h w => setAt h w false) g w = g w := fun g =>
    foldl_setAtBit_notMem false _ _ _ (by
      intro hmem
      simp only [strideWires, List.mem_map, List.mem_range] at hmem
      obtain ⟨t, ht, he⟩ := hmem
      exact hac t ht (by omega))
  rw [hancoff]
  by_cases hyc : ∃ i, i < n ∧ w = qa + st * i
  · obtain ⟨i, hi, rfl⟩ := hyc
    rw [writeBits_stride_at qa st uy hst n _ i hi]
    exact (cmpEnc0_qa n qa qb st qanc (qanc + n + 1) uy vx i hst hi hab haz hax).symm
  simp only [not_exists, not_and] at hyc
  rw [writeBits_stride_off qa st uy n _ w (fun i hi he => hyc i hi he)]
  by_cases hxc : ∃ i, i < n ∧ w = qb + st * i
  · obtain ⟨i, hi, rfl⟩ := hxc
    rw [writeBits_stride_at qb st vx hst n _ i hi]
    exact (cmpEnc0_qb n qa qb st qanc (qanc + n + 1) uy vx i hst hi hbz hbx).symm
  simp only [not_exists, not_and] at hxc
  rw [writeBits_stride_off qb st vx n _ w (fun i hi he => hxc i hi he)]
  exact (cmpEnc0_off (B := fun _ => false) n qa qb st qanc (qanc + n + 1) uy vx w
    (fun i hi => hyc i hi) (fun i hi => hxc i hi) (fun j hj => hac j (by omega))
    (fun y hy => by rw [show qanc + n + 1 + y = qanc + (n + 1 + y) from by ring]
                    exact hac (n + 1 + y) (by omega))).symm

set_option maxHeartbeats 16000000 in
/-- ★★★★★★ **`80_CainXu2026`'s `qclaPieceAdd` MEETS ITS SPEC.** -/
theorem qclaPieceAdd_correct (F : Nat) (c : Ctx) (dim n lg qbase qanc : Nat)
    (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hsep : qbase + 2 * n + 2 ≤ qanc ∨ qanc + 2 * n + 1 ≤ qbase)
    (hbd : qbase + 2 * n + 2 ≤ dim) (had : qanc + 2 * n + 1 ≤ dim)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ))
    (hqbase : c.lookupVar "qbase" = ((qbase : Nat) : ℂ))
    (hqanc : c.lookupVar "qanc" = ((qanc : Nat) : ℂ)) :
    specTriple cxPieceAddReq cxDefs (F + 2) c dim
      (gateCom dim (inPlaceGate n lg (qbase + 2) (qbase + 1) 2 qanc (qanc + n + 1))) := by
  -- ★ the block's ONE separation disjunct, unpacked into the six the gate lemmas want
  have hab : ∀ i, i < n → ∀ j, j < n → qbase + 2 + 2 * i ≠ qbase + 1 + 2 * j := by
    intro i _ j _; omega
  have haz : ∀ i, i < n → ∀ j, j ≤ n → qbase + 2 + 2 * i ≠ qanc + j := by
    intro i hi j hj; rcases hsep with h | h <;> omega
  have hbz : ∀ i, i < n → ∀ j, j ≤ n → qbase + 1 + 2 * i ≠ qanc + j := by
    intro i hi j hj; rcases hsep with h | h <;> omega
  have hax : ∀ i, i < n → ∀ w, w < n → qbase + 2 + 2 * i ≠ qanc + n + 1 + w := by
    intro i hi w hw; rcases hsep with h | h <;> omega
  have hbx : ∀ i, i < n → ∀ w, w < n → qbase + 1 + 2 * i ≠ qanc + n + 1 + w := by
    intro i hi w hw; rcases hsep with h | h <;> omega
  have hzx : ∀ w, w < n → ∀ j, j ≤ n → qanc + n + 1 + w ≠ qanc + j := by
    intro w hw j hj; omega
  have hwt := inPlaceGate_wellTyped dim n lg (qbase + 2) (qbase + 1) 2 qanc (qanc + n + 1)
    (by omega) h2n hlo hhi (by omega) (by omega) (by omega) (by omega) hab haz hbz hbx hzx
  refine specTriple_of_basis_relabel cxPieceAddReq cxDefs (F + 2) c dim _ pcPre pcPost
    (fun c' => Gate.applyNat (inPlaceGate n lg (qbase + 2) (qbase + 1) 2 qanc (qanc + n + 1))
      (basisOf cxDefs (F + 2) c' pcPre (fun _ => false)))
    rfl rfl rfl rfl ?_
  rw [pc_binders]
  intro jx hjx jy hjy
  set cc : Ctx := (c.withVar "x" ((jx : Nat) : ℂ)).withVar "y" ((jy : Nat) : ℂ) with hcc
  have hnn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hn]; rfl)
  have hbb : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qbase") = ((qbase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqbase]; rfl)
  have haa : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qanc") = ((qanc : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqanc]; rfl)
  have hxx : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hyy : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "y") = ((jy : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hx2 : jx < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + 2) c _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ hn))] at hjx
    exact hjx
  have hy2 : jy < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + 2) _ _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by rw [← hn]; rfl)))] at hjy
    exact hjy
  have hwx : Band.wires cxDefs (F + 2) cc pcXBand = strideWires (qbase + 1) 2 n := by
    rw [pcXBand, wires_strided_q cxDefs (F + 2) cc _ _ _ (qbase + 1) (qbase + 2 * n + 1) 2
      (valN_add _ _ _ _ _ qbase 1 (hbb _) (valN_lit _ _ _ _))
      (valN_add _ _ _ _ _ (qbase + 2 * n) 1
        (valN_add _ _ _ _ _ qbase (2 * n) (hbb _)
          (valN_mul _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hnn _))) (valN_lit _ _ _ _))
      (valN_lit _ _ _ _) (by omega),
      show qbase + 2 * n + 1 - (qbase + 1) + 2 - 1 = 2 * n + 2 - 1 from by omega,
      stride_cells n 2 (by omega)]
  have hwy : Band.wires cxDefs (F + 2) cc pcYBand = strideWires (qbase + 2) 2 n := by
    rw [pcYBand, wires_strided_q cxDefs (F + 2) cc _ _ _ (qbase + 2) (qbase + 2 * n + 2) 2
      (valN_add _ _ _ _ _ qbase 2 (hbb _) (valN_lit _ _ _ _))
      (valN_add _ _ _ _ _ (qbase + 2 * n) 2
        (valN_add _ _ _ _ _ qbase (2 * n) (hbb _)
          (valN_mul _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hnn _))) (valN_lit _ _ _ _))
      (valN_lit _ _ _ _) (by omega),
      show qbase + 2 * n + 2 - (qbase + 2) + 2 - 1 = 2 * n + 2 - 1 from by omega,
      stride_cells n 2 (by omega)]
  have hwanc : Band.wires cxDefs (F + 2) cc pcAncBand = strideWires qanc 1 (2 * n + 1) := by
    rw [pcAncBand, wires_range_q cxDefs (F + 2) cc _ _ qanc (qanc + 2 * n + 1) (haa _)
      (valN_add _ _ _ _ _ (qanc + 2 * n) 1
        (valN_add _ _ _ _ _ qanc (2 * n) (haa _)
          (valN_mul _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hnn _))) (valN_lit _ _ _ _))]
    congr 1; omega
  have hSum : toN (SExpr.evalF cxDefs (F + 2) cc
      (SExpr.mod ((SExpr.var "x").add (.var "y")) ((SExpr.lit 2).pow (.var "n"))))
      = (jx + jy) % 2 ^ n :=
    valN_toN (valN_mod _ _ _ _ _ (jx + jy) (2 ^ n)
      (valN_add _ _ _ _ _ jx jy (hxx _) (hyy _))
      (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hnn _)) (Nat.two_pow_pos n))
  -- ★★ THE ONE PIECE OF REAL WORK: the writer's fold is NOT `cmpEnc0`'s.  It nests the two data
  --    bands the other way round and merges the two ancilla bands into one range.
  have hpre : basisOf cxDefs (F + 2) cc pcPre (fun _ => false)
      = cmpEnc0 n (qbase + 2) (qbase + 1) 2 qanc (qanc + n + 1) jy jx := by
    simp only [basisOf, pcPre, hwx, hwy, hwanc, valN_toN (hxx _), valN_toN (hyy _)]
    exact pieceEnc_fold_eq n (qbase + 2) (qbase + 1) 2 qanc jy jx (by omega)
      hab haz hbz hax hbx hzx
  have hact : Gate.applyNat (inPlaceGate n lg (qbase + 2) (qbase + 1) 2 qanc (qanc + n + 1))
      (basisOf cxDefs (F + 2) cc pcPre (fun _ => false))
      = cmpEnc1 n (qbase + 2) (qbase + 1) 2 qanc (qanc + n + 1) jy ((jy + jx) % 2 ^ n) 0 := by
    rw [hpre]
    exact inPlaceGate_action n lg (qbase + 2) (qbase + 1) 2 qanc (qanc + n + 1) jy jx
      (by omega) h2n hlo hhi hy2 hx2 hab haz hbz hax hbx hzx
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [writerCells, pcPost, hwx, hwy, hwanc, valN_toN (hyy _), hSum,
      List.mem_append] at hq
    dsimp only
    rw [hact]
    rcases hq with (hq | hq) | hq
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem (qbase + 1) 2 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, cmpEnc1_qb n (qbase + 2) (qbase + 1) 2 qanc (qanc + n + 1) jy _ 0 r.2
        (by omega) hlt hbz hbx, Nat.add_comm jx jy]
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem (qbase + 2) 2 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval]
      exact cmpEnc1_qa n (qbase + 2) (qbase + 1) 2 qanc (qanc + n + 1) jy _ 0 r.2
        (by omega) hlt hab haz hax
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qanc 1 (2 * n + 1) r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show qanc + 1 * r.2 = qanc + r.2 from by ring]
      rcases Nat.lt_or_ge r.2 (n + 1) with ht' | ht'
      · rw [cmpEnc1_qz n (qbase + 2) (qbase + 1) 2 qanc (qanc + n + 1) jy _ 0 r.2
          (by omega) hzx]
        simp
      · rw [show qanc + r.2 = qanc + n + 1 + (r.2 - (n + 1)) from by omega]
        exact cmpEnc1_qx n (qbase + 2) (qbase + 1) 2 qanc (qanc + n + 1) jy _ 0
          (r.2 - (n + 1)) (by omega)
  · dsimp only
    exact c_eval_gateCom (inPlaceGate n lg (qbase + 2) (qbase + 1) 2 qanc (qanc + n + 1)) hwt _

/-! ## §3 THE WELD AND THE WITNESS -/

theorem qclaPieceAdd_spec_is_about_the_parsed_call (F G : Nat) (c : Ctx)
    (dim n lg qbase qanc : Nat) (env venv : VarEnv)
    (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (hsep : qbase + 2 * n + 2 ≤ qanc ∨ qanc + 2 * n + 1 ≤ qbase)
    (hbd : qbase + 2 * n + 2 ≤ dim) (had : qanc + 2 * n + 1 ≤ dim)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ))
    (hqbase : c.lookupVar "qbase" = ((qbase : Nat) : ℂ))
    (hqanc : c.lookupVar "qanc" = ((qanc : Nat) : ℂ)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G + 23) env
          (Circ.call "qclaPieceAdd"
            [GExpr.lit n, GExpr.lit lg, GExpr.lit qbase, GExpr.lit qanc]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0 = some C
        ∧ specTriple cxPieceAddReq cxDefs (F + 2) c dim C :=
  ⟨gateCom dim (inPlaceGate n lg (qbase + 2) (qbase + 1) 2 qanc (qanc + n + 1)),
   qclaPieceAdd_lower dim n lg qbase qanc G env venv,
   qclaPieceAdd_correct F c dim n lg qbase qanc h2n hlo hhi hsep hbd had hn hqbase hqanc⟩

/-- the witness context: `n = 4`, `lg = 2`, `qbase = 0`, `qanc = 10`. -/
noncomputable def pcCtx : Ctx :=
  { vars := [("n", ((4 : Nat) : ℂ)), ("qbase", ((0 : Nat) : ℂ)), ("qanc", ((10 : Nat) : ℂ))] }

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  ★ `qbase = 0` and `qanc = 10` takes the FIRST disjunct of
the block's separation clause (`qbase + 2n + 2 = 10 ≤ qanc`) at EQUALITY — the tightest packing
the `requires` allows, so no slack wire is hiding a collision. -/
theorem qclaPieceAdd_is_satisfiable (F G : Nat) :
    ∃ C : BaseCom 30,
      (elabAt cxGadgets [] (G + 23) []
          (Circ.call "qclaPieceAdd"
            [GExpr.lit 4, GExpr.lit 2, GExpr.lit 0, GExpr.lit 10]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] 30 [] 0 = some C
        ∧ specTriple cxPieceAddReq cxDefs (F + 2) pcCtx 30 C :=
  qclaPieceAdd_spec_is_about_the_parsed_call F G pcCtx 30 4 2 0 10 [] []
    (by omega) (by norm_num) (by norm_num) (Or.inl (by omega)) (by omega) (by omega)
    rfl rfl rfl

/-- ⚠⚠ ANTI-VACUITY: the two data bands really INTERLEAVE — `x` on the odd offsets, `y` on the
even ones — so a row that had confused them would be about a different set of wires. -/
theorem qclaPieceAdd_bands_interleave :
    strideWires (0 + 1) 2 4 = [1, 3, 5, 7] ∧ strideWires (0 + 2) 2 4 = [2, 4, 6, 8] := by
  refine ⟨by decide, by decide⟩


/-! ## §4 `qclaPieceAddC` — THE SAME PIECE, CONTIGUOUS

      qclaInPlace(n, lg, addBase, accBase, 1, qanc, qanc + n + 1)

★ The `C` is for CONTIGUOUS, not controlled: the two data bands are plain ranges at stride 1
rather than the odd/even interleave, and the block's separations come from a CHAIN of bounds
(`accBase + n ≤ addBase ≤ … ≤ qanc`) instead of a disjunction.
⚠ NOTE THE ROLE SWAP: the accumulator `accBase` is the adder's `qb` (it receives the sum) and
`addBase` is its `qa`. -/

def pcCAccBand : Band :=
  .range .q (.var "accBase") ((SExpr.var "accBase").add (.var "n"))

def pcCAddBand : Band :=
  .range .q (.var "addBase") ((SExpr.var "addBase").add (.var "n"))

def pcCAncBand : Band :=
  .range .q (.var "qanc")
    (((SExpr.var "qanc").add ((SExpr.lit 2).mul (.var "n"))).add (.lit 1))

def pcCPre : Writer :=
  .tensor (.tensor (.ketE (.var "x") pcCAccBand) (.ketE (.var "y") pcCAddBand))
    (.ketConst false pcCAncBand)

def pcCPost : Writer :=
  .tensor (.tensor
      (.ketE (SExpr.mod ((SExpr.var "x").add (.var "y")) ((SExpr.lit 2).pow (.var "n")))
        pcCAccBand)
      (.ketE (.var "y") pcCAddBand))
    (.ketConst false pcCAncBand)

qparmspec_def cxPieceAddCReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog"
  for "qclaPieceAddC"

/-- ⚠ ANTI-DRIFT.  `specTriple` reads a MISSING `ensures` as **False**. -/
theorem cxPieceAddCReq_is_a_full_triple :
    (cxPieceAddCReq.assumes.isSome && cxPieceAddCReq.ensures.isSome) = true := rfl

theorem pcC_assumes : cxPieceAddCReq.assumes = some { ket := .w pcCPre } := rfl

theorem pcC_ensures : cxPieceAddCReq.ensures = some { ket := .w pcCPost } := rfl

theorem pcC_binders : cxPieceAddCReq.binders = cxPieceAddReq.binders := rfl

theorem qclaPieceAddC_lower (dim n lg accBase addBase qanc F : Nat) (env venv : VarEnv) :
    (elabAt cxGadgets [] (F + 23) env
        (Circ.call "qclaPieceAddC"
          [GExpr.lit n, GExpr.lit lg, GExpr.lit accBase, GExpr.lit addBase, GExpr.lit qanc]
          (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] dim venv 0
      = some (gateCom dim (inPlaceGate n lg addBase accBase 1 qanc (qanc + n + 1))) := by
  have hel : elabAt cxGadgets [] (F + 23) env
      (Circ.call "qclaPieceAddC"
        [GExpr.lit n, GExpr.lit lg, GExpr.lit accBase, GExpr.lit addBase, GExpr.lit qanc]
        (MapExpr.gen (GExpr.var "#i")))
      = elabAt cxGadgets [] (F + 22) env
          (Circ.call "qclaInPlace"
            [GExpr.lit n, GExpr.lit lg, GExpr.lit addBase, GExpr.lit accBase, GExpr.lit 1,
             GExpr.lit qanc, GExpr.lit (qanc + n + 1)]
            (MapExpr.gen (GExpr.var "#i"))) := rfl
  rw [hel]
  exact qclaInPlace_lower dim n lg addBase accBase 1 qanc (qanc + n + 1) F env venv

set_option maxHeartbeats 16000000 in
/-- ★★★★★★ **`80_CainXu2026`'s `qclaPieceAddC` MEETS ITS SPEC.** -/
theorem qclaPieceAddC_correct (F : Nat) (c : Ctx) (dim n lg accBase addBase qanc : Nat)
    (h2n : 2 < n) (hlo : 2 ^ lg ≤ n) (hhi : n < 2 * 2 ^ lg)
    (h1 : accBase + n ≤ addBase) (h2 : addBase + n + 1 ≤ qanc) (h3 : qanc + 2 * n + 1 ≤ dim)
    (hn : c.lookupVar "n" = ((n : Nat) : ℂ))
    (hacc : c.lookupVar "accBase" = ((accBase : Nat) : ℂ))
    (hadd : c.lookupVar "addBase" = ((addBase : Nat) : ℂ))
    (hqanc : c.lookupVar "qanc" = ((qanc : Nat) : ℂ)) :
    specTriple cxPieceAddCReq cxDefs (F + 2) c dim
      (gateCom dim (inPlaceGate n lg addBase accBase 1 qanc (qanc + n + 1))) := by
  have hab : ∀ i, i < n → ∀ j, j < n → addBase + 1 * i ≠ accBase + 1 * j := by
    intro i _ j _; omega
  have haz : ∀ i, i < n → ∀ j, j ≤ n → addBase + 1 * i ≠ qanc + j := by intro i _ j _; omega
  have hbz : ∀ i, i < n → ∀ j, j ≤ n → accBase + 1 * i ≠ qanc + j := by intro i _ j _; omega
  have hax : ∀ i, i < n → ∀ y, y < n → addBase + 1 * i ≠ qanc + n + 1 + y := by
    intro i _ y _; omega
  have hbx : ∀ i, i < n → ∀ y, y < n → accBase + 1 * i ≠ qanc + n + 1 + y := by
    intro i _ y _; omega
  have hzx : ∀ y, y < n → ∀ j, j ≤ n → qanc + n + 1 + y ≠ qanc + j := by intro y _ j _; omega
  have hwt := inPlaceGate_wellTyped dim n lg addBase accBase 1 qanc (qanc + n + 1)
    (by omega) h2n hlo hhi (by omega) (by omega) (by omega) (by omega) hab haz hbz hbx hzx
  refine specTriple_of_basis_relabel cxPieceAddCReq cxDefs (F + 2) c dim _ pcCPre pcCPost
    (fun c' => Gate.applyNat (inPlaceGate n lg addBase accBase 1 qanc (qanc + n + 1))
      (basisOf cxDefs (F + 2) c' pcCPre (fun _ => false)))
    rfl rfl rfl rfl ?_
  rw [pcC_binders, pc_binders]
  intro jx hjx jy hjy
  set cc : Ctx := (c.withVar "x" ((jx : Nat) : ℂ)).withVar "y" ((jy : Nat) : ℂ) with hcc
  have hnn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hn]; rfl)
  have hac : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "accBase") = ((accBase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hacc]; rfl)
  have had : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "addBase") = ((addBase : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hadd]; rfl)
  have haq : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qanc") = ((qanc : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc, ← hqanc]; rfl)
  have hxx : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "x") = ((jx : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hyy : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "y") = ((jy : Nat) : ℂ) :=
    fun f => valN_var _ _ _ _ _ (by rw [hcc]; rfl)
  have hx2 : jx < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + 2) c _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ hn))] at hjx
    exact hjx
  have hy2 : jy < 2 ^ n := by
    rw [valN_toN (valN_pow cxDefs (F + 2) _ _ _ 2 n (valN_lit _ _ _ _)
      (valN_var _ _ _ _ _ (by rw [← hn]; rfl)))] at hjy
    exact hjy
  have hwacc : Band.wires cxDefs (F + 2) cc pcCAccBand = strideWires accBase 1 n := by
    rw [pcCAccBand, wires_range_q cxDefs (F + 2) cc _ _ accBase (accBase + n) (hac _)
      (valN_add _ _ _ _ _ accBase n (hac _) (hnn _))]
    congr 1; omega
  have hwadd : Band.wires cxDefs (F + 2) cc pcCAddBand = strideWires addBase 1 n := by
    rw [pcCAddBand, wires_range_q cxDefs (F + 2) cc _ _ addBase (addBase + n) (had _)
      (valN_add _ _ _ _ _ addBase n (had _) (hnn _))]
    congr 1; omega
  have hwanc : Band.wires cxDefs (F + 2) cc pcCAncBand = strideWires qanc 1 (2 * n + 1) := by
    rw [pcCAncBand, wires_range_q cxDefs (F + 2) cc _ _ qanc (qanc + 2 * n + 1) (haq _)
      (valN_add _ _ _ _ _ (qanc + 2 * n) 1
        (valN_add _ _ _ _ _ qanc (2 * n) (haq _)
          (valN_mul _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hnn _))) (valN_lit _ _ _ _))]
    congr 1; omega
  have hSum : toN (SExpr.evalF cxDefs (F + 2) cc
      (SExpr.mod ((SExpr.var "x").add (.var "y")) ((SExpr.lit 2).pow (.var "n"))))
      = (jx + jy) % 2 ^ n :=
    valN_toN (valN_mod _ _ _ _ _ (jx + jy) (2 ^ n)
      (valN_add _ _ _ _ _ jx jy (hxx _) (hyy _))
      (valN_pow _ _ _ _ _ 2 n (valN_lit _ _ _ _) (hnn _)) (Nat.two_pow_pos n))
  have hpre : basisOf cxDefs (F + 2) cc pcCPre (fun _ => false)
      = cmpEnc0 n addBase accBase 1 qanc (qanc + n + 1) jy jx := by
    simp only [basisOf, pcCPre, hwacc, hwadd, hwanc, valN_toN (hxx _), valN_toN (hyy _)]
    exact pieceEnc_fold_eq n addBase accBase 1 qanc jy jx (by omega) hab haz hbz hax hbx hzx
  have hact : Gate.applyNat (inPlaceGate n lg addBase accBase 1 qanc (qanc + n + 1))
      (basisOf cxDefs (F + 2) cc pcCPre (fun _ => false))
      = cmpEnc1 n addBase accBase 1 qanc (qanc + n + 1) jy ((jy + jx) % 2 ^ n) 0 := by
    rw [hpre]
    exact inPlaceGate_action n lg addBase accBase 1 qanc (qanc + n + 1) jy jx (by omega)
      h2n hlo hhi hy2 hx2 hab haz hbz hax hbx hzx
  refine ⟨?_, ?_⟩
  · intro q hq
    simp only [writerCells, pcCPost, hwacc, hwadd, hwanc, valN_toN (hyy _), hSum,
      List.mem_append] at hq
    dsimp only
    rw [hact]
    rcases hq with (hq | hq) | hq
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem accBase 1 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, cmpEnc1_qb n addBase accBase 1 qanc (qanc + n + 1) jy _ 0 r.2 (by omega) hlt
        hbz hbx, Nat.add_comm jx jy]
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem addBase 1 n r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval]
      exact cmpEnc1_qa n addBase accBase 1 qanc (qanc + n + 1) jy _ 0 r.2 (by omega) hlt
        hab haz hax
    · obtain ⟨r, hr, hre⟩ := List.mem_map.mp hq
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qanc 1 (2 * n + 1) r hr
      subst hre
      refine ⟨by rw [hval]; omega, ?_⟩
      rw [hval, show qanc + 1 * r.2 = qanc + r.2 from by ring]
      rcases Nat.lt_or_ge r.2 (n + 1) with ht | ht
      · rw [cmpEnc1_qz n addBase accBase 1 qanc (qanc + n + 1) jy _ 0 r.2 (by omega) hzx]
        simp
      · rw [show qanc + r.2 = qanc + n + 1 + (r.2 - (n + 1)) from by omega]
        exact cmpEnc1_qx n addBase accBase 1 qanc (qanc + n + 1) jy _ 0 (r.2 - (n + 1))
          (by omega)
  · dsimp only
    exact c_eval_gateCom (inPlaceGate n lg addBase accBase 1 qanc (qanc + n + 1)) hwt _

/-- the witness context: `n = 4`, `accBase = 0`, `addBase = 4`, `qanc = 9`. -/
noncomputable def pcCCtx : Ctx :=
  { vars := [("n", ((4 : Nat) : ℂ)), ("accBase", ((0 : Nat) : ℂ)),
             ("addBase", ((4 : Nat) : ℂ)), ("qanc", ((9 : Nat) : ℂ))] }

/-- ⚠⚠ **THE ANTI-VACUITY WITNESS.**  ★ Every one of the block's three chained bounds is TIGHT:
`accBase + n = 4 = addBase`, `addBase + n + 1 = 9 = qanc`, `qanc + 2n + 1 = 18 = dim`. -/
theorem qclaPieceAddC_is_satisfiable (F G : Nat) :
    ∃ C : BaseCom 18,
      (elabAt cxGadgets [] (G + 23) []
          (Circ.call "qclaPieceAddC"
            [GExpr.lit 4, GExpr.lit 2, GExpr.lit 0, GExpr.lit 4, GExpr.lit 9]
            (MapExpr.gen (GExpr.var "#i")))).toBaseCom [] 18 [] 0 = some C
        ∧ specTriple cxPieceAddCReq cxDefs (F + 2) pcCCtx 18 C :=
  ⟨gateCom 18 (inPlaceGate 4 2 4 0 1 9 14),
   qclaPieceAddC_lower 18 4 2 0 4 9 G [] [],
   qclaPieceAddC_correct F pcCCtx 18 4 2 0 4 9 (by omega) (by norm_num) (by norm_num)
     (by omega) (by omega) (by omega) rfl rfl rfl rfl⟩

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
