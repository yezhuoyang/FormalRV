/-
  FormalRV.Audit.CainXu2026.Semantic.QclaCcx — the two CCX rows on one fold: `qclaInitG` and `qclaMask`.
-/
import FormalRV.Audit.CainXu2026.Semantic.Prep

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace FormalRV.Audit.CainXu2026.SemanticProof

open FormalRV.QParamSpec.QParamSpec
open FormalRV.QParamSpec.QParamSpec.Meaning
open FormalRV.QParamSpec.QParamSpec.Binding
open FormalRV.Shor.Program.GateLang
open FormalRV.Framework
open FormalRV.QParamSpec.CorpusRail
open FormalRV.QParam (elabAt)
open FormalRV.Framework.BaseCom

qparmspec_def cxInitGReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaInitG"
qparmspec_def cxMaskReq from "FormalRV/Audit/CainXu2026/80_CainXu2026.prog" for "qclaMask"

/-! ## §8 `qclaInitG` — THE FIRST ROW WHOSE `ensures` NESTS ONE `define` INSIDE ANOTHER

    gadget qclaInitG[…](n, qa, qb, st, qz):
      for 0 ≤ k < n:
        CCX(qa + st*k, qb + st*k, qz + k + 1)

    spec qclaInitG:
      ∀ u < 2^n . ∀ v < 2^n . ∀ z < 2^n .
        assumes {{ |u⟩_q[qa, qa+st*n : st) ⊗ |v⟩_q[qb, qb+st*n : st) ⊗ |z⟩_q[qz+1, qz+n+1) }}
        ensures {{ |u⟩ ⊗ |v⟩ ⊗ |xorN(n, z, andN(n, u, v))⟩_q[qz+1, qz+n+1) }}

⚠⚠ **`xorN(n, z, andN(n, u, v))` IS WHY `xorN_value_at` HAD TO EXIST.**  The `∀ f` form demanded
its argument at EVERY fuel, which a nested `define` can never satisfy — `.app` is the one
fuel-consuming arm, so `andN(n,u,v)` evaluates to `0` at small fuel.  Rail §8a′ now ships the
single-fuel form and this is its first consumer.

★ THE FUEL ARITHMETIC IS THE WHOLE PLUMBING: the OUTER `xorN` at `k = n` needs its argument at
`F' + n`, and the INNER `andN` chain delivers at `F + (n+1)`.  Setting `F' = F + 1` makes those the
same number — which is why this block is stated at `(F+1) + (n+1)` and not at `F + (n+1)`.

★ NO BINDER BOUND IS NEEDED HERE, unlike `qclaInitP`: the mask is `(u &&& v) % 2^n` and the band
reads only bits `< n`, so `% 2^n` is invisible.  `qclaInitP` needed `u < 2^n` because its mask was
`u` itself. -/

theorem qclaInitG_lower (dim n qa qb st qz F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+3) env
        (Circ.call "qclaInitG" [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st,
          GExpr.lit qz] MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (Com.embedU (BaseUCom.CCX (qa + st * k) (qb + st * k) (qz + k + 1))))
                Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => Circ.CCX (GExpr.lit (qa + st * (0 + k))) (GExpr.lit (qb + st * (0 + k)))
            (GExpr.lit (qz + (0 + k) + 1))) (n - 0)).toBaseCom [] dim venv 0 = _
  rw [Nat.sub_zero]
  refine toBaseCom_unrollAsc [] dim venv 0 _ _ ?_ n
  intro k
  show some (Com.embedU (BaseUCom.CCX (0 + (qa + st * (0 + k))) (0 + (qb + st * (0 + k)))
    (0 + (qz + (0 + k) + 1)))) = _
  simp only [Nat.zero_add]

/-- ★★★★★★ **`qclaInitG` MEETS ITS PARSED `assumes`/`ensures`.** -/
theorem qclaInitG_correct (F dim n qa qb st qz : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : ℕ) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : ℕ) : ℂ)) (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ))
    (hqz : c.lookupVar "qz" = ((qz : ℕ) : ℂ))
    (hst : 0 < st)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qz + j + 1)
    (hbz : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qz + j + 1)
    (hda : qa + st * n ≤ dim) (hdb : qb + st * n ≤ dim) (hdz : qz + n + 1 ≤ dim) :
    specTriple cxInitGReq cxDefs ((F+1) + (n+1)) c dim
      ((List.range n).foldl
        (fun acc k => Com.useq acc
          (Com.embedU (BaseUCom.CCX (qa + st * k) (qb + st * k) (qz + k + 1)))) Com.cskip) := by
  have haz' : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ (qz+1) + 1 * j := by
    intro i hi j hj; have := haz i hi j hj; omega
  have hbz' : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ (qz+1) + 1 * j := by
    intro i hi j hj; have := hbz i hi j hj; omega
  refine specTriple_of_basis_relabel cxInitGReq cxDefs ((F+1) + (n+1)) c dim _ _ _
    (fun c' =>
      writeBits (strideWires (qz+1) 1 n)
        (Nat.xor (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "z")))
          ((Nat.land (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "u")))
                     (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "v")))) % 2^n))
        (writeBits (strideWires qb st n)
          (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "v")))
          (writeBits (strideWires qa st n)
            (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "u"))) (fun _ => false))))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs ((F+1) + (n+1))
    [("u", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))),
     ("v", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))),
     ("z", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))] c _
  intro ju hju jv hjv jz hjz
  dsimp only
  set cc : Ctx := ((c.withVar "u" ((ju : ℕ) : ℂ)).withVar "v" ((jv : ℕ) : ℂ)).withVar
    "z" ((jz : ℕ) : ℂ) with hcc
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hAA : cc.lookupVar "qa" = ((qa : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hBB : cc.lookupVar "qb" = ((qb : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hSS : cc.lookupVar "st" = ((st : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hZB : cc.lookupVar "qz" = ((qz : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hUU : cc.lookupVar "u" = ((ju : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hVV : cc.lookupVar "v" = ((jv : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hZZ : cc.lookupVar "z" = ((jz : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEa : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qa") = ((qa : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hAA
  have hEb : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qb") = ((qb : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hBB
  have hEs : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "st") = ((st : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hSS
  have hEz : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qz") = ((qz : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hZB
  have hEu : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "u") = ((ju : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hUU
  have hEv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "v") = ((jv : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hVV
  have hEZ : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "z") = ((jz : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hZZ
  have hband : ∀ (bexp : SExpr) (bv : Nat), (∀ f, SExpr.evalF cxDefs f cc bexp = ((bv : ℕ) : ℂ)) →
      Band.wires cxDefs ((F+1) + (n+1)) cc
        (Band.strided Space.q bexp (.add bexp (.mul (.var "st") (.var "n"))) (.var "st"))
        = strideWires bv st n := by
    intro bexp bv hb
    rw [wires_strided_q cxDefs ((F+1) + (n+1)) cc _ _ _ bv (bv + st * n) st (hb _)
          (valN_add _ _ _ _ _ bv (st * n) (hb _)
            (valN_mul _ _ _ _ _ _ _ (hEs _) (hEn _))) (hEs _) hst,
        show bv + st * n - bv + st - 1 = st * n + st - 1 by omega, stride_cells n st hst]
  have hwa := hband (SExpr.var "qa") qa hEa
  have hwb := hband (SExpr.var "qb") qb hEb
  have hwz : Band.wires cxDefs ((F+1) + (n+1)) cc
      (Band.range Space.q (.add (.var "qz") (.lit 1))
        (.add (.add (.var "qz") (.var "n")) (.lit 1))) = strideWires (qz+1) 1 n := by
    rw [wires_range_q cxDefs ((F+1) + (n+1)) cc _ _ (qz+1) (qz+n+1)
          (valN_add _ _ _ _ _ qz 1 (hEz _) (valN_lit _ _ _ _))
          (valN_add _ _ _ _ _ (qz+n) 1 (valN_add _ _ _ _ _ qz n (hEz _) (hEn _))
            (valN_lit _ _ _ _)),
        show qz + n + 1 - (qz + 1) = n by omega]
  -- ★★ THE NESTED `define`, and the fuel bookkeeping that makes it fit.
  have handN : SExpr.evalF cxDefs ((F+1) + n) cc
      (SExpr.app "andN" [.var "n", .var "u", .var "v"]) = ((andNN n ju jv : Nat) : ℂ) := by
    rw [show (F+1) + n = F + (n+1) from by omega]
    exact andN_value_at cxDefs cx_andN_lookup cx_bit_lookup ju jv n F cc _ _ _
      (hEn _) (hEu _) (hEv _)
  have hxorN : toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc
      (SExpr.app "xorN" [.var "n", .var "z",
        SExpr.app "andN" [.var "n", .var "u", .var "v"]])) = xorNN n jz (andNN n ju jv) :=
    valN_toN (xorN_value_at cxDefs cx_xorN_lookup cx_bit_lookup jz (andNN n ju jv) n (F+1) cc
      _ _ _ (hEn _) (hEZ _) handN)
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwa, hwb, hwz, hxorN, valN_toN (hEu ((F+1) + (n+1))),
               valN_toN (hEv ((F+1) + (n+1))), List.mem_append] at hp
    rcases hp with hp | hp
    · rcases hp with hp | hp
      · -- the FIRST preserved band
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
        obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qa st n q hq
        subst hqe
        refine ⟨by rw [hval]; exact stride_lt_dim qa st n q.2 dim hst hlt hda, ?_⟩
        show writeBits (strideWires (qz+1) 1 n) _ (writeBits (strideWires qb st n) _
            (writeBits (strideWires qa st n)
              (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "u"))) (fun _ => false)))
            q.1 = _
        rw [hval, valN_toN (hEu ((F+1) + (n+1))),
            writeBits_stride_off (qz+1) 1 _ n _ (qa + st * q.2)
              (fun j hj he => haz' q.2 hlt j hj he),
            writeBits_stride_off qb st _ n _ (qa + st * q.2)
              (fun j hj he => hab q.2 hlt j hj he),
            writeBits_stride_at qa st ju hst n _ q.2 hlt]
      · -- the SECOND preserved band
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
        obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qb st n q hq
        subst hqe
        refine ⟨by rw [hval]; exact stride_lt_dim qb st n q.2 dim hst hlt hdb, ?_⟩
        show writeBits (strideWires (qz+1) 1 n) _ (writeBits (strideWires qb st n)
            (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "v"))) _) q.1 = _
        rw [hval, valN_toN (hEv ((F+1) + (n+1))),
            writeBits_stride_off (qz+1) 1 _ n _ (qb + st * q.2)
              (fun j hj he => hbz' q.2 hlt j hj he),
            writeBits_stride_at qb st jv hst n _ q.2 hlt]
    · -- the WRITTEN band
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem (qz+1) 1 n q hq
      subst hqe
      refine ⟨by rw [hval]
                 exact stride_lt_dim (qz+1) 1 n q.2 dim (by omega) hlt (by omega), ?_⟩
      show writeBits (strideWires (qz+1) 1 n)
          (Nat.xor (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "z")))
            ((Nat.land (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "u")))
                       (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "v")))) % 2^n))
          _ q.1 = _
      rw [hval, valN_toN (hEu ((F+1) + (n+1))), valN_toN (hEv ((F+1) + (n+1))),
          valN_toN (hEZ ((F+1) + (n+1))),
          writeBits_stride_at (qz+1) 1 _ (by omega) n _ q.2 hlt,
          testBit_xorNN jz (andNN n ju jv) n q.2 hlt, nat_xor_eq, Nat.testBit_xor,
          testBit_andNN ju jv n q.2 hlt, Nat.testBit_mod_two_pow, nat_land_eq, Nat.testBit_land]
      simp [hlt]
  · have hbasis : basisOf cxDefs ((F+1) + (n+1)) cc
        (.tensor (.tensor
            (.ketE (.var "u") (Band.strided Space.q (.var "qa")
              (.add (.var "qa") (.mul (.var "st") (.var "n"))) (.var "st")))
            (.ketE (.var "v") (Band.strided Space.q (.var "qb")
              (.add (.var "qb") (.mul (.var "st") (.var "n"))) (.var "st"))))
          (.ketE (.var "z") (Band.range Space.q (.add (.var "qz") (.lit 1))
            (.add (.add (.var "qz") (.var "n")) (.lit 1))))) (fun _ => false)
        = writeBits (strideWires (qz+1) 1 n) jz
            (writeBits (strideWires qb st n) jv
              (writeBits (strideWires qa st n) ju (fun _ => false))) := by
      simp only [basisOf, hwa, hwb, hwz, valN_toN (hEu ((F+1) + (n+1))),
                 valN_toN (hEv ((F+1) + (n+1))), valN_toN (hEZ ((F+1) + (n+1)))]
    rw [hbasis, valN_toN (hEu ((F+1) + (n+1))), valN_toN (hEv ((F+1) + (n+1))),
        valN_toN (hEZ ((F+1) + (n+1)))]
    rw [c_eval_loop_basis _
      (fun k g => update g ((qz+1) + 1 * k)
        (xor (g ((qz+1) + 1 * k)) (g (qa + st * k) && g (qb + st * k))))
      (List.range n)
      (fun k hk g => by
        have hk' := List.mem_range.mp hk
        show c_eval (Com.embedU (BaseUCom.CCX (qa + st * k) (qb + st * k) (qz + k + 1)))
              (pureOf dim g)
            = pureOf dim (update g ((qz+1) + 1 * k)
                (xor (g ((qz+1) + 1 * k)) (g (qa + st * k) && g (qb + st * k))))
        rw [show (qz+1) + 1 * k = qz + k + 1 from by omega]
        exact c_eval_ccx_basis dim (qa + st * k) (qb + st * k) (qz + k + 1)
          (stride_lt_dim qa st n k dim hst hk' hda)
          (stride_lt_dim qb st n k dim hst hk' hdb)
          (by have := stride_lt_dim (qz+1) 1 n k dim (by omega) hk'
                        (by omega : (qz+1) + 1 * n ≤ dim)
              omega)
          (hab k hk' k hk') (by have := haz k hk' k hk'; omega)
          (by have := hbz k hk' k hk'; omega) g) _]
    rw [ccxBand_fold_eq qa st qb st (qz+1) 1 n hst hst (by omega) hab haz' hbz'
          ju jv jz n (le_refl n)]

theorem qclaInitG_spec_is_about_the_parsed_call (F dim n qa qb st qz : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqa : c.lookupVar "qa" = ((qa : ℕ) : ℂ))
    (hqb : c.lookupVar "qb" = ((qb : ℕ) : ℂ)) (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ))
    (hqz : c.lookupVar "qz" = ((qz : ℕ) : ℂ)) (hst : 0 < st)
    (hab : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qb + st * j)
    (haz : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qz + j + 1)
    (hbz : ∀ i, i < n → ∀ j, j < n → qb + st * i ≠ qz + j + 1)
    (hda : qa + st * n ≤ dim) (hdb : qb + st * n ≤ dim) (hdz : qz + n + 1 ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+3) env
          (Circ.call "qclaInitG" [GExpr.lit n, GExpr.lit qa, GExpr.lit qb, GExpr.lit st,
            GExpr.lit qz] MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxInitGReq cxDefs ((F+1) + (n+1)) c dim C :=
  ⟨_, qclaInitG_lower dim n qa qb st qz G env venv,
     qclaInitG_correct F dim n qa qb st qz c hn hqa hqb hsv hqz hst hab haz hbz hda hdb hdz⟩

/-- ⚠⚠ ANTI-VACUITY.  THREE `∀/∀` disjointness hypotheses at once is exactly the shape that can be
quietly unsatisfiable.  Discharged at `qa = 0, qb = 1, st = 2, qz = 9`: the two control bands
INTERLEAVE on the even/odd wires below 6 and the target band sits at `10,11,12`. -/
theorem qclaInitG_is_satisfiable :
    ∃ C : BaseCom 16,
      (elabAt cxGadgets [] 3 [] (Circ.call "qclaInitG"
          [GExpr.lit 3, GExpr.lit 0, GExpr.lit 1, GExpr.lit 2, GExpr.lit 9]
          MapExpr.idM)).toBaseCom [] 16 [] 0 = some C
      ∧ specTriple cxInitGReq cxDefs ((0+1) + (3+1))
          (ctxOf cxInitGReq 16 [("n",3),("qa",0),("qb",1),("st",2),("qz",9)]) 16 C :=
  qclaInitG_spec_is_about_the_parsed_call 0 16 3 0 1 2 9 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by omega)
    (by intro i hi j hj; omega) (by intro i hi j hj; omega) (by intro i hi j hj; omega)
    (by omega) (by omega) (by omega) 0 [] []

/-! ## §9 `qclaMask` — the SECOND CCX row, on the same fold at different strides

    gadget qclaMask[…](n, qcat, qa, st, qm):
      for 0 ≤ k < n:
        CCX(qcat + k, qa + st*k, qm + st*k)

    spec qclaMask:
      ∀ cv < 2^n . ∀ u < 2^n . ∀ mv < 2^n .
        assumes {{ |cv⟩_q[qcat, qcat+n) ⊗ |u⟩_q[qa, qa+st*n : st) ⊗ |mv⟩_q[qm, qm+st*n : st) }}
        ensures {{ |cv⟩ ⊗ |u⟩ ⊗ |xorN(n, mv, andN(n, cv, u))⟩_q[qm, qm+st*n : st) }}

★ `ccxBand_fold_eq` at `(ps, qs, ts) = (1, st, st)` where `qclaInitG` used `(st, st, 1)`.  This
block is the one that writes its three disjointness `requires` out explicitly, which is why it is
the better witness that the fold's three hypotheses are the artifact's and not the proof's. -/

theorem qclaMask_lower (dim n qcat qa st qm F : Nat) (env venv : List (String × Nat)) :
    (elabAt cxGadgets [] (F+3) env
        (Circ.call "qclaMask" [GExpr.lit n, GExpr.lit qcat, GExpr.lit qa, GExpr.lit st,
          GExpr.lit qm] MapExpr.idM)).toBaseCom [] dim venv 0
      = some ((List.range n).foldl
                (fun acc k => Com.useq acc
                  (Com.embedU (BaseUCom.CCX (qcat + k) (qa + st * k) (qm + st * k))))
                Com.cskip) := by
  show (FormalRV.QParam.unrollAsc
          (fun k => Circ.CCX (GExpr.lit (qcat + (0 + k))) (GExpr.lit (qa + st * (0 + k)))
            (GExpr.lit (qm + st * (0 + k)))) (n - 0)).toBaseCom [] dim venv 0 = _
  rw [Nat.sub_zero]
  refine toBaseCom_unrollAsc [] dim venv 0 _ _ ?_ n
  intro k
  show some (Com.embedU (BaseUCom.CCX (0 + (qcat + (0 + k))) (0 + (qa + st * (0 + k)))
    (0 + (qm + st * (0 + k))))) = _
  simp only [Nat.zero_add]

/-- ★★★★★★ **`qclaMask` MEETS ITS PARSED `assumes`/`ensures`.** -/
theorem qclaMask_correct (F dim n qcat qa st qm : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqc : c.lookupVar "qcat" = ((qcat : ℕ) : ℂ))
    (hqa : c.lookupVar "qa" = ((qa : ℕ) : ℂ)) (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ))
    (hqm : c.lookupVar "qm" = ((qm : ℕ) : ℂ))
    (hst : 0 < st)
    (hca : ∀ i, i < n → ∀ j, j < n → qcat + i ≠ qa + st * j)
    (hcm : ∀ i, i < n → ∀ j, j < n → qcat + i ≠ qm + st * j)
    (ham : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qm + st * j)
    (hdc : qcat + n ≤ dim) (hda : qa + st * n ≤ dim) (hdm : qm + st * n ≤ dim) :
    specTriple cxMaskReq cxDefs ((F+1) + (n+1)) c dim
      ((List.range n).foldl
        (fun acc k => Com.useq acc
          (Com.embedU (BaseUCom.CCX (qcat + k) (qa + st * k) (qm + st * k)))) Com.cskip) := by
  have hca' : ∀ i, i < n → ∀ j, j < n → qcat + 1 * i ≠ qa + st * j := by
    intro i hi j hj; have := hca i hi j hj; omega
  have hcm' : ∀ i, i < n → ∀ j, j < n → qcat + 1 * i ≠ qm + st * j := by
    intro i hi j hj; have := hcm i hi j hj; omega
  have hdc' : qcat + 1 * n ≤ dim := by omega
  refine specTriple_of_basis_relabel cxMaskReq cxDefs ((F+1) + (n+1)) c dim _ _ _
    (fun c' =>
      writeBits (strideWires qm st n)
        (Nat.xor (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "mv")))
          ((Nat.land (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "cv")))
                     (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "u")))) % 2^n))
        (writeBits (strideWires qa st n)
          (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "u")))
          (writeBits (strideWires qcat 1 n)
            (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) c' (SExpr.var "cv"))) (fun _ => false))))
    rfl rfl rfl rfl ?_
  show underBinders cxDefs ((F+1) + (n+1))
    [("cv", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))),
     ("u", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n"))),
     ("mv", some (SExpr.pow (SExpr.lit 2) (SExpr.var "n")))] c _
  intro jc hjc ju hju jm hjm
  dsimp only
  set cc : Ctx := ((c.withVar "cv" ((jc : ℕ) : ℂ)).withVar "u" ((ju : ℕ) : ℂ)).withVar
    "mv" ((jm : ℕ) : ℂ) with hcc
  have hnn : cc.lookupVar "n" = ((n : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hCC : cc.lookupVar "qcat" = ((qcat : ℕ) : ℂ) := by
    rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hAA : cc.lookupVar "qa" = ((qa : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hSS : cc.lookupVar "st" = ((st : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hMM : cc.lookupVar "qm" = ((qm : ℕ) : ℂ) := by rw [hcc]; simpa [Ctx.withVar, Ctx.lookupVar]
  have hcv : cc.lookupVar "cv" = ((jc : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have huu : cc.lookupVar "u" = ((ju : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hmv : cc.lookupVar "mv" = ((jm : ℕ) : ℂ) := by rw [hcc]; simp [Ctx.withVar, Ctx.lookupVar]
  have hEn : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "n") = ((n : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hnn
  have hEc : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qcat") = ((qcat : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hCC
  have hEa : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qa") = ((qa : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hAA
  have hEs : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "st") = ((st : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hSS
  have hEm : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "qm") = ((qm : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hMM
  have hEcv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "cv") = ((jc : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hcv
  have hEu : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "u") = ((ju : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ huu
  have hEmv : ∀ f, SExpr.evalF cxDefs f cc (SExpr.var "mv") = ((jm : ℕ) : ℂ) :=
    fun f => valN_var _ _ _ _ _ hmv
  have hband : ∀ (bexp : SExpr) (bv : Nat), (∀ f, SExpr.evalF cxDefs f cc bexp = ((bv : ℕ) : ℂ)) →
      Band.wires cxDefs ((F+1) + (n+1)) cc
        (Band.strided Space.q bexp (.add bexp (.mul (.var "st") (.var "n"))) (.var "st"))
        = strideWires bv st n := by
    intro bexp bv hb
    rw [wires_strided_q cxDefs ((F+1) + (n+1)) cc _ _ _ bv (bv + st * n) st (hb _)
          (valN_add _ _ _ _ _ bv (st * n) (hb _)
            (valN_mul _ _ _ _ _ _ _ (hEs _) (hEn _))) (hEs _) hst,
        show bv + st * n - bv + st - 1 = st * n + st - 1 by omega, stride_cells n st hst]
  have hwa := hband (SExpr.var "qa") qa hEa
  have hwm := hband (SExpr.var "qm") qm hEm
  have hwc : Band.wires cxDefs ((F+1) + (n+1)) cc
      (Band.range Space.q (.var "qcat") (.add (.var "qcat") (.var "n")))
      = strideWires qcat 1 n := by
    rw [wires_range_q cxDefs ((F+1) + (n+1)) cc _ _ qcat (qcat + n) (hEc _)
          (valN_add _ _ _ _ _ qcat n (hEc _) (hEn _)),
        show qcat + n - qcat = n by omega]
  have handN : SExpr.evalF cxDefs ((F+1) + n) cc
      (SExpr.app "andN" [.var "n", .var "cv", .var "u"]) = ((andNN n jc ju : Nat) : ℂ) := by
    rw [show (F+1) + n = F + (n+1) from by omega]
    exact andN_value_at cxDefs cx_andN_lookup cx_bit_lookup jc ju n F cc _ _ _
      (hEn _) (hEcv _) (hEu _)
  have hxorN : toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc
      (SExpr.app "xorN" [.var "n", .var "mv",
        SExpr.app "andN" [.var "n", .var "cv", .var "u"]])) = xorNN n jm (andNN n jc ju) :=
    valN_toN (xorN_value_at cxDefs cx_xorN_lookup cx_bit_lookup jm (andNN n jc ju) n (F+1) cc
      _ _ _ (hEn _) (hEmv _) handN)
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [writerCells, hwa, hwm, hwc, hxorN, valN_toN (hEcv ((F+1) + (n+1))),
               valN_toN (hEu ((F+1) + (n+1))), List.mem_append] at hp
    rcases hp with hp | hp
    · rcases hp with hp | hp
      · -- the CONTROL band `cv`, read through BOTH later writes
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
        obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qcat 1 n q hq
        subst hqe
        refine ⟨by rw [hval]; exact stride_lt_dim qcat 1 n q.2 dim (by omega) hlt hdc', ?_⟩
        show writeBits (strideWires qm st n) _ (writeBits (strideWires qa st n) _
            (writeBits (strideWires qcat 1 n)
              (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "cv"))) (fun _ => false)))
            q.1 = _
        rw [hval, valN_toN (hEcv ((F+1) + (n+1))),
            writeBits_stride_off qm st _ n _ (qcat + 1 * q.2)
              (fun j hj he => hcm' q.2 hlt j hj he),
            writeBits_stride_off qa st _ n _ (qcat + 1 * q.2)
              (fun j hj he => hca' q.2 hlt j hj he),
            writeBits_stride_at qcat 1 jc (by omega) n _ q.2 hlt]
      · -- the CONTROL band `u`
        obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
        obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qa st n q hq
        subst hqe
        refine ⟨by rw [hval]; exact stride_lt_dim qa st n q.2 dim hst hlt hda, ?_⟩
        show writeBits (strideWires qm st n) _ (writeBits (strideWires qa st n)
            (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "u"))) _) q.1 = _
        rw [hval, valN_toN (hEu ((F+1) + (n+1))),
            writeBits_stride_off qm st _ n _ (qa + st * q.2)
              (fun j hj he => ham q.2 hlt j hj he),
            writeBits_stride_at qa st ju hst n _ q.2 hlt]
    · -- the WRITTEN band
      obtain ⟨q, hq, hqe⟩ := List.mem_map.mp hp
      obtain ⟨hlt, hval⟩ := stride_zipIdx_mem qm st n q hq
      subst hqe
      refine ⟨by rw [hval]; exact stride_lt_dim qm st n q.2 dim hst hlt hdm, ?_⟩
      show writeBits (strideWires qm st n)
          (Nat.xor (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "mv")))
            ((Nat.land (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "cv")))
                       (toN (SExpr.evalF cxDefs ((F+1) + (n+1)) cc (SExpr.var "u")))) % 2^n))
          _ q.1 = _
      rw [hval, valN_toN (hEcv ((F+1) + (n+1))), valN_toN (hEu ((F+1) + (n+1))),
          valN_toN (hEmv ((F+1) + (n+1))),
          writeBits_stride_at qm st _ hst n _ q.2 hlt,
          testBit_xorNN jm (andNN n jc ju) n q.2 hlt, nat_xor_eq, Nat.testBit_xor,
          testBit_andNN jc ju n q.2 hlt, Nat.testBit_mod_two_pow, nat_land_eq, Nat.testBit_land]
      simp [hlt]
  · have hbasis : basisOf cxDefs ((F+1) + (n+1)) cc
        (.tensor (.tensor
            (.ketE (.var "cv") (Band.range Space.q (.var "qcat")
              (.add (.var "qcat") (.var "n"))))
            (.ketE (.var "u") (Band.strided Space.q (.var "qa")
              (.add (.var "qa") (.mul (.var "st") (.var "n"))) (.var "st"))))
          (.ketE (.var "mv") (Band.strided Space.q (.var "qm")
            (.add (.var "qm") (.mul (.var "st") (.var "n"))) (.var "st")))) (fun _ => false)
        = writeBits (strideWires qm st n) jm
            (writeBits (strideWires qa st n) ju
              (writeBits (strideWires qcat 1 n) jc (fun _ => false))) := by
      simp only [basisOf, hwa, hwm, hwc, valN_toN (hEcv ((F+1) + (n+1))),
                 valN_toN (hEu ((F+1) + (n+1))), valN_toN (hEmv ((F+1) + (n+1)))]
    rw [hbasis, valN_toN (hEcv ((F+1) + (n+1))), valN_toN (hEu ((F+1) + (n+1))),
        valN_toN (hEmv ((F+1) + (n+1)))]
    rw [c_eval_loop_basis _
      (fun k g => update g (qm + st * k)
        (xor (g (qm + st * k)) (g (qcat + 1 * k) && g (qa + st * k))))
      (List.range n)
      (fun k hk g => by
        have hk' := List.mem_range.mp hk
        show c_eval (Com.embedU (BaseUCom.CCX (qcat + k) (qa + st * k) (qm + st * k)))
              (pureOf dim g)
            = pureOf dim (update g (qm + st * k)
                (xor (g (qm + st * k)) (g (qcat + 1 * k) && g (qa + st * k))))
        rw [show qcat + 1 * k = qcat + k from by omega]
        exact c_eval_ccx_basis dim (qcat + k) (qa + st * k) (qm + st * k)
          (by have := stride_lt_dim qcat 1 n k dim (by omega) hk' hdc'; omega)
          (stride_lt_dim qa st n k dim hst hk' hda)
          (stride_lt_dim qm st n k dim hst hk' hdm)
          (by have := hca k hk' k hk'; omega) (by have := hcm k hk' k hk'; omega)
          (ham k hk' k hk') g) _]
    rw [ccxBand_fold_eq qcat 1 qa st qm st n (by omega) hst hst hca' hcm' ham
          jc ju jm n (le_refl n)]

theorem qclaMask_spec_is_about_the_parsed_call (F dim n qcat qa st qm : Nat) (c : Ctx)
    (hn : c.lookupVar "n" = ((n : ℕ) : ℂ)) (hqc : c.lookupVar "qcat" = ((qcat : ℕ) : ℂ))
    (hqa : c.lookupVar "qa" = ((qa : ℕ) : ℂ)) (hsv : c.lookupVar "st" = ((st : ℕ) : ℂ))
    (hqm : c.lookupVar "qm" = ((qm : ℕ) : ℂ)) (hst : 0 < st)
    (hca : ∀ i, i < n → ∀ j, j < n → qcat + i ≠ qa + st * j)
    (hcm : ∀ i, i < n → ∀ j, j < n → qcat + i ≠ qm + st * j)
    (ham : ∀ i, i < n → ∀ j, j < n → qa + st * i ≠ qm + st * j)
    (hdc : qcat + n ≤ dim) (hda : qa + st * n ≤ dim) (hdm : qm + st * n ≤ dim)
    (G : Nat) (env venv : List (String × Nat)) :
    ∃ C : BaseCom dim,
      (elabAt cxGadgets [] (G+3) env
          (Circ.call "qclaMask" [GExpr.lit n, GExpr.lit qcat, GExpr.lit qa, GExpr.lit st,
            GExpr.lit qm] MapExpr.idM)).toBaseCom [] dim venv 0 = some C
      ∧ specTriple cxMaskReq cxDefs ((F+1) + (n+1)) c dim C :=
  ⟨_, qclaMask_lower dim n qcat qa st qm G env venv,
     qclaMask_correct F dim n qcat qa st qm c hn hqc hqa hsv hqm hst hca hcm ham hdc hda hdm⟩

/-- ⚠⚠ ANTI-VACUITY at `qcat = 0, qa = 3, qm = 4, st = 2` — the control band is contiguous at
`0,1,2` and the two strided bands interleave at `3,5,7` and `4,6,8`, so all THREE disjointness
`requires` are met by genuinely overlapping-in-range but wire-disjoint layouts. -/
theorem qclaMask_is_satisfiable :
    ∃ C : BaseCom 16,
      (elabAt cxGadgets [] 3 [] (Circ.call "qclaMask"
          [GExpr.lit 3, GExpr.lit 0, GExpr.lit 3, GExpr.lit 2, GExpr.lit 4]
          MapExpr.idM)).toBaseCom [] 16 [] 0 = some C
      ∧ specTriple cxMaskReq cxDefs ((0+1) + (3+1))
          (ctxOf cxMaskReq 16 [("n",3),("qcat",0),("qa",3),("st",2),("qm",4)]) 16 C :=
  qclaMask_spec_is_about_the_parsed_call 0 16 3 0 3 2 4 _
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by simp [ctxOf, natEnv, Ctx.lookupVar])
    (by simp [ctxOf, natEnv, Ctx.lookupVar]) (by omega)
    (by intro i hi j hj; interval_cases i <;> interval_cases j <;> omega)
    (by intro i hi j hj; interval_cases i <;> interval_cases j <;> omega)
    (by intro i hi j hj; interval_cases i <;> interval_cases j <;> omega)
    (by omega) (by omega) (by omega) 0 [] []

end FormalRV.Audit.CainXu2026.SemanticProof

-- reparse-2026-08-29
